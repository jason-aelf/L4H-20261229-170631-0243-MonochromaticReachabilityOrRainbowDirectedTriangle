import Std.Sat.CNF
import Std.Tactic.BVDecide.LRAT

open Std.Sat
open Std.Tactic.BVDecide

private def requireSome {α : Type} (val : Option α) (message : String) : Except String α :=
  match val with
  | some a => .ok a
  | none => .error message

def parseDimacsClause (line : String) : Except String (CNF.Clause Nat) := do
  let (numbers : List Int) ← (line.splitOn " ").mapM fun field =>
    requireSome field.toInt? s!"Expected a DIMACS integer, got '{field}'"
  match numbers.reverse with
  | 0 :: tail =>
    tail.reverse.foldlM (init := CNF.Clause.empty) fun clause lit =>
      if lit == 0 then
        .error "Unexpected zero in clause body"
      else
        .ok (clause.add (lit.natAbs - 1) (decide (lit > 0)))
  | _ => .error "Missing DIMACS clause terminator"

def parseDimacs (input : String) : Except String (CNF Nat) := do
  match input.splitOn "\n" with
  | header :: lines =>
    match header.splitOn " " with
    | ["p", "cnf", vars, count] =>
      let _ ← requireSome vars.toNat? "Invalid variable count"
      let count ← requireSome count.toNat? "Invalid clause count"
      let data := lines.filter (· != "")
      if data.length != count then
        .error "Unexpected DIMACS clause count"
      else
        data.foldlM (init := CNF.empty) fun cnf line => do
          return cnf.add (← parseDimacsClause line)
    | _ => .error "Invalid DIMACS header"
  | _ => .error "Missing DIMACS header"

def replayLRAT (cnf : CNF Nat) (actions : Array LRAT.IntAction) : Bool :=
  LRAT.check actions cnf

theorem replayLRAT_sound {cnf : CNF Nat} {actions : Array LRAT.IntAction}
    (h : replayLRAT cnf actions = true) : cnf.Unsat :=
  LRAT.check_sound actions cnf h

def main (args : List String) : IO UInt32 := do
  let [cnfPath, certPath] := args
    | throw (IO.userError "Usage: lean --run CertificateCheck.lean FILE.cnf FILE.lrat")
  let cnf ← IO.ofExcept (parseDimacs (← IO.FS.readFile cnfPath))
  let proof ← LRAT.loadLRATProof certPath
  if replayLRAT cnf proof then
    IO.println s!"{cnfPath} VERIFIED by Lean Std LRAT checker"
    return 0
  else
    IO.println s!"{cnfPath} REJECTED by Lean Std LRAT checker"
    return 1

#print axioms replayLRAT_sound

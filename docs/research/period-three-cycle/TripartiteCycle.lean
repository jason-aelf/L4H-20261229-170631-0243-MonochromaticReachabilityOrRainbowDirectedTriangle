import Std

namespace PeriodicTournament

/-- A directed cycle traversing three residue classes in strict rotation in a finite
tournament forces a directed triangle with one vertex from each class. -/
theorem transversalTriangle (n : Nat) (hSize : 3 ≤ n) (hMultiple : 3 ∣ n)
    (arc : Nat → Nat → Prop)
    (hTournament : ∀ x y, x < n → y < n → x ≠ y → (arc x y ↔ ¬ arc y x))
    (hCycle : ∀ i, arc (i % n) ((i + 1) % n)) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ x % 3 ≠ y % 3 ∧
      y % 3 ≠ z % 3 ∧ z % 3 ≠ x % 3 ∧ arc x y ∧ arc y z ∧ arc z x := by
  classical
  apply Classical.byContradiction
  intro hNo
  have hn : 0 < n := by omega
  have modClass (i : Nat) : i % n % 3 = i % 3 :=
    Nat.mod_mod_of_dvd i hMultiple
  have close (i a b : Nat) (ha : a % 3 ≠ 0) (hab : a % 3 = b % 3)
      (hf : arc (i % n) ((i + a) % n))
      (hg : arc ((i + a) % n) ((i + a + b) % n)) :
      arc (i % n) ((i + a + b) % n) := by
    have hxy : i % n % 3 ≠ (i + a) % n % 3 := by
      simp only [modClass]
      omega
    have hyz : (i + a) % n % 3 ≠ (i + a + b) % n % 3 := by
      simp only [modClass]
      omega
    have hzx : (i + a + b) % n % 3 ≠ i % n % 3 := by
      simp only [modClass]
      omega
    have hne : i % n ≠ (i + a + b) % n := fun h => hzx (congrArg (· % 3) h.symm)
    apply (hTournament _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hne).mpr
    intro hb
    exact hNo ⟨_, _, _, Nat.mod_lt _ hn, Nat.mod_lt _ hn, Nat.mod_lt _ hn,
      hxy, hyz, hzx, hf, hg, hb⟩
  have allSteps (d : Nat) (hd : 0 < d) (hdn : d < n) (hColor : d % 3 ≠ 0) :
      ∀ i, arc (i % n) ((i + d) % n) := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i
      by_cases hOne : d = 1
      · simpa [hOne] using hCycle i
      let a : Nat := if d % 3 = 2 then 1 else 2
      have ha : 0 < a ∧ a < d ∧ a % 3 ≠ 0 ∧ a % 3 = (d - a) % 3 := by
        dsimp [a]
        split <;> omega
      have hb : 0 < d - a ∧ d - a < d ∧ (d - a) % 3 ≠ 0 := by
        omega
      have step := close i a (d - a) ha.2.2.1 ha.2.2.2
        (ih a ha.2.1 ha.1 (by omega) ha.2.2.1 i)
        (ih (d - a) hb.2.1 hb.1 (by omega) hb.2.2 (i + a))
      have hsum : i + a + (d - a) = i + d := by omega
      simpa only [hsum] using step
  have hMod : n % 3 = 0 := Nat.mod_eq_zero_of_dvd hMultiple
  have hForward : arc 0 1 := by
    simpa [Nat.mod_eq_of_lt (show 1 < n by omega)] using hCycle 0
  have hBackward : arc 1 0 := by
    have hStep := allSteps (n - 1) (by omega) (by omega) (by omega) 1
    rwa [show 1 + (n - 1) = n by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (show 1 < n by omega)] at hStep
  exact (hTournament 0 1 (by omega) (by omega) (by decide)).mp hForward hBackward

/-- When each unordered class pair has its own color, the transversal
triangle is rainbow, independently of colors within a class. -/
theorem pairColoredRainbow (n : Nat) (hSize : 3 ≤ n) (hMultiple : 3 ∣ n)
    (arc : Nat → Nat → Prop) (color : Nat → Nat → Nat)
    (hTournament : ∀ x y, x < n → y < n → x ≠ y → (arc x y ↔ ¬ arc y x))
    (hCycle : ∀ i, arc (i % n) ((i + 1) % n))
    (hPalette : ∀ x y, x < n → y < n → x % 3 ≠ y % 3 → arc x y →
      color x y = (6 - x % 3 - y % 3) % 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ arc x y ∧ arc y z ∧ arc z x ∧
      color x y ≠ color y z ∧ color y z ≠ color z x ∧ color z x ≠ color x y := by
  obtain ⟨x, y, z, hx, hy, hz, hnxy, hnyz, hnzx, hxy, hyz, hzx⟩ :=
    transversalTriangle n hSize hMultiple arc hTournament hCycle
  have cxy := hPalette x y hx hy hnxy hxy
  have cyz := hPalette y z hy hz hnyz hyz
  have czx := hPalette z x hz hx hnzx hzx
  refine ⟨x, y, z, hx, hy, hz, hxy, hyz, hzx, ?_, ?_, ?_⟩ <;> omega

#print axioms transversalTriangle
#print axioms pairColoredRainbow

end PeriodicTournament

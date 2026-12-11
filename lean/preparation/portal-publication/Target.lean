import Mathlib

def wishpool_target_prop : Prop :=
  let idealCount (r m : ℕ) : ℕ :=
    Nat.card {D : Finset (Multiset (Fin r)) //
      D.card = m ∧
        ∀ x ∈ D, 2 ≤ x.card ∧ ∀ y ≤ x, 2 ≤ y.card → y ∈ D}
  ∃ rows : ℕ → Polynomial ℚ,
    let alpha (m z : ℕ) : ℚ :=
      if z ≤ 2 * m then (rows m).coeff (2 * m - z) else 0
    (∀ m r : ℕ, (rows m).eval (r : ℚ) =
      (2 : ℚ) ^ m * (m.factorial : ℚ) * (idealCount r m : ℚ)) ∧
    (∀ m : ℕ, (rows m).natDegree ≤ 2 * m) ∧
    ∃ beta : ℕ → ℕ → ℚ,
      beta 0 0 = 1 ∧
      (∀ y : ℕ, 0 < y → beta (2 * y) y = 0) ∧
      (∀ z y : ℕ, z / 2 < y → beta z y = 0) ∧
      ∀ m z : ℕ,
        alpha m z =
          Finset.sum (Finset.range (z / 2 + 1))
            (fun y => (m.choose (z - y) : ℚ) * beta z y)

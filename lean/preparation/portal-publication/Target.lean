import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m p : ℕ), 0 < m → Nat.Prime p →
    let primorial := ((Finset.range (m + 1)).filter Nat.Prime).prod (fun q => q)
    Nat.ModEq primorial p 1 →
      ∃ f : Polynomial ℤ, ∀ j : ℕ, j ≤ m → f.eval (j : ℤ) = (p : ℤ) ^ j

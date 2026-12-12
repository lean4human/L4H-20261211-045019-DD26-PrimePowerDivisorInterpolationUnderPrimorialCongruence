import Target

private theorem factorial_dvd_power_of_small_prime_dvd {a k : ℕ} (ha : a ≠ 0)
    (hprime : ∀ q : ℕ, q.Prime → q ≤ k → q ∣ a) :
    k.factorial ∣ a ^ k := by
  apply (Nat.factorization_le_iff_dvd k.factorial_ne_zero (pow_ne_zero k ha)).mp
  intro q
  by_cases hq : q.Prime
  · by_cases hqk : q ≤ k
    · have hone : 1 ≤ a.factorization q :=
        (hq.dvd_iff_one_le_factorization ha).mp (hprime q hq hqk)
      calc
        k.factorial.factorization q ≤ k / (q - 1) :=
          Nat.factorization_factorial_le_div_pred hq k
        _ ≤ k := Nat.div_le_self _ _
        _ ≤ (a ^ k).factorization q := by
          simpa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using
            (Nat.mul_le_mul_left k hone)
    · rw [Nat.factorization_factorial_eq_zero_of_lt (Nat.lt_of_not_ge hqk)]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime k.factorial hq]
    exact Nat.zero_le _

theorem wishpool_solution : wishpool_target_prop := by
  classical
  dsimp [wishpool_target_prop]
  intro m p _ hp hmod
  let a := p - 1
  have ha : a ≠ 0 := by
    dsimp [a]
    have := hp.two_le
    omega
  have hprimorial : (∏ q ∈ (Finset.range (m + 1)).filter Nat.Prime, q) ∣ a :=
    Nat.modEq_iff_dvd' hp.one_lt.le |>.mp hmod.symm
  have hsmall (k : ℕ) (hk : k ≤ m) : k.factorial ∣ a ^ k := by
    apply factorial_dvd_power_of_small_prime_dvd ha
    intro q hq hqk
    exact (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hq⟩)).trans hprimorial
  refine ⟨∑ k ∈ Finset.range (m + 1),
    Polynomial.C (↑(a ^ k / k.factorial) : ℤ) * descPochhammer ℤ k, ?_⟩
  intro j hj
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  calc
    _ = ∑ k ∈ Finset.range (m + 1), (a : ℤ) ^ k * (j.choose k : ℤ) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdiv : ((a ^ k / k.factorial : ℕ) : ℤ) * (k.factorial : ℤ) =
          (a : ℤ) ^ k := by
        exact_mod_cast Nat.div_mul_cancel (hsmall k hk')
      rw [← mul_assoc, hdiv]
    _ = ∑ k ∈ Finset.range (j + 1), (a : ℤ) ^ k * (j.choose k : ℤ) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj))
      intro k _ hk
      have hjk : j < k := by
        simpa [Finset.mem_range] using hk
      simp [Nat.choose_eq_zero_of_lt hjk]
    _ = (p : ℤ) ^ j := by
      have hbase : (a : ℤ) + 1 = p := by
        exact_mod_cast Nat.sub_add_cancel hp.one_lt.le
      rw [← hbase, add_pow]
      simp

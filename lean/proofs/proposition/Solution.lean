import Target

-- Part A: Binomial-basis polynomials and negative binomial identity

private noncomputable def choosePoly0BC1 (d : ℕ) : Polynomial ℚ :=
  Polynomial.C ((d.factorial : ℚ)⁻¹) * descPochhammer ℚ d

private lemma choosePoly0BC1_eval_nat (d n : ℕ) :
    (choosePoly0BC1 d).eval (n : ℚ) = (n.choose d : ℚ) := by
  simp only [choosePoly0BC1, Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
  have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hch : (n.descFactorial d : ℚ) = (d.factorial : ℚ) * (n.choose d : ℚ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n d
  rw [hch, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

private lemma choosePoly0BC1_natDegree (d : ℕ) :
    (choosePoly0BC1 d).natDegree = d := by
  unfold choosePoly0BC1
  have hfac : ((d.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  rw [Polynomial.natDegree_C_mul hfac, descPochhammer_natDegree]

private lemma choosePoly0BC1_leadingCoeff (d : ℕ) :
    (choosePoly0BC1 d).leadingCoeff = (d.factorial : ℚ)⁻¹ := by
  unfold choosePoly0BC1
  have hmon : (descPochhammer ℚ d).Monic := monic_descPochhammer ℚ d
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]

private lemma exists_choosePoly0BC1_expansion :
    ∀ (d : ℕ) (P : Polynomial ℚ), P.natDegree ≤ d →
      ∃ c : ℕ → ℚ, P = (Finset.range (d + 1)).sum (fun k => Polynomial.C (c k) * choosePoly0BC1 k) := by
  intro d
  induction d with
  | zero =>
    intro P hP
    refine ⟨fun _ => P.coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    simp only [choosePoly0BC1, Nat.factorial_zero, Nat.cast_one, inv_one,
      descPochhammer_zero, map_one, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hP
  | succ d ih =>
    intro P hP
    let a : ℚ := P.coeff (d + 1) * ((d + 1).factorial : ℚ)
    let Q : Polynomial ℚ := P - Polynomial.C a * choosePoly0BC1 (d + 1)
    have hQdeg : Q.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
      intro k hk
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hch_deg : (choosePoly0BC1 (d + 1)).natDegree = d + 1 := choosePoly0BC1_natDegree (d + 1)
      by_cases hkeq : k = d + 1
      · subst hkeq
        have hlc : (choosePoly0BC1 (d + 1)).coeff (d + 1) = (((d + 1).factorial : ℚ)⁻¹) := by
          have h1 : (choosePoly0BC1 (d + 1)).coeff (choosePoly0BC1 (d + 1)).natDegree =
              (choosePoly0BC1 (d + 1)).leadingCoeff := rfl
          rw [hch_deg] at h1
          rw [h1, choosePoly0BC1_leadingCoeff]
        rw [hlc]
        have hfac : (((d + 1).factorial : ℚ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
        dsimp [a]
        field_simp [hfac]
        ring
      · have hkgt : d + 1 < k := by omega
        have h1 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hkgt)
        have h2 : (choosePoly0BC1 (d + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hch_deg]; exact hkgt)
        rw [h1, h2, mul_zero, sub_zero]
    obtain ⟨c, hQ⟩ := ih Q hQdeg
    refine ⟨fun k => if k = d + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : (Finset.range (d + 1)).sum
        (fun k => Polynomial.C (if k = d + 1 then a else c k) * choosePoly0BC1 k) = Q := by
      rw [hQ]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hne : k ≠ d + 1 := by
        rw [Finset.mem_range] at hk
        omega
      simp [hne]
    rw [hsum]
    dsimp [Q]
    ring

private lemma sum_range_choose_nat (k u : ℕ) :
    (Finset.range u).sum (fun i => i.choose k) = u.choose (k + 1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (d : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (s.sum f).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma exists_sum_poly0BC1 (d : ℕ) (R : Polynomial ℚ) (hR : R.natDegree ≤ d) :
    ∃ S : Polynomial ℚ, S.natDegree ≤ d + 1 ∧
      ∀ u : ℕ, S.eval (u : ℚ) = (Finset.range u).sum (fun i => R.eval (i : ℚ)) := by
  obtain ⟨c, hRc⟩ := exists_choosePoly0BC1_expansion d R hR
  let S : Polynomial ℚ :=
    (Finset.range (d + 1)).sum (fun k => Polynomial.C (c k) * choosePoly0BC1 (k + 1))
  refine ⟨S, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall _ _ (d + 1) (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [choosePoly0BC1_natDegree]
    omega
  · intro u
    simp only [S, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      choosePoly0BC1_eval_nat]
    have hR_eval : ∀ i : ℕ, R.eval (i : ℚ) =
        (Finset.range (d + 1)).sum (fun k => c k * (i.choose k : ℚ)) := by
      intro i
      conv_lhs => rw [hRc]
      simp [Polynomial.eval_finsetSum, choosePoly0BC1_eval_nat]
    simp_rw [hR_eval]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.mul_sum]
    have hs : ((Finset.range u).sum (fun i => (i.choose k : ℚ))) = (u.choose (k + 1) : ℚ) := by
      exact_mod_cast sum_range_choose_nat k u
    rw [hs]

private def negBinom0BC1 (b i : ℕ) : ℚ :=
  if b = 0 then (if i = 0 then 1 else 0)
  else ((-1 : ℚ) ^ i) * (((b + i - 1).choose i : ℕ) : ℚ)

private lemma choose_sub_one_eq_alt_sum (M u : ℕ) (hM : 1 ≤ M) :
    (((M - 1).choose u : ℕ) : ℚ) =
      (Finset.range (u + 1)).sum (fun k => ((-1 : ℚ) ^ k) * ((M.choose (u - k) : ℕ) : ℚ)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hpas : ((M.choose (u + 1) : ℕ) : ℚ) =
        (((M - 1).choose u : ℕ) : ℚ) + (((M - 1).choose (u + 1) : ℕ) : ℚ) := by
      have h1 : (M - 1).succ = M := by omega
      have hnat : (M - 1).succ.choose (u + 1) = (M - 1).choose u + (M - 1).choose (u + 1) :=
        Nat.choose_succ_succ (M - 1) u
      rw [h1] at hnat
      exact_mod_cast hnat
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul]
    have hshift : (Finset.range (u + 1)).sum
        (fun k => ((-1 : ℚ) ^ (k + 1)) * ((M.choose (u + 1 - (k + 1)) : ℕ) : ℚ)) =
        - (Finset.range (u + 1)).sum
          (fun k => ((-1 : ℚ) ^ k) * ((M.choose (u - k) : ℕ) : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [pow_succ]
    rw [hshift, ← ih]
    linarith

private lemma sum_negBinom_step (b i : ℕ) :
    (Finset.range (i + 1)).sum (fun k => ((-1 : ℚ) ^ (i - k)) * negBinom0BC1 b k) =
      negBinom0BC1 (b + 1) i := by
  by_cases hb : b = 0
  · subst hb
    simp [negBinom0BC1]
  · simp only [negBinom0BC1, hb, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    have hpow : ∀ k ∈ Finset.range (i + 1),
        ((-1 : ℚ) ^ (i - k)) * (((-1 : ℚ) ^ k) * (((b + k - 1).choose k : ℕ) : ℚ)) =
        ((-1 : ℚ) ^ i) * (((b + k - 1).choose k : ℕ) : ℚ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum]
    congr 1
    have hnat : (Finset.range (i + 1)).sum (fun k => (b + k - 1).choose k) = (b + i).choose i := by
      clear hpow
      induction i with
      | zero => simp
      | succ i ihi =>
        rw [Finset.sum_range_succ, ihi]
        have h1 : b + (i + 1) - 1 = b + i := by omega
        rw [h1]
        have h2 : (b + i).succ = b + (i + 1) := by omega
        rw [← h2, Nat.choose_succ_succ]
    have h2 : b + 1 + i - 1 = b + i := by omega
    rw [h2]
    exact_mod_cast hnat

private lemma choose_sub_eq_sum_negBinom0BC1 (N b u : ℕ) (hb : b ≤ N) :
    (((N - b).choose u : ℕ) : ℚ) =
      (Finset.range (u + 1)).sum (fun i => ((N.choose (u - i) : ℕ) : ℚ) * negBinom0BC1 b i) := by
  induction b generalizing u with
  | zero =>
    simp [negBinom0BC1]
  | succ b ih =>
    have hMb : 1 ≤ N - b := by omega
    have hsub : N - (b + 1) = N - b - 1 := by omega
    rw [hsub, choose_sub_one_eq_alt_sum (N - b) u hMb]
    have hstep : ∀ k ∈ Finset.range (u + 1),
        ((-1 : ℚ) ^ k) * (((N - b).choose (u - k) : ℕ) : ℚ) =
        (Finset.range (u - k + 1)).sum (fun j =>
          ((N.choose (u - (k + j)) : ℕ) : ℚ) * (((-1 : ℚ) ^ k) * negBinom0BC1 b j)) := by
      intro k hk
      rw [ih (u - k) (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hsub2 : u - k - j = u - (k + j) := by omega
      rw [hsub2]
      ring
    rw [Finset.sum_congr rfl hstep]
    have hreidx :
        (Finset.range (u + 1)).sum (fun k =>
          (Finset.range (u - k + 1)).sum (fun j =>
            ((N.choose (u - (k + j)) : ℕ) : ℚ) * (((-1 : ℚ) ^ k) * negBinom0BC1 b j))) =
        (Finset.range (u + 1)).sum (fun i =>
          ((N.choose (u - i) : ℕ) : ℚ) *
            (Finset.range (i + 1)).sum (fun j => ((-1 : ℚ) ^ (i - j)) * negBinom0BC1 b j)) := by
      trans ((Finset.range (u + 1)).sigma (fun k => Finset.range (u - k + 1))).sum (fun p =>
          ((N.choose (u - (p.1 + p.2)) : ℕ) : ℚ) * (((-1 : ℚ) ^ p.1) * negBinom0BC1 b p.2))
      · rw [Finset.sum_sigma]
      trans ((Finset.range (u + 1)).sigma (fun i => Finset.range (i + 1))).sum (fun p =>
          ((N.choose (u - p.1) : ℕ) : ℚ) * (((-1 : ℚ) ^ (p.1 - p.2)) * negBinom0BC1 b p.2))
      · refine Finset.sum_nbij (fun p => ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
          omega
        · intro p1 _ p2 _ heq
          rcases p1 with ⟨a1, b1⟩
          rcases p2 with ⟨a2, b2⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          have hb_eq : b1 = b2 := heq.2
          subst hb_eq
          have ha_eq : a1 = a2 := by omega
          subst ha_eq
          rfl
        · intro q hq
          rcases q with ⟨q1, q2⟩
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
          refine ⟨⟨q1 - q2, q2⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
            omega
          · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
            omega
        · intro p _
          simp only [Nat.add_sub_cancel]
      · rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
    rw [hreidx]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sum_negBinom_step]

-- Part B: P_u(r) and top-indexed coefficients q_t(u)

private noncomputable def pPoly0BC1 (u : ℕ) : Polynomial ℚ :=
  (Finset.range u).prod (fun i => Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (2 * (i : ℚ)))

private lemma pPoly0BC1_succ (u : ℕ) :
    pPoly0BC1 (u + 1) = pPoly0BC1 u * (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (2 * (u : ℚ))) := by
  simp [pPoly0BC1, Finset.prod_range_succ]

private lemma pPoly0BC1_natDegree (u : ℕ) : (pPoly0BC1 u).natDegree ≤ 2 * u := by
  induction u with
  | zero => simp [pPoly0BC1]
  | succ u ih =>
    rw [pPoly0BC1_succ]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hdeg : (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (2 * (u : ℚ))).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_C]
      refine max_le ?_ (Nat.zero_le 2)
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp [Polynomial.natDegree_X]
    omega

private lemma pPoly0BC1_eval_nat (u r : ℕ) :
    (pPoly0BC1 u).eval (r : ℚ) =
      (2 : ℚ) ^ u * (u.factorial : ℚ) * (((r * (r + 1) / 2).choose u : ℕ) : ℚ) := by
  have h2e : (2 : ℚ) * ((r * (r + 1) / 2 : ℕ) : ℚ) = (r : ℚ) ^ 2 + (r : ℚ) := by
    have hev : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
    have hnat : 2 * (r * (r + 1) / 2) = r * (r + 1) := Nat.mul_div_cancel' hev
    have hq : (2 : ℚ) * ((r * (r + 1) / 2 : ℕ) : ℚ) = ((r * (r + 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [hq]
    push_cast
    ring
  have hprod : (pPoly0BC1 u).eval (r : ℚ) =
      (2 : ℚ) ^ u * ((r * (r + 1) / 2).descFactorial u : ℚ) := by
    induction u with
    | zero => simp [pPoly0BC1]
    | succ u ih =>
      rw [pPoly0BC1_succ, Polynomial.eval_mul, ih]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Nat.descFactorial_succ]
      rw [← h2e]
      by_cases hle : u ≤ r * (r + 1) / 2
      · rw [Nat.cast_mul, Nat.cast_sub hle]
        ring
      · have hzero : (r * (r + 1) / 2).descFactorial u = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [hzero]
        simp
  rw [hprod]
  have hch : ((r * (r + 1) / 2).descFactorial u : ℚ) =
      (u.factorial : ℚ) * (((r * (r + 1) / 2).choose u : ℕ) : ℚ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (r * (r + 1) / 2) u
  rw [hch]
  ring

private noncomputable def qCoeff0BC1 (t u : ℕ) : ℚ :=
  if t ≤ 2 * u then (pPoly0BC1 u).coeff (2 * u - t) else 0

private lemma qCoeff0BC1_zero (u : ℕ) : qCoeff0BC1 0 u = 1 := by
  induction u with
  | zero => simp [qCoeff0BC1, pPoly0BC1]
  | succ u ih =>
    simp only [qCoeff0BC1, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at ih ⊢
    rw [pPoly0BC1_succ]
    have hmul : (pPoly0BC1 u * (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (2 * (u : ℚ)))).coeff (2 * (u + 1)) =
        (pPoly0BC1 u * Polynomial.X ^ 2).coeff (2 * u + 2) +
        (pPoly0BC1 u * Polynomial.X).coeff (2 * u + 2) -
        (pPoly0BC1 u * Polynomial.C (2 * (u : ℚ))).coeff (2 * u + 2) := by
      have hexp : pPoly0BC1 u * (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (2 * (u : ℚ))) =
          pPoly0BC1 u * Polynomial.X ^ 2 + pPoly0BC1 u * Polynomial.X -
          pPoly0BC1 u * Polynomial.C (2 * (u : ℚ)) := by ring
      have h2u : 2 * (u + 1) = 2 * u + 2 := by omega
      rw [hexp, h2u, Polynomial.coeff_sub, Polynomial.coeff_add]
    rw [hmul, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    have h1 : (pPoly0BC1 u).coeff (2 * u + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pPoly0BC1_natDegree u) (by omega))
    have h2 : (pPoly0BC1 u).coeff (2 * u + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pPoly0BC1_natDegree u) (by omega))
    rw [ih, h1, h2]
    ring

private lemma qCoeff0BC1_one_succ (u : ℕ) :
    qCoeff0BC1 1 (u + 1) = qCoeff0BC1 1 u + qCoeff0BC1 0 u := by
  have h0 : qCoeff0BC1 0 u = 1 := qCoeff0BC1_zero u
  rw [h0]
  simp only [qCoeff0BC1, show 1 ≤ 2 * (u + 1) by omega, ↓reduceIte]
  rw [pPoly0BC1_succ]
  have hexp : pPoly0BC1 u * (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (2 * (u : ℚ))) =
      pPoly0BC1 u * Polynomial.X ^ 2 + pPoly0BC1 u * Polynomial.X -
      pPoly0BC1 u * Polynomial.C (2 * (u : ℚ)) := by ring
  rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_mul_C]
  have hidx : 2 * (u + 1) - 1 = 2 * u + 1 := by omega
  rw [hidx, Polynomial.coeff_mul_X]
  have h2 : (pPoly0BC1 u).coeff (2 * u + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pPoly0BC1_natDegree u) (by omega))
  rw [h2, zero_mul, sub_zero]
  have h2u : (pPoly0BC1 u).coeff (2 * u) = 1 := by
    simpa [qCoeff0BC1] using h0
  rw [h2u]
  by_cases hu : u = 0
  · subst hu
    simp [pPoly0BC1]
  · have h1le : 1 ≤ 2 * u := by omega
    simp only [h1le, ↓reduceIte]
    have hpow : (pPoly0BC1 u * Polynomial.X ^ 2).coeff (2 * u + 1) = (pPoly0BC1 u).coeff (2 * u - 1) := by
      have : 2 * u + 1 = (2 * u - 1) + 2 := by omega
      rw [this, Polynomial.coeff_mul_X_pow]
    rw [hpow]

private lemma qCoeff0BC1_add_two_succ (t u : ℕ) :
    qCoeff0BC1 (t + 2) (u + 1) =
      qCoeff0BC1 (t + 2) u + qCoeff0BC1 (t + 1) u - (2 * (u : ℚ)) * qCoeff0BC1 t u := by
  by_cases htu : t ≤ 2 * u
  · have hle : t + 2 ≤ 2 * (u + 1) := by omega
    simp only [qCoeff0BC1, hle, htu, ↓reduceIte]
    rw [pPoly0BC1_succ]
    have hexp : pPoly0BC1 u * (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (2 * (u : ℚ))) =
        pPoly0BC1 u * Polynomial.X ^ 2 + pPoly0BC1 u * Polynomial.X -
        pPoly0BC1 u * Polynomial.C (2 * (u : ℚ)) := by ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_mul_C]
    have hidx : 2 * (u + 1) - (t + 2) = 2 * u - t := by omega
    rw [hidx]
    have hterm2 : (pPoly0BC1 u * Polynomial.X ^ 2).coeff (2 * u - t) =
        if t + 2 ≤ 2 * u then (pPoly0BC1 u).coeff (2 * u - (t + 2)) else 0 := by
      by_cases h : t + 2 ≤ 2 * u
      · simp only [h, ↓reduceIte]
        have : 2 * u - t = (2 * u - (t + 2)) + 2 := by omega
        rw [this, Polynomial.coeff_mul_X_pow]
      · simp only [h, ↓reduceIte]
        rw [Polynomial.coeff_mul_X_pow']
        simp [show ¬ 2 ≤ 2 * u - t by omega]
    have hterm1 : (pPoly0BC1 u * Polynomial.X).coeff (2 * u - t) =
        if t + 1 ≤ 2 * u then (pPoly0BC1 u).coeff (2 * u - (t + 1)) else 0 := by
      by_cases h : t + 1 ≤ 2 * u
      · simp only [h, ↓reduceIte]
        have : 2 * u - t = (2 * u - (t + 1)) + 1 := by omega
        rw [this, Polynomial.coeff_mul_X]
      · simp only [h, ↓reduceIte]
        have : 2 * u - t = 0 := by omega
        rw [this, Polynomial.coeff_mul_X_zero]
    rw [hterm2, hterm1]
    ring
  · have h1 : ¬ t + 2 ≤ 2 * (u + 1) := by omega
    have h2 : ¬ t + 2 ≤ 2 * u := by omega
    have h3 : ¬ t + 1 ≤ 2 * u := by omega
    simp [qCoeff0BC1, h1, h2, h3, htu]

private lemma exists_qPoly0BC1 :
    ∀ t : ℕ, ∃ Q : Polynomial ℚ, Q.natDegree ≤ t ∧ ∀ u : ℕ, qCoeff0BC1 t u = Q.eval (u : ℚ) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 =>
      refine ⟨1, by simp, fun u => ?_⟩
      simp [qCoeff0BC1_zero]
    | 1 =>
      refine ⟨Polynomial.X, by simp, fun u => ?_⟩
      induction u with
      | zero => simp [qCoeff0BC1]
      | succ u ihu =>
        rw [qCoeff0BC1_one_succ, ihu, qCoeff0BC1_zero]
        simp
    | t + 2 =>
      obtain ⟨Q1, hQ1d, hQ1e⟩ := ih (t + 1) (by omega)
      obtain ⟨Q0, hQ0d, hQ0e⟩ := ih t (by omega)
      let R : Polynomial ℚ := Q1 - Polynomial.C 2 * Polynomial.X * Q0
      have hRd : R.natDegree ≤ t + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le hQ1d ?_)
        refine Polynomial.natDegree_mul_le.trans ?_
        have h2x : (Polynomial.C (2 : ℚ) * Polynomial.X).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          simp
        omega
      obtain ⟨S, hSd, hSe⟩ := exists_sum_poly0BC1 (t + 1) R hRd
      refine ⟨S, hSd, fun u => ?_⟩
      rw [hSe u]
      induction u with
      | zero => simp [qCoeff0BC1]
      | succ u ihu =>
        rw [qCoeff0BC1_add_two_succ, Finset.sum_range_succ, ← ihu, hQ1e u, hQ0e u]
        simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        ring

private noncomputable def qPoly0BC1 (t : ℕ) : Polynomial ℚ :=
  Classical.choose (exists_qPoly0BC1 t)

private lemma qPoly0BC1_natDegree (t : ℕ) : (qPoly0BC1 t).natDegree ≤ t :=
  (Classical.choose_spec (exists_qPoly0BC1 t)).1

private lemma qPoly0BC1_eval (t u : ℕ) : (qPoly0BC1 t).eval (u : ℚ) = qCoeff0BC1 t u :=
  ((Classical.choose_spec (exists_qPoly0BC1 t)).2 u).symm

-- Part C: High ideals, required 2-multisets, support bound, and idealCount decomposition

private def isIdeal0BC1 (r m : ℕ) (D : Finset (Multiset (Fin r))) : Prop :=
  D.card = m ∧ ∀ x ∈ D, 2 ≤ x.card ∧ ∀ y ≤ x, 2 ≤ y.card → y ∈ D

private def isHighIdeal0BC1 (r : ℕ) (H : Finset (Multiset (Fin r))) : Prop :=
  ∀ x ∈ H, 3 ≤ x.card ∧ ∀ y ≤ x, 3 ≤ y.card → y ∈ H

private def supp0BC1 {r : ℕ} (D : Finset (Multiset (Fin r))) : Finset (Fin r) :=
  D.biUnion Multiset.toFinset

private lemma mem_supp0BC1 {r : ℕ} {D : Finset (Multiset (Fin r))} {v : Fin r} :
    v ∈ supp0BC1 D ↔ ∃ x ∈ D, v ∈ x := by
  simp [supp0BC1]

private def edges2_0BC1 (r : ℕ) : Finset (Multiset (Fin r)) :=
  ((Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin r))).image
    (fun p => (p.1 ::ₘ p.2 ::ₘ 0 : Multiset (Fin r)))

private lemma mem_edges2_0BC1 {r : ℕ} {y : Multiset (Fin r)} :
    y ∈ edges2_0BC1 r ↔ y.card = 2 := by
  constructor
  · intro hy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
    simp
  · intro hy
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < y.card)
    obtain ⟨y1, rfl⟩ := Multiset.exists_cons_of_mem ha
    have hy1 : y1.card = 1 := by simp at hy; omega
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hy1
    exact Finset.mem_image.mpr ⟨(a, b), by simp, rfl⟩

private lemma card_edges2_0BC1 (r : ℕ) : (edges2_0BC1 r).card = r * (r + 1) / 2 := by
  let upper : Finset (Fin r × Fin r) := Finset.univ.filter (fun p => p.1 ≤ p.2)
  have hbij : (edges2_0BC1 r).card = upper.card := by
    symm
    refine Finset.card_bij (fun p _ => (p.1 ::ₘ p.2 ::ₘ 0 : Multiset (Fin r))) ?_ ?_ ?_
    · intro p _
      exact mem_edges2_0BC1.mpr (by simp)
    · intro p1 hp1 p2 hp2 heq
      have h1 : p1.1.val ≤ p1.2.val := (Finset.mem_filter.mp hp1).2
      have h2 : p2.1.val ≤ p2.2.val := (Finset.mem_filter.mp hp2).2
      have hm1 : p1.1 ∈ (p2.1 ::ₘ p2.2 ::ₘ 0 : Multiset (Fin r)) := by
        rw [← heq]; simp
      have hm2 : p1.2 ∈ (p2.1 ::ₘ p2.2 ::ₘ 0 : Multiset (Fin r)) := by
        rw [← heq]; simp
      have hm3 : p2.1 ∈ (p1.1 ::ₘ p1.2 ::ₘ 0 : Multiset (Fin r)) := by
        rw [heq]; simp
      have hm4 : p2.2 ∈ (p1.1 ::ₘ p1.2 ::ₘ 0 : Multiset (Fin r)) := by
        rw [heq]; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm1 hm2 hm3 hm4
      have hv1 : p1.1.val = p2.1.val := by
        rcases hm1 with h | h <;> rcases hm3 with h' | h'
        · exact congrArg Fin.val h
        · have := congrArg Fin.val h; have := congrArg Fin.val h'; omega
        · have := congrArg Fin.val h; have := congrArg Fin.val h'; omega
        · have := congrArg Fin.val h; have := congrArg Fin.val h'; omega
      have hv2 : p1.2.val = p2.2.val := by
        rcases hm2 with h | h <;> rcases hm4 with h' | h'
        · have := congrArg Fin.val h; have := congrArg Fin.val h'; omega
        · have := congrArg Fin.val h; have := congrArg Fin.val h'; omega
        · have := congrArg Fin.val h; have := congrArg Fin.val h'; omega
        · exact congrArg Fin.val h
      exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)
    · intro y hy
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
      by_cases hle : p.1 ≤ p.2
      · exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
      · refine ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge hle⟩, ?_⟩
        exact Multiset.cons_swap p.2 p.1 0
  rw [hbij]
  have hsum : upper.card = (Finset.range r).sum (fun j => j + 1) := by
    have h1 : upper.card = (Finset.univ : Finset (Fin r)).sum
        (fun j => ((Finset.univ : Finset (Fin r)).filter (fun i => i ≤ j)).card) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter] at hp1 hp2
        exact Prod.ext heq (hp1.2.trans hp2.2.symm)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩, rfl⟩
    rw [h1]
    have hcard : ∀ j : Fin r,
        ((Finset.univ : Finset (Fin r)).filter (fun i => i ≤ j)).card = j.val + 1 := by
      intro j
      have hbi : ((Finset.univ : Finset (Fin r)).filter (fun i => i ≤ j)).card =
          (Finset.range (j.val + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]
          have : i.val ≤ j.val := hi.2
          omega
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          exact show k ≤ j.val by omega
      rw [hbi, Finset.card_range]
    simp_rw [hcard]
    rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) r]
  rw [hsum]
  have h2 : 2 * (Finset.range r).sum (fun j => j + 1) = r * (r + 1) := by
    clear upper hbij hsum
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  omega

private def req0BC1 (r : ℕ) (H : Finset (Multiset (Fin r))) : Finset (Multiset (Fin r)) :=
  by
    classical
    exact (edges2_0BC1 r).filter (fun y => ∃ x ∈ H, y ≤ x)

private lemma mem_req0BC1 {r : ℕ} {H : Finset (Multiset (Fin r))} {y : Multiset (Fin r)} :
    y ∈ req0BC1 r H ↔ y.card = 2 ∧ ∃ x ∈ H, y ≤ x := by
  classical
  simp [req0BC1, mem_edges2_0BC1]

private lemma exists_cross_edge_of_walk {V : Type*} {G : SimpleGraph V} {s : Finset V}
    {v w : V} (hv : v ∈ s) (hw : w ∉ s) (p : G.Walk v w) :
    ∃ a b : V, a ∈ s ∧ b ∉ s ∧ G.Adj a b := by
  induction p with
  | nil => exact absurd hv hw
  | cons hadj rest ih =>
    rename_i u x y
    by_cases hx : x ∈ s
    · exact ih hx hw
    · exact ⟨u, x, hv, hx, hadj⟩

private lemma card_vert_le_card_edgeFinset_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  obtain ⟨v0⟩ := hconn.nonempty
  have hrec : ∀ k : ℕ, ∀ s : Finset V, s.Nonempty → (Finset.univ \ s).card = k →
      s.card ≤ (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ s)).card + 1 →
      Fintype.card V ≤ G.edgeFinset.card + 1 := by
    intro k
    induction k with
    | zero =>
      intro s _ hk hle
      have hsub : Finset.univ ⊆ s := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
        exact hk
      have hse : s = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun x => hsub (Finset.mem_univ x))
      rw [hse] at hle
      exact hle.trans (Nat.add_le_add_right (Finset.card_filter_le _ _) 1)
    | succ k ih =>
      intro s hs hk hle
      have hne : (Finset.univ \ s).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne
      have hwns : w ∉ s := (Finset.mem_sdiff.mp hw).2
      obtain ⟨v, hvs⟩ := hs
      obtain ⟨p⟩ := hconn v w
      obtain ⟨a, b, has, hbns, hadj⟩ := exists_cross_edge_of_walk hvs hwns p
      let s' : Finset V := insert b s
      have hcard_s' : s'.card = s.card + 1 := Finset.card_insert_of_notMem hbns
      have hdiff_s' : (Finset.univ \ s').card = k := by
        have h1 : Finset.univ \ s' = (Finset.univ \ s).erase b := by
          ext x; simp [s', Finset.mem_sdiff, Finset.mem_erase, and_comm, or_comm]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbns⟩)]
        omega
      let E1 := G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ s)
      let E2 := G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ s')
      have hsubE : E1 ⊆ E2 := by
        intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨he.1, fun u hu => Finset.mem_insert_of_mem (he.2 u hu)⟩
      have hmemE2 : s(a, b) ∈ E2 := by
        rw [Finset.mem_filter]
        refine ⟨G.mem_edgeFinset.mpr hadj, fun u hu => ?_⟩
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_insert_of_mem has
        · exact Finset.mem_insert_self _ s
      have hnmemE1 : s(a, b) ∉ E1 := by
        intro h
        have hmem := (Finset.mem_filter.mp h).2 b (by simp)
        exact hbns hmem
      have hcardE : E1.card + 1 ≤ E2.card := by
        have hins : insert s(a, b) E1 ⊆ E2 := Finset.insert_subset hmemE2 hsubE
        have := Finset.card_le_card hins
        rw [Finset.card_insert_of_notMem hnmemE1] at this
        exact this
      have hle' : s'.card ≤ E2.card + 1 := by
        have hle1 : s.card ≤ E1.card + 1 := hle
        omega
      exact ih s' ⟨b, Finset.mem_insert_self b s⟩ hdiff_s' hle'
  exact hrec (Finset.univ \ {v0}).card {v0} ⟨v0, Finset.mem_singleton_self v0⟩ rfl (by simp)

private lemma card_supp_le_card_req0BC1 (r : ℕ) (H : Finset (Multiset (Fin r)))
    (hH : isHighIdeal0BC1 r H) : (supp0BC1 H).card ≤ (req0BC1 r H).card := by
  classical
  let S : Finset (Fin r) := supp0BC1 H
  let L : Finset (Fin r) := S.filter (fun v => (v ::ₘ v ::ₘ 0 : Multiset (Fin r)) ∈ req0BC1 r H)
  let E2 : Finset (Multiset (Fin r)) := (req0BC1 r H).filter (fun y => y.toFinset.card = 2)
  have hreq_split : L.card + E2.card ≤ (req0BC1 r H).card := by
    let Limg : Finset (Multiset (Fin r)) := L.image (fun v => (v ::ₘ v ::ₘ 0 : Multiset (Fin r)))
    have hLcard : Limg.card = L.card := by
      refine Finset.card_image_of_injective L ?_
      intro a b hab
      have hab' : (a ::ₘ a ::ₘ 0 : Multiset (Fin r)) = (b ::ₘ b ::ₘ 0 : Multiset (Fin r)) := hab
      have hm : a ∈ (b ::ₘ b ::ₘ 0 : Multiset (Fin r)) := by rw [← hab']; simp
      simp at hm
      exact hm
    have hLsub : Limg ⊆ req0BC1 r H := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint Limg E2 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy1
      have h2 := (Finset.mem_filter.mp hy2).2
      have : (v ::ₘ v ::ₘ 0 : Multiset (Fin r)).toFinset = {v} := by
        ext x; simp
      rw [this, Finset.card_singleton] at h2
      omega
    rw [← hLcard, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hLsub (Finset.filter_subset _ _))
  let G : SimpleGraph S :=
    { Adj := fun u v => u.1 ≠ v.1 ∧ (u.1 ::ₘ v.1 ::ₘ 0 : Multiset (Fin r)) ∈ req0BC1 r H
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [Multiset.cons_swap]; exact h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  have hE2_eq : G.edgeFinset.card ≤ E2.card := by
    let f : Sym2 S → Multiset (Fin r) :=
      Sym2.lift ⟨fun u v => (u.1 ::ₘ v.1 ::ₘ 0 : Multiset (Fin r)),
        fun u v => Multiset.cons_swap u.1 v.1 0⟩
    have hf_mem : ∀ e ∈ G.edgeFinset, f e ∈ E2 := by
      intro e he
      refine Sym2.inductionOn e (fun u v h => ?_) he
      have hadj : G.Adj u v := G.mem_edgeFinset.mp h
      change (u.1 ::ₘ v.1 ::ₘ 0 : Multiset (Fin r)) ∈ E2
      refine Finset.mem_filter.mpr ⟨hadj.2, ?_⟩
      have htf : (u.1 ::ₘ v.1 ::ₘ 0 : Multiset (Fin r)).toFinset = {u.1, v.1} := by
        ext x; simp
      rw [htf, Finset.card_pair hadj.1]
    have hf_inj : Set.InjOn f (G.edgeFinset : Set (Sym2 S)) := by
      intro e1 he1 e2 he2 hEq
      refine Sym2.inductionOn e1 (fun u1 v1 h1 => ?_) he1 hEq
      refine Sym2.inductionOn e2 (fun u2 v2 h2 => ?_) he2
      intro hEq
      have h1' : G.Adj u1 v1 := G.mem_edgeFinset.mp h1
      have hEq' : (u1.1 ::ₘ v1.1 ::ₘ 0 : Multiset (Fin r)) = (u2.1 ::ₘ v2.1 ::ₘ 0 : Multiset (Fin r)) := hEq
      have hm1 : u1.1 ∈ (u2.1 ::ₘ v2.1 ::ₘ 0 : Multiset (Fin r)) := by rw [← hEq']; simp
      have hm2 : v1.1 ∈ (u2.1 ::ₘ v2.1 ::ₘ 0 : Multiset (Fin r)) := by rw [← hEq']; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · exfalso; exact h1'.1 (h11.trans h21.symm)
      · have hu : u1 = u2 := Subtype.ext h11
        have hv : v1 = v2 := Subtype.ext h22
        subst hu; subst hv; rfl
      · have hu : u1 = v2 := Subtype.ext h12
        have hv : v1 = u2 := Subtype.ext h21
        subst hu; subst hv; exact Sym2.eq_swap
      · exfalso; exact h1'.1 (h12.trans h22.symm)
    calc G.edgeFinset.card = (G.edgeFinset.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ E2.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
  have hcomp : ∀ C : G.ConnectedComponent,
      ((Finset.univ : Finset S).filter (fun u => G.connectedComponentMk u = C)).card ≤
        (L.filter (fun v => ∃ h : v ∈ S, G.connectedComponentMk ⟨v, h⟩ = C)).card +
        (G.edgeFinset.filter (fun e => ∀ u ∈ e, G.connectedComponentMk u = C)).card := by
    intro C
    let VC : Finset S := Finset.univ.filter (fun u => G.connectedComponentMk u = C)
    let LC : Finset (Fin r) := L.filter (fun v => ∃ h : v ∈ S, G.connectedComponentMk ⟨v, h⟩ = C)
    let EC : Finset (Sym2 S) := G.edgeFinset.filter (fun e => ∀ u ∈ e, G.connectedComponentMk u = C)
    let GC : SimpleGraph VC := G.induce (VC : Set S)
    have hGC_conn : GC.Connected := by
      obtain ⟨u0, hu0⟩ := C.nonempty_supp
      have hu0VC : u0 ∈ VC := Finset.mem_filter.mpr ⟨Finset.mem_univ u0, hu0⟩
      letI : Nonempty VC := ⟨⟨u0, hu0VC⟩⟩
      refine SimpleGraph.Connected.mk ?_
      intro a b
      have ha : G.connectedComponentMk a.1 = C := (Finset.mem_filter.mp a.2).2
      have hb : G.connectedComponentMk b.1 = C := (Finset.mem_filter.mp b.2).2
      have hreach : G.Reachable a.1 b.1 :=
        SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
      obtain ⟨p⟩ := hreach
      have liftWalk : ∀ {x y : S} (hx : x ∈ VC) (hy : y ∈ VC) (q : G.Walk x y),
          GC.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hx hy q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj rest ih =>
          rename_i x1 x2 x3
          have hx2 : x2 ∈ VC := by
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ x2, ?_⟩
            rw [← hx.2]
            exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm
          exact (SimpleGraph.Adj.reachable (show GC.Adj ⟨x1, hx⟩ ⟨x2, hx2⟩ from hadj)).trans
            (ih hx2 hy)
      exact liftWalk a.2 b.2 p
    have hGC_edges : GC.edgeFinset.card ≤ EC.card := by
      let g : Sym2 VC → Sym2 S := Sym2.map Subtype.val
      have hg_inj : Function.Injective g := Sym2.map.injective Subtype.val_injective
      have hg_mem : ∀ e ∈ GC.edgeFinset, g e ∈ EC := by
        intro e he
        refine Sym2.inductionOn e (fun u v h => ?_) he
        have hadj : G.Adj u.1 v.1 := GC.mem_edgeFinset.mp h
        refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, fun w hw => ?_⟩
        dsimp [g] at hw
        rw [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact (Finset.mem_filter.mp u.2).2
        · exact (Finset.mem_filter.mp v.2).2
      calc GC.edgeFinset.card = (GC.edgeFinset.image g).card :=
            (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ EC.card := Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)
    change VC.card ≤ LC.card + EC.card
    by_cases hLC : LC.Nonempty
    · have h1 : 1 ≤ LC.card := Finset.card_pos.mpr hLC
      have h2 : Fintype.card VC ≤ GC.edgeFinset.card + 1 :=
        card_vert_le_card_edgeFinset_add_one GC hGC_conn
      rw [Fintype.card_coe] at h2
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hLC
      obtain ⟨u0, hu0⟩ := C.nonempty_supp
      have hu0S : u0.1 ∈ supp0BC1 H := u0.2
      obtain ⟨x, hxH, hu0x⟩ := mem_supp0BC1.mp hu0S
      have hx3 : 3 ≤ x.card := (hH x hxH).1
      have hpair : ∀ p q : Fin r, p ∈ x → q ∈ x → p ≠ q →
          (p ::ₘ q ::ₘ 0 : Multiset (Fin r)) ∈ req0BC1 r H := by
        intro p q hp hq hpq
        refine mem_req0BC1.mpr ⟨by simp, x, hxH, ?_⟩
        rw [Multiset.le_iff_count]
        intro w
        by_cases hw1 : w = p
        · subst hw1
          have hpos : 0 < x.count w := Multiset.count_pos.mpr hp
          simp [hpq]; omega
        · by_cases hw2 : w = q
          · subst hw2
            have hpos : 0 < x.count w := Multiset.count_pos.mpr hq
            simp [hw1]; omega
          · simp [hw1, hw2]
      have hx_nodup : x.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro v
        by_contra hgt
        have hgt' : 2 ≤ x.count v := by omega
        have hvv : (v ::ₘ v ::ₘ 0 : Multiset (Fin r)) ≤ x := by
          rw [Multiset.le_iff_count]
          intro w
          by_cases hw : w = v
          · subst hw; simp; omega
          · simp [hw]
        have hvx : v ∈ x := Multiset.count_pos.mp (by omega)
        have hvS : v ∈ S := mem_supp0BC1.mpr ⟨x, hxH, hvx⟩
        have hvReq : (v ::ₘ v ::ₘ 0 : Multiset (Fin r)) ∈ req0BC1 r H :=
          mem_req0BC1.mpr ⟨by simp, x, hxH, hvv⟩
        have hvL : v ∈ L := Finset.mem_filter.mpr ⟨hvS, hvReq⟩
        have hvC : G.connectedComponentMk ⟨v, hvS⟩ = C := by
          by_cases hvu : v = u0.1
          · subst hvu; exact hu0
          · have hadj : G.Adj u0 ⟨v, hvS⟩ :=
              ⟨Ne.symm hvu, hpair u0.1 v hu0x hvx (Ne.symm hvu)⟩
            rw [← hu0]
            exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm
        have : v ∈ LC := Finset.mem_filter.mpr ⟨hvL, hvS, hvC⟩
        rw [hLC] at this
        exact Finset.notMem_empty v this
      have htf3 : 3 ≤ x.toFinset.card := by
        rw [Multiset.toFinset_card_of_nodup hx_nodup]; exact hx3
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
          ∃ a ∈ x.toFinset, ∃ b ∈ x.toFinset, ∃ c ∈ x.toFinset, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < x.toFinset.card)
        have h1 : 2 ≤ (x.toFinset.erase a).card := by
          rw [Finset.card_erase_of_mem ha]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (x.toFinset.erase a).card)
        have h2 : 1 ≤ ((x.toFinset.erase a).erase b).card := by
          rw [Finset.card_erase_of_mem hb]; omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((x.toFinset.erase a).erase b).card)
        refine ⟨a, ha, b, (Finset.mem_erase.mp hb).2, c,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2,
          (Finset.mem_erase.mp hb).1.symm,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm,
          (Finset.mem_erase.mp hc).1.symm⟩
      have hmemx : ∀ v ∈ x.toFinset, v ∈ x := fun v hv => Multiset.mem_toFinset.mp hv
      have hmemVC : ∀ v ∈ x, ∃ hv : v ∈ S, (⟨v, hv⟩ : S) ∈ VC := by
        intro v hv
        have hvS : v ∈ S := mem_supp0BC1.mpr ⟨x, hxH, hv⟩
        refine ⟨hvS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        by_cases hvu : v = u0.1
        · subst hvu; exact hu0
        · have hadj : G.Adj u0 ⟨v, hvS⟩ := ⟨Ne.symm hvu, hpair u0.1 v hu0x hv (Ne.symm hvu)⟩
          rw [← hu0]
          exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm
      obtain ⟨haS, haVC⟩ := hmemVC a (hmemx a ha)
      obtain ⟨hbS, hbVC⟩ := hmemVC b (hmemx b hb)
      obtain ⟨hcS, hcVC⟩ := hmemVC c (hmemx c hc)
      let va : VC := ⟨⟨a, haS⟩, haVC⟩
      let vb : VC := ⟨⟨b, hbS⟩, hbVC⟩
      let vc : VC := ⟨⟨c, hcS⟩, hcVC⟩
      have hadj_ab : GC.Adj va vb := ⟨hab, hpair a b (hmemx a ha) (hmemx b hb) hab⟩
      have hadj_ac : GC.Adj va vc := ⟨hac, hpair a c (hmemx a ha) (hmemx c hc) hac⟩
      have hadj_bc : GC.Adj vb vc := ⟨hbc, hpair b c (hmemx b hb) (hmemx c hc) hbc⟩
      let GC' : SimpleGraph VC := GC.deleteEdges ({s(va, vb)} : Set (Sym2 VC))
      have hGC'_conn : GC'.Connected := by
        letI : Nonempty VC := ⟨va⟩
        refine SimpleGraph.Connected.mk ?_
        intro p q
        obtain ⟨w⟩ := hGC_conn p q
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj rest ih =>
          rename_i x1 x2 x3
          have hstep : GC'.Reachable x1 x2 := by
            by_cases he : s(x1, x2) = s(va, vb)
            · have hcase : (x1 = va ∧ x2 = vb) ∨ (x1 = vb ∧ x2 = va) := by
                rwa [Sym2.eq_iff] at he
              have hac' : GC'.Adj va vc := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hadj_ac, ?_⟩
                intro h
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
                rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hbc (congrArg (fun z : VC => z.1.1) h2).symm
                · exact hab (congrArg (fun z : VC => z.1.1) h1)
              have hbc' : GC'.Adj vb vc := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hadj_bc, ?_⟩
                intro h
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
                rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hab (congrArg (fun z : VC => z.1.1) h1).symm
                · exact hac (congrArg (fun z : VC => z.1.1) h2).symm
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (SimpleGraph.Adj.reachable hac').trans (SimpleGraph.Adj.reachable hbc'.symm)
              · exact (SimpleGraph.Adj.reachable hbc').trans (SimpleGraph.Adj.reachable hac'.symm)
            · refine SimpleGraph.Adj.reachable ?_
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨hadj, fun h => he (Set.mem_singleton_iff.mp h)⟩
          exact hstep.trans ih
      have hcard' : Fintype.card VC ≤ GC'.edgeFinset.card + 1 :=
        card_vert_le_card_edgeFinset_add_one GC' hGC'_conn
      have hsub' : insert s(va, vb) GC'.edgeFinset ⊆ GC.edgeFinset := by
        refine Finset.insert_subset (GC.mem_edgeFinset.mpr hadj_ab) ?_
        intro e he
        refine Sym2.inductionOn e (fun u v h => ?_) he
        exact GC.mem_edgeFinset.mpr ((SimpleGraph.deleteEdges_adj.mp (GC'.mem_edgeFinset.mp h)).1)
      have hnmem' : s(va, vb) ∉ GC'.edgeFinset := by
        intro h
        exact (SimpleGraph.deleteEdges_adj.mp (GC'.mem_edgeFinset.mp h)).2 (Set.mem_singleton _)
      have hedg : GC'.edgeFinset.card + 1 ≤ GC.edgeFinset.card := by
        have := Finset.card_le_card hsub'
        rwa [Finset.card_insert_of_notMem hnmem'] at this
      rw [Fintype.card_coe] at hcard'
      omega
  have hsum_V : S.card = (Finset.univ : Finset G.ConnectedComponent).sum
      (fun C => ((Finset.univ : Finset S).filter (fun u => G.connectedComponentMk u = C)).card) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp [Fintype.card_coe]
  have hsum_L : (Finset.univ : Finset G.ConnectedComponent).sum
      (fun C => (L.filter (fun v => ∃ h : v ∈ S, G.connectedComponentMk ⟨v, h⟩ = C)).card) ≤ L.card := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent)
        (fun C => L.filter (fun v => ∃ h : v ∈ S, G.connectedComponentMk ⟨v, h⟩ = C)) := by
      intro C1 _ C2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨h1, hc1⟩ := (Finset.mem_filter.mp hv1).2
      obtain ⟨h2, hc2⟩ := (Finset.mem_filter.mp hv2).2
      exact hne (hc1.symm.trans hc2)
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
  have hsum_E : (Finset.univ : Finset G.ConnectedComponent).sum
      (fun C => (G.edgeFinset.filter (fun e => ∀ u ∈ e, G.connectedComponentMk u = C)).card) ≤
      G.edgeFinset.card := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent)
        (fun C => G.edgeFinset.filter (fun e => ∀ u ∈ e, G.connectedComponentMk u = C)) := by
      intro C1 _ C2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      refine Sym2.inductionOn e (fun u v h1 h2 => ?_) he1 he2
      have h1' := (Finset.mem_filter.mp h1).2 u (by simp)
      have h2' := (Finset.mem_filter.mp h2).2 u (by simp)
      exact hne (h1'.symm.trans h2')
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
  have htot := Finset.sum_le_sum (fun C (_ : C ∈ (Finset.univ : Finset G.ConnectedComponent)) => hcomp C)
  rw [Finset.sum_add_distrib, ← hsum_V] at htot
  have hS_eq : S.card = (supp0BC1 H).card := rfl
  omega

-- Finiteness and idealCount decomposition

private lemma exists_le_card_eq0BC1 {α : Type*} (x : Multiset α) {j : ℕ} (hj : j ≤ x.card) :
    ∃ y ≤ x, y.card = j := by
  refine Quot.inductionOn x (fun l hj => ?_) hj
  refine ⟨↑(l.take j), ?_, ?_⟩
  · exact Multiset.coe_le.mpr (List.take_sublist j l).subperm
  · have hjl : j ≤ l.length := by simpa using hj
    simp [List.length_take, Nat.min_eq_left hjl]

private lemma card_le_of_isHighIdeal0BC1 {r : ℕ} {H : Finset (Multiset (Fin r))}
    (hH : isHighIdeal0BC1 r H) {x : Multiset (Fin r)} (hx : x ∈ H) : x.card ≤ H.card + 2 := by
  have hIcc : Finset.Icc 3 x.card ⊆ H.image Multiset.card := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨y, hyx, hyc⟩ := exists_le_card_eq0BC1 x hj.2
    exact Finset.mem_image.mpr ⟨y, (hH x hx).2 y hyx (hyc ▸ hj.1), hyc⟩
  have hcard : (Finset.Icc 3 x.card).card ≤ H.card :=
    (Finset.card_le_card hIcc).trans Finset.card_image_le
  rw [Nat.card_Icc] at hcard
  have hx3 : 3 ≤ x.card := (hH x hx).1
  omega

private abbrev HighIdeal0BC1 (r j : ℕ) :=
  {H : Finset (Multiset (Fin r)) // isHighIdeal0BC1 r H ∧ H.card + (req0BC1 r H).card ≤ j}

private lemma finite_highIdeal0BC1 (r j : ℕ) : Finite (HighIdeal0BC1 r j) := by
  let f : HighIdeal0BC1 r j → Finset (Fin r → Fin (j + 3)) :=
    fun H => H.1.image (fun x i =>
      if h : x.count i < j + 3 then ⟨x.count i, h⟩ else ⟨0, by omega⟩)
  refine Finite.of_injective f ?_
  intro H1 H2 hEq
  apply Subtype.ext
  ext x
  have hrec : ∀ (A : HighIdeal0BC1 r j) (y z : Multiset (Fin r)), y ∈ A.1 →
      (∀ i : Fin r, (if h : y.count i < j + 3 then (⟨y.count i, h⟩ : Fin (j + 3)) else ⟨0, by omega⟩) =
        (if h : z.count i < j + 3 then ⟨z.count i, h⟩ else ⟨0, by omega⟩)) →
      z.card ≤ j + 2 → y = z := by
    intro A y z hy hfun hz
    have hyc : y.card ≤ j + 2 := (card_le_of_isHighIdeal0BC1 A.2.1 hy).trans (by have := A.2.2; omega)
    ext i
    have hyi : y.count i < j + 3 := Nat.lt_of_le_of_lt ((Multiset.count_le_card i y).trans hyc) (by omega)
    have hzi : z.count i < j + 3 := Nat.lt_of_le_of_lt ((Multiset.count_le_card i z).trans hz) (by omega)
    have hi := hfun i
    simp only [hyi, hzi, ↓reduceDIte] at hi
    exact congrArg Fin.val hi
  constructor
  · intro hx
    have hmem : (fun i => if h : x.count i < j + 3 then (⟨x.count i, h⟩ : Fin (j + 3)) else ⟨0, by omega⟩) ∈ f H2 := by
      rw [← hEq]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
    have hy_eq : y = x := hrec H2 y x hy (congrFun hyx)
      ((card_le_of_isHighIdeal0BC1 H1.2.1 hx).trans (by have := H1.2.2; omega))
    rwa [← hy_eq]
  · intro hx
    have hmem : (fun i => if h : x.count i < j + 3 then (⟨x.count i, h⟩ : Fin (j + 3)) else ⟨0, by omega⟩) ∈ f H1 := by
      rw [hEq]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
    have hy_eq : y = x := hrec H1 y x hy (congrFun hyx)
      ((card_le_of_isHighIdeal0BC1 H2.2.1 hx).trans (by have := H2.2.2; omega))
    rwa [← hy_eq]

private lemma idealCount_eq_sum_high0BC1 (r m : ℕ) :
    (Nat.card {D : Finset (Multiset (Fin r)) // isIdeal0BC1 r m D} : ℚ) =
      letI : Finite (HighIdeal0BC1 r m) := finite_highIdeal0BC1 r m
      letI : Fintype (HighIdeal0BC1 r m) := Fintype.ofFinite _
      (Finset.univ : Finset (HighIdeal0BC1 r m)).sum (fun H =>
        (((r * (r + 1) / 2 - (req0BC1 r H.1).card).choose
          (m - H.1.card - (req0BC1 r H.1).card) : ℕ) : ℚ)) := by
  classical
  letI : Finite (HighIdeal0BC1 r m) := finite_highIdeal0BC1 r m
  letI : Fintype (HighIdeal0BC1 r m) := Fintype.ofFinite _
  let equiv : {D : Finset (Multiset (Fin r)) // isIdeal0BC1 r m D} ≃
      (H : HighIdeal0BC1 r m) ×
        {F : Finset (Multiset (Fin r)) //
          F ⊆ edges2_0BC1 r \ req0BC1 r H.1 ∧ F.card = m - H.1.card - (req0BC1 r H.1).card} :=
    { toFun := fun D =>
        let H0 : Finset (Multiset (Fin r)) := D.1.filter (fun x => 3 ≤ x.card)
        let D2 : Finset (Multiset (Fin r)) := D.1.filter (fun x => x.card = 2)
        have hH0 : isHighIdeal0BC1 r H0 := by
          intro x hx
          have hx' := Finset.mem_filter.mp hx
          refine ⟨hx'.2, fun y hyx hy3 => Finset.mem_filter.mpr ⟨(D.2.2 x hx'.1).2 y hyx (by omega), hy3⟩⟩
        have hreq_sub : req0BC1 r H0 ⊆ D2 := by
          intro y hy
          obtain ⟨hy2, x, hxH0, hyx⟩ := mem_req0BC1.mp hy
          exact Finset.mem_filter.mpr ⟨(D.2.2 x (Finset.mem_filter.mp hxH0).1).2 y hyx (by omega), hy2⟩
        have hdisj : Disjoint H0 D2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (Finset.mem_filter.mp hx1).2
          have h2 := (Finset.mem_filter.mp hx2).2
          omega
        have hunion : H0 ∪ D2 = D.1 := by
          ext x
          simp only [H0, D2, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            have hx2 : 2 ≤ x.card := (D.2.2 x hx).1
            by_cases h3 : 3 ≤ x.card
            · exact Or.inl ⟨hx, h3⟩
            · exact Or.inr ⟨hx, by omega⟩
        have hcard_sum : H0.card + D2.card = m := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, D.2.1]
        have hle : H0.card + (req0BC1 r H0).card ≤ m := by
          have := Finset.card_le_card hreq_sub; omega
        let F0 := D2 \ req0BC1 r H0
        have hF0_sub : F0 ⊆ edges2_0BC1 r \ req0BC1 r H0 := by
          intro y hy
          rw [Finset.mem_sdiff] at hy ⊢
          exact ⟨mem_edges2_0BC1.mpr (Finset.mem_filter.mp hy.1).2, hy.2⟩
        have hF0_card : F0.card = m - H0.card - (req0BC1 r H0).card := by
          rw [Finset.card_sdiff_of_subset hreq_sub]; omega
        ⟨⟨H0, hH0, hle⟩, ⟨F0, hF0_sub, hF0_card⟩⟩
      invFun := fun p =>
        let H0 := p.1.1
        let F0 := p.2.1
        let D0 := H0 ∪ (req0BC1 r H0 ∪ F0)
        have hdisj1 : Disjoint (req0BC1 r H0) F0 := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (Finset.mem_sdiff.mp (p.2.2.1 hy2)).2 hy1
        have hdisj0 : Disjoint H0 (req0BC1 r H0 ∪ F0) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h3 : 3 ≤ x.card := (p.1.2.1 x hx1).1
          rw [Finset.mem_union] at hx2
          rcases hx2 with h | h
          · have h2 := (mem_req0BC1.mp h).1; omega
          · have h2 := mem_edges2_0BC1.mp (Finset.mem_sdiff.mp (p.2.2.1 h)).1; omega
        have hD0_card : D0.card = m := by
          rw [Finset.card_union_of_disjoint hdisj0, Finset.card_union_of_disjoint hdisj1, p.2.2.2]
          dsimp [H0]
          have := p.1.2.2; omega
        have hD0_ideal : isIdeal0BC1 r m D0 := by
          refine ⟨hD0_card, fun x hx => ?_⟩
          simp only [D0, Finset.mem_union] at hx
          rcases hx with hxH | hxR | hxF
          · have hx3 : 3 ≤ x.card := (p.1.2.1 x hxH).1
            refine ⟨by omega, fun y hyx hy2 => ?_⟩
            by_cases hy3 : 3 ≤ y.card
            · exact Finset.mem_union_left _ ((p.1.2.1 x hxH).2 y hyx hy3)
            · have hy2eq : y.card = 2 := by omega
              exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_req0BC1.mpr ⟨hy2eq, x, hxH, hyx⟩))
          · have hx2 : x.card = 2 := (mem_req0BC1.mp hxR).1
            refine ⟨by omega, fun y hyx hy2 => ?_⟩
            have hyx_eq : y = x := Multiset.eq_of_le_of_card_le hyx (by omega)
            subst hyx_eq
            exact Finset.mem_union_right _ (Finset.mem_union_left _ hxR)
          · have hx2 : x.card = 2 := mem_edges2_0BC1.mp (Finset.mem_sdiff.mp (p.2.2.1 hxF)).1
            refine ⟨by omega, fun y hyx hy2 => ?_⟩
            have hyx_eq : y = x := Multiset.eq_of_le_of_card_le hyx (by omega)
            subst hyx_eq
            exact Finset.mem_union_right _ (Finset.mem_union_right _ hxF)
        ⟨D0, hD0_ideal⟩
      left_inv := fun D => by
        apply Subtype.ext
        dsimp
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | hR | ⟨⟨hx, _⟩, _⟩)
          · exact hx
          · obtain ⟨hy2, z, hz, hxz⟩ := mem_req0BC1.mp hR
            exact (D.2.2 z (Finset.mem_filter.mp hz).1).2 x hxz (by omega)
          · exact hx
        · intro hx
          have hx2 : 2 ≤ x.card := (D.2.2 x hx).1
          by_cases h3 : 3 ≤ x.card
          · exact Or.inl ⟨hx, h3⟩
          · by_cases hR : x ∈ req0BC1 r (D.1.filter (fun z => 3 ≤ z.card))
            · exact Or.inr (Or.inl hR)
            · exact Or.inr (Or.inr ⟨⟨hx, by omega⟩, hR⟩)
      right_inv := fun p => by
        rcases p with ⟨H, F⟩
        dsimp only
        have h1 : (H.1 ∪ (req0BC1 r H.1 ∪ F.1)).filter (fun x => 3 ≤ x.card) = H.1 := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hxH | hxR | hxF, hx3⟩
            · exact hxH
            · have := (mem_req0BC1.mp hxR).1; omega
            · have := mem_edges2_0BC1.mp (Finset.mem_sdiff.mp (F.2.1 hxF)).1; omega
          · intro hxH
            exact ⟨Or.inl hxH, (H.2.1 x hxH).1⟩
        have h2 : (H.1 ∪ (req0BC1 r H.1 ∪ F.1)).filter (fun x => x.card = 2) \
            req0BC1 r H.1 = F.1 := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨⟨hxH | hxR | hxF, hx2⟩, hnr⟩
            · have := (H.2.1 x hxH).1; omega
            · exact absurd hxR hnr
            · exact hxF
          · intro hxF
            have hs := Finset.mem_sdiff.mp (F.2.1 hxF)
            exact ⟨⟨Or.inr (Or.inr hxF), mem_edges2_0BC1.mp hs.1⟩, hs.2⟩
        have hsig : ∀ (A B : HighIdeal0BC1 r m)
            (FA : {F : Finset (Multiset (Fin r)) //
              F ⊆ edges2_0BC1 r \ req0BC1 r A.1 ∧ F.card = m - A.1.card - (req0BC1 r A.1).card})
            (FB : {F : Finset (Multiset (Fin r)) //
              F ⊆ edges2_0BC1 r \ req0BC1 r B.1 ∧ F.card = m - B.1.card - (req0BC1 r B.1).card}),
            A.1 = B.1 → FA.1 = FB.1 →
            (⟨A, FA⟩ : (H : HighIdeal0BC1 r m) ×
              {F : Finset (Multiset (Fin r)) //
                F ⊆ edges2_0BC1 r \ req0BC1 r H.1 ∧ F.card = m - H.1.card - (req0BC1 r H.1).card}) =
            ⟨B, FB⟩ := by
          intro A B FA FB hAB hF
          have hAB' : A = B := Subtype.ext hAB
          subst hAB'
          congr 1
          exact Subtype.ext hF
        apply hsig
        · exact h1
        · dsimp only
          rw [h1]
          exact h2 }
  have hfib_equiv : ∀ H : HighIdeal0BC1 r m,
      {F : Finset (Multiset (Fin r)) //
        F ⊆ edges2_0BC1 r \ req0BC1 r H.1 ∧ F.card = m - H.1.card - (req0BC1 r H.1).card} ≃
      ((edges2_0BC1 r \ req0BC1 r H.1).powersetCard (m - H.1.card - (req0BC1 r H.1).card)) :=
    fun H =>
      { toFun := fun F => ⟨F.1, Finset.mem_powersetCard.mpr F.2⟩
        invFun := fun F => ⟨F.1, Finset.mem_powersetCard.mp F.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  letI : ∀ H : HighIdeal0BC1 r m,
      Fintype {F : Finset (Multiset (Fin r)) //
        F ⊆ edges2_0BC1 r \ req0BC1 r H.1 ∧ F.card = m - H.1.card - (req0BC1 r H.1).card} :=
    fun H => Fintype.ofEquiv _ (hfib_equiv H).symm
  have hcard : Nat.card {D : Finset (Multiset (Fin r)) // isIdeal0BC1 r m D} =
      (Finset.univ : Finset (HighIdeal0BC1 r m)).sum (fun H =>
        ((r * (r + 1) / 2 - (req0BC1 r H.1).card).choose
          (m - H.1.card - (req0BC1 r H.1).card))) := by
    rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl (fun H _ => ?_)
    have hsub_req : req0BC1 r H.1 ⊆ edges2_0BC1 r := Finset.filter_subset _ _
    rw [Fintype.card_congr (hfib_equiv H), Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset hsub_req, card_edges2_0BC1]
  rw [hcard]
  push_cast
  rfl

private noncomputable def gVal0BC1 (r j : ℕ) : ℚ :=
  letI : Finite (HighIdeal0BC1 r j) := finite_highIdeal0BC1 r j
  letI : Fintype (HighIdeal0BC1 r j) := Fintype.ofFinite _
  (Finset.univ : Finset (HighIdeal0BC1 r j)).sum (fun H =>
    negBinom0BC1 (req0BC1 r H.1).card (j - H.1.card - (req0BC1 r H.1).card))

private lemma idealCount_eq_sum_choose0BC1 (r m : ℕ) :
    (Nat.card {D : Finset (Multiset (Fin r)) // isIdeal0BC1 r m D} : ℚ) =
      (Finset.range (m + 1)).sum (fun j =>
        (((r * (r + 1) / 2).choose (m - j) : ℕ) : ℚ) * gVal0BC1 r j) := by
  classical
  rw [idealCount_eq_sum_high0BC1]
  letI : Finite (HighIdeal0BC1 r m) := finite_highIdeal0BC1 r m
  letI : Fintype (HighIdeal0BC1 r m) := Fintype.ofFinite _
  have hexp : ∀ H : HighIdeal0BC1 r m,
      (((r * (r + 1) / 2 - (req0BC1 r H.1).card).choose
        (m - H.1.card - (req0BC1 r H.1).card) : ℕ) : ℚ) =
      (Finset.range (m + 1)).sum (fun j =>
        if H.1.card + (req0BC1 r H.1).card ≤ j then
          (((r * (r + 1) / 2).choose (m - j) : ℕ) : ℚ) *
            negBinom0BC1 (req0BC1 r H.1).card (j - H.1.card - (req0BC1 r H.1).card)
        else 0) := by
    intro H
    have hble : (req0BC1 r H.1).card ≤ r * (r + 1) / 2 := by
      rw [← card_edges2_0BC1 r]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    rw [choose_sub_eq_sum_negBinom0BC1 (r * (r + 1) / 2) (req0BC1 r H.1).card
      (m - H.1.card - (req0BC1 r H.1).card) hble]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun i => H.1.card + (req0BC1 r H.1).card + i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      have := H.2.2
      omega
    · intro i1 _ i2 _ heq; dsimp at heq; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨j - H.1.card - (req0BC1 r H.1).card, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_range]; omega
      · dsimp; omega
    · intro i _
      have h1 : m - H.1.card - (req0BC1 r H.1).card - i =
          m - (H.1.card + (req0BC1 r H.1).card + i) := by omega
      have h2 : H.1.card + (req0BC1 r H.1).card + i - H.1.card - (req0BC1 r H.1).card = i := by omega
      rw [h1, h2]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  dsimp [gVal0BC1]
  letI : Finite (HighIdeal0BC1 r j) := finite_highIdeal0BC1 r j
  letI : Fintype (HighIdeal0BC1 r j) := Fintype.ofFinite _
  rw [Finset.mul_sum, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij
    (fun H : HighIdeal0BC1 r j => (⟨H.1, H.2.1, H.2.2.trans (by omega)⟩ : HighIdeal0BC1 r m)) ?_ ?_ ?_ ?_
  · intro H _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.2.2⟩
  · intro H1 _ H2 _ heq
    exact Subtype.ext (congrArg (fun x : HighIdeal0BC1 r m => x.1) heq)
  · intro H hH
    have hle : H.1.card + (req0BC1 r H.1).card ≤ j := (Finset.mem_filter.mp hH).2
    exact ⟨⟨H.1, H.2.1, hle⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  · intro _ _; rfl

private lemma gVal0BC1_zero (r : ℕ) : gVal0BC1 r 0 = 1 := by
  classical
  dsimp [gVal0BC1]
  letI : Finite (HighIdeal0BC1 r 0) := finite_highIdeal0BC1 r 0
  letI : Fintype (HighIdeal0BC1 r 0) := Fintype.ofFinite _
  let e0 : HighIdeal0BC1 r 0 := ⟨∅, by intro x hx; exact absurd hx (Finset.notMem_empty x), by
    have : req0BC1 r ∅ = ∅ := by ext y; simp [mem_req0BC1]
    simp [this]⟩
  have huniv : (Finset.univ : Finset (HighIdeal0BC1 r 0)) = {e0} := by
    ext H
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Subtype.ext
    have hcard0 : H.1.card = 0 := by have := H.2.2; omega
    exact Finset.card_eq_zero.mp hcard0
  rw [huniv, Finset.sum_singleton]
  have hreq0 : req0BC1 r ∅ = ∅ := by ext y; simp [mem_req0BC1]
  simp [e0, hreq0, negBinom0BC1]

private abbrev FullHighIdeal0BC1 (s j : ℕ) :=
  {H : Finset (Multiset (Fin s)) //
    isHighIdeal0BC1 s H ∧ H.card + (req0BC1 s H).card ≤ j ∧ supp0BC1 H = Finset.univ}

private lemma finite_fullHighIdeal0BC1 (s j : ℕ) : Finite (FullHighIdeal0BC1 s j) := by
  haveI := finite_highIdeal0BC1 s j
  exact Finite.of_injective
    (fun H : FullHighIdeal0BC1 s j => (⟨H.1, H.2.1, H.2.2.1⟩ : HighIdeal0BC1 s j))
    (fun a b h => Subtype.ext (congrArg (fun x : HighIdeal0BC1 s j => x.1) h))

private noncomputable def cVal0BC1 (j s : ℕ) : ℚ :=
  letI : Finite (FullHighIdeal0BC1 s j) := finite_fullHighIdeal0BC1 s j
  letI : Fintype (FullHighIdeal0BC1 s j) := Fintype.ofFinite _
  (Finset.univ : Finset (FullHighIdeal0BC1 s j)).sum (fun H =>
    negBinom0BC1 (req0BC1 s H.1).card (j - H.1.card - (req0BC1 s H.1).card))

private lemma sum_highIdeal_fixed_supp0BC1 {r s j : ℕ} (S : Finset (Fin r)) (hS : S.card = s) :
    (letI : Finite (HighIdeal0BC1 r j) := finite_highIdeal0BC1 r j
     letI : Fintype (HighIdeal0BC1 r j) := Fintype.ofFinite _
     ((Finset.univ : Finset (HighIdeal0BC1 r j)).filter (fun H => supp0BC1 H.1 = S)).sum (fun H =>
       negBinom0BC1 (req0BC1 r H.1).card (j - H.1.card - (req0BC1 r H.1).card))) =
      cVal0BC1 j s := by
  classical
  letI : Finite (HighIdeal0BC1 r j) := finite_highIdeal0BC1 r j
  letI : Fintype (HighIdeal0BC1 r j) := Fintype.ofFinite _
  letI : Finite (FullHighIdeal0BC1 s j) := finite_fullHighIdeal0BC1 s j
  letI : Fintype (FullHighIdeal0BC1 s j) := Fintype.ofFinite _
  let e : Fin s ≃ S := (S.orderIsoOfFin hS).toEquiv
  let emb : Fin s ↪ Fin r := ⟨fun i => (e i).1, fun a b hab => e.injective (Subtype.ext hab)⟩
  let pushM (x : Multiset (Fin s)) : Multiset (Fin r) := x.map emb
  have hpush_inj : Function.Injective pushM := Multiset.map_injective emb.injective
  have hpush_le : ∀ x y : Multiset (Fin s), pushM x ≤ pushM y ↔ x ≤ y := by
    intro x y
    constructor
    · intro hle
      rw [Multiset.le_iff_count] at hle ⊢
      intro i
      have hi := hle (emb i)
      simpa [pushM, Multiset.count_map_eq_count' emb _ emb.injective] using hi
    · exact Multiset.map_le_map
  have hpull_ex : ∀ y : Multiset (Fin r), (∀ v ∈ y, v ∈ S) → ∃ z : Multiset (Fin s), pushM z = y := by
    intro y hy
    refine Quot.inductionOn y (fun l hl => ?_) hy
    refine ⟨↑(l.attach.map (fun v => e.symm ⟨v.1, hl v.1 v.2⟩)), ?_⟩
    simp only [pushM, Multiset.map_coe, List.map_map, Function.comp_def]
    congr 1
    have hmap : l.attach.map (fun v => emb (e.symm ⟨v.1, hl v.1 v.2⟩)) = l.attach.map Subtype.val := by
      refine List.map_congr_left (fun v _ => ?_)
      exact congrArg Subtype.val (e.apply_symm_apply ⟨v.1, hl v.1 v.2⟩)
    rw [hmap]; simp
  have hpush_req : ∀ H : Finset (Multiset (Fin s)),
      req0BC1 r (H.image pushM) = (req0BC1 s H).image pushM := by
    intro H
    ext y
    simp only [mem_req0BC1, Finset.mem_image]
    constructor
    · rintro ⟨hy2, x, ⟨x0, hx0, rfl⟩, hyx⟩
      have hyS : ∀ v ∈ y, v ∈ S := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hyx hv)
        exact (e i).2
      obtain ⟨y0, rfl⟩ := hpull_ex y hyS
      refine ⟨y0, ⟨?_, x0, hx0, (hpush_le y0 x0).mp hyx⟩, rfl⟩
      simpa [pushM] using hy2
    · rintro ⟨y0, ⟨hy02, x0, hx0, hy0x0⟩, rfl⟩
      exact ⟨by simpa [pushM] using hy02, pushM x0, ⟨x0, hx0, rfl⟩, Multiset.map_le_map hy0x0⟩
  have hpush_supp : ∀ H : Finset (Multiset (Fin s)),
      supp0BC1 (H.image pushM) = (supp0BC1 H).image emb := by
    intro H
    ext v
    simp only [mem_supp0BC1, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨x0, hx0, rfl⟩, hvx⟩
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hvx
      exact ⟨i, ⟨x0, hx0, hi⟩, rfl⟩
    · rintro ⟨i, ⟨x0, hx0, hi⟩, rfl⟩
      exact ⟨pushM x0, ⟨x0, hx0, rfl⟩, Multiset.mem_map_of_mem emb hi⟩
  have hpush_high : ∀ H : FullHighIdeal0BC1 s j,
      isHighIdeal0BC1 r (H.1.image pushM) ∧
      (H.1.image pushM).card + (req0BC1 r (H.1.image pushM)).card ≤ j ∧
      supp0BC1 (H.1.image pushM) = S := by
    intro H
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨by simpa [pushM] using (H.2.1 x0 hx0).1, fun y hyx hy3 => ?_⟩
      have hyS : ∀ v ∈ y, v ∈ S := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hyx hv)
        exact (e i).2
      obtain ⟨y0, rfl⟩ := hpull_ex y hyS
      exact Finset.mem_image.mpr
        ⟨y0, (H.2.1 x0 hx0).2 y0 ((hpush_le y0 x0).mp hyx) (by simpa [pushM] using hy3), rfl⟩
    · rw [hpush_req, Finset.card_image_of_injective _ hpush_inj,
        Finset.card_image_of_injective _ hpush_inj]
      exact H.2.2.1
    · rw [hpush_supp, H.2.2.2]
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, emb]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hv => ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩⟩
  symm
  dsimp [cVal0BC1]
  refine Finset.sum_nbij
    (fun H : FullHighIdeal0BC1 s j =>
      (⟨H.1.image pushM, (hpush_high H).1, (hpush_high H).2.1⟩ : HighIdeal0BC1 r j)) ?_ ?_ ?_ ?_
  · intro H _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpush_high H).2.2⟩
  · intro H1 _ H2 _ heq
    have h12 : H1.1.image pushM = H2.1.image pushM := congrArg Subtype.val heq
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have : pushM x ∈ H2.1.image pushM := h12 ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      rwa [← hpush_inj hyx]
    · intro hx
      have : pushM x ∈ H1.1.image pushM := h12.symm ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      rwa [← hpush_inj hyx]
  · intro H hH
    have hsuppH : supp0BC1 H.1 = S := (Finset.mem_filter.mp hH).2
    let H0 : Finset (Multiset (Fin s)) :=
      H.1.attach.image (fun x => Classical.choose (hpull_ex x.1 (fun v hv =>
        hsuppH ▸ mem_supp0BC1.mpr ⟨x.1, x.2, hv⟩)))
    have hH0_img : H0.image pushM = H.1 := by
      ext y
      simp only [H0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rw [Classical.choose_spec (hpull_ex x (fun v hv => hsuppH ▸ mem_supp0BC1.mpr ⟨x, hx, hv⟩))]
        exact hx
      · intro hy
        refine ⟨Classical.choose (hpull_ex y (fun v hv => hsuppH ▸ mem_supp0BC1.mpr ⟨y, hy, hv⟩)),
          ⟨y, hy, rfl⟩,
          Classical.choose_spec (hpull_ex y (fun v hv => hsuppH ▸ mem_supp0BC1.mpr ⟨y, hy, hv⟩))⟩
    have hH0_high : isHighIdeal0BC1 s H0 := by
      intro x hx
      have hpx : pushM x ∈ H.1 := hH0_img ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩
      refine ⟨by simpa [pushM] using (H.2.1 _ hpx).1, fun y hyx hy3 => ?_⟩
      have hpy : pushM y ∈ H.1 :=
        (H.2.1 _ hpx).2 (pushM y) (Multiset.map_le_map hyx) (by simpa [pushM] using hy3)
      have hpy' : pushM y ∈ H0.image pushM := hH0_img.symm ▸ hpy
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hpy'
      rwa [← hpush_inj hzy]
    have hH0_card : H0.card + (req0BC1 s H0).card ≤ j := by
      have h := H.2.2
      rw [← hH0_img, hpush_req, Finset.card_image_of_injective _ hpush_inj,
        Finset.card_image_of_injective _ hpush_inj] at h
      exact h
    have hH0_supp : supp0BC1 H0 = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      have hei : emb i ∈ S := (e i).2
      rw [← hsuppH, ← hH0_img, hpush_supp] at hei
      obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hei
      rwa [← emb.injective hki]
    exact ⟨⟨H0, hH0_high, hH0_card, hH0_supp⟩, Finset.mem_univ _, Subtype.ext hH0_img⟩
  · intro H _
    dsimp
    rw [hpush_req, Finset.card_image_of_injective _ hpush_inj,
      Finset.card_image_of_injective _ hpush_inj]

private lemma gVal0BC1_eq_sum_choose (r j : ℕ) (hj : 1 ≤ j) :
    gVal0BC1 r j = (Finset.range j).sum (fun s => ((r.choose s : ℕ) : ℚ) * cVal0BC1 j s) := by
  classical
  dsimp [gVal0BC1]
  letI : Finite (HighIdeal0BC1 r j) := finite_highIdeal0BC1 r j
  letI : Fintype (HighIdeal0BC1 r j) := Fintype.ofFinite _
  -- Partition HighIdeal0BC1 r j by supp0BC1 H.1 : Finset (Fin r)
  have hpart : (Finset.univ : Finset (HighIdeal0BC1 r j)).sum (fun H =>
      negBinom0BC1 (req0BC1 r H.1).card (j - H.1.card - (req0BC1 r H.1).card)) =
      (Finset.univ : Finset (Finset (Fin r))).sum (fun S =>
        ((Finset.univ : Finset (HighIdeal0BC1 r j)).filter (fun H => supp0BC1 H.1 = S)).sum
          (fun H => negBinom0BC1 (req0BC1 r H.1).card (j - H.1.card - (req0BC1 r H.1).card))) := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun H : HighIdeal0BC1 r j => supp0BC1 H.1)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  have hterm : ∀ S : Finset (Fin r),
      ((Finset.univ : Finset (HighIdeal0BC1 r j)).filter (fun H => supp0BC1 H.1 = S)).sum
        (fun H => negBinom0BC1 (req0BC1 r H.1).card (j - H.1.card - (req0BC1 r H.1).card)) =
      cVal0BC1 j S.card := fun S => sum_highIdeal_fixed_supp0BC1 S rfl
  simp_rw [hterm]
  have hzero_ge : ∀ s : ℕ, j ≤ s → cVal0BC1 j s = 0 := by
    intro s hs
    dsimp [cVal0BC1]
    letI : Finite (FullHighIdeal0BC1 s j) := finite_fullHighIdeal0BC1 s j
    letI : Fintype (FullHighIdeal0BC1 s j) := Fintype.ofFinite _
    refine Finset.sum_eq_zero (fun H _ => ?_)
    exfalso
    have hne : H.1.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsu := H.2.2.2
      rw [hempty] at hsu
      have hsupp_empty : supp0BC1 (∅ : Finset (Multiset (Fin s))) = ∅ := by simp [supp0BC1]
      rw [hsupp_empty] at hsu
      have hcard0 : (Finset.univ : Finset (Fin s)).card = 0 := by rw [← hsu]; simp
      simp at hcard0
      omega
    have hcard_pos : 1 ≤ H.1.card := Finset.card_pos.mpr hne
    have hsupp_le : (supp0BC1 H.1).card ≤ (req0BC1 s H.1).card :=
      card_supp_le_card_req0BC1 s H.1 H.2.1
    rw [H.2.2.2, Finset.card_univ, Fintype.card_fin] at hsupp_le
    have hle := H.2.2.1
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (r + 1))
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      have := Finset.card_le_univ S
      simpa using this)))]
  have hcard_fib : ∀ s ∈ Finset.range (r + 1),
      ((Finset.univ : Finset (Finset (Fin r))).filter (fun S => S.card = s)).sum (fun S => cVal0BC1 j S.card) =
        ((r.choose s : ℕ) : ℚ) * cVal0BC1 j s := by
    intro s _
    have hcongr : ((Finset.univ : Finset (Finset (Fin r))).filter (fun S => S.card = s)).sum (fun S => cVal0BC1 j S.card) =
        ((Finset.univ : Finset (Finset (Fin r))).filter (fun S => S.card = s)).sum (fun _ => cVal0BC1 j s) :=
      Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hpow : (Finset.univ : Finset (Finset (Fin r))).filter (fun S => S.card = s) =
        (Finset.univ : Finset (Fin r)).powersetCard s := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hcard_fib]
  have hmin : (Finset.range (r + 1)).sum (fun s => ((r.choose s : ℕ) : ℚ) * cVal0BC1 j s) =
      (Finset.range (max (r + 1) j)).sum (fun s => ((r.choose s : ℕ) : ℚ) * cVal0BC1 j s) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) (fun s _ hs => ?_)
    rw [Finset.mem_range] at hs
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have hmin2 : (Finset.range j).sum (fun s => ((r.choose s : ℕ) : ℚ) * cVal0BC1 j s) =
      (Finset.range (max (r + 1) j)).sum (fun s => ((r.choose s : ℕ) : ℚ) * cVal0BC1 j s) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) (fun s _ hs => ?_)
    rw [Finset.mem_range] at hs
    rw [hzero_ge s (by omega), mul_zero]
  rw [hmin, ← hmin2]

private noncomputable def gPoly0BC1 (j : ℕ) : Polynomial ℚ :=
  if j = 0 then 1
  else (Finset.range j).sum (fun s => Polynomial.C (cVal0BC1 j s) * choosePoly0BC1 s)

private lemma gPoly0BC1_zero : gPoly0BC1 0 = 1 := by simp [gPoly0BC1]

private lemma gPoly0BC1_natDegree_le (j : ℕ) (hj : 1 ≤ j) : (gPoly0BC1 j).natDegree ≤ j - 1 := by
  have hj0 : j ≠ 0 := by omega
  simp only [gPoly0BC1, hj0, ↓reduceIte]
  refine natDegree_sum_le_of_forall _ _ (j - 1) (fun s hs => ?_)
  rw [Finset.mem_range] at hs
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [choosePoly0BC1_natDegree]
  omega

private lemma gPoly0BC1_eval_nat (j r : ℕ) : (gPoly0BC1 j).eval (r : ℚ) = gVal0BC1 r j := by
  by_cases hj : j = 0
  · subst hj; simp [gPoly0BC1, gVal0BC1_zero]
  · simp only [gPoly0BC1, hj, ↓reduceIte, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, choosePoly0BC1_eval_nat]
    rw [gVal0BC1_eq_sum_choose r j (by omega)]
    refine Finset.sum_congr rfl (fun s _ => mul_comm _ _)

-- Part D: rows, alpha, polynomiality in m of alpha(m, z), and beta(z, y)

private noncomputable def hPoly0BC1 (j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((2 : ℚ) ^ j * (j.factorial : ℚ)) * gPoly0BC1 j

private lemma hPoly0BC1_zero : hPoly0BC1 0 = 1 := by
  simp [hPoly0BC1, gPoly0BC1_zero]

private lemma hPoly0BC1_natDegree_le (j : ℕ) (hj : 1 ≤ j) : (hPoly0BC1 j).natDegree ≤ j - 1 :=
  (Polynomial.natDegree_C_mul_le _ _).trans (gPoly0BC1_natDegree_le j hj)

private noncomputable def rows0BC1 (m : ℕ) : Polynomial ℚ :=
  (Finset.range (m + 1)).sum (fun j =>
    Polynomial.C ((m.choose j : ℕ) : ℚ) * (hPoly0BC1 j * pPoly0BC1 (m - j)))

private lemma rows0BC1_natDegree (m : ℕ) : (rows0BC1 m).natDegree ≤ 2 * m := by
  refine natDegree_sum_le_of_forall _ _ (2 * m) (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  have hp : (pPoly0BC1 (m - j)).natDegree ≤ 2 * (m - j) := pPoly0BC1_natDegree (m - j)
  by_cases hj0 : j = 0
  · subst hj0; simp [hPoly0BC1_zero]; omega
  · have hh : (hPoly0BC1 j).natDegree ≤ j - 1 := hPoly0BC1_natDegree_le j (by omega)
    omega

private lemma rows0BC1_eval_nat (m r : ℕ) :
    (rows0BC1 m).eval (r : ℚ) =
      (2 : ℚ) ^ m * (m.factorial : ℚ) *
        (Nat.card {D : Finset (Multiset (Fin r)) // isIdeal0BC1 r m D} : ℚ) := by
  rw [idealCount_eq_sum_choose0BC1 r m, Finset.mul_sum]
  simp only [rows0BC1, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    hPoly0BC1, gPoly0BC1_eval_nat, pPoly0BC1_eval_nat]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have hle : j ≤ m := by omega
  have hfac : ((m.choose j : ℕ) : ℚ) * (j.factorial : ℚ) * ((m - j).factorial : ℚ) =
      (m.factorial : ℚ) := by
    have hnat : m.choose j * j.factorial * (m - j).factorial = m.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hle
      linarith
    exact_mod_cast hnat
  have hpow : (2 : ℚ) ^ j * (2 : ℚ) ^ (m - j) = (2 : ℚ) ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  calc ((m.choose j : ℕ) : ℚ) *
        (((2 : ℚ) ^ j * (j.factorial : ℚ) * gVal0BC1 r j) *
          ((2 : ℚ) ^ (m - j) * ((m - j).factorial : ℚ) * (((r * (r + 1) / 2).choose (m - j) : ℕ) : ℚ)))
      = ((2 : ℚ) ^ j * (2 : ℚ) ^ (m - j)) *
        (((m.choose j : ℕ) : ℚ) * (j.factorial : ℚ) * ((m - j).factorial : ℚ)) *
        (((r * (r + 1) / 2).choose (m - j) : ℕ) : ℚ) * gVal0BC1 r j := by ring
    _ = (2 : ℚ) ^ m * (m.factorial : ℚ) *
        ((((r * (r + 1) / 2).choose (m - j) : ℕ) : ℚ) * gVal0BC1 r j) := by
        rw [hpow, hfac]; ring

private noncomputable def alpha0BC1 (m z : ℕ) : ℚ :=
  if z ≤ 2 * m then (rows0BC1 m).coeff (2 * m - z) else 0

private noncomputable def aPoly0BC1 (z : ℕ) : Polynomial ℚ :=
  qPoly0BC1 z +
    (Finset.Ico 1 z).sum (fun j =>
      choosePoly0BC1 j *
        (Finset.range j).sum (fun s =>
          if 2 * j - s ≤ z then
            Polynomial.C ((hPoly0BC1 j).coeff s) *
              (qPoly0BC1 (z + s - 2 * j)).comp (Polynomial.X - Polynomial.C (j : ℚ))
          else 0))

private lemma aPoly0BC1_natDegree (z : ℕ) : (aPoly0BC1 z).natDegree ≤ z := by
  unfold aPoly0BC1
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (qPoly0BC1_natDegree z) ?_)
  refine natDegree_sum_le_of_forall _ _ z (fun j hj => ?_)
  rw [Finset.mem_Ico] at hj
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [choosePoly0BC1_natDegree]
  have hinner :
      ((Finset.range j).sum (fun s =>
        if 2 * j - s ≤ z then
          Polynomial.C ((hPoly0BC1 j).coeff s) *
            (qPoly0BC1 (z + s - 2 * j)).comp (Polynomial.X - Polynomial.C (j : ℚ))
        else 0)).natDegree ≤ z - j := by
    refine natDegree_sum_le_of_forall _ _ (z - j) (fun s hs => ?_)
    rw [Finset.mem_range] at hs
    split_ifs with hle
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine Polynomial.natDegree_comp_le.trans ?_
      have hlin : (Polynomial.X - Polynomial.C (j : ℚ)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp [Polynomial.natDegree_X]
      have hq : (qPoly0BC1 (z + s - 2 * j)).natDegree ≤ z + s - 2 * j :=
        qPoly0BC1_natDegree _
      calc (qPoly0BC1 (z + s - 2 * j)).natDegree * (Polynomial.X - Polynomial.C (j : ℚ)).natDegree
          ≤ (z + s - 2 * j) * 1 := Nat.mul_le_mul hq hlin
        _ = z + s - 2 * j := mul_one _
        _ ≤ z - j := by omega
    · simp
  omega

private lemma coeff_hPoly_mul_pPoly0BC1 (m z j : ℕ) (hjm : j ≤ m) (hj : 1 ≤ j) (hzm : z ≤ 2 * m) :
    (hPoly0BC1 j * pPoly0BC1 (m - j)).coeff (2 * m - z) =
      (Finset.range j).sum (fun s =>
        if 2 * j - s ≤ z then (hPoly0BC1 j).coeff s * qCoeff0BC1 (z + s - 2 * j) (m - j) else 0) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    (hPoly0BC1 j).coeff a * (pPoly0BC1 (m - j)).coeff b)]
  have hdegH : (hPoly0BC1 j).natDegree ≤ j - 1 := hPoly0BC1_natDegree_le j hj
  trans (Finset.range j).sum (fun s =>
      if s ≤ 2 * m - z then (hPoly0BC1 j).coeff s * (pPoly0BC1 (m - j)).coeff (2 * m - z - s) else 0)
  · rw [← Finset.sum_filter]
    have h1 : (Finset.range (2 * m - z + 1)).sum (fun s =>
        (hPoly0BC1 j).coeff s * (pPoly0BC1 (m - j)).coeff (2 * m - z - s)) =
        ((Finset.range (2 * m - z + 1)).filter (fun s => s < j)).sum (fun s =>
          (hPoly0BC1 j).coeff s * (pPoly0BC1 (m - j)).coeff (2 * m - z - s)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun s hs hsn => ?_)
      rw [Finset.mem_filter] at hsn
      have hge : j ≤ s := by
        by_contra hlt
        exact hsn ⟨hs, by omega⟩
      have hc0 : (hPoly0BC1 j).coeff s = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegH (by omega))
      rw [hc0, zero_mul]
    rw [h1]
    have hset : (Finset.range (2 * m - z + 1)).filter (fun s => s < j) =
        (Finset.range j).filter (fun s => s ≤ 2 * m - z) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hset]
  · refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [Finset.mem_range] at hs
    by_cases h1 : s ≤ 2 * m - z
    · by_cases h2 : 2 * j - s ≤ z
      · simp only [h1, h2, ↓reduceIte, qCoeff0BC1]
        have h3 : z + s - 2 * j ≤ 2 * (m - j) := by omega
        have h4 : 2 * (m - j) - (z + s - 2 * j) = 2 * m - z - s := by omega
        simp only [h3, ↓reduceIte, h4]
      · simp only [h1, h2, ↓reduceIte]
        have hgt : 2 * (m - j) < 2 * m - z - s := by omega
        have hc0 : (pPoly0BC1 (m - j)).coeff (2 * m - z - s) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pPoly0BC1_natDegree (m - j)) hgt)
        rw [hc0, mul_zero]
    · by_cases h2 : 2 * j - s ≤ z
      · simp only [h1, h2, ↓reduceIte, qCoeff0BC1]
        have h3 : ¬ z + s - 2 * j ≤ 2 * (m - j) := by omega
        simp [h3]
      · simp [h1, h2]

private lemma aPoly0BC1_eval_nat (z m : ℕ) : (aPoly0BC1 z).eval (m : ℚ) = alpha0BC1 m z := by
  simp only [aPoly0BC1, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    choosePoly0BC1_eval_nat, qPoly0BC1_eval]
  have hterm : ∀ j ∈ Finset.Ico 1 z,
      ((m.choose j : ℕ) : ℚ) *
        (Finset.range j).sum (fun s =>
          (if 2 * j - s ≤ z then
            Polynomial.C ((hPoly0BC1 j).coeff s) *
              (qPoly0BC1 (z + s - 2 * j)).comp (Polynomial.X - Polynomial.C (j : ℚ))
          else 0).eval (m : ℚ)) =
      if j ≤ m then
        ((m.choose j : ℕ) : ℚ) *
          (Finset.range j).sum (fun s =>
            if 2 * j - s ≤ z then (hPoly0BC1 j).coeff s * qCoeff0BC1 (z + s - 2 * j) (m - j) else 0)
      else 0 := by
    intro j hj
    by_cases hjm : j ≤ m
    · simp only [hjm, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl (fun s _ => ?_)
      split_ifs with hle
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_X]
        rw [← Nat.cast_sub hjm, qPoly0BC1_eval]
      · simp
    · simp only [hjm, ↓reduceIte]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hzm : z ≤ 2 * m
  · simp only [alpha0BC1, hzm, ↓reduceIte, rows0BC1, Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, hPoly0BC1_zero, Nat.sub_zero]
    have hq0 : qCoeff0BC1 z m = (pPoly0BC1 m).coeff (2 * m - z) := by
      simp [qCoeff0BC1, hzm]
    rw [hq0, add_comm]
    congr 1
    -- Compare sum over j in Ico 1 z (with if j <= m) and sum over k in range m (j = k + 1)
    have hshift : (Finset.range m).sum (fun k =>
        ((m.choose (k + 1) : ℕ) : ℚ) * (hPoly0BC1 (k + 1) * pPoly0BC1 (m - (k + 1))).coeff (2 * m - z)) =
        (Finset.Ico 1 (m + 1)).sum (fun j =>
          ((m.choose j : ℕ) : ℚ) * (hPoly0BC1 j * pPoly0BC1 (m - j)).coeff (2 * m - z)) := by
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
      · intro a _ b _ h; dsimp at h; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico] at hj; exact ⟨j - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
      · intro _ _; rfl
    rw [hshift]
    have h1 : (Finset.Ico 1 z).sum (fun j =>
        if j ≤ m then
          ((m.choose j : ℕ) : ℚ) *
            (Finset.range j).sum (fun s =>
              if 2 * j - s ≤ z then (hPoly0BC1 j).coeff s * qCoeff0BC1 (z + s - 2 * j) (m - j) else 0)
        else 0) =
        (Finset.Ico 1 (min z (m + 1))).sum (fun j =>
          ((m.choose j : ℕ) : ℚ) * (hPoly0BC1 j * pPoly0BC1 (m - j)).coeff (2 * m - z)) := by
      rw [← Finset.sum_filter]
      have hfil : (Finset.Ico 1 z).filter (fun j => j ≤ m) = Finset.Ico 1 (min z (m + 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff]; omega
      rw [hfil]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_Ico] at hj
      rw [coeff_hPoly_mul_pPoly0BC1 m z j (by omega) hj.1 hzm]
    have h2 : (Finset.Ico 1 (m + 1)).sum (fun j =>
        ((m.choose j : ℕ) : ℚ) * (hPoly0BC1 j * pPoly0BC1 (m - j)).coeff (2 * m - z)) =
        (Finset.Ico 1 (min z (m + 1))).sum (fun j =>
          ((m.choose j : ℕ) : ℚ) * (hPoly0BC1 j * pPoly0BC1 (m - j)).coeff (2 * m - z)) := by
      symm
      refine Finset.sum_subset (Finset.Ico_subset_Ico_right (min_le_right _ _)) (fun j hj hjn => ?_)
      rw [Finset.mem_Ico] at hj hjn
      have hzj : z ≤ j := by omega
      rw [coeff_hPoly_mul_pPoly0BC1 m z j (by omega) hj.1 hzm]
      have hsum0 : (Finset.range j).sum (fun s =>
          if 2 * j - s ≤ z then (hPoly0BC1 j).coeff s * qCoeff0BC1 (z + s - 2 * j) (m - j) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun s hs => ?_)
        rw [Finset.mem_range] at hs
        have : ¬ 2 * j - s ≤ z := by omega
        simp [this]
      rw [hsum0, mul_zero]
    rw [h1, h2]
  · simp only [alpha0BC1, hzm, ↓reduceIte]
    have hq0 : qCoeff0BC1 z m = 0 := by simp [qCoeff0BC1, hzm]
    rw [hq0, zero_add]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    split_ifs with hjm
    · have hsum0 : (Finset.range j).sum (fun s =>
          if 2 * j - s ≤ z then (hPoly0BC1 j).coeff s * qCoeff0BC1 (z + s - 2 * j) (m - j) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun s hs => ?_)
        rw [Finset.mem_range] at hs
        split_ifs with hle
        · have hgt : ¬ z + s - 2 * j ≤ 2 * (m - j) := by omega
          simp [qCoeff0BC1, hgt]
        · rfl
      rw [hsum0, mul_zero]
    · rfl

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨rows0BC1, ?_, rows0BC1_natDegree, ?_⟩
  · intro m r
    exact rows0BC1_eval_nat m r
  · have hex : ∀ z : ℕ, ∃ c : ℕ → ℚ,
        aPoly0BC1 z = (Finset.range (z + 1)).sum (fun k => Polynomial.C (c k) * choosePoly0BC1 k) :=
      fun z => exists_choosePoly0BC1_expansion z (aPoly0BC1 z) (aPoly0BC1_natDegree z)
    let c : ℕ → ℕ → ℚ := fun z => Classical.choose (hex z)
    have hc_eq : ∀ z m : ℕ, alpha0BC1 m z =
        (Finset.range (z + 1)).sum (fun k => ((m.choose k : ℕ) : ℚ) * c z k) := by
      intro z m
      rw [← aPoly0BC1_eval_nat z m, Classical.choose_spec (hex z)]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        choosePoly0BC1_eval_nat]
      refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    have hc_zero_low : ∀ z k : ℕ, 2 * k < z → c z k = 0 := by
      intro z k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        have halpha0 : alpha0BC1 k z = 0 := by
          simp only [alpha0BC1]
          have : ¬ z ≤ 2 * k := by omega
          simp [this]
        have hsum := hc_eq z k
        rw [halpha0] at hsum
        have hsplit : (Finset.range (z + 1)).sum (fun i => ((k.choose i : ℕ) : ℚ) * c z i) = c z k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro i hi hne
            by_cases hik : i < k
            · rw [ih i hik (by omega), mul_zero]
            · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
          · intro hk_not
            exfalso
            rw [Finset.mem_range] at hk_not
            omega
        rw [hsplit] at hsum
        exact hsum.symm
    let beta : ℕ → ℕ → ℚ := fun z y => if y ≤ z / 2 then c z (z - y) else 0
    refine ⟨beta, ?_, ?_, ?_, ?_⟩
    · have h0 := hc_eq 0 0
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul] at h0
      have ha0 : alpha0BC1 0 0 = 1 := by
        simp only [alpha0BC1, le_refl, ↓reduceIte, Nat.sub_zero, mul_zero, rows0BC1,
          Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, map_one, one_mul,
          hPoly0BC1_zero, pPoly0BC1, Finset.prod_range_zero, Polynomial.coeff_one_zero]
      simp only [beta, Nat.zero_div, le_refl, ↓reduceIte, Nat.sub_zero]
      linarith
    · intro y hy
      simp only [beta, show y ≤ 2 * y / 2 by omega, ↓reduceIte, show 2 * y - y = y by omega]
      have hsum := hc_eq (2 * y) y
      have hsplit : (Finset.range (2 * y + 1)).sum (fun i => ((y.choose i : ℕ) : ℚ) * c (2 * y) i) =
          c (2 * y) y := by
        rw [Finset.sum_eq_single y]
        · simp
        · intro i _ hne
          by_cases hiy : i < y
          · rw [hc_zero_low (2 * y) i (by omega), mul_zero]
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · intro hy_not
          exfalso
          rw [Finset.mem_range] at hy_not
          omega
      rw [hsplit] at hsum
      have ha_zero : alpha0BC1 y (2 * y) = 0 := by
        simp only [alpha0BC1, le_refl, ↓reduceIte, Nat.sub_self]
        have hev0 : (rows0BC1 y).coeff 0 = (rows0BC1 y).eval (0 : ℚ) :=
          Polynomial.coeff_zero_eq_eval_zero (rows0BC1 y)
        rw [hev0]
        have hcast : (0 : ℚ) = ((0 : ℕ) : ℚ) := by simp
        rw [hcast, rows0BC1_eval_nat y 0]
        have hcard0 : Nat.card {D : Finset (Multiset (Fin 0)) // isIdeal0BC1 0 y D} = 0 := by
          haveI : IsEmpty {D : Finset (Multiset (Fin 0)) // isIdeal0BC1 0 y D} := ⟨fun D => by
            have hne : D.1.Nonempty := Finset.card_pos.mp (by rw [D.2.1]; omega)
            obtain ⟨x, hx⟩ := hne
            have hx2 : 2 ≤ x.card := (D.2.2 x hx).1
            obtain ⟨v, _⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < x.card)
            exact Fin.elim0 v⟩
          exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
        rw [hcard0]
        simp
      linarith
    · intro z y hy
      simp only [beta, show ¬ y ≤ z / 2 by omega, ↓reduceIte]
    · intro m z
      change alpha0BC1 m z = (Finset.range (z / 2 + 1)).sum (fun y => ((m.choose (z - y) : ℕ) : ℚ) * beta z y)
      rw [hc_eq z m]
      have hsub : (Finset.range (z + 1)).sum (fun k => ((m.choose k : ℕ) : ℚ) * c z k) =
          ((Finset.range (z + 1)).filter (fun k => z ≤ 2 * k)).sum
            (fun k => ((m.choose k : ℕ) : ℚ) * c z k) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hkn => ?_)
        rw [Finset.mem_filter] at hkn
        have hlt : 2 * k < z := by
          by_contra hge
          exact hkn ⟨hk, by omega⟩
        rw [hc_zero_low z k hlt, mul_zero]
      rw [hsub]
      symm
      refine Finset.sum_nbij (fun y => z - y) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_range] at hy
        rw [Finset.mem_filter, Finset.mem_range]
        omega
      · intro y1 hy1 y2 hy2 heq
        simp only [Finset.mem_coe, Finset.mem_range] at hy1 hy2
        dsimp at heq
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨z - k, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
      · intro y hy
        rw [Finset.mem_range] at hy
        simp only [beta, show y ≤ z / 2 by omega, ↓reduceIte]

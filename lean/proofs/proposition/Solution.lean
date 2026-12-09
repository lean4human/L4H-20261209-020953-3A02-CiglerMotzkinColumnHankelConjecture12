-- trureturing-ref: 63185f022feaf2e0fd83ec4ad53ca657f4ea77f2
import Target
import D5.S3.Combinatorics.MotzkinHankel.CiglerMotzkinColumn

open Polynomial Finset
open D5.S3.Combinatorics.MotzkinHankel
open CiglerMotzkinHankelDefs CiglerMotzkinColumnDefs CiglerMotzkinHankelOrthogonal

private theorem column_moment_eq (n k : ℕ) :
    ciglerColumnMoment n k = specialize (motzkin n k) := by
  have t_image : specialize tVar = (X : ℤ[X]) := by simp [specialize, tVar]
  have s_image : specialize sVar = (X : ℤ[X]) := by simp [specialize, sVar]
  induction n generalizing k with
  | zero => by_cases h : k = 0 <;> simp [ciglerColumnMoment, motzkin, h]
  | succ n ih =>
    by_cases h : k = 0 <;>
      simp [ciglerColumnMoment, motzkin, h, ih, t_image, s_image]

private theorem column_hankel_eq (k m n : ℕ) :
    ciglerColumnHankel k m n = columnHankel k m n := by
  simp only [ciglerColumnHankel, columnHankel, column_moment_eq]

private theorem column_lucas_eq (r : ℕ) :
    ciglerColumnLucas r = specialize (lucas r) := by
  have t_image : specialize tVar = (X : ℤ[X]) := by simp [specialize, tVar]
  induction r using Nat.twoStepInduction with
  | zero =>
    change (2 : ℤ[X]) = specialize (2 : Base)
    exact (map_natCast specialize 2).symm
  | one => simp [ciglerColumnLucas, lucas, t_image]
  | more r ih₀ ih₁ => simp [ciglerColumnLucas, lucas, ih₀, ih₁, t_image]

private theorem column_moment_of_lt (n k : ℕ) (h : n < k) :
    ciglerColumnMoment n k = 0 := by
  induction n generalizing k with
  | zero => simp [ciglerColumnMoment, show k ≠ 0 by omega]
  | succ n ih =>
    simp [ciglerColumnMoment, show k ≠ 0 by omega, ih (k - 1) (by omega),
      ih k (by omega), ih (k + 1) (by omega)]

/-- The zero-shift determinants repeat after k + 1 up to the sign of (1.26). -/
private theorem column_zero_shift_period (k n : ℕ) :
    columnHankel k 0 (n + (k + 1)) = (-1) ^ (k + 1).choose 2 * columnHankel k 0 n := by
  classical
  obtain ⟨K, field, characteristic, phi, _, zeta, injective, _, _, primitive, _⟩ :=
    CiglerMotzkinColumnSequence.scalar_model k 0
  let := field
  let := characteristic
  let psi : Base →+* K := phi.comp specialize.toRingHom
  let r (j : Fin k) : K := phi X + zeta ^ (j.val + 1) + (zeta ^ (j.val + 1))⁻¹
  let V := (Matrix.vandermonde r).det
  let p (q : ℕ) := Polynomial.map psi (orthogonal q)
  let E (q : ℕ) : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun i j => (p (q + i.val)).eval (r j)
  have roots := CiglerMotzkinColumnDenominator.fixed_roots phi k zeta primitive
  have V_ne : V ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr roots.1
  have eval_period (q : ℕ) (j : Fin k) :
      (p (q + (k + 1))).eval (r j) = (-1 : K) ^ (j.val + 1) * (p q).eval (r j) := by
    let u : K := zeta ^ (j.val + 1)
    have u_ne : u ≠ 0 := pow_ne_zero _ (primitive.ne_zero (by omega))
    have u_sub_inv : u - u⁻¹ ≠ 0 := by
      intro h
      have h_sq : u ^ 2 = 1 := by
        calc
          u ^ 2 = u * u := pow_two u
          _ = u * u⁻¹ := congrArg (u * ·) (sub_eq_zero.mp h)
          _ = 1 := mul_inv_cancel₀ u_ne
      apply primitive.pow_ne_one_of_pos_of_lt
        (by omega : (j.val + 1) * 2 ≠ 0) (by omega)
      simpa only [u, pow_mul] using h_sq
    have power : u ^ (k + 1) = (-1 : K) ^ (j.val + 1) := roots.2.1 j
    have inv_power : u⁻¹ ^ (k + 1) = (-1 : K) ^ (j.val + 1) := by
      rw [inv_pow, power, ← inv_pow, inv_neg, inv_one]
    apply mul_left_cancel₀ u_sub_inv
    rw [mul_left_comm (u - u⁻¹)]
    simp only [show ∀ s : ℕ, (u - u⁻¹) * (p s).eval (r j) =
      u ^ (s + 1) - u⁻¹ ^ (s + 1) from roots.2.2.1 j]
    rw [show q + (k + 1) + 1 = q + 1 + (k + 1) by omega,
      pow_add u (q + 1) (k + 1), pow_add u⁻¹ (q + 1) (k + 1), power, inv_power]
    ring
  have det_period : (E (n + (k + 1))).det = (-1 : K) ^ (k + 1).choose 2 * (E n).det := by
    have matrix : E (n + (k + 1)) =
        Matrix.of fun i j => (-1 : K) ^ (j.val + 1) * E n i j := by
      ext i j
      exact (congrArg (fun q : ℕ => (p q).eval (r j))
        (by omega : n + (k + 1) + i.val = n + i.val + (k + 1))).trans
          (eval_period (n + i.val) j)
    have sum_indices (l : ℕ) : (∑ j : Fin l, (j.val + 1)) = (l + 1).choose 2 := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Fin.sum_univ_castSucc, Nat.choose_succ_succ, Nat.choose_one_right]
        simp only [Fin.val_castSucc, Fin.val_last, ih]
        exact Nat.add_comm _ _
    rw [matrix, Matrix.det_mul_row, prod_pow_eq_pow_sum, sum_indices]
  have evaluation_det (q : ℕ) :
      (E q).det = V *
        (Matrix.of fun i j : Fin k => ((p (q + i.val)) %ₘ p k).coeff j.val).det := by
    have mixed := roots.2.2.2.2 0 (fun i => p (q + i.val)) (Fin.elim0 : Fin 0 → K)
    simp only [Nat.choose_zero_succ, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero,
      pow_zero, Matrix.det_isEmpty, one_mul, mul_one, prod_const_one,
      PowerSeries.coeff_zero_eq_constantCoeff,
      RingHom.map_det, RingHom.mapMatrix_apply] at mixed
    let index : Fin k ≃ Fin (0 + k) := finCongr (Nat.zero_add k).symm
    let values : Matrix (Fin (0 + k)) (Fin (0 + k)) (PowerSeries K) :=
      Matrix.of fun i j =>
        PowerSeries.C ((p (q + i.val)).eval (r (index.symm j)))
    let remainders : Matrix (Fin (0 + k)) (Fin (0 + k)) K :=
      Matrix.of fun i j => ((p (q + i.val)) %ₘ p k).coeff j.val
    change (values.map PowerSeries.constantCoeff).det = V * remainders.det at mixed
    have evaluated :
        (values.map PowerSeries.constantCoeff).submatrix index index = E q := by
      ext i j
      change PowerSeries.constantCoeff
        (PowerSeries.C ((p (q + (index i).val)).eval (r (index.symm (index j))))) =
        (p (q + i.val)).eval (r j)
      rw [PowerSeries.constantCoeff_C, index.symm_apply_apply]
      rfl
    have remainder_entries : remainders.submatrix index index =
        Matrix.of (fun i j : Fin k => ((p (q + i.val)) %ₘ p k).coeff j.val) := by
      ext i j
      rfl
    rw [← Matrix.det_submatrix_equiv_self index (values.map PowerSeries.constantCoeff), evaluated,
      ← Matrix.det_submatrix_equiv_self index remainders, remainder_entries] at mixed
    exact mixed
  obtain ⟨ell, moments, ortho⟩ := CiglerMotzkinColumnTransfer.column_moments
  have transfer (q : ℕ) : V * phi (columnHankel k 0 q) =
      (-1 : K) ^ (q * k) * (E q).det := by
    have integral := CiglerMotzkinColumnDeterminant.multiplier_remainders
      orthogonal (fun t => (orthogonal_basis t).1) ell ortho (orthogonal k) k q
      (orthogonal_basis k).1
    have entries (i j : Fin q) : ell (orthogonal k * X ^ (i.val + j.val)) =
        motzkin (i.val + j.val) k := by rw [mul_comm, moments]
    simp only [entries] at integral
    have mapped := congrArg psi integral
    rw [map_mul, map_pow, map_neg, map_one, psi.map_det, psi.map_det] at mapped
    have remainder (i j : Fin k) :
        psi ((orthogonal (q + i.val) %ₘ orthogonal k).coeff j.val) =
          ((p (q + i.val)) %ₘ p k).coeff j.val := by
      rw [← coeff_map, map_modByMonic psi (orthogonal_basis k).1.monic]
    change (Matrix.of fun i j : Fin q => psi (motzkin (i.val + j.val) k)).det =
      (-1 : K) ^ (q * k) *
        (Matrix.of fun i j : Fin k =>
          psi ((orthogonal (q + i.val) %ₘ orthogonal k).coeff j.val)).det at mapped
    simp only [remainder] at mapped
    have hankel : phi (columnHankel k 0 q) =
        (Matrix.of fun i j : Fin q => psi (motzkin (i.val + j.val) k)).det := by
      simp only [columnHankel, phi.map_det, RingHom.mapMatrix_apply, Nat.zero_add]
      rfl
    rw [hankel, mapped, evaluation_det]
    ring
  have sign_period : (-1 : K) ^ ((n + (k + 1)) * k) = (-1 : K) ^ (n * k) := by
    have even : Even ((k + 1) * k) := by
      simpa only [Nat.mul_comm] using Nat.even_mul_succ_self k
    rw [add_mul, pow_add, even.neg_one_pow, mul_one]
  apply injective
  rw [map_mul, map_pow, map_neg, map_one]
  apply mul_left_cancel₀ V_ne
  rw [transfer, det_period, sign_period, mul_left_comm V, transfer]
  ring

private theorem column_zero_shift (k : ℕ) :
    (1 : PowerSeries ℤ[X]) =
      (columnDenominator k 0 : PowerSeries ℤ[X]) * PowerSeries.mk (columnHankel k 0) := by
  have first_zero (n : ℕ) (hn : 0 < n) (hk : n < k + 1) : columnHankel k 0 n = 0 := by
    rw [← column_hankel_eq]
    apply Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩
    intro j
    apply column_moment_of_lt
    simp only [Nat.add_zero, Nat.zero_add]
    omega
  have denominator : columnDenominator k 0 =
      1 - C ((-1 : ℤ[X]) ^ (k + 1).choose 2) * X ^ (k + 1) := by
    simp [columnDenominator, columnFactor]
  apply PowerSeries.ext
  intro n
  rw [denominator]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, sub_mul, one_mul,
    map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : k + 1 ≤ n
  · simp only [ite_eq_left hn, ite_eq_right (show n ≠ 0 by omega)]
    nth_rewrite 1 [← Nat.sub_add_cancel hn]
    rw [column_zero_shift_period, sub_self]
  · simp only [ite_eq_right hn, mul_zero, sub_zero]
    by_cases h : n = 0
    · subst n
      simp [columnHankel]
    · rw [ite_eq_right h, first_zero n (by omega) (by omega)]

/-- Pascal's identity bounds each denominator multiplicity of (1.30) by that of (1.29). -/
private theorem one_add_mul_le_choose (r s : ℕ) : 1 + r * s ≤ (r + s).choose r := by
  induction r generalizing s with
  | zero => simp
  | succ r ihr =>
    induction s with
    | zero => simp
    | succ s ihs =>
      have left_bound : 1 + r * (s + 1) ≤ (r + s + 1).choose r := ihr (s + 1)
      have right_bound : 1 + (r + 1) * s ≤ (r + s + 1).choose (r + 1) := by
        simpa only [show r + 1 + s = r + s + 1 by omega] using ihs
      rw [show r + 1 + (s + 1) = r + s + 1 + 1 by omega, Nat.choose_succ_succ]
      calc
        1 + (r + 1) * (s + 1) ≤ (1 + r * (s + 1)) + (1 + (r + 1) * s) := by
          nlinarith
        _ ≤ _ := Nat.add_le_add left_bound right_bound

private theorem column_denominator_dvd (k m : ℕ) :
    columnDenominator k m ∣ ciglerBinomialDenominator k m := by
  let factor (j : ℕ) := columnFactor k ((k + 1) * (m - 2 * j))
  let exponent (j : ℕ) := 1 + j * (m - j)
  refine ⟨∏ j ∈ range (m / 2 + 1), factor j ^ (m.choose j - exponent j), ?_⟩
  have factor_eq (r : ℕ) : ciglerColumnFactor k r = columnFactor k r := by
    simp only [ciglerColumnFactor, columnFactor, column_lucas_eq]
  simp only [columnDenominator, ciglerBinomialDenominator, factor_eq]
  change (∏ j ∈ range (m / 2 + 1), factor j ^ m.choose j) =
    (∏ j ∈ range (m / 2 + 1), factor j ^ exponent j) *
      ∏ j ∈ range (m / 2 + 1), factor j ^ (m.choose j - exponent j)
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have hjm : j ≤ m := by
    have := mem_range.mp hj
    omega
  have bound : exponent j ≤ m.choose j := by
    simpa only [exponent, Nat.add_sub_of_le hjm] using one_add_mul_le_choose j (m - j)
  rw [← pow_add, Nat.add_sub_of_le bound]

/-- Use (1.26) at shift zero and the stronger denominator formula (1.30) at positive shifts. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro k m _
  have reduced : ∃ R : (ℤ[X])[X], (R : PowerSeries ℤ[X]) =
      (columnDenominator k m : PowerSeries ℤ[X]) *
        PowerSeries.mk (columnHankel k m) := by
    cases m with
    | zero => exact ⟨1, by simpa only [Polynomial.coe_one] using column_zero_shift k⟩
    | succ m =>
      obtain ⟨R, hR, _⟩ := CiglerMotzkinColumn.result k (m + 1) (by omega)
      exact ⟨R, hR⟩
  obtain ⟨R, hR⟩ := reduced
  obtain ⟨Q, hQ⟩ := column_denominator_dvd k m
  refine ⟨Q * R, ?_⟩
  have hankel_series : PowerSeries.mk (ciglerColumnHankel k m) =
      PowerSeries.mk (columnHankel k m) :=
    congrArg PowerSeries.mk (funext (column_hankel_eq k m))
  rw [hankel_series, hQ, Polynomial.coe_mul, Polynomial.coe_mul, hR]
  ac_rfl

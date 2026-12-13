module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import OQP40Lower.Majorization

@[expose] public section

/-!
# Power Golden–Thompson / Araki–Lieb–Thirring Inequality via Dyadic Iteration & Lie–Trotter

Proves:
- `trace_mul_dyadic_le`: `((P * Q) ^ (k * 2 ^ r)).trace.re ≤ ((P ^ (2 ^ r) * Q ^ (2 ^ r)) ^ k).trace.re`
- `lie_trotter_tendsto`: `(exp(X / m) * exp(Y / m)) ^ m → exp(X + Y)` as `m → ∞`
- `golden_thompson_pow`: `(cfc Real.exp ((k : ℝ) • (X + Y))).trace.re ≤ ((cfc Real.exp X * cfc Real.exp Y) ^ k).trace.re`
- `alt_golden_thompson`: `(cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤ ((cfc Real.exp ((n / m : ℝ) • cfc Real.log A) * B) ^ m).trace.re`
-/

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace OpenQuantumProblem40

section GoldenThompsonPow

variable {d : ℕ}

/-- Dyadic Araki–Lieb–Thirring trace inequality: for positive definite `P, Q` and `k ≥ 1`, `r ∈ ℕ`,
`tr((P * Q) ^ (k * 2 ^ r)) ≤ tr((P ^ (2 ^ r) * Q ^ (2 ^ r)) ^ k)`. -/
lemma trace_mul_dyadic_le {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (k : ℕ) (hk : 0 < k) :
    ∀ r : ℕ, (((P * Q) ^ (k * 2 ^ r)).trace).re ≤ (((P ^ (2 ^ r) * Q ^ (2 ^ r)) ^ k).trace).re := by
  intro r
  induction r generalizing P Q with
  | zero => simp
  | succ r ih =>
    have hP2 : (P ^ 2).PosDef := by
      rw [← cfc_exp_nat_smul_log hP]
      exact cfc_exp_isPosDef (herm_smul (cfc_log_isHermitian hP) _)
    have hQ2 : (Q ^ 2).PosDef := by
      rw [← cfc_exp_nat_smul_log hQ]
      exact cfc_exp_isPosDef (herm_smul (cfc_log_isHermitian hQ) _)
    have hstep := trace_mul_two_pow_le hP hQ (k * 2 ^ r) (Nat.mul_pos hk (pow_pos (by norm_num) r))
    have hrec := ih hP2 hQ2
    have hexp1 : 2 * (k * 2 ^ r) = k * 2 ^ (r + 1) := by ring
    have hexp2 : (P ^ 2) ^ (2 ^ r) = P ^ (2 ^ (r + 1)) := by rw [← pow_mul]; congr 1; ring
    have hexp3 : (Q ^ 2) ^ (2 ^ r) = Q ^ (2 ^ (r + 1)) := by rw [← pow_mul]; congr 1; ring
    rw [hexp1] at hstep
    rw [hexp2, hexp3] at hrec
    exact hstep.trans hrec

/-- Telescoping bound in a normed ring: `‖U ^ m - V ^ m‖ ≤ m * M ^ m * ‖U - V‖`
whenever `‖U‖ ≤ M` and `‖V‖ ≤ M` (`M ≥ 1`). -/
lemma norm_pow_sub_pow_le {R : Type*} [NormedRing R] [NormOneClass R]
    (U V : R) (M : ℝ) (hM : 1 ≤ M) (hU : ‖U‖ ≤ M) (hV : ‖V‖ ≤ M) :
    ∀ m : ℕ, ‖U ^ m - V ^ m‖ ≤ (m : ℝ) * M ^ m * ‖U - V‖ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hdecomp : U ^ (m + 1) - V ^ (m + 1) =
        U * (U ^ m - V ^ m) + (U - V) * V ^ m := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hdecomp]
    have hM_nonneg : 0 ≤ M := by linarith
    have hVpow : ‖V ^ m‖ ≤ M ^ m := (norm_pow_le V m).trans (pow_le_pow_left₀ (norm_nonneg V) hV m)
    have h1 : ‖U * (U ^ m - V ^ m)‖ ≤ M * ((m : ℝ) * M ^ m * ‖U - V‖) := by
      calc ‖U * (U ^ m - V ^ m)‖ ≤ ‖U‖ * ‖U ^ m - V ^ m‖ := norm_mul_le _ _
        _ ≤ M * ((m : ℝ) * M ^ m * ‖U - V‖) :=
            mul_le_mul hU ih (norm_nonneg _) hM_nonneg
    have h2 : ‖(U - V) * V ^ m‖ ≤ ‖U - V‖ * M ^ m := by
      calc ‖(U - V) * V ^ m‖ ≤ ‖U - V‖ * ‖V ^ m‖ := norm_mul_le _ _
        _ ≤ ‖U - V‖ * M ^ m := mul_le_mul_of_nonneg_left hVpow (norm_nonneg _)
    have hMpow_le : M ^ m ≤ M ^ (m + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hM_nonneg m) hM
    calc ‖U * (U ^ m - V ^ m) + (U - V) * V ^ m‖
        ≤ ‖U * (U ^ m - V ^ m)‖ + ‖(U - V) * V ^ m‖ := norm_add_le _ _
      _ ≤ M * ((m : ℝ) * M ^ m * ‖U - V‖) + ‖U - V‖ * M ^ m := add_le_add h1 h2
      _ ≤ (m : ℝ) * M ^ (m + 1) * ‖U - V‖ + M ^ (m + 1) * ‖U - V‖ := by
          have hterm1 : M * ((m : ℝ) * M ^ m * ‖U - V‖) = (m : ℝ) * M ^ (m + 1) * ‖U - V‖ := by
            rw [pow_succ]; ring
          have hterm2 : ‖U - V‖ * M ^ m ≤ M ^ (m + 1) * ‖U - V‖ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hMpow_le (norm_nonneg _)
          linarith
      _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖U - V‖ := by push_cast; ring

open Filter Topology NormedSpace

/-- Rescaled increments at the origin along the reciprocal integers. -/
lemma slope_seq {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (F : ℝ → R) (Z : R) (h0 : F 0 = 1) (h : HasDerivAt F Z 0) :
    Tendsto (fun n : ℕ => (n : ℝ) • (F (n : ℝ)⁻¹ - 1)) atTop (𝓝 Z) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne']
  simpa only [Function.comp_def, zero_add, h0, inv_inv] using
    (hasDerivAt_iff_tendsto_slope_zero.mp h).comp ht

lemma step_bound {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R]
    (n : ℕ) (hn : 0 < (n : ℝ)) (U : R) (C : ℝ)
    (hu : ‖(n : ℝ) • (U - 1)‖ < C) :
    ‖U‖ ≤ Real.exp (C / n) := by
  rw [norm_smul,Real.norm_of_nonneg hn.le] at hu
  have h : ‖U - 1‖ ≤ C / n := (le_div_iff₀ hn).mpr (by rw [mul_comm]; exact hu.le)
  calc
    ‖U‖ ≤ ‖U - 1‖ + ‖(1:R)‖ := by simpa using norm_add_le (U-1) (1:R)
    _ ≤ C / n + 1 := by rw [norm_one]; gcongr
    _ ≤ _ := Real.add_one_le_exp _

lemma first_order_limit {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R]
    (F G : ℝ → R) (Z : R) (hF : F 0 = 1) (hG : G 0 = 1)
    (dF : HasDerivAt F Z 0) (dG : HasDerivAt G Z 0) :
    Tendsto (fun n : ℕ => F (n : ℝ)⁻¹ ^ n - G (n : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
  have hf := slope_seq F Z hF dF
  have hg := slope_seq G Z hG dG
  let C := ‖Z‖ + 1
  have hc : ‖Z‖ < C := by dsimp [C]; linarith
  have hd := (hf.sub hg).norm.const_mul (Real.exp C)
  rw [sub_self, norm_zero, mul_zero] at hd
  refine squeeze_zero_norm' ?_ hd
  filter_upwards [eventually_gt_atTop 0, hf.norm.eventually (gt_mem_nhds hc),
    hg.norm.eventually (gt_mem_nhds hc)] with n hn h₁ h₂
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : 1 ≤ Real.exp (C / n) := Real.one_le_exp_iff.mpr (by unfold C; positivity)
  have hpow : Real.exp (C / n) ^ n = Real.exp C := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn'.ne']
  have hb := norm_pow_sub_pow_le _ _ _ he (step_bound n hn' (F (n : ℝ)⁻¹) C h₁)
    (step_bound n hn' (G (n : ℝ)⁻¹) C h₂) n
  rw [hpow] at hb
  simp only [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hn'.le]
  exact hb.trans_eq (by ring)

lemma lie_trotter_tendsto (X Y : Matrix (Fin d) (Fin d) ℂ) :
    Tendsto (fun m : ℕ =>
        (exp ((m : ℝ)⁻¹ • X) * exp ((m : ℝ)⁻¹ • Y)) ^ m)
      atTop (𝓝 (exp (X + Y))) := by
  by_cases hd : d = 0
  · subst d
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => Subsingleton.elim _ _)
  let : Nonempty (Fin d) := ⟨⟨0,Nat.pos_of_ne_zero hd⟩⟩
  have dif (A : Matrix (Fin d) (Fin d) ℂ) :
      HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const A (0 : ℝ)
  let F : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => exp (t • X) * exp (t • Y)
  let G : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => exp (t • (X + Y))
  have df : HasDerivAt F (X+Y) 0 := by simpa [F,Pi.mul_def] using (dif X).mul (dif Y)
  have h := first_order_limit F G (X+Y) (by simp [F]) (by simp [G]) df (dif _)
  have hg : Tendsto (fun n : ℕ => G (n : ℝ)⁻¹ ^ n) atTop (𝓝 (exp (X+Y))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [G]
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
  simpa only [sub_add_cancel,zero_add] using h.add hg

theorem golden_thompson_pow (d k : ℕ) (hk : 0 < k)
    (X Y : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (cfc Real.exp ((k : ℝ) • (X + Y))).trace.re ≤
      ((cfc Real.exp X * cfc Real.exp Y) ^ k).trace.re := by
  -- Define dyadic sequence `f r = ((exp(X/2^r) * exp(Y/2^r)) ^ (2^r)) ^ k`
  let seq : ℕ → Matrix (Fin d) (Fin d) ℂ := fun r =>
    ((NormedSpace.exp (((2 ^ r : ℕ) : ℝ)⁻¹ • X) *
      NormedSpace.exp (((2 ^ r : ℕ) : ℝ)⁻¹ • Y)) ^ (2 ^ r)) ^ k
  -- For every r, `(seq r).trace.re ≤ ((cfc Real.exp X * cfc Real.exp Y) ^ k).trace.re`
  have hle : ∀ r : ℕ, (seq r).trace.re ≤ ((cfc Real.exp X * cfc Real.exp Y) ^ k).trace.re := by
    intro r
    let t : ℝ := ((2 ^ r : ℕ) : ℝ)⁻¹
    let Pr := cfc Real.exp (t • X)
    let Qr := cfc Real.exp (t • Y)
    have hPr : Pr.PosDef := cfc_exp_isPosDef (herm_smul hX t)
    have hQr : Qr.PosDef := cfc_exp_isPosDef (herm_smul hY t)
    have hPr_eq : Pr = NormedSpace.exp (t • X) := by
      exact cfc_exp_eq_normedExp (herm_smul hX t)
    have hQr_eq : Qr = NormedSpace.exp (t • Y) := by
      exact cfc_exp_eq_normedExp (herm_smul hY t)
    have hPr_pow : Pr ^ (2 ^ r) = cfc Real.exp X := by
      rw [cfc_exp_pow (herm_smul hX t) (2 ^ r), smul_smul]
      have h1 : ((2 ^ r : ℕ) : ℝ) * t = 1 := mul_inv_cancel₀ (by positivity)
      rw [h1, one_smul]
    have hQr_pow : Qr ^ (2 ^ r) = cfc Real.exp Y := by
      rw [cfc_exp_pow (herm_smul hY t) (2 ^ r), smul_smul]
      have h1 : ((2 ^ r : ℕ) : ℝ) * t = 1 := mul_inv_cancel₀ (by positivity)
      rw [h1, one_smul]
    have hdy := trace_mul_dyadic_le hPr hQr k hk r
    rw [hPr_pow, hQr_pow] at hdy
    have hseq_eq : seq r = (Pr * Qr) ^ (k * 2 ^ r) := by
      dsimp [seq]
      rw [← hPr_eq, ← hQr_eq, ← pow_mul, mul_comm (2 ^ r) k]
    rw [hseq_eq]
    exact hdy
  -- Limit of `seq r` as `r → ∞` is `(NormedSpace.exp (X + Y)) ^ k = cfc Real.exp ((k : ℝ) • (X + Y))`
  have htend_sub : Filter.Tendsto (fun r : ℕ => (2 : ℕ) ^ r) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun r => Nat.le_of_lt (Nat.lt_two_pow_self (n := r))) Filter.tendsto_id
  have htend_mat : Filter.Tendsto seq Filter.atTop (nhds ((NormedSpace.exp (X + Y)) ^ k)) := by
    have hbase := (lie_trotter_tendsto X Y).comp htend_sub
    exact hbase.pow k
  have hcont_tr : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace.re) :=
    by simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
  have htend_re : Filter.Tendsto (fun r => (seq r).trace.re) Filter.atTop
      (nhds (((NormedSpace.exp (X + Y)) ^ k).trace.re)) :=
    hcont_tr.continuousAt.tendsto.comp htend_mat
  have hlim_le : (((NormedSpace.exp (X + Y)) ^ k).trace).re ≤
      ((cfc Real.exp X * cfc Real.exp Y) ^ k).trace.re :=
    le_of_tendsto htend_re (Filter.Eventually.of_forall hle)
  have hlhs_eq : cfc Real.exp ((k : ℝ) • (X + Y)) = (NormedSpace.exp (X + Y)) ^ k := by
    rw [← cfc_exp_pow (hX.add hY) k, cfc_exp_eq_normedExp (hX.add hY)]
  rw [hlhs_eq]
  exact hlim_le

/-- Positive-definite fractional power form:
`tr exp(n log A + m log B) ≤ tr((A^{n/m} B)^m)` for `A, B ≻ 0` and `m ≥ 1`. -/
theorem alt_golden_thompson (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (n m : ℕ) (hm : 0 < m) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      ((cfc Real.exp (((n : ℝ) / m) • cfc Real.log A) * B) ^ m).trace.re := by
  let X := ((n : ℝ) / m) • cfc Real.log A
  let Y := cfc Real.log B
  have hX : X.IsHermitian := herm_smul (cfc_log_isHermitian hA) _
  have hY : Y.IsHermitian := cfc_log_isHermitian hB
  have hgt := golden_thompson_pow d m hm X Y hX hY
  have hsmul : (m : ℝ) • (X + Y) = (n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B := by
    dsimp [X, Y]
    rw [smul_add, smul_smul, mul_div_cancel₀ (n : ℝ) (Nat.cast_ne_zero.mpr hm.ne')]
  unfold Y at hgt hsmul
  rw [hsmul, cfc_exp_log hB] at hgt
  exact hgt

end GoldenThompsonPow

end OpenQuantumProblem40

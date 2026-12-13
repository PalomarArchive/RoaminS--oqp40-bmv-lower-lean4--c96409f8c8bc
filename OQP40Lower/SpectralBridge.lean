module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import OQP40Lower.Model

@[expose] public section

/-!
# Spectral Bridge (`cfc Real.exp`, `cfc Real.log`, `NormedSpace.exp`, and `PosDef`)

Provides the clean bridge between Mathlib's continuous functional calculus (`cfc Real.exp`,
`cfc Real.log`), spectral diagonalization (`Matrix.IsHermitian.spectral_theorem`), and
`NormedSpace.exp` on `Matrix (Fin d) (Fin d) ℂ`.
-/

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace OpenQuantumProblem40

section Spectral

variable {d : ℕ}

/-- Unitary conjugation preserves `Matrix.trace`. -/
lemma trace_conj_unitary (U : Matrix.unitaryGroup (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    ((U : Matrix (Fin d) (Fin d) ℂ) * M * star (U : Matrix (Fin d) (Fin d) ℂ)).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem U.property, one_mul]

/-- Unitary conjugation (left-star form) preserves `Matrix.trace`. -/
lemma trace_star_conj_unitary (U : Matrix.unitaryGroup (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    (star (U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, Unitary.mul_star_self_of_mem U.property, one_mul]

/-- The trace of a diagonal matrix of real numbers cast to `ℂ` has real part equal to the real sum. -/
lemma trace_re_diagonal_ofReal (f : Fin d → ℝ) :
    (Matrix.diagonal (fun i => (f i : ℂ))).trace.re = ∑ i : Fin d, f i := by
  simp [Matrix.trace, Matrix.diag]

/-- For a Hermitian matrix `H`, `cfc Real.exp H` equals `U * diag (exp ∘ λ) * U*` in its
eigenbasis `U = hH.eigenvectorUnitary`, and therefore coincides with `NormedSpace.exp H`. -/
lemma cfc_exp_eq_spectral (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) :
    cfc Real.exp H =
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
  simpa [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def] using
    (hH.cfc_eq Real.exp)

/-- For a positive definite matrix `A`, `cfc Real.log A` is Hermitian and equals
`U * diag (log ∘ λ) * U*`. -/
lemma cfc_log_isHermitian {A : Matrix (Fin d) (Fin d) ℂ} (_hA : A.PosDef) :
    (cfc Real.log A).IsHermitian := by
  have hsa : IsSelfAdjoint (cfc Real.log A) := cfc_predicate (p := IsSelfAdjoint) Real.log A
  exact hsa

lemma cfc_log_eq_spectral {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    cfc Real.log A =
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)) *
        star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
  simpa [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def] using
    (hA.isHermitian.cfc_eq Real.log)

lemma herm_smul {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (r : ℝ) :
    (r • H).IsHermitian := hH.smul (show IsSelfAdjoint r from star_trivial r)

lemma cfc_exp_eq_normedExp {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    cfc Real.exp H = NormedSpace.exp H :=
  CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint

lemma cfc_exp_pow {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (k : ℕ) :
    (cfc Real.exp H) ^ k = cfc Real.exp ((k : ℝ) • H) := by
  rw [cfc_exp_eq_normedExp hH, cfc_exp_eq_normedExp (herm_smul hH _),
    Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul]

lemma cfc_exp_isPosDef {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    (cfc Real.exp H).PosDef := by
  rw [cfc_exp_eq_spectral H hH]
  let U := hH.eigenvectorUnitary
  have hd : (Matrix.diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact_mod_cast Real.exp_pos (hH.eigenvalues i)
  have hu : IsUnit (star (U : Matrix (Fin d) (Fin d) ℂ)) :=
    IsUnit.of_mul_eq_one _ (Unitary.star_mul_self_of_mem U.property)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
    hd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hu)

lemma cfc_exp_trace_re_pos [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    0 < (cfc Real.exp H).trace.re := by
  rw [cfc_exp_eq_spectral H hH, trace_conj_unitary, trace_re_diagonal_ofReal]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma exp_real_diagonal_conj (U : Matrix.unitaryGroup (Fin d) ℂ) (v : Fin d → ℝ) :
    NormedSpace.exp ((U : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (v i : ℂ)) * star (U : Matrix (Fin d) (Fin d) ℂ)) =
    (U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun i => (Real.exp (v i) : ℂ)) *
      star (U : Matrix (Fin d) (Fin d) ℂ) := by
  let W : (Matrix (Fin d) (Fin d) ℂ)ˣ := ⟨U, star (U : Matrix (Fin d) (Fin d) ℂ),
    Unitary.mul_star_self_of_mem U.property, Unitary.star_mul_self_of_mem U.property⟩
  have e : NormedSpace.exp (fun i => (v i : ℂ)) = fun i => (Real.exp (v i) : ℂ) := by
    funext i
    rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin d => ℂ) i)
      (continuous_apply i) (fun i => (v i : ℂ))
  have h := Matrix.exp_units_conj W (Matrix.diagonal (fun i => (v i : ℂ)))
  rw [Matrix.exp_diagonal, e] at h
  exact h

lemma cfc_exp_smul_log_of_diag {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    (hAdiag : A = (U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) *
      star (U : Matrix (Fin d) (Fin d) ℂ)) (r : ℝ) :
    cfc Real.exp (r • cfc Real.log A) =
      (U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun i => ((lam i ^ r : ℝ) : ℂ)) *
      star (U : Matrix (Fin d) (Fin d) ℂ) := by
  let D := Matrix.diagonal (fun i => (Real.log (lam i) : ℂ))
  let M := (U : Matrix (Fin d) (Fin d) ℂ)
  have he : NormedSpace.exp (M * D * star M) = A := by
    rw [exp_real_diagonal_conj U (fun i => Real.log (lam i))]
    simp only [Real.exp_log (hlam _)]
    exact hAdiag.symm
  have hs : IsSelfAdjoint (M * D * star M) := by
    have hd : star D = D := by
      simp [D, Matrix.star_eq_conjTranspose]
    unfold IsSelfAdjoint
    rw [star_mul, star_mul, star_star, hd, mul_assoc]
  have hl : cfc Real.log A = M * D * star M := by
    change CFC.log A = _
    rw [← he, CFC.log_exp _ hs]
  rw [cfc_exp_eq_normedExp (herm_smul (cfc_log_isHermitian hA) r), hl,
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  have hd : r • D = Matrix.diagonal (fun i => ((Real.log (lam i) * r : ℝ) : ℂ)) := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    simp [Complex.real_smul, mul_comm]
  rw [hd, exp_real_diagonal_conj U (fun i => Real.log (lam i) * r)]
  simp only [Real.rpow_def_of_pos (hlam _)]

lemma cfc_exp_smul_log_eq_spectral {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (r : ℝ) :
    cfc Real.exp (r • cfc Real.log A) =
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ r : ℝ) : ℂ)) *
        star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) :=
  cfc_exp_smul_log_of_diag hA _ _ hA.eigenvalues_pos hA.isHermitian.spectral_theorem r

lemma cfc_exp_log {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    cfc Real.exp (cfc Real.log A) = A := by
  have h := cfc_exp_smul_log_eq_spectral hA 1
  simp only [one_smul, Real.rpow_one] at h
  exact h.trans hA.isHermitian.spectral_theorem.symm

lemma cfc_exp_nat_smul_log {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (n : ℕ) :
    cfc Real.exp ((n : ℝ) • cfc Real.log A) = A ^ n := by
  rw [← cfc_exp_pow (cfc_log_isHermitian hA), cfc_exp_log hA]

end Spectral

end OpenQuantumProblem40

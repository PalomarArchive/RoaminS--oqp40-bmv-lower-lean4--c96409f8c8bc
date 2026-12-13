module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import OQP40Lower.SpectralBridge

@[expose] public section

/-!
# Sharp Boundary Obstruction at `(d = 3, n = 3, m = 3)`

Constructs the explicit exact integer positive definite `3 × 3` matrices `A_wit` and `B_wit`
from the unit upper-triangular eigenvector matrix `V` at `t = 13`:
- `A_wit = Vinvᴴ * diag(1, 2, 3) * Vinv`
- `B_wit = V * Vᴴ`
and certifies:
- `A_wit.PosDef`, `B_wit.PosDef`
- `((A_wit * B_wit) ^ 3).trace.re = 36 > 0`
- `(A_wit ^ 2 * B_wit ^ 2 * A_wit * B_wit).trace.re = -133 < 0 < (cfc Real.exp (3 log A + 3 log B)).trace.re`.
-/

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem40

set_option maxHeartbeats 800000
namespace Obstruction

/-- Unit upper-triangular eigenvector matrix at `t = 13`. -/
noncomputable def Vmat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 13, 78; 0, 1, 13; 0, 0, 1]

/-- Exact integer inverse of `Vmat`. -/
noncomputable def Vinv : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, -13, 91; 0, 1, -13; 0, 0, 1]

/-- Diagonal positive matrix `diag(1, 2, 3)`. -/
noncomputable def Dmat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(1 : ℂ), 2, 3]

/-- Explicit integer SPD witness `A = Vinvᴴ * diag(1, 2, 3) * Vinv`. -/
noncomputable def Awit : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, -13, 91; -13, 171, -1209; 91, -1209, 8622]

/-- Explicit integer SPD witness `B = V * Vᴴ`. -/
noncomputable def Bwit : Matrix (Fin 3) (Fin 3) ℂ :=
  !![6254, 1027, 78; 1027, 170, 13; 78, 13, 1]

lemma Vmat_mul_Vinv : Vmat * Vinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Vmat, Vinv, Matrix.mul_apply, Fin.sum_univ_three]

lemma Vinv_mul_Vmat : Vinv * Vmat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Vmat, Vinv, Matrix.mul_apply, Fin.sum_univ_three]

lemma Awit_eq : Awit = Vinvᴴ * Dmat * Vinv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Awit, Vinv, Dmat, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat] <;> norm_num

lemma Bwit_eq : Bwit = Vmat * Vmatᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bwit, Vmat, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat] <;> norm_num

lemma Awit_posDef : Awit.PosDef := by
  rw [Awit_eq]
  have hD : Dmat.PosDef := by
    rw [Dmat, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hu : IsUnit Vinv := IsUnit.of_mul_eq_one _ Vinv_mul_Vmat
  exact hD.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hu)

lemma Bwit_posDef : Bwit.PosDef := by
  rw [Bwit_eq]
  have hI : (1 : Matrix (Fin 3) (Fin 3) ℂ).PosDef := Matrix.PosDef.one
  have hu : IsUnit Vmatᴴ := IsUnit.of_mul_eq_one Vinvᴴ (by
    rw [← Matrix.conjTranspose_mul, Vinv_mul_Vmat, Matrix.conjTranspose_one])
  simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_one] using
    hI.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hu)

lemma Awit_Bwit_trace_neg : (Awit ^ 2 * Bwit ^ 2 * Awit * Bwit).trace.re = -133 := by
  simp [Awit, Bwit, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

lemma Awit_Bwit_cube_trace : ((Awit * Bwit) ^ 3).trace.re = 36 := by
  simp [Awit, Bwit, pow_succ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

end Obstruction

/-- Sharp boundary obstruction at `(d = 3, n = 3, m = 3)`. -/
theorem word_lower_bound_fails_dim3_three_three :
    ∃ (A B : Matrix (Fin 3) (Fin 3) ℂ), A.PosDef ∧ B.PosDef ∧
      (A ^ 2 * B ^ 2 * A * B).trace.re < 0 ∧
      0 < ((A * B) ^ 3).trace.re ∧
      ∃ w : Fin (3 + 3) → Bool,
        (Finset.univ.filter (w · = true)).card = 3 ∧
        (List.ofFn fun i => if w i then A else B).prod.trace.re <
          (cfc Real.exp ((3 : ℝ) • cfc Real.log A + (3 : ℝ) • cfc Real.log B)).trace.re := by
  refine ⟨Obstruction.Awit, Obstruction.Bwit, Obstruction.Awit_posDef, Obstruction.Bwit_posDef,
    ?_, ?_, ![true, true, false, false, true, false], by decide, ?_⟩
  · rw [Obstruction.Awit_Bwit_trace_neg]; norm_num
  · rw [Obstruction.Awit_Bwit_cube_trace]; norm_num
  · have hprod :
        (List.ofFn fun i : Fin (3 + 3) =>
            if (![true, true, false, false, true, false] : Fin 6 → Bool) i then
              Obstruction.Awit else Obstruction.Bwit).prod =
        Obstruction.Awit ^ 2 * Obstruction.Bwit ^ 2 * Obstruction.Awit * Obstruction.Bwit := by
      simp [List.ofFn_succ, sq, Matrix.mul_assoc]
    rw [hprod, Obstruction.Awit_Bwit_trace_neg]
    have hH : ((3 : ℝ) • cfc Real.log Obstruction.Awit +
        (3 : ℝ) • cfc Real.log Obstruction.Bwit).IsHermitian :=
      (herm_smul (cfc_log_isHermitian Obstruction.Awit_posDef) 3).add
        (herm_smul (cfc_log_isHermitian Obstruction.Bwit_posDef) 3)
    have hpos : 0 < (cfc Real.exp ((3 : ℝ) • cfc Real.log Obstruction.Awit +
        (3 : ℝ) • cfc Real.log Obstruction.Bwit)).trace.re :=
      cfc_exp_trace_re_pos hH
    linarith

end OpenQuantumProblem40

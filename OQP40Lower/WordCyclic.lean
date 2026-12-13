module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import OQP40Lower.Paths

@[expose] public section

/-!
# OQP 40, lower bounds by the tangent inequality on closed paths
-/

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem40

section WordCyclic

variable {d : ℕ}

/-- Averaging a lower bound over all words of type `(n, m)` gives the same lower bound
for `(wordTraceAverage A B n m).re`. -/
lemma wordTraceAverage_re_ge_of_forall {A B : Matrix (Fin d) (Fin d) ℂ} {n m : ℕ} {c : ℝ}
    (hall : ∀ w : Fin (n + m) → Bool,
      (Finset.univ.filter (w · = true)).card = n →
      c ≤ (List.ofFn fun i => if w i then A else B).prod.trace.re) :
    c ≤ (wordTraceAverage A B n m).re := by
  let S := Finset.univ.filter
    (fun w : Fin (n + m) → Bool => (Finset.univ.filter (w · = true)).card = n)
  have hcard : S.card = (n + m).choose n := by
    let e : S ≃ (Finset.univ : Finset (Fin (n + m))).powersetCard n :=
      { toFun := fun ⟨w, hw⟩ =>
          ⟨Finset.univ.filter (w · = true),
           Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩⟩
        invFun := fun ⟨s, hs⟩ =>
          ⟨fun i => decide (i ∈ s),
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
             have : Finset.univ.filter (fun i => decide (i ∈ s) = true) = s := by ext i; simp
             rw [this]; exact (Finset.mem_powersetCard.mp hs).2⟩⟩
        left_inv := fun ⟨w, _⟩ => by ext i; simp
        right_inv := fun ⟨s, _⟩ => by ext i; simp }
    have h1 := Fintype.card_congr e
    simpa [Fintype.card_coe, Finset.card_powersetCard] using h1
  have hpos : (0 : ℝ) < ((n + m).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right n m))
  rw [wordTraceAverage, wordTraceSum]
  change c ≤ ((∑ w ∈ S, (List.ofFn fun i => if w i then A else B).prod.trace) / ((n + m).choose n : ℂ)).re
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum, le_div_iff₀ hpos]
  calc c * ((n + m).choose n : ℝ)
      = ∑ _w ∈ S, c := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
    _ ≤ ∑ w ∈ S, (List.ofFn fun i => if w i then A else B).prod.trace.re :=
        Finset.sum_le_sum (fun w hw => hall w (Finset.mem_filter.mp hw).2)

/-- Symmetry of the word-trace average under swapping `(A, n)` and `(B, m)`. -/
theorem wordTraceAverage_comm (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ) :
    wordTraceAverage A B n m = wordTraceAverage B A m n := by
  rw [wordTraceAverage, wordTraceAverage, wordTraceSum, wordTraceSum]
  have hchoose : (n + m).choose n = (m + n).choose m := by
    rw [Nat.add_comm n m]
    simpa using Nat.choose_symm (Nat.le_add_right m n)
  rw [hchoose]
  congr 1
  let e : Fin (n + m) ≃ Fin (m + n) := finCongr (Nat.add_comm n m)
  refine Finset.sum_nbij (fun w : Fin (n + m) → Bool => fun i : Fin (m + n) => !(w (e.symm i)))
    ?_ ?_ ?_ ?_
  · intro w hw
    have hcard_t : (Finset.univ.filter (w · = true)).card = n := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcompl : (Finset.univ.filter (fun i : Fin (n + m) => !w i = true)).card = m := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + m))))
        (p := fun i => w i = true)
      have heq : Finset.univ.filter (fun i : Fin (n + m) => !w i = true) =
          Finset.univ.filter (fun i : Fin (n + m) => ¬ w i = true) := by
        ext i; cases w i <;> simp
      rw [heq]; simp only [Finset.card_fin] at htot; omega
    have hbij_idx : (Finset.univ.filter (fun i : Fin (m + n) => !(w (e.symm i)) = true)).card =
        (Finset.univ.filter (fun i : Fin (n + m) => !w i = true)).card := by
      refine Finset.card_nbij (fun i => e.symm i) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro a _ b _ h; exact e.symm.injective h
      · intro j hj
        exact ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩
    simpa using hbij_idx.trans hcompl
  · intro w₁ _ w₂ _ hEq
    funext i
    have := congrFun hEq (e i)
    simp only [Equiv.symm_apply_apply] at this
    exact Bool.not_inj this
  · intro u hu
    let w : Fin (n + m) → Bool := fun i => !(u (e i))
    have hcard_u : (Finset.univ.filter (u · = true)).card = m := (Finset.mem_filter.mp hu).2
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hcompl : (Finset.univ.filter (fun j : Fin (m + n) => !u j = true)).card = n := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + n))))
          (p := fun j => u j = true)
        have heq : Finset.univ.filter (fun j : Fin (m + n) => !u j = true) =
            Finset.univ.filter (fun j : Fin (m + n) => ¬ u j = true) := by
          ext j; cases u j <;> simp
        rw [heq]; simp only [Finset.card_fin] at htot; omega
      have hbij_idx : (Finset.univ.filter (fun i : Fin (n + m) => !(u (e i)) = true)).card =
          (Finset.univ.filter (fun j : Fin (m + n) => !u j = true)).card := by
        refine Finset.card_nbij (fun i => e i) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro a _ b _ h; exact e.injective h
        · intro j hj
          exact ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩
      simpa [w] using hbij_idx.trans hcompl
    · funext j; simp [w]
  · intro w _
    congr 2
    apply List.ext_getElem
    · simp [Nat.add_comm]
    · intro k hk1 hk2
      simp only [List.getElem_ofFn]
      have he : e.symm ⟨k, by simpa using hk2⟩ = ⟨k, by simpa using hk1⟩ := by ext; rfl
      simp [he]
      cases w ⟨k, by simpa using hk1⟩ <;> simp

/-- Lower bound of Open Quantum Problem 40 for `m = 0` (exact equality). -/
theorem refined_bmv_lower_zero_right (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (n : ℕ) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (0 : ℝ) • cfc Real.log B)).trace.re ≤
      (wordTraceAverage A B n 0).re := by
  -- The challenge assumes positivity of both matrices even when B is absent.
  have _hB := hB.isHermitian
  simp only [zero_smul, add_zero, cfc_exp_nat_smul_log hA n]
  apply wordTraceAverage_re_ge_of_forall
  intro w hw
  have hall_true : ∀ i : Fin (n + 0), w i = true := by
    intro i
    have hcard_univ : (Finset.univ : Finset (Fin (n + 0))).card = n := by simp
    have hsub : Finset.univ.filter (w · = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hw, hcard_univ])
    have hi : i ∈ Finset.univ.filter (w · = true) := by rw [hsub]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  have hprod : (List.ofFn fun i : Fin (n + 0) => if w i then A else B).prod = A ^ n := by
    have hlist : (List.ofFn fun i : Fin (n + 0) => if w i then A else B) = List.replicate n A := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp [hall_true ⟨k, by simpa using hk1⟩]
    rw [hlist, List.prod_replicate]
  rw [hprod]

open Paths
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

lemma word_comparison (A B : Mat) (hA : A.PosDef) (hB : B.PosDef)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    (hAdiag : A = (U : Mat) * Matrix.diagonal (fun i => (lam i : ℂ)) * star (U : Mat))
    (n m : ℕ) (hm : 0 < m)
    (hc : ∀ i, good (star (U : Mat) * B * (U : Mat)) m i i 1)
    (w : Fin (n + m) → Bool) (hw : (Finset.univ.filter (w · = true)).card = n) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      (List.ofFn fun i => if w i then A else B).prod.trace.re := by
  let C := star (U : Mat) * B * (U : Mat)
  let v : Fin d → ℝ := fun i => Real.log (lam i)
  let t := (n : ℝ) / m
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin d) (Fin d) ℂ) U
  have tr (M : Mat) : (φ M).trace = M.trace := trace_conj_unitary U M
  have ha : φ (factor v 1) = A := by
    simp only [factor,entries,v,one_mul,Real.exp_log (hlam _)]
    exact hAdiag.symm
  have hb : φ C = B := by
    change (U : Mat) * (star (U : Mat) * B * (U : Mat)) * star (U : Mat) = B
    rw [← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem U.property, one_mul,
        mul_assoc, Unitary.mul_star_self_of_mem U.property, mul_one]
  have ht : cfc Real.exp (t • cfc Real.log A) = φ (factor v t) := by
    rw [cfc_exp_smul_log_of_diag hA U lam hlam hAdiag]
    simp only [φ,Unitary.conjStarAlgAut_apply,factor,entries,v,Real.rpow_def_of_pos (hlam _),
      mul_comm t]
  have hn : num true (List.ofFn w) = n := (count_ofFn _ w true).trans hw
  have hf : num false (List.ofFn w) = m := by
    rw [count_ofFn]
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n+m))))
      (p := fun i => w i = true)
    simp only [hw,Finset.card_fin,Bool.not_eq_true] at h
    omega
  have hmid : ((cfc Real.exp (t • cfc Real.log A) * B) ^ m).trace =
      ((factor v t * C) ^ m).trace := by
    rw [ht, ← tr ((factor v t * C) ^ m), map_pow, map_mul, hb]
  have hword : (List.ofFn fun i => if w i then A else B).prod.trace =
      (Paths.prod (factor v 1) C (List.ofFn w)).trace := by
    rw [← tr (Paths.prod _ _ _),Paths.prod,map_list_prod,List.map_map,List.map_ofFn]
    simp only [Function.comp_def,apply_ite φ,ha,hb]
  refine (alt_golden_thompson d A B hA hB n m hm).trans ?_
  rw [hmid,hword]
  exact Paths.compare v C n m hm _ hn hf hc

lemma standard_basis_word (A B : Mat) (hA : A.PosDef) (hB : B.PosDef)
    (n m : ℕ) (hm : 0 < m) (hs : m ≤ 2 ∨ d ≤ 2)
    (w : Fin (n + m) → Bool) (hw : (Finset.univ.filter (w · = true)).card = n) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      (List.ofFn fun i => if w i then A else B).prod.trace.re := by
  let U := hA.isHermitian.eigenvectorUnitary
  have hu : IsUnit (U : Mat) := IsUnit.of_mul_eq_one _ (Unitary.mul_star_self_of_mem U.property)
  have hc : (star (U : Mat) * B * (U : Mat)).PosDef :=
    hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hu)
  apply word_comparison A B hA hB U _ hA.eigenvalues_pos hA.isHermitian.spectral_theorem n m hm _ w hw
  rcases hs with h | h
  · exact short hc h
  · exact small hc h m

theorem refined_bmv_lower_one_right (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (n : ℕ) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (1 : ℝ) • cfc Real.log B)).trace.re ≤
      (wordTraceAverage A B n 1).re := by
  apply wordTraceAverage_re_ge_of_forall
  intro w hw
  simpa only [Nat.cast_one] using standard_basis_word A B hA hB n 1 (by decide)
    (.inl (by decide)) w hw

theorem refined_bmv_lower_two_right_word (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (n : ℕ)
    (w : Fin (n + 2) → Bool) (hw : (Finset.univ.filter (w · = true)).card = n) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (2 : ℝ) • cfc Real.log B)).trace.re ≤
      (List.ofFn fun i => if w i then A else B).prod.trace.re := by
  simpa only [Nat.cast_ofNat] using standard_basis_word A B hA hB n 2 (by decide)
    (.inl (by decide)) w hw

theorem refined_bmv_lower_min_le_two (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (n m : ℕ) (hnm : min n m ≤ 2) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      (wordTraceAverage A B n m).re := by
  have hright : ∀ (P Q : Matrix (Fin d) (Fin d) ℂ), P.PosDef → Q.PosDef →
      ∀ (a b : ℕ), b ≤ 2 →
      (cfc Real.exp ((a : ℝ) • cfc Real.log P + (b : ℝ) • cfc Real.log Q)).trace.re ≤
        (wordTraceAverage P Q a b).re := by
    intro P Q hP hQ a b hb
    match b with
    | 0 => simpa only [Nat.cast_zero] using refined_bmv_lower_zero_right d P Q hP hQ a
    | 1 => simpa only [Nat.cast_one] using refined_bmv_lower_one_right d P Q hP hQ a
    | 2 =>
      apply wordTraceAverage_re_ge_of_forall
      intro w hw
      exact refined_bmv_lower_two_right_word d P Q hP hQ a w hw
    | b + 3 => omega
  rcases le_or_gt m n with hmn | hnm'
  · have hm2 : m ≤ 2 := by simpa [min_eq_right hmn] using hnm
    exact hright A B hA hB n m hm2
  · have hn2 : n ≤ 2 := by simpa [min_eq_left hnm'.le] using hnm
    rw [wordTraceAverage_comm d A B n m, add_comm]
    exact hright B A hB hA m n hn2

theorem refined_bmv_lower_nonneg_eigenbasis (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosDef) (hB : B.PosDef)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    (hAdiag : A = (U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) *
      star (U : Matrix (Fin d) (Fin d) ℂ))
    (R : Matrix (Fin d) (Fin d) ℝ) (hR : ∀ i j, 0 ≤ R i j)
    (hBnonneg : star (U : Matrix (Fin d) (Fin d) ℂ) * B * (U : Matrix (Fin d) (Fin d) ℂ) =
      R.map Complex.ofReal)
    (n m : ℕ) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      (wordTraceAverage A B n m).re := by
  by_cases hm : m = 0
  · subst m
    simpa only [Nat.cast_zero] using refined_bmv_lower_zero_right d A B hA hB n
  apply wordTraceAverage_re_ge_of_forall
  refine word_comparison A B hA hB U lam hlam hAdiag n m (Nat.pos_of_ne_zero hm) ?_
  rw [hBnonneg]
  intro i
  apply nonnegative _ m i i 1 zero_le_one
  intro x y
  change 0 ≤ (R x y : ℂ)
  exact_mod_cast hR x y

theorem refined_bmv_lower_dim_le_two (d : ℕ) (hd : d ≤ 2)
    (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosDef) (hB : B.PosDef) (n m : ℕ) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      (wordTraceAverage A B n m).re := by
  by_cases hm : m = 0
  · subst m
    simpa only [Nat.cast_zero] using refined_bmv_lower_zero_right d A B hA hB n
  apply wordTraceAverage_re_ge_of_forall
  exact standard_basis_word A B hA hB n m (Nat.pos_of_ne_zero hm) (.inr hd)

end WordCyclic
end OpenQuantumProblem40

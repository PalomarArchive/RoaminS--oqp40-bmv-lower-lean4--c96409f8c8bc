module
public import OQP40Lower.GoldenThompsonPow
@[expose] public section
open scoped Matrix ComplexOrder
namespace OpenQuantumProblem40
variable {d : ℕ}
noncomputable section
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
namespace Paths

/-- A path from i to j carries the real part of its product of entries,
including the initial factor z. Only paths with the prescribed endpoint matter. -/
def good (C : Mat) : ℕ → Fin d → Fin d → ℂ → Prop
  | 0, i, j, z => i = j → 0 ≤ z.re
  | n+1, i, j, z => ∀ k, good C n k j (z * C i k)

lemma diagonal_pos {C : Mat} (hC : C.PosDef) (i : Fin d) : 0 ≤ C i i :=
  hC.posSemidef.diag_nonneg

lemma pair_pos {C : Mat} (hC : C.PosDef) (i j : Fin d) : 0 ≤ C i j * C j i := by
  have he : star (C i j) = C j i := congrArg (fun M : Mat => M j i) hC.isHermitian.eq
  rw [← he]
  exact mul_star_self_nonneg _

lemma short {C : Mat} (hC : C.PosDef) {m : ℕ} (hm : m ≤ 2) (i : Fin d) :
    good C m i i 1 := by
  interval_cases m
  · intro _; simp
  · intro j hj
    subst j
    rw [one_mul]
    exact (diagonal_pos hC i).1
  · intro j k hk
    subst k
    rw [one_mul]
    exact (pair_pos hC i j).1

lemma nonnegative {C : Mat} (hc : ∀ i j, 0 ≤ C i j) (m : ℕ)
    (i j : Fin d) (z : ℂ) (hz : 0 ≤ z) : good C m i j z := by
  induction m generalizing i z with
  | zero => intro _; exact hz.1
  | succ m ih => intro k; exact ih k _ (mul_nonneg hz (hc _ _))

lemma small {C : Mat} (hC : C.PosDef) (hd : d ≤ 2) (m : ℕ) (j : Fin d) :
    good C m j j 1 := by
  suffices hh : ∀ n (i : Fin d) (a : ℂ), 0 ≤ a →
      good C n i j (if i = j then a else a * C j i) by
    simpa using hh m j 1 (by exact zero_le_one)
  intro n
  induction n with
  | zero =>
    intro i a ha h
    rw [ite_eq_left h]
    exact ha.1
  | succ n ih =>
    intro i a ha k
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl]
      by_cases hkj : k = j
      · subst k
        simpa using ih j _ (mul_nonneg ha (diagonal_pos hC j))
      · simpa only [ite_eq_right hkj] using ih k a ha
    rw [ite_eq_right hij]
    by_cases hkj : k = j
    · subst k
      rw [mul_assoc]
      simpa using ih j _ (mul_nonneg ha (pair_pos hC j i))
    have hki : k = i := by omega
    subst k
    rw [mul_right_comm]
    simpa only [ite_eq_right hij] using ih i _ (mul_nonneg ha (diagonal_pos hC i))

def entries (v : Fin d → ℝ) : Mat := Matrix.diagonal (fun i => (v i : ℂ))
def factor (v : Fin d → ℝ) (t : ℝ) := entries (fun i => Real.exp (t * v i))
def num (b : Bool) (l : List Bool) := (l.map (fun x => if x = b then (1:ℕ) else 0)).sum
def prod (A B : Mat) (l : List Bool) := (l.map (fun x => if x then A else B)).prod

/-- Linear term in the expansion about equal exponents. -/
def delta (L P : Mat) (t : ℝ) : List Bool → Mat
  | [] => 0
  | true :: l => L * P ^ num false l + delta L P t l
  | false :: l => P * delta L P t l - t • (L * P ^ (num false l + 1))

lemma linear_trace (L P : Mat) (t : ℝ) (l : List Bool) (k : ℕ) :
    ((delta L P t l * P ^ k).trace).re =
    ((num true l : ℝ) - (num false l : ℝ) * t) * (L * P ^ (num false l + k)).trace.re := by
  induction l generalizing k with
  | nil => simp [delta,num]
  | cons b l ih =>
    cases b
    · simp only [delta, sub_mul, Matrix.smul_mul, mul_assoc, ← pow_add, Matrix.trace_sub,
        Matrix.trace_smul, Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul]
      rw [Matrix.trace_mul_comm P, mul_assoc, ← pow_succ, ih]
      simp only [num, List.map_cons, List.sum_cons, ite_true, Bool.false_eq_true, ite_false,
        zero_add, Nat.cast_add, Nat.cast_one, Nat.add_comm, Nat.add_assoc]
      ring
    · simp only [delta, add_mul, Matrix.trace_add, Complex.add_re, ih, mul_assoc, ← pow_add]
      simp [num]
      ring

lemma tangent (v : Fin d → ℝ) (C : Mat) (t : ℝ)
    (l : List Bool) (i j : Fin d) (z : ℂ) (hz : good C (num false l) i j z) (u : ℝ) :
    let P := factor v t * C
    (1+u) * (z * (P ^ num false l) i j).re + (z * delta (entries v) P t l i j).re ≤
    Real.exp u * (z * prod (factor v 1) C l i j).re := by
  let P := factor v t * C
  induction l generalizing i z u with
  | nil =>
    simp only [num, List.map_nil,List.sum_nil, pow_zero,delta,Matrix.zero_apply,
      mul_zero, Complex.zero_re,add_zero,prod,List.prod_nil]
    have hn : 0 ≤ (z * (1 : Mat) i j).re := by
      by_cases h : i = j
      · simp only [Matrix.one_apply, ite_eq_left h, mul_one]
        exact hz h
      · simp [h]
    exact mul_le_mul_of_nonneg_right (by rw [add_comm]; exact Real.add_one_le_exp _) hn
  | cons b l ih =>
    cases b
    · have hnum : num false (false :: l) = num false l + 1 := by simp [num, Nat.add_comm]
      rw [hnum] at hz
      change (1+u) * (z * (P ^ num false (false::l)) i j).re +
          (z * delta (entries v) P t (false::l) i j).re ≤ _
      have hp (M : Mat) : (P * M) i j =
          ∑ k, (Real.exp (t * v i) : ℂ) * C i k * M k j := by
        rw [Matrix.mul_apply]
        simp only [P, factor, entries, Matrix.diagonal_mul]
      have hq : prod (factor v 1) C (false :: l) = C * prod (factor v 1) C l := by simp [prod]
      rw [hnum,delta,hq,pow_succ',Matrix.sub_apply,Matrix.smul_apply,
        show (entries v * (P * P ^ num false l)) i j =
          (v i : ℂ) * (P * P ^ num false l) i j by rw [entries,Matrix.diagonal_mul],
        hp, hp, Matrix.mul_apply]
      simp only [Complex.real_smul, mul_sub, Finset.mul_sum, Complex.sub_re, Complex.re_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      have h := mul_le_mul_of_nonneg_left (ih k (z*C i k) (hz k) (u - t*v i))
        (Real.exp_pos (t*v i)).le
      rw [← mul_assoc (Real.exp (t*v i)) (Real.exp _), ← Real.exp_add, show t*v i + (u - t*v i) = u by ring] at h
      simp only [P, Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at h ⊢
      linarith only [h]
    · have hnum : num false (true :: l) = num false l := by simp [num]
      rw [hnum] at hz
      change (1+u) * (z * (P ^ num false (true::l)) i j).re +
          (z * delta (entries v) P t (true::l) i j).re ≤ _
      have hq : prod (factor v 1) C (true :: l) = factor v 1 * prod (factor v 1) C l := by simp [prod]
      rw [hnum,delta,hq,Matrix.add_apply,entries,Matrix.diagonal_mul,
          show (factor v 1 * prod (factor v 1) C l) i j =
            (Real.exp (v i) : ℂ) * prod (factor v 1) C l i j by
              rw [factor,entries,Matrix.diagonal_mul,one_mul]]
      have h := ih i z hz (u + v i)
      dsimp only at h
      rw [Real.exp_add] at h
      simp only [P, entries, Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.add_re,Complex.add_im] at h ⊢
      linarith only [h]


lemma count_ofFn (N : ℕ) (w : Fin N → Bool) (b : Bool) :
    num b (List.ofFn w) = (Finset.univ.filter (w · = b)).card := by
  rw [num,List.map_ofFn,List.sum_ofFn]
  simp [Finset.sum_boole]

lemma compare (v : Fin d → ℝ) (C : Mat) (n m : ℕ) (hm : 0 < m)
    (l : List Bool) (hn : num true l = n) (hb : num false l = m)
    (hc : ∀ i, good C m i i 1) :
    ((factor v ((n : ℝ) / m) * C) ^ m).trace.re ≤ (prod (factor v 1) C l).trace.re := by
  let t := (n : ℝ) / m
  let P := factor v t * C
  have hlin := linear_trace (entries v) P t l 0
  have hcanc : (n : ℝ) - (m : ℝ) * t = 0 := by
    unfold t
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'), sub_self]
  rw [hn,hb,hcanc,zero_mul,pow_zero,mul_one] at hlin
  have ha : (P ^ m).trace.re + (delta (entries v) P t l).trace.re ≤
      (prod (factor v 1) C l).trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := tangent v C t l i i 1 (by rw [hb]; exact hc i) 0
    simpa only [P,hb,add_zero,Real.exp_zero,one_mul] using h
  rw [hlin,add_zero] at ha
  exact ha

end Paths
end
end OpenQuantumProblem40

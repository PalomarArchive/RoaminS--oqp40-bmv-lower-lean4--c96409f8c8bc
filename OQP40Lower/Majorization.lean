module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import OQP40Lower.SpectralBridge

@[expose] public section

/-!
The trace inequality needed for dyadic iteration follows from reflection of a
maximizing word. This avoids any assumption about diagonalizability of P * Q.
-/

open scoped Matrix ComplexOrder
namespace OpenQuantumProblem40
namespace Reflection
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

def letter (X : Mat) (b : Bool) : Mat := if b then X else star X

lemma flip (X : Mat) (b : Bool) : letter X (!b) = star (letter X b) := by
  cases b <;> simp [letter]

def ev (X : Mat) (l : List Bool) := (l.map (letter X)).prod

@[simp] lemma app (X : Mat) (l t : List Bool) : ev X (l ++ t) = ev X l * ev X t := by
  simp [ev]

@[simp] lemma cons (X : Mat) (b : Bool) (l : List Bool) :
    ev X (b :: l) = letter X b * ev X l := by simp [ev]

def rev (l : List Bool) := l.reverse.map (!·)

@[simp] lemma rev_length (l : List Bool) : (rev l).length = l.length := by simp [rev]

@[simp] lemma rev_ev (X : Mat) (l : List Bool) : ev X (rev l) = star (ev X l) := by
  induction l with
  | nil => simp [ev, rev]
  | cons b l ih =>
    rw [show rev (b :: l) = rev l ++ [!b] by simp [rev], app, ih, cons, cons, flip, star_mul]
    simp [ev]

lemma reflect_le (A B : Mat) :
    2 * (A * B).trace.re ≤ (star A * A).trace.re + (B * star B).trace.re := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (A - star B)
  have h : 0 ≤ ((star (A - star B) * (A - star B)).trace).re := hp.trace_nonneg.1
  rw [star_sub, star_star, sub_mul, mul_sub, mul_sub, ← star_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.star_eq_conjTranspose (B * A),
    Matrix.trace_conjTranspose] at h
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re] at h
  rw [Matrix.trace_mul_comm A B]
  linarith

def alt (b : Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => b :: alt (!b) n

@[simp] lemma alt_len (b : Bool) (n : ℕ) : (alt b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [alt, ih]

lemma slide (A B : Mat) (k : ℕ) :
    A * (B * A) ^ k = (A * B) ^ k * A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, pow_succ]
    simp only [mul_assoc]

lemma cycle (A B : Mat) (k : ℕ) :
    ((A * B) ^ k).trace = ((B * A) ^ k).trace := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ, ← mul_assoc, ← slide, Matrix.trace_mul_comm, ← mul_assoc, ← pow_succ']

lemma alt_prod (X : Mat) (b : Bool) (n : ℕ) :
    ev X (alt b n) * star (ev X (alt b n)) = (letter X b * star (letter X b)) ^ n := by
  induction n generalizing b with
  | zero => simp [alt, ev]
  | succ n ih =>
    rw [alt, cons, star_mul, ← mul_assoc, mul_assoc (letter X b), ih, flip, star_star,
      slide, mul_assoc, ← pow_succ]

lemma max_reflect {X : Mat} {k : ℕ} {M : ℝ} 
    (bound : ∀ l : List Bool, l.length = 2*k → (ev X l).trace.re ≤ M)
    {l t : List Bool} (hl : l.length = k) (ht : t.length = k)
    (he : (ev X (l ++ t)).trace.re = M) :
    (star (ev X l) * ev X l).trace.re = M := by
  have ha := bound (rev l ++ l) (by simp [hl, two_mul])
  have hb := bound (t ++ rev t) (by simp [ht, two_mul])
  rw [app, rev_ev] at ha hb
  rw [app] at he
  linarith [reflect_le (ev X l) (ev X t)]

lemma extremum (X : Mat) (k : ℕ) (hk : 0 < k) :
    ((X ^ (2*k)).trace).re ≤ ((X * star X) ^ k).trace.re := by
  classical
  let f := fun w : Fin (2*k) → Bool => (ev X (List.ofFn w)).trace.re
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let M := f w
  have bound : ∀ l : List Bool, l.length = 2*k → (ev X l).trace.re ≤ M := by
    intro l hl
    have hh := hw (fun i => l.get ⟨i.val, by omega⟩) (Finset.mem_univ _)
    have hlist : (List.ofFn fun i : Fin (2*k) => l.get ⟨i.val, by omega⟩) = l := by
      apply List.ext_getElem <;> simp [hl]
    simpa only [f, hlist] using hh
  have prefix_max : ∀ n : ℕ, n < k → ∃ (b : Bool) (t : List Bool),
      (n+1) + t.length = 2*k ∧ (ev X (alt b (n+1) ++ t)).trace.re = M := by
    intro n
    induction n with
    | zero =>
      intro _
      have hlen : (List.ofFn w).length = 2*k := List.length_ofFn
      have hmax : (ev X (List.ofFn w)).trace.re = M := rfl
      cases h : List.ofFn w with
      | nil => rw [h] at hlen; simp at hlen; omega
      | cons b t =>
        rw [h, List.length_cons] at hlen
        rw [h] at hmax
        exact ⟨b,t,by omega,hmax⟩
    | succ n ih =>
      intro hn
      obtain ⟨b,t,hlen,he⟩ := ih (by omega)
      let p := t.take (k-(n+1))
      let q := t.drop (k-(n+1))
      let u := alt (!b) n ++ p
      have hp : p.length = k-(n+1) := by simp only [p,List.length_take]; omega
      have hq : q.length = k := by simp only [q,List.length_drop]; omega
      have hu : u.length = k-1 := by simp only [u,List.length_append,alt_len,hp]; omega
      have ht : p ++ q = t := List.take_append_drop _ _
      have hx : (ev X ((b :: u) ++ q)).trace.re = M := by
        simpa only [u,List.cons_append,List.append_assoc,ht,alt] using he
      have hm := max_reflect bound (by simp only [List.length_cons,hu]; omega :
        (b :: u).length = k) hq hx
      refine ⟨!b, p ++ rev u, by simp only [List.length_append,rev_length,hu,hp]; omega, ?_⟩
      rw [cons, star_mul, mul_assoc, Matrix.trace_mul_comm] at hm
      simp only [alt,List.cons_append, Bool.not_not, cons, app, flip, rev_ev,
        u, mul_assoc] at hm ⊢
      exact hm
  obtain ⟨b,t,hlen,he⟩ := prefix_max (k-1) (by omega)
  rw [Nat.sub_add_cancel hk] at hlen he
  have h := max_reflect bound (alt_len b k) (by omega : t.length = k) he
  rw [Matrix.trace_mul_comm, alt_prod] at h
  have hM : ((X * star X) ^ k).trace.re = M := by
    cases b with
    | false => simp only [letter, Bool.false_eq_true, ite_false, star_star] at h
               rw [cycle]; exact h
    | true => exact h
  rw [hM]
  simpa [ev,letter] using bound (List.replicate (2*k) true) (by simp)

end Reflection

lemma trace_mul_two_pow_le {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (k : ℕ) (hk : 0 < k) :
    (((P * Q) ^ (2 * k)).trace).re ≤ (((P ^ 2 * Q ^ 2) ^ k).trace).re := by
  have h := Reflection.extremum (P * Q) k hk
  rw [star_mul, hP.isHermitian.isSelfAdjoint, hQ.isHermitian.isSelfAdjoint,
    ← mul_assoc, Reflection.cycle (P * Q * Q) P] at h
  simpa only [sq, mul_assoc] using h

end OpenQuantumProblem40

module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

/-!
# Open Quantum Problem 40 (Refined BMV Lower Bound) — Palomar Challenge Surface

Definitions `OpenQuantumProblem40.wordTraceSum` and `OpenQuantumProblem40.wordTraceAverage`
are reproduced verbatim from `google-deepmind/formal-conjectures`
(`FormalConjectures/OpenQuantumProblems/40.lean`).

This challenge formalizes:
1. The Araki–Lieb–Thirring / Golden–Thompson power inequality for arbitrary dimension `d`
   and arbitrary integer exponent `k ≥ 1`:
   `tr(exp(k (X + Y))) ≤ tr((exp X * exp Y)^k)`.
2. The complete infinite slice `min(n, m) ≤ 2` (all dimensions `d`, unbounded degree) of
   `OpenQuantumProblem40.refined_bmv.parts.lower`, including the stronger word-by-word
   lower bound for every word of type `(n, 2)` and `(2, m)`.
3. The complete infinite slice `d ≤ 2` (all `2 × 2` positive definite matrices, arbitrary
   `n, m : ℕ`) and the general-dimension eigenbasis-nonnegative slice of
   `OpenQuantumProblem40.refined_bmv.parts.lower`.
4. The sharp boundary obstruction at the very first case outside both slices (`d = 3`,
   `n = m = 3`): explicit integer positive definite `3 × 3` matrices `A, B` with
   `Re tr(A^2 B^2 A B) < 0 < tr(exp(3 log A + 3 log B))`.
-/

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem40

variable {d : ℕ}

/-- The sum of $\operatorname{tr} W$ over all words $W$ with $n$ letters $A$ and $m$ letters $B$.
A word is a map `w : Fin (n + m) → Bool` with exactly $n$ values `true`, where `true` stands for
$A$. This sum is the coefficient of $t^n s^m$ in $\operatorname{tr}(tA + sB)^{n+m}$. -/
noncomputable def wordTraceSum (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ) : ℂ :=
  ∑ w ∈ Finset.univ.filter
      (fun w : Fin (n + m) → Bool => (Finset.univ.filter (w · = true)).card = n),
    (List.ofFn fun i => if w i then A else B).prod.trace

/-- The average $p_{nm}(A, B)$ of $\operatorname{tr} W$ over all $\binom{n+m}{n}$ words $W$ with
$n$ letters $A$ and $m$ letters $B$. -/
noncomputable def wordTraceAverage (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ) : ℂ :=
  wordTraceSum A B n m / (n + m).choose n

/-- General power Golden–Thompson / Araki–Lieb–Thirring inequality:
for all Hermitian matrices $X, Y \in M_d(\mathbb{C})$ and every integer $k \ge 1$,
$\operatorname{tr}\exp(k(X + Y)) \le \operatorname{tr}((\exp X \exp Y)^k)$. -/
theorem golden_thompson_pow (d k : ℕ) (hk : 0 < k)
    (X Y : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (cfc Real.exp ((k : ℝ) • (X + Y))).trace.re ≤
      ((cfc Real.exp X * cfc Real.exp Y) ^ k).trace.re := by sorry

/-- Positive-definite fractional power form of the power Golden–Thompson inequality:
for $A, B \succ 0$ and $n \ge 0, m \ge 1$,
$\operatorname{tr}\exp(n \log A + m \log B) \le \operatorname{tr}((A^{n/m} B)^m)$. -/
theorem alt_golden_thompson (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (n m : ℕ) (hm : 0 < m) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      ((cfc Real.exp (((n : ℝ) / m) • cfc Real.log A) * B) ^ m).trace.re := by sorry

/-- Symmetry of the word-trace average under swapping $(A, n)$ and $(B, m)$. -/
theorem wordTraceAverage_comm (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ) :
    wordTraceAverage A B n m = wordTraceAverage B A m n := by sorry

/-- Lower bound of Open Quantum Problem 40 for $m = 0$ (arbitrary dimension $d$ and $n \ge 0$). -/
theorem refined_bmv_lower_zero_right (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (n : ℕ) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (0 : ℝ) • cfc Real.log B)).trace.re ≤
      (wordTraceAverage A B n 0).re := by sorry

/-- Lower bound of Open Quantum Problem 40 for $m = 1$ (arbitrary dimension $d$ and $n \ge 0$). -/
theorem refined_bmv_lower_one_right (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (n : ℕ) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (1 : ℝ) • cfc Real.log B)).trace.re ≤
      (wordTraceAverage A B n 1).re := by sorry

/-- Stronger word-by-word lower bound for every word with $n$ letters $A$ and $2$ letters $B$,
in arbitrary dimension $d$: every individual word trace dominates $\operatorname{tr}\exp(n\log A + 2\log B)$. -/
theorem refined_bmv_lower_two_right_word (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (n : ℕ)
    (w : Fin (n + 2) → Bool) (hw : (Finset.univ.filter (w · = true)).card = n) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (2 : ℝ) • cfc Real.log B)).trace.re ≤
      (List.ofFn fun i => if w i then A else B).prod.trace.re := by sorry

/-- Infinite slice $\min(n, m) \le 2$ of Open Quantum Problem 40 lower bound
(`OpenQuantumProblem40.refined_bmv.parts.lower`) in arbitrary dimension $d \in \mathbb{N}$. -/
theorem refined_bmv_lower_min_le_two (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (n m : ℕ) (hnm : min n m ≤ 2) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      (wordTraceAverage A B n m).re := by sorry

/-- General-dimension eigenbasis-nonnegative theorem: whenever $U^* B U$ has real nonnegative
entries in a unitary eigenbasis $U$ of $A$, Open Quantum Problem 40's lower bound holds for
all $n, m \in \mathbb{N}$ (and indeed word-by-word). -/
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
      (wordTraceAverage A B n m).re := by sorry

/-- Complete infinite slice $d \le 2$ of Open Quantum Problem 40 lower bound
(`OpenQuantumProblem40.refined_bmv.parts.lower`): holds for all positive definite matrices
of order at most $2$ and all $n, m \in \mathbb{N}$. -/
theorem refined_bmv_lower_dim_le_two (d : ℕ) (hd : d ≤ 2)
    (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosDef) (hB : B.PosDef) (n m : ℕ) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      (wordTraceAverage A B n m).re := by sorry

/-- Sharp boundary obstruction at $(d = 3, n = 3, m = 3)$: the word-by-word lower bound
fails strictly at the first point outside $d \le 2$ and $\min(n, m) \le 2$, witnessed by
explicit integer positive definite $3 \times 3$ matrices with $\operatorname{tr}(A^2 B^2 A B) < 0$. -/
theorem word_lower_bound_fails_dim3_three_three :
    ∃ (A B : Matrix (Fin 3) (Fin 3) ℂ), A.PosDef ∧ B.PosDef ∧
      (A ^ 2 * B ^ 2 * A * B).trace.re < 0 ∧
      0 < ((A * B) ^ 3).trace.re ∧
      ∃ w : Fin (3 + 3) → Bool,
        (Finset.univ.filter (w · = true)).card = 3 ∧
        (List.ofFn fun i => if w i then A else B).prod.trace.re <
          (cfc Real.exp ((3 : ℝ) • cfc Real.log A + (3 : ℝ) • cfc Real.log B)).trace.re := by sorry

end OpenQuantumProblem40

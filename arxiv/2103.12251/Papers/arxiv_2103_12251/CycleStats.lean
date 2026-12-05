module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinny Pagano, "A $p$-adic Approach To
   Piecewise Polynomial Dynamical Systems", arXiv:2103.12251, https://arxiv.org/abs/2103.12251.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Cycle Statistics and Piecewise Polynomial Dynamical Systems

Orbit prefix statistics ($S_{\mathfrak{P}}$, $S_{\mathfrak{P}}^k$, $N_{\mathfrak{P}}$, and total
sum $S$) and piecewise polynomial maps $f : \mathbb{Z} \to \mathbb{Q}$ / $\mathbb{Z} \to \mathbb{Z}$
of the form $P(x) / p$ when $p \mid x$ and $Q(x)$ otherwise.

## Main declarations

- `Papers.arxiv_2103_12251.orbitSum`, `Papers.arxiv_2103_12251.orbitPowSum`,
  `Papers.arxiv_2103_12251.orbitCount`, `Papers.arxiv_2103_12251.totalOrbitSum`:
  finite orbit-prefix sums, power sums, counts, and total sum with `*_def`, `@[simp, grind =]`,
  partition, and periodic shift-invariance lemmas.
- `Papers.arxiv_2103_12251.piecewisePolyMap`, `Papers.arxiv_2103_12251.IsPiecewisePolyStep`,
  `Papers.arxiv_2103_12251.piecewisePolyIntMap`:
  piecewise polynomial dynamical maps over $\mathbb{Z}$ and their single-step algebraic branch
  characterization `Papers.arxiv_2103_12251.branchDiffTerm`.
- `Papers.arxiv_2103_12251.eval_eq_split_support`,
  `Papers.arxiv_2103_12251.eval_eq_split_Icc`: explicit polynomial coefficient splits into
  degree-$0$, degree-$1$, and higher-degree terms.

## Source correspondence

- `arXiv:2103.12251` (`main.tex`, Definition 1 at lines 44–48): `orbitSum`, `orbitPowSum`,
  `orbitCount`, `totalOrbitSum`, and `orbitSum_add_not`
  ($S = S_{\mathfrak{P}} + S_{\neg\mathfrak{P}}$).
- `arXiv:2103.12251` (`main.tex`, Theorem `` map definition at lines 50–54):
  `piecewisePolyMap`, `IsPiecewisePolyStep`, `piecewisePolyIntMap`, and `branchDiffTerm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12251

open Polynomial

section OrbitStats

variable (m k : ℕ) (P : ℤ → Prop) [DecidablePred P] (α : ℕ → ℤ)

/-- Sum of terms `α i` for `0 ≤ i < m` satisfying predicate `P`. -/
def orbitSum : ℤ :=
  ∑ i ∈ Finset.range m, if P (α i) then α i else 0

/-- Sum of `k`-th powers `(α i) ^ k` for `0 ≤ i < m` satisfying predicate `P`. -/
def orbitPowSum : ℤ :=
  ∑ i ∈ Finset.range m, if P (α i) then α i ^ k else 0

/-- Number of indices `0 ≤ i < m` where `α i` satisfies predicate `P`. -/
def orbitCount : ℕ :=
  ∑ i ∈ Finset.range m, if P (α i) then 1 else 0

/-- Total sum of the length-`m` orbit prefix `(α 0, ..., α (m - 1))`. -/
def totalOrbitSum : ℤ :=
  ∑ i ∈ Finset.range m, α i

/-- Definitional equality for `orbitSum`. -/
lemma orbitSum_def :
    orbitSum m P α = ∑ i ∈ Finset.range m, if P (α i) then α i else 0 := by
  unfold orbitSum
  rfl

/-- Definitional equality for `orbitPowSum`. -/
lemma orbitPowSum_def :
    orbitPowSum m k P α = ∑ i ∈ Finset.range m, if P (α i) then α i ^ k else 0 := by
  unfold orbitPowSum
  rfl

/-- Definitional equality for `orbitCount`. -/
lemma orbitCount_def :
    orbitCount m P α = ∑ i ∈ Finset.range m, if P (α i) then 1 else 0 := by
  unfold orbitCount
  rfl

/-- Definitional equality for `totalOrbitSum`. -/
lemma totalOrbitSum_def :
    totalOrbitSum m α = ∑ i ∈ Finset.range m, α i := by
  unfold totalOrbitSum
  rfl

@[simp, grind =]
theorem orbitSum_zero : orbitSum 0 P α = 0 := by
  simp [orbitSum_def]

@[simp, grind =]
theorem orbitPowSum_zero_len : orbitPowSum 0 k P α = 0 := by
  simp [orbitPowSum_def]

@[simp, grind =]
theorem orbitCount_zero : orbitCount 0 P α = 0 := by
  simp [orbitCount_def]

@[simp, grind =]
theorem totalOrbitSum_zero : totalOrbitSum 0 α = 0 := by
  simp [totalOrbitSum_def]

/-- Inductive step identity for `orbitSum`. -/
theorem orbitSum_succ :
    orbitSum (m + 1) P α = orbitSum m P α + if P (α m) then α m else 0 := by
  simp [orbitSum_def, Finset.sum_range_succ]

/-- Inductive step identity for `orbitPowSum`. -/
theorem orbitPowSum_succ :
    orbitPowSum (m + 1) k P α = orbitPowSum m k P α + if P (α m) then α m ^ k else 0 := by
  simp [orbitPowSum_def, Finset.sum_range_succ]

/-- Inductive step identity for `orbitCount`. -/
theorem orbitCount_succ :
    orbitCount (m + 1) P α = orbitCount m P α + if P (α m) then 1 else 0 := by
  rw [orbitCount_def, orbitCount_def, Finset.sum_range_succ]

/-- Inductive step identity for `totalOrbitSum`. -/
theorem totalOrbitSum_succ :
    totalOrbitSum (m + 1) α = totalOrbitSum m α + α m := by
  simp [totalOrbitSum_def, Finset.sum_range_succ]

@[simp, grind =]
theorem orbitPowSum_one : orbitPowSum m 1 P α = orbitSum m P α := by
  simp [orbitPowSum_def, orbitSum_def]

@[simp, grind =]
theorem orbitPowSum_zero_exp : orbitPowSum m 0 P α = (orbitCount m P α : ℤ) := by
  simp [orbitPowSum_def, orbitCount_def]

/-- Partition identity `S = S_P + S_{¬P}` for orbit sums. -/
theorem orbitSum_add_not :
    orbitSum m P α + orbitSum m (fun x ↦ ¬ P x) α = totalOrbitSum m α := by
  simp only [orbitSum_def, totalOrbitSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Partition identity for counts `N_P + N_{¬P} = m`. -/
theorem orbitCount_add_not :
    orbitCount m P α + orbitCount m (fun x ↦ ¬ P x) α = m := by
  simp only [orbitCount_def, ← Finset.sum_add_distrib]
  calc
    ∑ i ∈ Finset.range m, ((if P (α i) then 1 else 0) + if ¬ P (α i) then 1 else 0) =
        ∑ _i ∈ Finset.range m, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    _ = m := by simp

/-- Bound `orbitCount m P α ≤ m`. -/
theorem orbitCount_le : orbitCount m P α ≤ m := by
  have h := orbitCount_add_not m P α
  omega

/-- General periodic shift invariance for sums of length `m`. -/
theorem sum_range_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hper : ∀ i, f (i + m) = f i) (j : ℕ) :
    ∑ i ∈ Finset.range m, f (i + j) = ∑ i ∈ Finset.range m, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases m with
    | zero => simp
    | succ k =>
      calc
        ∑ i ∈ Finset.range (k + 1), f (i + (j + 1)) =
            (∑ i ∈ Finset.range k, f (i + 1 + j)) + f (k + 1 + j) := by
          rw [Finset.sum_range_succ]
          refine congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun i _ ↦ by ring_nf) (by ring_nf)
        _ = (∑ i ∈ Finset.range k, f (i + 1 + j)) + f (0 + j) := by
          have h1 : k + 1 + j = j + (k + 1) := by omega
          rw [h1, hper j, zero_add]
        _ = ∑ i ∈ Finset.range (k + 1), f (i + j) :=
          (Finset.sum_range_succ' (fun i ↦ f (i + j)) k).symm
        _ = ∑ i ∈ Finset.range (k + 1), f i := ih

/-- Shift invariance of `orbitSum` under `m`-periodicity. -/
theorem orbitSum_shift (hper : ∀ i, α (i + m) = α i) (j : ℕ) :
    orbitSum m P (fun i ↦ α (i + j)) = orbitSum m P α := by
  simp only [orbitSum_def]
  exact sum_range_shift m (fun i ↦ if P (α i) then α i else 0)
    (fun i ↦ by rw [hper i]) j

/-- Shift invariance of `orbitPowSum` under `m`-periodicity. -/
theorem orbitPowSum_shift (hper : ∀ i, α (i + m) = α i) (j : ℕ) :
    orbitPowSum m k P (fun i ↦ α (i + j)) = orbitPowSum m k P α := by
  simp only [orbitPowSum_def]
  exact sum_range_shift m (fun i ↦ if P (α i) then α i ^ k else 0)
    (fun i ↦ by rw [hper i]) j

/-- Shift invariance of `orbitCount` under `m`-periodicity. -/
theorem orbitCount_shift (hper : ∀ i, α (i + m) = α i) (j : ℕ) :
    orbitCount m P (fun i ↦ α (i + j)) = orbitCount m P α := by
  simp only [orbitCount_def]
  exact sum_range_shift m (fun i ↦ if P (α i) then 1 else 0)
    (fun i ↦ by rw [hper i]) j

/-- Shift invariance of `totalOrbitSum` under `m`-periodicity. -/
theorem totalOrbitSum_shift (hper : ∀ i, α (i + m) = α i) (j : ℕ) :
    totalOrbitSum m (fun i ↦ α (i + j)) = totalOrbitSum m α := by
  simp only [totalOrbitSum_def]
  exact sum_range_shift m α hper j

end OrbitStats

section PolynomialSplit

/-- Split any integer polynomial evaluation into degree-`0`, degree-`1`, and degree `≥ 2`
support terms. -/
theorem eval_eq_split_support (P : ℤ[X]) (x : ℤ) :
    P.eval x =
      P.coeff 0 + P.coeff 1 * x + ∑ i ∈ P.support.filter (2 ≤ ·), P.coeff i * x ^ i := by
  classical
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hpart :
      ∑ i ∈ P.support, P.coeff i * x ^ i =
        (∑ i ∈ P.support.filter (· < 2), P.coeff i * x ^ i) +
          ∑ i ∈ P.support.filter (2 ≤ ·), P.coeff i * x ^ i := by
    rw [← Finset.sum_filter_add_sum_filter_not P.support (· < 2)]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext i
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    omega
  rw [hpart]
  have h01 :
      ∑ i ∈ P.support.filter (· < 2), P.coeff i * x ^ i = P.coeff 0 + P.coeff 1 * x := by
    have hsub : P.support.filter (· < 2) ⊆ {0, 1} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      omega
    rw [Finset.sum_subset hsub]
    · simp
    · intro i hi hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, not_and] at hnot
      by_cases hmem : i ∈ P.support
      · exact absurd (by omega) (hnot hmem)
      · rw [Polynomial.notMem_support_iff.mp hmem, zero_mul]
  rw [h01]

/-- Split any integer polynomial evaluation into degree-`0`, degree-`1`, and `Finset.Icc 2 N`
when all coefficients above `N` vanish. -/
theorem eval_eq_split_Icc (P : ℤ[X]) (N : ℕ) (hP : ∀ k, N < k → P.coeff k = 0) (x : ℤ) :
    P.eval x = P.coeff 0 + P.coeff 1 * x + ∑ i ∈ Finset.Icc 2 N, P.coeff i * x ^ i := by
  rw [eval_eq_split_support]
  congr 1
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
  · simp only [Finset.mem_filter, Polynomial.mem_support_iff] at hi
    refine Finset.mem_Icc.mpr ⟨hi.2, ?_⟩
    by_contra hlt
    exact hi.1 (hP i (Nat.lt_of_not_ge hlt))
  · simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_filter, Polynomial.mem_support_iff, not_and] at hnot
    have hcoeff : P.coeff i = 0 := by
      by_contra hc
      exact (hnot hc) hi.1
    rw [hcoeff, zero_mul]

/-- Explicit coefficient-function version of `eval_eq_split_Icc` for `1 ≤ N`. -/
theorem sum_range_coeff_split {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℤ) (x : ℤ) :
    ∑ i ∈ Finset.range (N + 1), a i * x ^ i =
      a 0 + a 1 * x + ∑ i ∈ Finset.Icc 2 N, a i * x ^ i := by
  have h1 : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp [add_assoc]

end PolynomialSplit

section PiecewisePoly

/-- Piecewise polynomial map $f : \mathbb{Z} \to \mathbb{Q}$ evaluating to $P(x) / p$ when
$p \mid x$, and to $Q(x)$ otherwise. -/
def piecewisePolyMap (p : ℕ) (P Q : ℤ[X]) (x : ℤ) : ℚ :=
  if (p : ℤ) ∣ x then ((P.eval x : ℤ) : ℚ) / p else ((Q.eval x : ℤ) : ℚ)

/-- Definitional equality for `piecewisePolyMap`. -/
lemma piecewisePolyMap_def (p : ℕ) (P Q : ℤ[X]) (x : ℤ) :
    piecewisePolyMap p P Q x =
      if (p : ℤ) ∣ x then ((P.eval x : ℤ) : ℚ) / p else ((Q.eval x : ℤ) : ℚ) := by
  unfold piecewisePolyMap
  rfl

@[simp, grind =]
theorem piecewisePolyMap_of_dvd {p : ℕ} (P Q : ℤ[X]) {x : ℤ} (hx : (p : ℤ) ∣ x) :
    piecewisePolyMap p P Q x = ((P.eval x : ℤ) : ℚ) / p := by
  simp [piecewisePolyMap_def, hx]

@[simp, grind =]
theorem piecewisePolyMap_of_not_dvd {p : ℕ} (P Q : ℤ[X]) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    piecewisePolyMap p P Q x = ((Q.eval x : ℤ) : ℚ) := by
  simp [piecewisePolyMap_def, hx]

/-- Integer single-step relation `y = f(x)` for the piecewise polynomial map
`piecewisePolyMap p P Q`: `p * y = P.eval x` when `p ∣ x`, and `y = Q.eval x` otherwise. -/
def IsPiecewisePolyStep (p : ℕ) (P Q : ℤ[X]) (x y : ℤ) : Prop :=
  if (p : ℤ) ∣ x then (p : ℤ) * y = P.eval x else y = Q.eval x

/-- Definitional equality for `IsPiecewisePolyStep`. -/
lemma isPiecewisePolyStep_def (p : ℕ) (P Q : ℤ[X]) (x y : ℤ) :
    IsPiecewisePolyStep p P Q x y =
      if (p : ℤ) ∣ x then (p : ℤ) * y = P.eval x else y = Q.eval x := by
  unfold IsPiecewisePolyStep
  rfl

/-- Equivalence between `IsPiecewisePolyStep p P Q x y` and `(y : ℚ) = piecewisePolyMap p P Q x`
for positive `p`. -/
theorem isPiecewisePolyStep_iff_cast_eq {p : ℕ} (hp : 0 < p) (P Q : ℤ[X]) (x y : ℤ) :
    IsPiecewisePolyStep p P Q x y ↔ (y : ℚ) = piecewisePolyMap p P Q x := by
  rw [isPiecewisePolyStep_def, piecewisePolyMap_def]
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  split_ifs with hx
  · rw [eq_div_iff hpq]
    norm_cast
    rw [mul_comm]
  · norm_cast

/-- Total integer-valued piecewise polynomial map when `p ∣ P.coeff 0`. -/
def piecewisePolyIntMap (p : ℕ) (P Q : ℤ[X]) (x : ℤ) : ℤ :=
  if (p : ℤ) ∣ x then P.eval x / p else Q.eval x

/-- Definitional equality for `piecewisePolyIntMap`. -/
lemma piecewisePolyIntMap_def (p : ℕ) (P Q : ℤ[X]) (x : ℤ) :
    piecewisePolyIntMap p P Q x = if (p : ℤ) ∣ x then P.eval x / p else Q.eval x := by
  unfold piecewisePolyIntMap
  rfl

@[simp, grind =]
theorem piecewisePolyIntMap_of_dvd {p : ℕ} (P Q : ℤ[X]) {x : ℤ} (hx : (p : ℤ) ∣ x) :
    piecewisePolyIntMap p P Q x = P.eval x / p := by
  simp [piecewisePolyIntMap_def, hx]

@[simp, grind =]
theorem piecewisePolyIntMap_of_not_dvd {p : ℕ} (P Q : ℤ[X]) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    piecewisePolyIntMap p P Q x = Q.eval x := by
  simp [piecewisePolyIntMap_def, hx]

private theorem dvd_eval_of_dvd_coeff_zero {p : ℤ} (P : ℤ[X]) (hp0 : p ∣ P.coeff 0)
    {x : ℤ} (hx : p ∣ x) : p ∣ P.eval x := by
  rw [eval_eq_split_support]
  refine dvd_add (dvd_add hp0 (dvd_mul_of_dvd_right hx _)) ?_
  refine Finset.dvd_sum fun k hk ↦ ?_
  have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
  exact dvd_mul_of_dvd_right (dvd_pow hx (by omega)) _

/-- Compatibility of `piecewisePolyIntMap` with `piecewisePolyMap` under `0 < p` and
`p ∣ P.coeff 0`. -/
theorem cast_piecewisePolyIntMap {p : ℕ} (hp : 0 < p) {P : ℤ[X]} (hp0 : (p : ℤ) ∣ P.coeff 0)
    (Q : ℤ[X]) (x : ℤ) :
    (piecewisePolyIntMap p P Q x : ℚ) = piecewisePolyMap p P Q x := by
  rw [piecewisePolyIntMap_def, piecewisePolyMap_def]
  split_ifs with hx
  · have hdvd : (p : ℤ) ∣ P.eval x := dvd_eval_of_dvd_coeff_zero P hp0 hx
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rw [eq_div_iff hpq]
    norm_cast
    exact Int.ediv_mul_cancel hdvd
  · rfl

/-- Single-step relation for `piecewisePolyIntMap` when `0 < p` and `p ∣ P.coeff 0`. -/
theorem isPiecewisePolyStep_piecewisePolyIntMap {p : ℕ} (hp : 0 < p) {P : ℤ[X]}
    (hp0 : (p : ℤ) ∣ P.coeff 0) (Q : ℤ[X]) (x : ℤ) :
    IsPiecewisePolyStep p P Q x (piecewisePolyIntMap p P Q x) :=
  (isPiecewisePolyStep_iff_cast_eq hp P Q x _).mpr (cast_piecewisePolyIntMap hp hp0 Q x)

/-- Single-step algebraic contribution `p * f(x) - x` on the `p ∣ x` and `p ∤ x` branches. -/
def branchDiffTerm (p : ℕ) (P Q : ℤ[X]) (x : ℤ) : ℤ :=
  if (p : ℤ) ∣ x then
    P.coeff 0 + (P.coeff 1 - 1) * x + ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * x ^ k
  else
    (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * x +
      ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * x ^ k

/-- Definitional equality for `branchDiffTerm`. -/
lemma branchDiffTerm_def (p : ℕ) (P Q : ℤ[X]) (x : ℤ) :
    branchDiffTerm p P Q x =
      if (p : ℤ) ∣ x then
        P.coeff 0 + (P.coeff 1 - 1) * x + ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * x ^ k
      else
        (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * x +
          ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * x ^ k := by
  unfold branchDiffTerm
  rfl

@[simp, grind =]
theorem branchDiffTerm_of_dvd {p : ℕ} (P Q : ℤ[X]) {x : ℤ} (hx : (p : ℤ) ∣ x) :
    branchDiffTerm p P Q x =
      P.coeff 0 + (P.coeff 1 - 1) * x + ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * x ^ k := by
  simp [branchDiffTerm_def, hx]

@[simp, grind =]
theorem branchDiffTerm_of_not_dvd {p : ℕ} (P Q : ℤ[X]) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    branchDiffTerm p P Q x =
      (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * x +
        ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * x ^ k := by
  simp [branchDiffTerm_def, hx]

/-- Fundamental branch identity: whenever `IsPiecewisePolyStep p P Q x y`,
`p * y - x = branchDiffTerm p P Q x`. -/
theorem mul_sub_eq_branchDiffTerm {p : ℕ} {P Q : ℤ[X]} {x y : ℤ}
    (hstep : IsPiecewisePolyStep p P Q x y) :
    (p : ℤ) * y - x = branchDiffTerm p P Q x := by
  rw [isPiecewisePolyStep_def] at hstep
  rw [branchDiffTerm_def]
  split_ifs at hstep ⊢ with hx
  · rw [hstep, eval_eq_split_support P x]
    ring
  · rw [hstep, eval_eq_split_support Q x]
    have hmul :
        (p : ℤ) * ∑ k ∈ Q.support.filter (2 ≤ ·), Q.coeff k * x ^ k =
          ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * x ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc
      (p : ℤ) * (Q.coeff 0 + Q.coeff 1 * x +
          ∑ k ∈ Q.support.filter (2 ≤ ·), Q.coeff k * x ^ k) - x =
          (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * x +
            (p : ℤ) * ∑ k ∈ Q.support.filter (2 ≤ ·), Q.coeff k * x ^ k := by ring
      _ = (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * x +
            ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * x ^ k := by rw [hmul]

/-- Concrete check: the Collatz map as a piecewise polynomial system for `p = 2` on even inputs. -/
theorem piecewisePolyMap_collatz_even {x : ℤ} (hx : Even x) :
    piecewisePolyMap 2 X (3 * X + 1) x = ((x / 2 : ℤ) : ℚ) := by
  obtain ⟨k, rfl⟩ := hx
  have hdvd : (2 : ℤ) ∣ k + k := ⟨k, by ring⟩
  rw [piecewisePolyMap_of_dvd _ _ hdvd]
  have hk2 : (k + k) / 2 = k := by omega
  rw [hk2]
  simp only [eval_X]
  push_cast
  ring

/-- Concrete check: the Collatz map as a piecewise polynomial system for `p = 2` on odd inputs. -/
theorem piecewisePolyMap_collatz_odd {x : ℤ} (hx : Odd x) :
    piecewisePolyMap 2 X (3 * X + 1) x = ((3 * x + 1 : ℤ) : ℚ) := by
  have hnd : ¬ (2 : ℤ) ∣ x := by
    intro h
    exact Int.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h) hx
  rw [piecewisePolyMap_of_not_dvd _ _ hnd]
  simp

end PiecewisePoly

end Papers.arxiv_2103_12251

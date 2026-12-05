module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Bingham, Tasmin L. Symons, "Integral
   Representations of Ultraspherical Polynomials II", arXiv:2101.11809 (v1),
   https://arxiv.org/abs/2101.11809v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2101_11809.BinghamMeasures

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Order.ProjIcc

/-!
# Schoenberg Mixture Classes and Dimension-Walk Operators

Formalizes §4 (Eq. (4.1), Theorem 4.1, Corollary 4.2, and
monotonicity) under standard Lean axioms for N. H. Bingham and Tasmin L. Symons, "Integral
Representations of Ultraspherical Polynomials II" (`arXiv:2101.11809v1`).

## Main declarations

* `Papers.«arxiv-2101.11809».schoenbergClass`, `Papers.«arxiv-2101.11809».schoenbergClassInfty`:
  Schoenberg mixture classes $\mathcal{P}_\nu$ and $\mathcal{P}_\infty$ on $[-1, 1]$.
* `Papers.«arxiv-2101.11809».integral_sub_sq_binghamMeasure`,
  `Papers.«arxiv-2101.11809».continuousOn_integral_binghamMeasure`,
  `Papers.«arxiv-2101.11809».integral_binghamMeasure_semigroup`: Korovkin variance identity,
  Feller continuity, and Chapman–Kolmogorov semigroup identity for $M_\nu^\lambda$.
* `Papers.«arxiv-2101.11809».dimWalkOp`, `Papers.«arxiv-2101.11809».hasSum_dimWalkOp`,
  `Papers.«arxiv-2101.11809».dimWalkOp_mem_schoenbergClass`,
  `Papers.«arxiv-2101.11809».dimWalkOp_self`, `Papers.«arxiv-2101.11809».dimWalkOp_comp`:
  dimension-walk integral operator and its semigroup property.
* `Papers.«arxiv-2101.11809».schoenbergClass_antitone`: monotonicity $\mathcal{P}_\nu \subseteq
  \mathcal{P}_\mu$ for $0 \le \mu \le \nu$.

## Source correspondence

* `intrep_new.tex` (`arXiv:2101.11809v1`, §4).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2101_11809

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi_int.add hs_int, by rw [integral_add hi_int hs_int, hs_eq]⟩

private lemma integral_le_of_ae_le_const {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ}
    (hf : Integrable f μ) (h : ∀ᵐ a ∂μ, f a ≤ C) :
    ∫ a, f a ∂μ ≤ C := by
  have hmono := integral_mono_ae hf (integrable_const C) h
  simpa only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
    one_mul] using hmono


/-! ### 2. Schoenberg Mixture Classes and Dimension Walks -/

/-- The Schoenberg class $\mathcal{P}_\nu$ of continuous functions on $[-1, 1]$ admitting a
convex series mixture $\sum_{n=0}^\infty a_n W_n^\nu(x)$ with $a_n \ge 0$ and $\sum a_n = 1$. -/
def schoenbergClass (ν : ℝ) : Set C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  { f | ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ HasSum a 1 ∧
      ∀ x : Set.Icc (-1 : ℝ) 1, HasSum (fun n ↦ a n * (ultrasphericalW ν n).eval (x : ℝ)) (f x) }

/-- Definitional characterization of membership in `schoenbergClass ν`. -/
theorem schoenbergClass_def (ν : ℝ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    f ∈ schoenbergClass ν ↔
      ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ HasSum a 1 ∧
        ∀ x : Set.Icc (-1 : ℝ) 1,
          HasSum (fun n ↦ a n * (ultrasphericalW ν n).eval (x : ℝ)) (f x) :=
  Iff.rfl

/-- The limiting Schoenberg class $\mathcal{P}_\infty$ of probability generating functions
$\sum_{n=0}^\infty a_n x^n$ on $[-1, 1]$ with $a_n \ge 0$ and $\sum a_n = 1$. -/
def schoenbergClassInfty : Set C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  { f | ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ HasSum a 1 ∧
      ∀ x : Set.Icc (-1 : ℝ) 1, HasSum (fun n ↦ a n * (x : ℝ) ^ n) (f x) }

/-- Definitional characterization of membership in `schoenbergClassInfty`. -/
theorem schoenbergClassInfty_def (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    f ∈ schoenbergClassInfty ↔
      ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ HasSum a 1 ∧
        ∀ x : Set.Icc (-1 : ℝ) 1, HasSum (fun n ↦ a n * (x : ℝ) ^ n) (f x) :=
  Iff.rfl

/-- Every continuous function on $[-1, 1]$ is integrable with respect to `binghamMeasure μ lam x`
when $0 \le \mu \le \lambda$ and $x \in [-1, 1]$. -/
theorem integrable_binghamMeasure_of_continuousOn {μ lam x : ℝ} (hμ : 0 ≤ μ) (hlam : μ ≤ lam)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    MeasureTheory.Integrable g (binghamMeasure μ lam x) := by
  have : IsProbabilityMeasure (binghamMeasure μ lam x) :=
    isProbabilityMeasure_binghamMeasure hμ hlam hx
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hae : ∀ᵐ y ∂binghamMeasure μ lam x, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact binghamMeasure_compl_Icc hx
  have haesm : AEStronglyMeasurable g (binghamMeasure μ lam x) := by
    refine AEStronglyMeasurable.congr (f := Set.indicator (Icc (-1 : ℝ) 1) g)
      ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hg.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [hae] with y hy
    simp [hy]
  refine Integrable.of_bound haesm C ?_
  filter_upwards [hae] with y hy
  exact hC y hy

/-- Explicit Korovkin variance identity for `binghamMeasure μ lam x`: for $0 \le \mu \le \lambda$
and $x \in [-1, 1]$,
$\int (y - x)^2\,M_\mu^\lambda(x; \mathrm{d}y) =
\frac{(\lambda - \mu)(1 - x^2)}{(\mu + 1)(2\lambda + 1)}$. -/
theorem integral_sub_sq_binghamMeasure {μ lam x : ℝ} (hμ : 0 ≤ μ) (hlam : μ ≤ lam)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ y, (y - x) ^ 2 ∂binghamMeasure μ lam x =
      (lam - μ) * (1 - x ^ 2) / ((μ + 1) * (2 * lam + 1)) := by
  have hprob : IsProbabilityMeasure (binghamMeasure μ lam x) :=
    isProbabilityMeasure_binghamMeasure hμ hlam hx
  have hint_const : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (binghamMeasure μ lam x) :=
    integrable_const 1
  have hint_id : Integrable (fun y : ℝ ↦ y) (binghamMeasure μ lam x) :=
    integrable_binghamMeasure_of_continuousOn hμ hlam hx continuous_id.continuousOn
  have hint_sq : Integrable (fun y : ℝ ↦ y ^ 2) (binghamMeasure μ lam x) :=
    integrable_binghamMeasure_of_continuousOn hμ hlam hx (continuous_pow 2).continuousOn
  have hm0 : ∫ _ : ℝ, (1 : ℝ) ∂binghamMeasure μ lam x = 1 := by simp
  have hm1 : ∫ y : ℝ, y ∂binghamMeasure μ lam x = x := by
    have h1 := eval_ultrasphericalW_eq_integral_binghamMeasure hμ hlam hx 1
    rw [ultrasphericalW_one (by linarith), ultrasphericalW_one (by linarith)] at h1
    simpa only [eval_X] using h1.symm
  have hm2 : ∫ y : ℝ, y ^ 2 ∂binghamMeasure μ lam x =
      ((2 * μ + 1) * (lam + 1) * x ^ 2 + (lam - μ)) / ((μ + 1) * (2 * lam + 1)) := by
    have h2 := eval_ultrasphericalW_eq_integral_binghamMeasure hμ hlam hx 2
    rw [ultrasphericalW_two (by linarith), ultrasphericalW_two (by linarith)] at h2
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h2
    have hlin : ∫ y, ((2 * μ + 2) / (2 * μ + 1) * y ^ 2 - 1 / (2 * μ + 1))
          ∂binghamMeasure μ lam x =
        (2 * μ + 2) / (2 * μ + 1) * (∫ y, y ^ 2 ∂binghamMeasure μ lam x) - 1 / (2 * μ + 1) := by
      rw [integral_sub (hint_sq.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    rw [hlin] at h2
    have h1 : 2 * μ + 1 ≠ 0 := by linarith
    have h2' : 2 * lam + 1 ≠ 0 := by linarith
    have h3 : μ + 1 ≠ 0 := by linarith
    field_simp [h1, h2', h3] at h2 ⊢
    linarith
  have hexp : ∫ y, (y - x) ^ 2 ∂binghamMeasure μ lam x =
      (∫ y, y ^ 2 ∂binghamMeasure μ lam x) - 2 * x * (∫ y, y ∂binghamMeasure μ lam x) +
        x ^ 2 * (∫ _ : ℝ, (1 : ℝ) ∂binghamMeasure μ lam x) := by
    have hsub : ∫ y, (y ^ 2 - 2 * x * y) ∂binghamMeasure μ lam x =
        (∫ y, y ^ 2 ∂binghamMeasure μ lam x) - 2 * x * (∫ y, y ∂binghamMeasure μ lam x) := by
      rw [integral_sub hint_sq (hint_id.const_mul (2 * x)), integral_const_mul]
    have hcongr : (fun y : ℝ ↦ (y - x) ^ 2) = fun y ↦ (y ^ 2 - 2 * x * y) + x ^ 2 * 1 := by
      ext y; ring
    rw [hcongr, integral_add (f := fun y ↦ y ^ 2 - 2 * x * y) (g := fun _ ↦ x ^ 2 * 1)
      (hint_sq.sub (hint_id.const_mul (2 * x))) (hint_const.const_mul (x ^ 2)),
      hsub, integral_const_mul]
  rw [hexp, hm0, hm1, hm2]
  have h2l : 2 * lam + 1 ≠ 0 := by linarith
  have hm1' : μ + 1 ≠ 0 := by linarith
  field_simp [h2l, hm1']; ring

private lemma poly_in_span_ultrasphericalW {ν : ℝ} (hν : -1 / 2 < ν) (P : ℝ[X]) :
    ∃ (N : ℕ) (c : ℕ → ℝ),
      ∀ y : ℝ, P.eval y = ∑ k ∈ range N, c k * (ultrasphericalW ν k).eval y := by
  obtain ⟨N, c, hc⟩ : ∃ (N : ℕ) (c : ℕ → ℝ), P = ∑ k ∈ range N, C (c k) * ultrasphericalW ν k := by
    induction hn : P.natDegree using Nat.strongRecOn generalizing P with
    | ind d ih =>
      by_cases hP : P = 0
      · exact ⟨0, fun _ ↦ 0, by simp [hP]⟩
      · have hdeg : (ultrasphericalW ν d).natDegree = d := natDegree_ultrasphericalW hν d
        have hlc_ne : (ultrasphericalW ν d).leadingCoeff ≠ 0 :=
          leadingCoeff_ne_zero.mpr (ultrasphericalW_ne_zero hν d)
        let α := P.leadingCoeff / (ultrasphericalW ν d).leadingCoeff
        let Q := P - C α * ultrasphericalW ν d
        have hQ_lt : Q = 0 ∨ Q.natDegree < d := by
          by_cases hQ0 : Q = 0
          · exact Or.inl hQ0
          · right
            refine natDegree_lt_iff_degree_lt hQ0 |>.mpr ?_
            have hdegP : P.degree = (d : WithBot ℕ) := by
              rw [degree_eq_natDegree hP, hn]
            have hdegW : (C α * ultrasphericalW ν d).degree ≤ (d : WithBot ℕ) := by
              refine (degree_mul_le (C α) (ultrasphericalW ν d)).trans ?_
              have h1 : (C α).degree ≤ 0 := degree_C_le
              have h2 : (ultrasphericalW ν d).degree = (d : WithBot ℕ) := by
                rw [degree_eq_natDegree (ultrasphericalW_ne_zero hν d), hdeg]
              rw [h2]; exact add_le_of_nonpos_left h1
            refine lt_of_le_of_ne ((degree_sub_le _ _).trans (max_le hdegP.le hdegW)) ?_
            intro heq
            have hcoeff : Q.coeff d = 0 := by
              have hc1 : (C α * ultrasphericalW ν d).coeff d =
                  α * (ultrasphericalW ν d).leadingCoeff := by
                rw [coeff_C_mul]
                congr 1
                have h := coeff_natDegree (p := ultrasphericalW ν d)
                rwa [hdeg] at h
              have hc2 : P.coeff d = P.leadingCoeff := by
                rw [← hn]; exact coeff_natDegree
              dsimp only [Q]
              rw [coeff_sub, hc1, hc2]
              dsimp only [α]
              rw [div_mul_cancel₀ _ hlc_ne, sub_self]
            have hne := coeff_ne_zero_of_eq_degree heq
            exact hne hcoeff
        rcases hQ_lt with hQ0 | hQ_lt
        · refine ⟨d + 1, fun k ↦ if k = d then α else 0, ?_⟩
          have hsum : ∑ k ∈ range (d + 1), C (if k = d then α else 0) * ultrasphericalW ν k =
              C α * ultrasphericalW ν d := by
            rw [Finset.sum_eq_single d (fun k _ hk ↦ by simp [hk])
              (fun hd ↦ absurd (Finset.mem_range.mpr (by omega)) hd)]
            simp
          change P = ∑ k ∈ range (d + 1), C (if k = d then α else 0) * ultrasphericalW ν k
          rw [hsum]
          linear_combination hQ0
        · obtain ⟨M, c', hc'⟩ := ih Q.natDegree hQ_lt Q rfl
          let N := max M (d + 1)
          refine ⟨N, fun k ↦ (if k < M then c' k else 0) + (if k = d then α else 0), ?_⟩
          simp_rw [map_add, add_mul, Finset.sum_add_distrib]
          have h1 : ∑ k ∈ range N, C (if k < M then c' k else 0) * ultrasphericalW ν k = Q := by
            rw [hc']
            refine Finset.sum_subset (Finset.range_mono (le_max_left M (d + 1))) ?_ |>.symm.trans ?_
            · intro k hk1 hk2
              rw [Finset.mem_range, not_lt] at hk2
              simp [not_lt.mpr hk2]
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h]
          have h2 : ∑ k ∈ range N, C (if k = d then α else 0) * ultrasphericalW ν k =
              C α * ultrasphericalW ν d := by
            rw [Finset.sum_eq_single d (fun k _ hk ↦ by simp [hk])
              (fun hd ↦ absurd (Finset.mem_range.mpr
                (lt_of_lt_of_le (Nat.lt_succ_self d) (le_max_right M (d + 1)))) hd)]
            simp
          rw [h1, h2]
          dsimp only [Q]; ring
  refine ⟨N, c, fun y ↦ ?_⟩
  rw [hc, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

private lemma integral_poly_binghamMeasure_eq_poly {ν lam : ℝ} (hν : 0 ≤ ν) (hlam : ν ≤ lam)
    (P : ℝ[X]) :
    ∃ Q : ℝ[X], ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ∫ y, P.eval y ∂binghamMeasure ν lam x = Q.eval x := by
  obtain ⟨N, c, hc⟩ := poly_in_span_ultrasphericalW (ν := ν) (by linarith) P
  refine ⟨∑ k ∈ range N, C (c k) * ultrasphericalW lam k, fun x hx ↦ ?_⟩
  have hint : ∀ k ∈ range N, Integrable (fun y ↦ c k * (ultrasphericalW ν k).eval y)
      (binghamMeasure ν lam x) := fun k _ ↦
    integrable_binghamMeasure_of_continuousOn hμ hlam hx
      ((continuous_const.mul (ultrasphericalW ν k).continuous).continuousOn)
  have hcongr : (fun y : ℝ ↦ P.eval y) =
      fun y ↦ ∑ k ∈ range N, c k * (ultrasphericalW ν k).eval y :=
    funext hc
  rw [hcongr, (integrable_and_integral_finset_sum _ hint).2, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← eval_ultrasphericalW_eq_integral_binghamMeasure hν hlam hx k,
    eval_mul, eval_C]
  where
    hμ := hν

/-- Feller continuity of the Bingham projection kernel on $[-1, 1]$: for $0 \le \nu \le \lambda$
and $g$ continuous on $[-1, 1]$, $x \mapsto \int g(y)\,M_\nu^\lambda(x; \mathrm{d}y)$ is continuous
on $[-1, 1]$. -/
theorem continuousOn_integral_binghamMeasure {ν lam : ℝ} (hν : 0 ≤ ν) (hlam : ν ≤ lam)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ y, g y ∂binghamMeasure ν lam x) (Set.Icc (-1 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg (ε / 3) (by linarith)
  obtain ⟨Q, hQ⟩ := integral_poly_binghamMeasure_eq_poly hν hlam P
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp
    Q.continuous.continuousOn x hx (ε / 3) (by linarith)
  refine ⟨δ, hδ_pos, fun z hz hzx ↦ ?_⟩
  have hbound : ∀ w ∈ Icc (-1 : ℝ) 1,
      |∫ y, g y ∂binghamMeasure ν lam w - ∫ y, P.eval y ∂binghamMeasure ν lam w| ≤ ε / 3 := by
    intro w hw
    have hprob : IsProbabilityMeasure (binghamMeasure ν lam w) :=
      isProbabilityMeasure_binghamMeasure hν hlam hw
    have hae : ∀ᵐ y ∂binghamMeasure ν lam w, y ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact binghamMeasure_compl_Icc hw
    have hg_int := integrable_binghamMeasure_of_continuousOn hν hlam hw hg
    have hP_int := integrable_binghamMeasure_of_continuousOn hν hlam hw P.continuous.continuousOn
    rw [← integral_sub hg_int hP_int]
    refine (norm_integral_le_integral_norm _).trans
      (integral_le_of_ae_le_const (hg_int.sub hP_int).norm ?_)
    filter_upwards [hae] with y hy
    change |g y - P.eval y| ≤ ε / 3
    rw [abs_sub_comm]
    exact (hP y hy).le
  have h1 := hbound z hz
  have h2 := hbound x hx
  rw [abs_sub_comm] at h2
  have hQzx : |Q.eval z - Q.eval x| < ε / 3 := hδ z hz hzx
  rw [← hQ z hz, ← hQ x hx] at hQzx
  rw [Real.dist_eq]
  calc |∫ y, g y ∂binghamMeasure ν lam z - ∫ y, g y ∂binghamMeasure ν lam x|
      ≤ |∫ y, g y ∂binghamMeasure ν lam z - ∫ y, P.eval y ∂binghamMeasure ν lam z| +
        |∫ y, P.eval y ∂binghamMeasure ν lam z - ∫ y, P.eval y ∂binghamMeasure ν lam x| +
        |∫ y, P.eval y ∂binghamMeasure ν lam x - ∫ y, g y ∂binghamMeasure ν lam x| := by
          have h_eq : ∫ y, g y ∂binghamMeasure ν lam z - ∫ y, g y ∂binghamMeasure ν lam x =
              (∫ y, g y ∂binghamMeasure ν lam z - ∫ y, P.eval y ∂binghamMeasure ν lam z) +
                (∫ y, P.eval y ∂binghamMeasure ν lam z - ∫ y, P.eval y ∂binghamMeasure ν lam x) +
                (∫ y, P.eval y ∂binghamMeasure ν lam x - ∫ y, g y ∂binghamMeasure ν lam x) := by
            ring
          rw [h_eq]
          have htri1 := abs_add_le
            ((∫ y, g y ∂binghamMeasure ν lam z - ∫ y, P.eval y ∂binghamMeasure ν lam z) +
              (∫ y, P.eval y ∂binghamMeasure ν lam z - ∫ y, P.eval y ∂binghamMeasure ν lam x))
            (∫ y, P.eval y ∂binghamMeasure ν lam x - ∫ y, g y ∂binghamMeasure ν lam x)
          have htri2 := abs_add_le
            (∫ y, g y ∂binghamMeasure ν lam z - ∫ y, P.eval y ∂binghamMeasure ν lam z)
            (∫ y, P.eval y ∂binghamMeasure ν lam z - ∫ y, P.eval y ∂binghamMeasure ν lam x)
          linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Chapman–Kolmogorov semigroup identity** for the Bingham projection measures on $[-1, 1]$:
for $0 \le \mu \le \nu \le \lambda$, $x \in [-1, 1]$, and $g$ continuous on $[-1, 1]$,
$\int \bigl(\int g(y)\,M_\mu^\nu(z; \mathrm{d}y)\bigr)\,M_\nu^\lambda(x; \mathrm{d}z) =
\int g(y)\,M_\mu^\lambda(x; \mathrm{d}y)$. -/
theorem integral_binghamMeasure_semigroup {μ ν lam x : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν)
    (hνl : ν ≤ lam) (hx : x ∈ Set.Icc (-1 : ℝ) 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    ∫ z, (∫ y, g y ∂binghamMeasure μ ν z) ∂binghamMeasure ν lam x =
      ∫ y, g y ∂binghamMeasure μ lam x := by
  have hpoly : ∀ P : ℝ[X],
      ∫ z, (∫ y, P.eval y ∂binghamMeasure μ ν z) ∂binghamMeasure ν lam x =
        ∫ y, P.eval y ∂binghamMeasure μ lam x := by
    intro P
    obtain ⟨N, c, hc⟩ := poly_in_span_ultrasphericalW (ν := μ) (by linarith) P
    have hP_eq : (fun y : ℝ ↦ P.eval y) =
        fun y ↦ ∑ k ∈ range N, c k * (ultrasphericalW μ k).eval y :=
      funext hc
    have hinner : ∀ z ∈ Icc (-1 : ℝ) 1,
        ∫ y, P.eval y ∂binghamMeasure μ ν z =
          ∑ k ∈ range N, c k * (ultrasphericalW ν k).eval z := fun z hz ↦ by
      have hint : ∀ k ∈ range N, Integrable (fun y ↦ c k * (ultrasphericalW μ k).eval y)
          (binghamMeasure μ ν z) := fun k _ ↦
        integrable_binghamMeasure_of_continuousOn hμ hμν hz
          (continuous_const.mul (ultrasphericalW μ k).continuous).continuousOn
      rw [hP_eq, (integrable_and_integral_finset_sum _ hint).2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, ← eval_ultrasphericalW_eq_integral_binghamMeasure hμ hμν hz k]
    have hae : ∀ᵐ z ∂binghamMeasure ν lam x, z ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact binghamMeasure_compl_Icc hx
    have hLHS : ∫ z, (∫ y, P.eval y ∂binghamMeasure μ ν z) ∂binghamMeasure ν lam x =
        ∫ z, (∑ k ∈ range N, c k * (ultrasphericalW ν k).eval z) ∂binghamMeasure ν lam x := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hz
      exact hinner z hz
    have hint_ν : ∀ k ∈ range N, Integrable (fun z ↦ c k * (ultrasphericalW ν k).eval z)
        (binghamMeasure ν lam x) := fun k _ ↦
      integrable_binghamMeasure_of_continuousOn (le_trans hμ hμν) hνl hx
        (continuous_const.mul (ultrasphericalW ν k).continuous).continuousOn
    have hint_μ : ∀ k ∈ range N, Integrable (fun y ↦ c k * (ultrasphericalW μ k).eval y)
        (binghamMeasure μ lam x) := fun k _ ↦
      integrable_binghamMeasure_of_continuousOn hμ (le_trans hμν hνl) hx
        (continuous_const.mul (ultrasphericalW μ k).continuous).continuousOn
    rw [hLHS, (integrable_and_integral_finset_sum _ hint_ν).2, hP_eq,
      (integrable_and_integral_finset_sum _ hint_μ).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_const_mul,
      ← eval_ultrasphericalW_eq_integral_binghamMeasure (le_trans hμ hμν) hνl hx k,
      ← eval_ultrasphericalW_eq_integral_binghamMeasure hμ (le_trans hμν hνl) hx k]
  refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  · obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg (ε / 3) (by linarith)
    have hprob_xν : IsProbabilityMeasure (binghamMeasure ν lam x) :=
      isProbabilityMeasure_binghamMeasure (le_trans hμ hμν) hνl hx
    have hprob_xμ : IsProbabilityMeasure (binghamMeasure μ lam x) :=
      isProbabilityMeasure_binghamMeasure hμ (le_trans hμν hνl) hx
    have hae_z : ∀ᵐ z ∂binghamMeasure ν lam x, z ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact binghamMeasure_compl_Icc hx
    have hae_y : ∀ᵐ y ∂binghamMeasure μ lam x, y ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact binghamMeasure_compl_Icc hx
    have h1 : ∫ z, (∫ y, g y ∂binghamMeasure μ ν z) ∂binghamMeasure ν lam x -
        ∫ z, (∫ y, P.eval y ∂binghamMeasure μ ν z) ∂binghamMeasure ν lam x ≤ ε / 3 := by
      have hg_out := integrable_binghamMeasure_of_continuousOn (le_trans hμ hμν) hνl hx
        (continuousOn_integral_binghamMeasure hμ hμν hg)
      have hP_out := integrable_binghamMeasure_of_continuousOn (le_trans hμ hμν) hνl hx
        (continuousOn_integral_binghamMeasure hμ hμν P.continuous.continuousOn)
      rw [← integral_sub hg_out hP_out]
      refine integral_le_of_ae_le_const (hg_out.sub hP_out) ?_
      filter_upwards [hae_z] with z hz
      have hprob_z : IsProbabilityMeasure (binghamMeasure μ ν z) :=
        isProbabilityMeasure_binghamMeasure hμ hμν hz
      have hae_zy : ∀ᵐ y ∂binghamMeasure μ ν z, y ∈ Icc (-1 : ℝ) 1 := by
        rw [ae_iff]; exact binghamMeasure_compl_Icc hz
      have hgz := integrable_binghamMeasure_of_continuousOn hμ hμν hz hg
      have hPz := integrable_binghamMeasure_of_continuousOn hμ hμν hz P.continuous.continuousOn
      rw [← integral_sub hgz hPz]
      refine integral_le_of_ae_le_const (hgz.sub hPz) ?_
      filter_upwards [hae_zy] with y hy
      rw [← sub_nonneg]; exact le_trans (by linarith [(abs_sub_lt_iff.mp (hP y hy)).2]) le_rfl
    have h2 : ∫ y, P.eval y ∂binghamMeasure μ lam x -
        ∫ y, g y ∂binghamMeasure μ lam x ≤ ε / 3 := by
      have hgx := integrable_binghamMeasure_of_continuousOn hμ (le_trans hμν hνl) hx hg
      have hPx := integrable_binghamMeasure_of_continuousOn hμ (le_trans hμν hνl) hx
        P.continuous.continuousOn
      rw [← integral_sub hPx hgx]
      refine integral_le_of_ae_le_const (hPx.sub hgx) ?_
      filter_upwards [hae_y] with y hy
      exact (abs_sub_lt_iff.mp (hP y hy)).1.le
    linarith [hpoly P]
  · obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg (ε / 3) (by linarith)
    have hprob_xν : IsProbabilityMeasure (binghamMeasure ν lam x) :=
      isProbabilityMeasure_binghamMeasure (le_trans hμ hμν) hνl hx
    have hprob_xμ : IsProbabilityMeasure (binghamMeasure μ lam x) :=
      isProbabilityMeasure_binghamMeasure hμ (le_trans hμν hνl) hx
    have hae_z : ∀ᵐ z ∂binghamMeasure ν lam x, z ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact binghamMeasure_compl_Icc hx
    have hae_y : ∀ᵐ y ∂binghamMeasure μ lam x, y ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact binghamMeasure_compl_Icc hx
    have h1 : ∫ z, (∫ y, P.eval y ∂binghamMeasure μ ν z) ∂binghamMeasure ν lam x -
        ∫ z, (∫ y, g y ∂binghamMeasure μ ν z) ∂binghamMeasure ν lam x ≤ ε / 3 := by
      have hg_out := integrable_binghamMeasure_of_continuousOn (le_trans hμ hμν) hνl hx
        (continuousOn_integral_binghamMeasure hμ hμν hg)
      have hP_out := integrable_binghamMeasure_of_continuousOn (le_trans hμ hμν) hνl hx
        (continuousOn_integral_binghamMeasure hμ hμν P.continuous.continuousOn)
      rw [← integral_sub hP_out hg_out]
      refine integral_le_of_ae_le_const (hP_out.sub hg_out) ?_
      filter_upwards [hae_z] with z hz
      have hprob_z : IsProbabilityMeasure (binghamMeasure μ ν z) :=
        isProbabilityMeasure_binghamMeasure hμ hμν hz
      have hae_zy : ∀ᵐ y ∂binghamMeasure μ ν z, y ∈ Icc (-1 : ℝ) 1 := by
        rw [ae_iff]; exact binghamMeasure_compl_Icc hz
      have hgz := integrable_binghamMeasure_of_continuousOn hμ hμν hz hg
      have hPz := integrable_binghamMeasure_of_continuousOn hμ hμν hz P.continuous.continuousOn
      rw [← integral_sub hPz hgz]
      refine integral_le_of_ae_le_const (hPz.sub hgz) ?_
      filter_upwards [hae_zy] with y hy
      exact (abs_sub_lt_iff.mp (hP y hy)).1.le
    have h2 : ∫ y, g y ∂binghamMeasure μ lam x -
        ∫ y, P.eval y ∂binghamMeasure μ lam x ≤ ε / 3 := by
      have hgx := integrable_binghamMeasure_of_continuousOn hμ (le_trans hμν hνl) hx hg
      have hPx := integrable_binghamMeasure_of_continuousOn hμ (le_trans hμν hνl) hx
        P.continuous.continuousOn
      rw [← integral_sub hgx hPx]
      refine integral_le_of_ae_le_const (hgx.sub hPx) ?_
      filter_upwards [hae_y] with y hy
      exact (abs_sub_lt_iff.mp (hP y hy)).2.le
    linarith [hpoly P]

/-- The Bingham dimension-walk integral operator mapping $f \in C([-1, 1], \mathbb{R})$ to
$x \mapsto \int_{-1}^1 f(y)\,M_\nu^\lambda(x; \mathrm{d}y)$ for $0 \le \nu \le \lambda$ (and
the identity otherwise). -/
def dimWalkOp (ν lam : ℝ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  if h : 0 ≤ ν ∧ ν ≤ lam then
    ⟨fun x ↦ ∫ y, Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y
        ∂binghamMeasure ν lam (x : ℝ),
      (continuousOn_integral_binghamMeasure h.1 h.2
        (g := Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f)
        (f.continuous.comp
          (continuous_projIcc (h := (by norm_num : (-1 : ℝ) ≤ 1)))).continuousOn).comp_continuous
        continuous_subtype_val (fun x ↦ x.2)⟩
  else f

/-- Evaluation of `dimWalkOp ν lam f` at $x \in [-1, 1]$ when $0 \le \nu \le \lambda$. -/
@[simp]
theorem dimWalkOp_apply {ν lam : ℝ} (hν : 0 ≤ ν) (hlam : ν ≤ lam)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (x : Set.Icc (-1 : ℝ) 1) :
    dimWalkOp ν lam f x =
      ∫ y, Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y ∂binghamMeasure ν lam (x : ℝ) := by
  simp only [dimWalkOp, hν, hlam, and_self, ↓reduceDIte]; rfl

/-- Pointwise $\mathbb{R} \to \mathbb{R}$ form of the dimension-walk series theorem: for
$0 \le \nu \le \lambda$, a probability law $(a_n)$, and $g(y) = \sum_{n=0}^\infty a_n W_n^\nu(y)$
on $[-1, 1]$, we have $\sum_{n=0}^\infty a_n W_n^\lambda(x) =
\int g(y)\,M_\nu^\lambda(x; \mathrm{d}y)$
for all $x \in [-1, 1]$. -/
theorem integral_binghamMeasure_mixture {ν lam : ℝ} (hν : 0 ≤ ν) (hlam : ν ≤ lam)
    {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : HasSum a 1)
    {g : ℝ → ℝ} (hg : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun n ↦ a n * (ultrasphericalW ν n).eval y) (g y))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n ↦ a n * (ultrasphericalW lam n).eval x)
      (∫ y, g y ∂binghamMeasure ν lam x) := by
  have hprob : IsProbabilityMeasure (binghamMeasure ν lam x) :=
    isProbabilityMeasure_binghamMeasure hν hlam hx
  have hae : ∀ᵐ y ∂binghamMeasure ν lam x, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact binghamMeasure_compl_Icc hx
  let F : ℕ → ℝ → ℝ := fun n y ↦ a n * (ultrasphericalW ν n).eval y
  let bnd : ℕ → ℝ → ℝ := fun n _ ↦ a n
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (binghamMeasure ν lam x) := fun n ↦
    (continuous_const.mul (ultrasphericalW ν n).continuous).aestronglyMeasurable
  have hF_le : ∀ n : ℕ, ∀ᵐ y ∂binghamMeasure ν lam x, ‖F n y‖ ≤ bnd n y := fun n ↦ by
    filter_upwards [hae] with y hy
    dsimp only [F, bnd]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn n)]
    exact mul_le_of_le_one_right (ha_nn n) (abs_eval_ultrasphericalW_le_one hν n hy)
  have hF_lim : ∀ᵐ y ∂binghamMeasure ν lam x, HasSum (fun n ↦ F n y) (g y) := by
    filter_upwards [hae] with y hy; exact hg y hy
  have hdom := hasSum_integral_of_dominated_convergence bnd hF_meas hF_le
    (Eventually.of_forall fun _ ↦ ha_sum.summable)
    (integrable_const (∑' n, a n)) hF_lim
  refine hdom.congr_fun fun n ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, ← eval_ultrasphericalW_eq_integral_binghamMeasure hν hlam hx n]

/-- **Dimension walks theorem** (`HasSum` form, Theorem 4.1): if $0 \le \nu \le \lambda$
and $f(x) = \sum_{n=0}^\infty a_n W_n^\nu(x)$ with $a_n \ge 0$ and $\sum a_n = 1$, then
$(\mathrm{dimWalkOp}\,\nu\,\lambda\,f)(x) = \sum_{n=0}^\infty a_n W_n^\lambda(x)$. -/
theorem hasSum_dimWalkOp {ν lam : ℝ} (hν : 0 ≤ ν) (hlam : ν ≤ lam)
    {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : HasSum a 1)
    {f : C(Set.Icc (-1 : ℝ) 1, ℝ)}
    (hf : ∀ x : Set.Icc (-1 : ℝ) 1,
      HasSum (fun n ↦ a n * (ultrasphericalW ν n).eval (x : ℝ)) (f x))
    (x : Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n ↦ a n * (ultrasphericalW lam n).eval (x : ℝ)) (dimWalkOp ν lam f x) := by
  rw [dimWalkOp_apply hν hlam f x]
  refine integral_binghamMeasure_mixture hν hlam ha_nn ha_sum (fun y hy ↦ ?_) x.2
  have hext : Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y = f ⟨y, hy⟩ :=
    Set.IccExtend_of_mem (by norm_num) f hy
  rw [hext]
  exact hf ⟨y, hy⟩

/-- `tsum` form of the dimension walks theorem. -/
theorem dimWalkOp_eq_tsum {ν lam : ℝ} (hν : 0 ≤ ν) (hlam : ν ≤ lam)
    {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : HasSum a 1)
    {f : C(Set.Icc (-1 : ℝ) 1, ℝ)}
    (hf : ∀ x : Set.Icc (-1 : ℝ) 1,
      HasSum (fun n ↦ a n * (ultrasphericalW ν n).eval (x : ℝ)) (f x))
    (x : Set.Icc (-1 : ℝ) 1) :
    dimWalkOp ν lam f x = ∑' n : ℕ, a n * (ultrasphericalW lam n).eval (x : ℝ) :=
  (hasSum_dimWalkOp hν hlam ha_nn ha_sum hf x).tsum_eq.symm

/-- `dimWalkOp ν lam` maps $\mathcal{P}_\nu$ into $\mathcal{P}_\lambda$ for
$0 \le \nu \le \lambda$. -/
theorem dimWalkOp_mem_schoenbergClass {ν lam : ℝ} (hν : 0 ≤ ν) (hlam : ν ≤ lam)
    {f : C(Set.Icc (-1 : ℝ) 1, ℝ)} (hf : f ∈ schoenbergClass ν) :
    dimWalkOp ν lam f ∈ schoenbergClass lam := by
  obtain ⟨a, ha_nn, ha_sum, hfa⟩ := hf
  exact ⟨a, ha_nn, ha_sum, fun x ↦ hasSum_dimWalkOp hν hlam ha_nn ha_sum hfa x⟩

/-- Identity law for the dimension-walk semigroup: `dimWalkOp ν ν f = f` for $0 \le \nu$. -/
theorem dimWalkOp_self {ν : ℝ} (hν : 0 ≤ ν) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    dimWalkOp ν ν f = f := by
  ext x
  rw [dimWalkOp_apply hν le_rfl f x, binghamMeasure_self, integral_dirac,
    Set.IccExtend_of_mem (by norm_num) f x.2]

/-- **Semigroup property** of the dimension-walk operator (Corollary 4.2): for
$0 \le \mu \le \nu \le \lambda$ and every $f \in C([-1, 1], \mathbb{R})$,
`dimWalkOp ν lam (dimWalkOp μ ν f) = dimWalkOp μ lam f`. -/
theorem dimWalkOp_comp {μ ν lam : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν) (hνl : ν ≤ lam)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    dimWalkOp ν lam (dimWalkOp μ ν f) = dimWalkOp μ lam f := by
  ext x
  rw [dimWalkOp_apply (le_trans hμ hμν) hνl, dimWalkOp_apply hμ (le_trans hμν hνl) f x]
  have hcongr : ∫ z, Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (dimWalkOp μ ν f) z
        ∂binghamMeasure ν lam (x : ℝ) =
      ∫ z, (∫ y, Set.IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f y ∂binghamMeasure μ ν z)
        ∂binghamMeasure ν lam (x : ℝ) := by
    have hae : ∀ᵐ z ∂binghamMeasure ν lam (x : ℝ), z ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact binghamMeasure_compl_Icc x.2
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [Set.IccExtend_of_mem (by norm_num) (dimWalkOp μ ν f) hz, dimWalkOp_apply hμ hμν f ⟨z, hz⟩]
  rw [hcongr]
  exact integral_binghamMeasure_semigroup hμ hμν hνl x.2
    (f.continuous.comp (continuous_projIcc (h := (by norm_num : (-1 : ℝ) ≤ 1)))).continuousOn

/-! ### 3. Monotonicity and Continuity of the Schoenberg Classes -/

private lemma exists_convex_ultrasphericalW_of_le {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν) (n : ℕ) :
    ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k > n, c k = 0) ∧
      (∑ k ∈ range (n + 1), c k = 1) ∧
      ∀ x : ℝ, (ultrasphericalW ν n).eval x =
        ∑ k ∈ range (n + 1), c k * (ultrasphericalW μ k).eval x := by
  rcases hμν.eq_or_lt with rfl | hlt
  · refine ⟨fun k ↦ if k = n then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
      fun k hk ↦ by simp [hk.ne'], by simp, fun x ↦ by simp⟩
  · rcases hμ.eq_or_lt with rfl | hμ_pos
    · have hc_pos : 0 < (Polynomial.gegenbauerPoly ℝ ν n).eval 1 :=
        Polynomial.eval_one_gegenbauerPoly_pos hlt n
      let a : ℕ → ℝ := fun k ↦
        Ring.choose ((k : ℝ) + ν - 1) k *
          Ring.choose (((n - k : ℕ) : ℝ) + ν - 1) (n - k) /
          (Polynomial.gegenbauerPoly ℝ ν n).eval 1
      have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by
        dsimp only [a]
        have hν2 : 0 < ν / 2 := half_pos hlt
        have h1 : 0 ≤ Ring.choose ((k : ℝ) + ν - 1) k := by
          rw [show (k : ℝ) + ν - 1 = (k : ℝ) + 2 * (ν / 2) - 1 by ring,
            ← Polynomial.eval_one_gegenbauerPoly ℝ (ν / 2) k]
          exact (Polynomial.eval_one_gegenbauerPoly_pos hν2 k).le
        have h2 : 0 ≤ Ring.choose (((n - k : ℕ) : ℝ) + ν - 1) (n - k) := by
          rw [show (((n - k : ℕ) : ℝ) + ν - 1) = (((n - k : ℕ) : ℝ) + 2 * (ν / 2) - 1) by ring,
            ← Polynomial.eval_one_gegenbauerPoly ℝ (ν / 2) (n - k)]
          exact (Polynomial.eval_one_gegenbauerPoly_pos hν2 (n - k)).le
        exact div_nonneg (mul_nonneg h1 h2) hc_pos.le
      let c : ℕ → ℝ := fun m ↦
        ∑ k ∈ range (n + 1), if (n : ℤ) - 2 * (k : ℤ) = (m : ℤ) ∨
          (n : ℤ) - 2 * (k : ℤ) = -(m : ℤ) then a k else 0
      have hc_nn : ∀ m, 0 ≤ c m := fun m ↦
        Finset.sum_nonneg fun k _ ↦ by split_ifs; exacts [ha_nn k, le_rfl]
      have hc_zero : ∀ m > n, c m = 0 := fun m hm ↦ Finset.sum_eq_zero fun k hk ↦ by
        have hkn := Finset.mem_range.mp hk
        rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      have hc_eval : ∀ θ : ℝ, (ultrasphericalW ν n).eval (Real.cos θ) =
          ∑ m ∈ range (n + 1), c m * (ultrasphericalW 0 m).eval (Real.cos θ) := by
        intro θ
        rw [eval_ultrasphericalW_eq_div_gegenbauerPoly hlt n (Real.cos θ),
          Polynomial.gegenbauerPoly_eval_cos_eq_sum ν n θ, Finset.sum_div]
        have h_term : ∑ k ∈ range (n + 1),
              a k * Real.cos (((n : ℤ) - 2 * (k : ℤ)) * θ) =
            ∑ m ∈ range (n + 1), c m * (ultrasphericalW 0 m).eval (Real.cos θ) := by
          simp_rw [c, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn := Finset.mem_range.mp hk
          set m₀ := Int.natAbs ((n : ℤ) - 2 * (k : ℤ))
          have hm₀_le : m₀ ≤ n := by omega
          have hcos_eq : Real.cos (((n : ℤ) - 2 * (k : ℤ)) * θ) =
              (ultrasphericalW 0 m₀).eval (Real.cos θ) := by
            rw [eval_cos_ultrasphericalW_zero]
            rcases le_or_gt (0 : ℤ) ((n : ℤ) - 2 * (k : ℤ)) with hnonneg | hneg
            · rw [show (((n : ℤ) : ℝ) - 2 * ((k : ℤ) : ℝ)) = (m₀ : ℝ) by
                exact_mod_cast (by omega : (n : ℤ) - 2 * k = m₀)]
            · rw [show (((n : ℤ) : ℝ) - 2 * ((k : ℤ) : ℝ)) = -(m₀ : ℝ) by
                exact_mod_cast (by omega : (n : ℤ) - 2 * k = -m₀),
                neg_mul, Real.cos_neg]
          rw [hcos_eq, Finset.sum_eq_single m₀]
          · have hcond : (n : ℤ) - 2 * (k : ℤ) = (m₀ : ℤ) ∨
                (n : ℤ) - 2 * (k : ℤ) = -(m₀ : ℤ) := by omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
          · intro m _ hm
            rw [ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
          · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
        dsimp only [a] at h_term
        rw [← h_term]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hc_poly : ultrasphericalW ν n = ∑ m ∈ range (n + 1), C (c m) * ultrasphericalW 0 m := by
        set D := ultrasphericalW ν n - ∑ m ∈ range (n + 1), C (c m) * ultrasphericalW 0 m
        by_contra hne
        have hfin : (Icc (-1 : ℝ) 1).Finite := by
          refine (D.roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne)]
          change D.eval x = 0
          dsimp only [D]
          rw [eval_sub, eval_finsetSum, ← Real.cos_arccos hx.1 hx.2, hc_eval (Real.arccos x)]
          simp only [eval_mul, eval_C, sub_self]
        exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)) hfin
      refine ⟨c, hc_nn, hc_zero, ?_, fun x ↦ ?_⟩
      · have h1 := congrArg (Polynomial.eval (1 : ℝ)) hc_poly
        rw [eval_one_ultrasphericalW (by linarith), eval_finsetSum] at h1
        simpa only [eval_mul, eval_C, eval_one_ultrasphericalW (by norm_num : (-1 / 2 : ℝ) < 0),
          mul_one] using h1.symm
      · have hx := congrArg (Polynomial.eval x) hc_poly
        simpa only [eval_finsetSum, eval_mul, eval_C] using hx
    · obtain ⟨N, c₀, hc₀⟩ := poly_in_span_ultrasphericalW (ν := μ) (by linarith)
        (ultrasphericalW ν n)
      have hW_poly : ultrasphericalW ν n = ∑ k ∈ range N, C (c₀ k) * ultrasphericalW μ k := by
        set D := ultrasphericalW ν n - ∑ k ∈ range N, C (c₀ k) * ultrasphericalW μ k
        by_contra hne
        have hfin : (Set.univ : Set ℝ).Finite := by
          refine (D.roots.toFinset.finite_toSet).subset fun x _ ↦ ?_
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne)]
          change D.eval x = 0
          dsimp only [D]
          rw [eval_sub, eval_finsetSum, hc₀ x]
          simp only [eval_mul, eval_C, sub_self]
        exact Set.infinite_univ hfin
      let c : ℕ → ℝ := fun k ↦
        if k ≤ n then
          ultrasphericalWeight μ k *
            ∫ t, (ultrasphericalW ν n).eval t * (ultrasphericalW μ k).eval t
              ∂ultrasphericalMeasure μ
        else 0
      have hc_nn : ∀ k, 0 ≤ c k := by
        intro k
        dsimp only [c]
        split_ifs with hkn
        · refine mul_nonneg (ultrasphericalWeight_pos hμ_pos k).le ?_
          have hν_pos : 0 < ν := lt_trans hμ_pos hlt
          simp_rw [eval_ultrasphericalW_eq_div_gegenbauerPoly hν_pos n,
            eval_ultrasphericalW_eq_div_gegenbauerPoly hμ_pos k]
          rw [integral_ultrasphericalMeasure_eq_intervalIntegral (by linarith)]
          have hcongr : ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ (μ - 1 / 2) *
                ((gegenbauerPoly ℝ ν n).eval y / (gegenbauerPoly ℝ ν n).eval 1 *
                  ((gegenbauerPoly ℝ μ k).eval y / (gegenbauerPoly ℝ μ k).eval 1)) =
              ((gegenbauerPoly ℝ ν n).eval 1 * (gegenbauerPoly ℝ μ k).eval 1)⁻¹ *
                ∫ y in (-1 : ℝ)..1, (gegenbauerPoly ℝ ν n).eval y *
                  (gegenbauerPoly ℝ μ k).eval y * (1 - y ^ 2) ^ (μ - 1 / 2) := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun y _ ↦ by ring
          rw [hcongr,
            Polynomial.integral_gegenbauerPoly_mul_gegenbauerPoly_weight hν_pos hμ_pos hkn]
          have hκ : 0 ≤ Real.Gamma (μ + 1) / (Real.sqrt Real.pi * Real.Gamma (μ + 1 / 2)) := by
            have := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1)
            have := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1 / 2)
            positivity
          have hc1 : 0 < (gegenbauerPoly ℝ ν n).eval 1 * (gegenbauerPoly ℝ μ k).eval 1 :=
            mul_pos (Polynomial.eval_one_gegenbauerPoly_pos hν_pos n)
              (Polynomial.eval_one_gegenbauerPoly_pos hμ_pos k)
          have hfac : 0 ≤ Real.Gamma (μ + 1 / 2) * Real.Gamma ((k : ℝ) + 2 * μ) /
                ((k ! : ℝ) * Real.Gamma (2 * μ) * Real.Gamma ((k : ℝ) + μ + 1 / 2)) *
              (Real.Gamma (ν + k) / Real.Gamma ν) := by
            have := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1 / 2)
            have := Real.Gamma_pos_of_pos
              (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < (k : ℝ) + 2 * μ)
            have := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * μ)
            have := Real.Gamma_pos_of_pos
              (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < (k : ℝ) + μ + 1 / 2)
            have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < ν + k)
            have := Real.Gamma_pos_of_pos hν_pos
            positivity
          have hint_nn : 0 ≤ ∫ t in (-1 : ℝ)..1,
              (gegenbauerPoly ℝ (ν + k) (n - k)).eval t *
                (1 - t ^ 2) ^ ((k : ℝ) + μ - 1 / 2) := by
            set α := ν + k
            set β := μ + k
            have hα : 0 < α := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have hβ : 0 < β := by linarith [Nat.cast_nonneg (α := ℝ) k]
            rw [show (k : ℝ) + μ - 1 / 2 = β - 1 / 2 by ring]
            have hrew : ∀ t : ℝ,
                (gegenbauerPoly ℝ α (n - k)).eval t * (1 - t ^ 2) ^ (β - 1 / 2) =
                  (1 - t ^ 2) ^ ((β + 1 / 2) - 1) * (gegenbauerPoly ℝ α (n - k)).eval t :=
              fun t ↦ by rw [show β - 1 / 2 = (β + 1 / 2) - 1 by ring, mul_comm]
            simp_rw [hrew]
            rcases Nat.even_or_odd (n - k) with ⟨m, hm⟩ | ⟨m, hm⟩
            · have hm' : n - k = 2 * m := by omega
              rw [hm', ← integral_cos_mul_sin_rpow_eq_intervalIntegral
                (μ := β + 1 / 2) (fun t ↦ (gegenbauerPoly ℝ α (2 * m)).eval t)]
              rw [Polynomial.integral_gegenbauerPoly_cos_mul_sin_rpow_even α
                (by linarith : 0 < β + 1 / 2) m]
              have hdiff_exp : α - (β + 1 / 2) + 1 / 2 = ν - μ := by
                dsimp only [α, β]; ring
              rw [hdiff_exp]
              have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < β + 1 / 2)
              have hG2 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
              have hG3 := Real.Gamma_pos_of_pos (by linarith : 0 < (β + 1 / 2) + 1 / 2)
              have hpoch_nn : ∀ (x : ℝ) (r : ℕ), 0 ≤ x → 0 ≤ (ascPochhammer ℝ r).eval x := by
                intro x r hx
                induction r with
                | zero => simp
                | succ r ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)
              have hp1 : 0 ≤ (ascPochhammer ℝ m).eval α := hpoch_nn α m hα.le
              have hp2 : 0 ≤ (ascPochhammer ℝ m).eval (ν - μ) :=
                hpoch_nn (ν - μ) m (sub_pos.mpr hlt).le
              have hp3 : 0 < (ascPochhammer ℝ m).eval ((β + 1 / 2) + 1 / 2) := by
                have : 0 ≤ (ascPochhammer ℝ m).eval ((β + 1 / 2) + 1 / 2) :=
                  hpoch_nn _ m (by linarith)
                refine lt_of_le_of_ne this (Ne.symm ?_)
                rw [Ne, ascPochhammer_eval_eq_zero_iff]
                rintro ⟨r, _, hr⟩; linarith [Nat.cast_nonneg (α := ℝ) r]
              positivity
            · have hm' : n - k = 2 * m + 1 := by omega
              rw [hm', ← integral_cos_mul_sin_rpow_eq_intervalIntegral
                (μ := β + 1 / 2) (fun t ↦ (gegenbauerPoly ℝ α (2 * m + 1)).eval t)]
              rw [Polynomial.integral_gegenbauerPoly_cos_mul_sin_rpow_odd α (β + 1 / 2) m]
          exact mul_nonneg hκ (mul_nonneg (inv_nonneg.mpr hc1.le) (mul_nonneg hfac hint_nn))
        · rfl
      have hc0_eq : ∀ k, c k = if k < N then c₀ k else 0 := by
        intro k
        have hint : ∀ j ∈ range N, Integrable
            (fun t ↦ c₀ j * ((ultrasphericalW μ j).eval t * (ultrasphericalW μ k).eval t))
            (ultrasphericalMeasure μ) := fun j _ ↦
          integrable_ultrasphericalMeasure_of_continuousOn (by linarith)
            ((continuous_const.mul ((ultrasphericalW μ j).continuous.mul
              (ultrasphericalW μ k).continuous)).continuousOn)
        have hcongr : (fun t ↦ (ultrasphericalW ν n).eval t * (ultrasphericalW μ k).eval t) =
            fun t ↦ ∑ j ∈ range N, c₀ j *
              ((ultrasphericalW μ j).eval t * (ultrasphericalW μ k).eval t) := by
          ext t; rw [hc₀ t, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have horth : ∫ t, (ultrasphericalW ν n).eval t * (ultrasphericalW μ k).eval t
              ∂ultrasphericalMeasure μ =
            if k < N then c₀ k * (ultrasphericalWeight μ k)⁻¹ else 0 := by
          rw [hcongr, (integrable_and_integral_finset_sum _ hint).2]
          simp_rw [integral_const_mul, integral_ultrasphericalW_mul hμ_pos _ k]
          by_cases hkN : k < N
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkN h,
              Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
              (fun hk ↦ absurd (Finset.mem_range.mpr hkN) hk)]
            simp
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkN]
            exact Finset.sum_eq_zero fun j hj ↦ by
              have hjk : j ≠ k := fun h ↦ hkN (h ▸ Finset.mem_range.mp hj)
              simp [hjk]
        have hk_vanish : ¬ k ≤ n →
            ∫ t, (ultrasphericalW ν n).eval t * (ultrasphericalW μ k).eval t
              ∂ultrasphericalMeasure μ = 0 := by
          intro hkn
          have hnk : n < k := not_le.mp hkn
          have hν_pos : 0 < ν := lt_trans hμ_pos hlt
          simp_rw [eval_ultrasphericalW_eq_div_gegenbauerPoly hν_pos n,
            eval_ultrasphericalW_eq_div_gegenbauerPoly hμ_pos k]
          rw [integral_ultrasphericalMeasure_eq_intervalIntegral (by linarith)]
          have hcongr' : ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ (μ - 1 / 2) *
                ((gegenbauerPoly ℝ ν n).eval y / (gegenbauerPoly ℝ ν n).eval 1 *
                  ((gegenbauerPoly ℝ μ k).eval y / (gegenbauerPoly ℝ μ k).eval 1)) =
              ((gegenbauerPoly ℝ ν n).eval 1 * (gegenbauerPoly ℝ μ k).eval 1)⁻¹ *
                ∫ y in (-1 : ℝ)..1, (gegenbauerPoly ℝ ν n).eval y *
                  (gegenbauerPoly ℝ μ k).eval y * (1 - y ^ 2) ^ (μ - 1 / 2) := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun y _ ↦ by ring
          rw [hcongr',
            Polynomial.integral_gegenbauerPoly_mul_gegenbauerPoly_weight_of_lt ν hμ_pos hnk]
          simp
        dsimp only [c]
        by_cases hkn : k ≤ n <;> by_cases hkN : k < N
        · simp only [hkn, hkN, ↓reduceIte]
          rw [horth, ite_eq_left_iff.mpr fun h ↦ absurd hkN h, ← mul_assoc,
            mul_right_comm (ultrasphericalWeight μ k) (c₀ k),
            mul_inv_cancel₀ (ultrasphericalWeight_pos hμ_pos k).ne', one_mul]
        · simp only [hkn, hkN, ↓reduceIte]
          rw [horth, ite_eq_right_iff.mpr fun h ↦ absurd h hkN, mul_zero]
        · simp only [hkn, hkN, ↓reduceIte]
          have hv := hk_vanish hkn
          rw [horth, ite_eq_left_iff.mpr fun h ↦ absurd hkN h] at hv
          have hden : (ultrasphericalWeight μ k)⁻¹ ≠ 0 :=
            inv_ne_zero (ultrasphericalWeight_pos hμ_pos k).ne'
          exact ((mul_eq_zero.mp hv).resolve_right hden).symm
        · simp only [hkn, hkN, ↓reduceIte]
      have hc_eval : ∀ x : ℝ, (ultrasphericalW ν n).eval x =
          ∑ k ∈ range (n + 1), c k * (ultrasphericalW μ k).eval x := by
        intro x
        rw [hc₀ x]
        have heq_sum : ∑ k ∈ range N, c₀ k * (ultrasphericalW μ k).eval x =
            ∑ k ∈ range (max N (n + 1)), c k * (ultrasphericalW μ k).eval x := by
          rw [← Finset.sum_subset (Finset.range_mono (le_max_left N (n + 1)))]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [hc0_eq k, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h]
          · intro k _ hkN
            rw [Finset.mem_range, not_lt] at hkN
            rw [hc0_eq k, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hkN), zero_mul]
        rw [heq_sum, ← Finset.sum_subset (Finset.range_mono (le_max_right N (n + 1)))]
        intro k _ hkn
        rw [Finset.mem_range, not_lt] at hkn
        dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hkn), zero_mul]
      refine ⟨c, hc_nn, fun k hk ↦ by
        dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk)], ?_, hc_eval⟩
      have h1 := (hc_eval 1).symm
      rw [eval_one_ultrasphericalW (by linarith : -1 / 2 < ν)] at h1
      simp_rw [eval_one_ultrasphericalW (by linarith : -1 / 2 < μ), mul_one] at h1
      exact h1
where
  integral_cos_mul_sin_rpow_eq_intervalIntegral {μ : ℝ} (g : ℝ → ℝ) :
      ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1) =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1) * g t := by
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
      (g := fun t ↦ (1 - t ^ 2) ^ (μ - 1) * g t) Real.continuous_cos.continuousOn
      (fun θ _ ↦ Real.hasDerivAt_cos θ)
      (fun θ hθ ↦ by
        rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
        exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
    rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
    dsimp only [Function.comp_apply] at hsub
    have hneg : ∫ θ in (0 : ℝ)..Real.pi,
          ((1 - Real.cos θ ^ 2) ^ (μ - 1) * g (Real.cos θ)) * (-Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ θ ∂volume, θ ≠ Real.pi by rw [ae_iff]; simp] with θ hθpi hθ
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hθpi)
      have hrp : (1 - Real.cos θ ^ 2) ^ (μ - 1) * Real.sin θ = (Real.sin θ) ^ (2 * μ - 1) := by
        rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
          ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin.le]
        conv_lhs => rhs; rw [← Real.rpow_one (Real.sin θ)]
        rw [← Real.rpow_add hsin]; congr 1; push_cast; ring
      linear_combination -g (Real.cos θ) * hrp
    linarith

/-- **Monotonicity of Schoenberg classes**: $\mathcal{P}_\nu \subseteq \mathcal{P}_\mu$ whenever
$0 \le \mu \le \nu$. -/
theorem schoenbergClass_antitone {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν) :
    schoenbergClass ν ⊆ schoenbergClass μ := by
  intro f ⟨a, ha_nn, ha_sum, hfa⟩
  have hc : ∀ n : ℕ, ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k > n, c k = 0) ∧
      (∑ k ∈ range (n + 1), c k = 1) ∧
      ∀ x : ℝ, (ultrasphericalW ν n).eval x =
        ∑ k ∈ range (n + 1), c k * (ultrasphericalW μ k).eval x :=
    fun n ↦ exists_convex_ultrasphericalW_of_le hμ hμν n
  choose c hc_nn hc_zero hc_sum hc_eval using hc
  let b : ℕ → ℝ := fun k ↦ ∑' n : ℕ, a n * c n k
  have hrow_sum : ∀ n, HasSum (fun k ↦ a n * c n k) (a n) := fun n ↦ by
    have hfin : ∑ k ∈ range (n + 1), a n * c n k = a n := by
      rw [← Finset.mul_sum, hc_sum n, mul_one]
    have hs : HasSum (fun k ↦ a n * c n k) (∑ k ∈ range (n + 1), a n * c n k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        rw [hc_zero n k (not_lt.mp (Finset.mem_range.not.mp hk)), mul_zero]
    rwa [hfin] at hs
  have hprod_summable : Summable (fun p : ℕ × ℕ ↦ a p.1 * c p.1 p.2) := by
    rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (ha_nn p.1) (hc_nn p.1 p.2))]
    refine ⟨fun n ↦ (hrow_sum n).summable, ?_⟩
    exact ha_sum.summable.congr fun n ↦ (hrow_sum n).tsum_eq.symm
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ tsum_nonneg fun n ↦ mul_nonneg (ha_nn n) (hc_nn n k)
  have hprod_hasSum : HasSum (fun p : ℕ × ℕ ↦ a p.1 * c p.1 p.2) 1 := by
    have hs := HasSum.sigma_of_hasSum (f := fun p : Σ _ : ℕ, ℕ ↦ a p.1 * c p.1 p.2)
      ha_sum (fun n ↦ hrow_sum n)
      ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hprod_summable)
    exact (Equiv.sigmaEquivProd ℕ ℕ).symm.hasSum_iff.mpr hs
  have hb_sum : HasSum b 1 := by
    have hswap : HasSum (fun p : ℕ × ℕ ↦ a p.2 * c p.2 p.1) 1 :=
      (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hprod_hasSum
    exact hswap.prod_fiberwise fun k ↦ by
      have hk_sum : Summable (fun n ↦ a n * c n k) :=
        hprod_summable.comp_injective (i := fun n : ℕ ↦ (n, k))
          fun _ _ h ↦ (Prod.ext_iff.mp h).1
      exact hk_sum.hasSum
  refine ⟨b, hb_nn, hb_sum, fun x ↦ ?_⟩
  have hterm_abs : Summable
      (fun p : ℕ × ℕ ↦ ‖a p.1 * c p.1 p.2 * (ultrasphericalW μ p.2).eval (x : ℝ)‖) := by
    refine hprod_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (ha_nn p.1), abs_of_nonneg (hc_nn p.1 p.2)]
    exact mul_le_of_le_one_right (mul_nonneg (ha_nn p.1) (hc_nn p.1 p.2))
      (abs_eval_ultrasphericalW_le_one hμ p.2 x.2)
  have hterm_summable : Summable
      (fun p : ℕ × ℕ ↦ a p.1 * c p.1 p.2 * (ultrasphericalW μ p.2).eval (x : ℝ)) :=
    hterm_abs.of_norm
  have hrow_x : ∀ n, HasSum (fun k ↦ a n * c n k * (ultrasphericalW μ k).eval (x : ℝ))
      (a n * (ultrasphericalW ν n).eval (x : ℝ)) := fun n ↦ by
    have hfin : ∑ k ∈ range (n + 1), a n * c n k * (ultrasphericalW μ k).eval (x : ℝ) =
        a n * (ultrasphericalW ν n).eval (x : ℝ) := by
      rw [hc_eval n (x : ℝ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hs : HasSum (fun k ↦ a n * c n k * (ultrasphericalW μ k).eval (x : ℝ))
        (∑ k ∈ range (n + 1), a n * c n k * (ultrasphericalW μ k).eval (x : ℝ)) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        rw [hc_zero n k (not_lt.mp (Finset.mem_range.not.mp hk)), mul_zero, zero_mul]
    rwa [hfin] at hs
  have hprod_x : HasSum
      (fun p : ℕ × ℕ ↦ a p.1 * c p.1 p.2 * (ultrasphericalW μ p.2).eval (x : ℝ)) (f x) := by
    have hs := HasSum.sigma_of_hasSum
      (f := fun p : Σ _ : ℕ, ℕ ↦ a p.1 * c p.1 p.2 * (ultrasphericalW μ p.2).eval (x : ℝ))
      (hfa x) hrow_x ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hterm_summable)
    exact (Equiv.sigmaEquivProd ℕ ℕ).symm.hasSum_iff.mpr hs
  have hswap_x : HasSum
      (fun p : ℕ × ℕ ↦ a p.2 * c p.2 p.1 * (ultrasphericalW μ p.1).eval (x : ℝ)) (f x) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hprod_x
  refine hswap_x.prod_fiberwise fun k ↦ ?_
  have hk_sum : Summable (fun n ↦ a n * c n k) :=
    hprod_summable.comp_injective (i := fun n : ℕ ↦ (n, k))
      fun _ _ h ↦ (Prod.ext_iff.mp h).1
  exact (hk_sum.hasSum.mul_right ((ultrasphericalW μ k).eval (x : ℝ))).congr_fun fun n ↦ rfl


end Papers.arxiv_2101_11809

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demi Allen, Baowei Wang, "A note on
   weighted simultaneous Diophantine approximation on manifolds", arXiv:2103.06822
   (arXiv:2103.06822v1), https://arxiv.org/abs/2103.06822, DOI:
   https://doi.org/10.5802/jtnb.1263. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.NumberTheory.GeometryOfNumbers.LinearForms

/-!
# Dirichlet-Type Weighted Simultaneous Approximation on $C^2$ Manifolds

This module formalizes Section 3.1 of Demi Allen and Baowei Wang,
*A note on weighted simultaneous Diophantine approximation on manifolds* (`arXiv:2103.06822v1`),
under standard Lean axioms.

Given an open domain $U \subseteq \mathbb{R}^d$ ($d \ge 1$) and a $C^2$ map
$f : U \to \mathbb{R}^m$ parametrizing a Monge manifold
$\mathcal{M} = \{(x, f(x)) : x \in U\} \subseteq \mathbb{R}^{d+m}$, together with positive weight
exponents $\tau \in \mathbb{R}_{>0}^{d+m}$ satisfying $\sum_{j=1}^m \tau_{d+j} < 1$ and auxiliary
exponents $a \in \mathbb{R}_{>1}^d$ satisfying
$\sum_{i=1}^d (a_i - 1) + \sum_{j=1}^m \tau_{d+j} = 1$, we establish:

1. A mixed strict/non-strict version of Minkowski's theorem for systems of linear forms
   (`exists_ne_zero_int_abs_sum_mul_lt_and_le`), producing a nonzero integer point where the first
   $n$ linear forms satisfy strict bounds and the final form satisfies a non-strict bound whenever
   $|\det A| \le \prod_k b_k$.
2. Uniform first- and second-derivative bounds on compact closed thickenings and closed balls in
   $U$, together with a coordinatewise second-order Taylor remainder estimate on convex subsets
   (`exists_cthickening_contDiffOn_two_bounds`, `exists_closedBall_contDiffOn_two_bounds`,
   `abs_sub_fderiv_coord_le_of_contDiffOn_two`).
3. The finite-scale and infinite-scale Dirichlet-type rational approximation theorems on $C^2$
   Monge manifolds (`exists_dirichlet_manifold_approx`, `infinite_dirichlet_manifold_approx`).

## Main declarations

* `Papers.«arxiv-2103.06822».exists_ne_zero_int_abs_sum_mul_lt_and_le`: Minkowski's linear forms
  theorem with strict inequalities in the first $n$ coordinates and a non-strict inequality in the
  last coordinate.
* `Papers.«arxiv-2103.06822».abs_sub_fderiv_coord_le_of_contDiffOn_two`: coordinatewise quadratic
  Taylor remainder bound $|f_j(y) - f_j(x) - (Df(x)(y - x))_j| \le \frac{C}{2} \|y - x\|^2$ on a
  convex subset $K \subseteq U$.
* `Papers.«arxiv-2103.06822».exists_cthickening_contDiffOn_two_bounds`: existence of a compact
  convex closed $\delta$-thickening inside $U$ with uniform bounds on $\|Df\|$ and $\|D^2 f\|$.
* `Papers.«arxiv-2103.06822».exists_closedBall_contDiffOn_two_bounds`: existence of a closed ball
  around $x \in U$ inside $U$ with uniform bounds on $\|Df\|$ and $\|D^2 f\|$.
* `Papers.«arxiv-2103.06822».exists_dirichlet_manifold_approx`: finite-scale weighted Dirichlet
  theorem on a $C^2$ Monge manifold for all sufficiently large denominator bounds $Q > Q_0$.
* `Papers.«arxiv-2103.06822».infinite_dirichlet_manifold_approx`: existence of infinitely many
  weighted rational approximations on a $C^2$ Monge manifold at every
  $x \in U \setminus \mathbb{Q}^d$.

## Source correspondence

* `main.tex` (`arXiv:2103.06822v1`, `\label{Dirichlet section}`):
  * `\label{Dirichlet4}`, `\label{Dirichlet5}`, `\label{Dirichlet6}` (Schmidt 1980, Theorem 2C):
    `Papers.«arxiv-2103.06822».exists_ne_zero_int_abs_sum_mul_lt_and_le`.
  * `\label{C definition}`, `\label{Taylor}`:
    `Papers.«arxiv-2103.06822».exists_cthickening_contDiffOn_two_bounds`,
    `Papers.«arxiv-2103.06822».exists_closedBall_contDiffOn_two_bounds`,
    `Papers.«arxiv-2103.06822».abs_sub_fderiv_coord_le_of_contDiffOn_two`.
  * `\label{Dirichlet Theorem}`, `\label{a condition}`, `\label{Dirichlet1}`, `\label{Dirichlet2}`:
    `Papers.«arxiv-2103.06822».exists_dirichlet_manifold_approx`.
  * `\label{Dirichlet Theorem}`, `\label{Dirichlet2}`, `\label{Dirichlet3}`:
    `Papers.«arxiv-2103.06822».infinite_dirichlet_manifold_approx`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_06822

open Set Filter
open scoped ContDiff Topology

/-! ### Strict/non-strict Minkowski theorem for systems of linear forms -/

private lemma finite_int_setOf_abs_mulVec_le {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : A.det ≠ 0)
    (b₂ : Fin (n + 1) → ℝ) :
    {z : Fin (n + 1) → ℤ | ∀ i, |∑ l, A i l * (z l : ℝ)| ≤ b₂ i}.Finite := by
  let S₂ : Set (Fin (n + 1) → ℝ) := {x | ∀ i, |(A.mulVec x) i| ≤ b₂ i}
  have hS₂ : S₂ = Matrix.toLin' A ⁻¹' Icc (-b₂) b₂ := by
    ext x
    simp [S₂, abs_le, Pi.le_def, forall_and]
  have hcpt : IsCompact S₂ := hS₂ ▸
    (((Matrix.toLin' A).equivOfDetNeZero (by rwa [LinearMap.det_toLin'])).toContinuousLinearEquiv
      |>.toHomeomorph.isCompact_preimage).2 isCompact_Icc
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall 0
  let M : ℤ := (⌈R⌉₊ : ℤ)
  refine (Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.Icc (-M) M).finite_toSet.subset
    fun z hz ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have hzS : (fun l ↦ (z l : ℝ)) ∈ S₂ := fun k ↦ by
    simpa only [Matrix.mulVec_apply_eq_sum] using hz k
  have hnorm : ‖(fun l ↦ (z l : ℝ))‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hzS
  have hi : |(z i : ℝ)| ≤ (M : ℝ) :=
    ((norm_le_pi_norm (fun l ↦ (z l : ℝ)) i).trans hnorm).trans (Nat.le_ceil R)
  have hi' : -(M : ℝ) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ (M : ℝ) := abs_le.mp hi
  have hneg : ((-M : ℤ) : ℝ) ≤ (z i : ℝ) := by simpa only [Int.cast_neg] using hi'.1
  exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp hneg, Int.cast_le.mp hi'.2⟩

/-- **Minkowski's linear forms theorem (mixed strict/non-strict form).** Let `A` be an invertible
real `(n + 1) × (n + 1)` matrix and let `b k > 0` satisfy `|det A| ≤ ∏ k, b k`. Then there exists
a nonzero integer vector `z` satisfying the strict bounds
`|∑ l, A k.castSucc l * z l| < b k.castSucc` for all `k : Fin n` and the non-strict bound
`|∑ l, A (Fin.last n) l * z l| ≤ b (Fin.last n)`. -/
theorem exists_ne_zero_int_abs_sum_mul_lt_and_le {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : A.det ≠ 0)
    {b : Fin (n + 1) → ℝ} (hb : ∀ k, 0 < b k) (hdet : |A.det| ≤ ∏ k, b k) :
    ∃ z : Fin (n + 1) → ℤ, z ≠ 0 ∧
      (∀ k : Fin n, |∑ l, A k.castSucc l * (z l : ℝ)| < b k.castSucc) ∧
      |∑ l, A (Fin.last n) l * (z l : ℝ)| ≤ b (Fin.last n) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨z, hz0, hz⟩ :=
      A.exists_ne_zero_int_abs_sum_mul_le hA (fun k ↦ (hb k).le) hdet
    exact ⟨z, hz0, fun k ↦ k.elim0, hz (Fin.last 0)⟩
  · let b₂ : Fin (n + 1) → ℝ :=
      Fin.snoc (fun k : Fin n ↦ b k.castSucc) (2 * b (Fin.last n))
    have hF : {z : Fin (n + 1) → ℤ | ∀ i, |∑ l, A i l * (z l : ℝ)| ≤ b₂ i}.Finite :=
      finite_int_setOf_abs_mulVec_le A hA b₂
    let L : (Fin (n + 1) → ℤ) → ℝ := fun z ↦ |∑ l, A (Fin.last n) l * (z l : ℝ)|
    let F' : Finset (Fin (n + 1) → ℤ) :=
      hF.toFinset.filter fun z ↦ b (Fin.last n) < L z
    have hη_exists : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
        ∀ z, (∀ i, |∑ l, A i l * (z l : ℝ)| ≤ b₂ i) →
          L z ≤ (1 + η) * b (Fin.last n) → L z ≤ b (Fin.last n) := by
      rcases F'.eq_empty_or_nonempty with hF' | hF'
      · refine ⟨1, zero_lt_one, le_rfl, fun z hz _ ↦ ?_⟩
        by_contra! hlt
        have hzF' : z ∈ F' := Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr hz, hlt⟩
        simp [hF'] at hzF'
      · let g : (Fin (n + 1) → ℤ) → ℝ :=
          fun z ↦ (L z - b (Fin.last n)) / (2 * b (Fin.last n))
        let η : ℝ := min 1 (F'.inf' hF' g)
        have hbl : 0 < b (Fin.last n) := hb (Fin.last n)
        have hη_pos : 0 < η := by
          refine lt_min zero_lt_one ((Finset.lt_inf'_iff hF').mpr fun z hz ↦ ?_)
          have hlt : b (Fin.last n) < L z := (Finset.mem_filter.mp hz).2
          exact div_pos (sub_pos.mpr hlt) (by positivity)
        refine ⟨η, hη_pos, min_le_left _ _, fun z hz hLz ↦ ?_⟩
        by_contra! hlt
        have hzF' : z ∈ F' := Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr hz, hlt⟩
        have hη_le : η ≤ g z := (min_le_right _ _).trans (F'.inf'_le g hzF')
        have hmul : η * (2 * b (Fin.last n)) ≤ L z - b (Fin.last n) :=
          (le_div_iff₀ (by positivity)).mp hη_le
        have hpos : 0 < η * b (Fin.last n) := mul_pos hη_pos hbl
        linarith
    obtain ⟨η, hη_pos, hη_le, hη_gap⟩ := hη_exists
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let c : ℝ := (1 + η) ^ (-(1 / (n : ℝ)))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by linarith) _
    have hc_lt_one : c < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_neg_of_pos (div_pos zero_lt_one hn_pos))
    have hcn : c ^ n * (1 + η) = 1 := by
      have hexp : -(1 / (n : ℝ)) * (n : ℝ) = -1 := by
        field_simp [hn_pos.ne']
      rw [← Real.rpow_natCast c n, ← Real.rpow_mul (by linarith), hexp, Real.rpow_neg_one,
        inv_mul_cancel₀ (by linarith)]
    let a : Fin (n + 1) → ℝ :=
      Fin.snoc (fun k : Fin n ↦ c * b k.castSucc) ((1 + η) * b (Fin.last n))
    have ha_nn : 0 ≤ a := by
      intro i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp only [a, Fin.snoc_last]
        exact mul_nonneg (by linarith) (hb _).le
      · simp only [a, Fin.snoc_castSucc]
        exact mul_nonneg hc_pos.le (hb _).le
    have hprod : |A.det| ≤ ∏ i, a i := by
      calc |A.det|
          ≤ ∏ i, b i := hdet
        _ = (∏ k : Fin n, b k.castSucc) * b (Fin.last n) := Fin.prod_univ_castSucc b
        _ = (c ^ n * ∏ k : Fin n, b k.castSucc) * ((1 + η) * b (Fin.last n)) := by
          calc (∏ k : Fin n, b k.castSucc) * b (Fin.last n)
              = (c ^ n * (1 + η)) * ((∏ k : Fin n, b k.castSucc) * b (Fin.last n)) := by
                rw [hcn, one_mul]
            _ = (c ^ n * ∏ k : Fin n, b k.castSucc) * ((1 + η) * b (Fin.last n)) := by ring
        _ = (∏ k : Fin n, (c * b k.castSucc)) * ((1 + η) * b (Fin.last n)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        _ = ∏ i, a i := by
          rw [Fin.prod_univ_castSucc]
          simp [a]
    obtain ⟨z, hz0, hz⟩ := A.exists_ne_zero_int_abs_sum_mul_le hA ha_nn hprod
    have hzk : ∀ k : Fin n, |∑ l, A k.castSucc l * (z l : ℝ)| < b k.castSucc := by
      intro k
      have hk := hz k.castSucc
      simp only [a, Fin.snoc_castSucc] at hk
      exact hk.trans_lt (mul_lt_of_lt_one_left (hb k.castSucc) hc_lt_one)
    have hzb₂ : ∀ i, |∑ l, A i l * (z l : ℝ)| ≤ b₂ i := by
      intro i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · have hl := hz (Fin.last n)
        simp only [a, b₂, Fin.snoc_last] at hl ⊢
        exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) (hb _).le)
      · simp only [b₂, Fin.snoc_castSucc]
        exact (hzk k).le
    have hzl : L z ≤ b (Fin.last n) := by
      have hl := hz (Fin.last n)
      simp only [a, Fin.snoc_last] at hl
      exact hη_gap z hzb₂ hl
    exact ⟨z, hz0, hzk, hzl⟩

/-! ### Uniform $C^2$ derivative bounds and coordinatewise quadratic Taylor remainder -/

private lemma convex_cthickening_of_isCompact {d : ℕ}
    {I : Set (EuclideanSpace ℝ (Fin d))} (hI_cpt : IsCompact I) (hI_conv : Convex ℝ I)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Convex ℝ (Metric.cthickening δ I) := by
  rw [hI_cpt.cthickening_eq_biUnion_closedBall hδ]
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  obtain ⟨p₁, hp₁, hxp₁⟩ := mem_iUnion₂.mp hx₁
  obtain ⟨p₂, hp₂, hxp₂⟩ := mem_iUnion₂.mp hx₂
  refine mem_iUnion₂.mpr ⟨a • p₁ + b • p₂, hI_conv hp₁ hp₂ ha hb hab, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hxp₁ hxp₂ ⊢
  have hsub : (a • x₁ + b • x₂) - (a • p₁ + b • p₂) = a • (x₁ - p₁) + b • (x₂ - p₂) := by
    module
  rw [hsub]
  calc ‖a • (x₁ - p₁) + b • (x₂ - p₂)‖
      ≤ ‖a • (x₁ - p₁)‖ + ‖b • (x₂ - p₂)‖ := norm_add_le _ _
    _ = a * ‖x₁ - p₁‖ + b * ‖x₂ - p₂‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * δ + b * δ := add_le_add (mul_le_mul_of_nonneg_left hxp₁ ha)
        (mul_le_mul_of_nonneg_left hxp₂ hb)
    _ = δ := by linear_combination δ * hab

private lemma continuousOn_fderiv_and_second_fderiv {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (fderiv ℝ f) U ∧ ContinuousOn (fderiv ℝ (fderiv ℝ f)) U := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hfz : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU.mem_nhds hz)
    exact ((hfz.fderiv_right (m := 1) le_rfl).continuousAt).continuousWithinAt
  · have hfz : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU.mem_nhds hz)
    have hf'z : ContDiffAt ℝ 1 (fderiv ℝ f) z := hfz.fderiv_right (m := 1) le_rfl
    exact ((hf'z.fderiv_right (m := 0) le_rfl).continuousAt).continuousWithinAt

/-- Given an open set `U ⊆ ℝ^d`, a compact convex subset `I ⊆ U`, and a `C²` map `f : U → ℝ^m`,
there exists a positive radius `δ > 0` such that the closed thickening `Metric.cthickening δ I`
is a compact convex subset of `U` on which `‖fderiv ℝ f‖` and `‖fderiv ℝ (fderiv ℝ f)‖` are
uniformly bounded by nonnegative constants `D` and `C`. -/
theorem exists_cthickening_contDiffOn_two_bounds {d m : ℕ}
    {U I : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hI_cpt : IsCompact I)
    (hI_conv : Convex ℝ I) (hIU : I ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U) :
    ∃ δ > 0, ∃ C ≥ 0, ∃ D ≥ 0,
      Metric.cthickening δ I ⊆ U ∧
      IsCompact (Metric.cthickening δ I) ∧
      Convex ℝ (Metric.cthickening δ I) ∧
      (∀ z ∈ Metric.cthickening δ I, ‖fderiv ℝ f z‖ ≤ D) ∧
      (∀ z ∈ Metric.cthickening δ I, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) := by
  obtain ⟨δ, hδ, hδU⟩ := hI_cpt.exists_cthickening_subset_open hU hIU
  let K := Metric.cthickening δ I
  have hK_cpt : IsCompact K := hI_cpt.cthickening
  have hK_conv : Convex ℝ K := convex_cthickening_of_isCompact hI_cpt hI_conv hδ.le
  obtain ⟨hcont₁, hcont₂⟩ := continuousOn_fderiv_and_second_fderiv hU hf
  obtain ⟨D₀, hD₀⟩ := (hK_cpt.image_of_continuousOn (continuous_norm.comp_continuousOn
    (hcont₁.mono hδU))).bddAbove
  obtain ⟨C₀, hC₀⟩ := (hK_cpt.image_of_continuousOn (continuous_norm.comp_continuousOn
    (hcont₂.mono hδU))).bddAbove
  refine ⟨δ, hδ, max C₀ 0, le_max_right _ _, max D₀ 0, le_max_right _ _,
    hδU, hK_cpt, hK_conv, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (hD₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  · exact (hC₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)

/-- Given an open set `U ⊆ ℝ^d`, a `C²` map `f : U → ℝ^m`, and a point `x ∈ U`, there exist a
positive radius `r > 0` and nonnegative constants `C, D ≥ 0` such that `Metric.closedBall x r ⊆ U`
and `‖fderiv ℝ f z‖ ≤ D` and `‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C` for all `z ∈ Metric.closedBall x r`. -/
theorem exists_closedBall_contDiffOn_two_bounds {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    ∃ r > 0, ∃ C ≥ 0, ∃ D ≥ 0,
      Metric.closedBall x r ⊆ U ∧
      (∀ z ∈ Metric.closedBall x r, ‖fderiv ℝ f z‖ ≤ D) ∧
      (∀ z ∈ Metric.closedBall x r, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) := by
  obtain ⟨r, hr, C, hC_nn, D, hD_nn, hrU, _, _, hD, hC⟩ :=
    exists_cthickening_contDiffOn_two_bounds hU isCompact_singleton (convex_singleton x)
      (singleton_subset_iff.mpr hx) hf
  rw [Metric.cthickening_singleton x hr.le] at hrU hD hC
  exact ⟨r, hr, C, hC_nn, D, hD_nn, hrU, hD, hC⟩

/-- **Coordinatewise second-order Taylor remainder bound on a convex subset.** Let `U ⊆ ℝ^d` be
open, let `K ⊆ U` be convex, and let `f : ℝ^d → ℝ^m` be `C²` on `U` with
`‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C` for all `z ∈ K` (where `C ≥ 0`). Then for all `x, y ∈ K` and
each coordinate `j : Fin m`,
`|f y j - f x j - (fderiv ℝ f x (y - x)) j| ≤ C / 2 * ‖y - x‖ ^ 2`. -/
theorem abs_sub_fderiv_coord_le_of_contDiffOn_two {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : K ⊆ U)
    (hK_conv : Convex ℝ K) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffOn ℝ 2 f U) {C : ℝ} (hC_nn : 0 ≤ C)
    (hC : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hy : y ∈ K) (j : Fin m) :
    |f y j - f x j - (fderiv ℝ f x (y - x)) j| ≤
      C / 2 * ‖y - x‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin d) := y - x
  let π : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj j
  let ψ : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ f (x + s • v)
  let φ : ℝ → ℝ := fun s ↦ π (ψ s)
  have hline_K : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ K := by
    intro t ht
    have hcomb : x + t • v = (1 - t) • x + t • y := by
      simp only [v]
      module
    rw [hcomb]
    exact hK_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hline_contDiff : ContDiff ℝ 2 (fun s : ℝ ↦ x + s • v) := by fun_prop
  have hψ_cd : ∀ t, x + t • v ∈ U → ContDiffAt ℝ 2 ψ t := fun t htU ↦
    (hf.contDiffAt (hU.mem_nhds htU)).comp t hline_contDiff.contDiffAt
  have hφ_cd : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 2 φ t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact π.contDiff.contDiffAt.comp t (hψ_cd t (hKU (hline_K t ht)))
  have hderiv_φ_eq : ∀ t, x + t • v ∈ U → deriv (deriv φ) t = π (deriv (deriv ψ) t) := by
    intro t htU
    have hnhds : ∀ᶠ s in 𝓝 t, x + s • v ∈ U :=
      hline_contDiff.continuous.continuousAt.tendsto.eventually (hU.mem_nhds htU)
    have hev : deriv φ =ᶠ[𝓝 t] fun s ↦ π (deriv ψ s) := by
      filter_upwards [hnhds] with s hsU
      have hs_diff : DifferentiableAt ℝ ψ s := (hψ_cd s hsU).differentiableAt two_ne_zero
      exact (π.hasFDerivAt.comp_hasDerivAt s hs_diff.hasDerivAt).deriv
    have ht_diff' : DifferentiableAt ℝ (deriv ψ) t := by
      have h1 : ContDiffAt ℝ 1 (deriv ψ) t := (hψ_cd t htU).derivWithin (m := 1) (by norm_num)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)
      exact h1.differentiableAt one_ne_zero
    exact ((π.hasFDerivAt.comp_hasDerivAt t ht_diff'.hasDerivAt).congr_of_eventuallyEq
      hev).deriv
  have hM : ∀ t ∈ uIoo (0 : ℝ) 1, |iteratedDeriv 2 φ t| ≤ C * ‖v‖ ^ 2 := by
    intro t ht
    rw [uIoo_of_lt zero_lt_one] at ht
    have htK : x + t • v ∈ K := hline_K t ⟨ht.1.le, ht.2.le⟩
    have htU : x + t • v ∈ U := hKU htK
    have hf_cd : ContDiffAt ℝ 2 f (x + t • v) := hf.contDiffAt (hU.mem_nhds htU)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_φ_eq t htU,
      hf_cd.deriv_deriv_comp_add_smul, EuclideanSpace.coe_proj]
    calc |(fderiv ℝ (fderiv ℝ f) (x + t • v) v v) j|
        ≤ ‖fderiv ℝ (fderiv ℝ f) (x + t • v) v v‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ j
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) (x + t • v) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) (x + t • v)‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
      _ ≤ (C * ‖v‖) * ‖v‖ :=
        mul_le_mul (mul_le_mul (hC _ htK) le_rfl (norm_nonneg v) hC_nn)
          le_rfl (norm_nonneg v) (mul_nonneg hC_nn (norm_nonneg v))
      _ = C * ‖v‖ ^ 2 := by ring
  have hTaylor := TauCeti.abs_sub_taylorWithinEval_le (n := 1) hφ_cd hM
  have hφ0 : φ 0 = f x j := by simp [φ, ψ, π]
  have hφ1 : φ 1 = f y j := by simp [φ, ψ, π, v]
  have hdφ0 : deriv φ 0 = (fderiv ℝ f x v) j := by
    have hxU : x ∈ U := hKU hx
    have hf_diff : DifferentiableAt ℝ f (x + (0 : ℝ) • v) := by
      simpa using (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt two_ne_zero
    have hψ_diff : DifferentiableAt ℝ ψ 0 :=
      (hψ_cd 0 (by simpa using hxU)).differentiableAt two_ne_zero
    calc deriv φ 0
        = π (deriv ψ 0) := (π.hasFDerivAt.comp_hasDerivAt 0 hψ_diff.hasDerivAt).deriv
      _ = π (fderiv ℝ f (x + (0 : ℝ) • v) v) := by rw [hf_diff.deriv_comp_add_smul]
      _ = (fderiv ℝ f x v) j := by simp [π]
  have hpoly : taylorWithinEval φ 1 univ 0 1 = f x j + (fderiv ℝ f x v) j := by
    simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, hφ0, hdφ0]
  rw [hφ1, hpoly] at hTaylor
  calc |f y j - f x j - (fderiv ℝ f x v) j|
      = |f y j - (f x j + (fderiv ℝ f x v) j)| := by ring_nf
    _ ≤ C * ‖v‖ ^ 2 * |(1 : ℝ) - 0| ^ (1 + 1) / (Nat.factorial (1 + 1) : ℝ) := hTaylor
    _ = C / 2 * ‖v‖ ^ 2 := by
      norm_num [Nat.factorial]
      ring

/-! ### Upper-triangular linear-forms matrix and weighted Dirichlet approximation -/

private noncomputable def dirichletMatrix {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (m + d + 1)) (Fin (m + d + 1)) ℝ :=
  let df : Fin m → Fin d → ℝ := fun j i ↦ (fderiv ℝ f x (EuclideanSpace.single i 1)) j
  let g : Fin m → ℝ := fun j ↦ f x j - (fderiv ℝ f x x) j
  Matrix.of fun r c ↦
    Fin.lastCases
      (Fin.lastCases (1 : ℝ) (fun _ ↦ 0) c)
      (fun kr ↦
        Fin.addCases
          (fun j ↦
            Fin.lastCases (g j)
              (fun kc ↦
                Fin.addCases
                  (fun j' ↦ if j = j' then -1 else 0)
                  (fun i' ↦ df j i')
                  kc)
              c)
          (fun i ↦
            Fin.lastCases (x i)
              (fun kc ↦
                Fin.addCases
                  (fun _ ↦ 0)
                  (fun i' ↦ if i = i' then -1 else 0)
                  kc)
              c)
          kr)
      r

private lemma abs_det_dirichletMatrix {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    |(dirichletMatrix f x).det| = 1 ∧ (dirichletMatrix f x).det ≠ 0 := by
  let A := dirichletMatrix f x
  have htri : A.BlockTriangular id := by
    intro r c hlt
    change c < r at hlt
    revert hlt
    refine Fin.lastCases ?_ (fun kr ↦ ?_) r
    · refine Fin.lastCases ?_ (fun kc ↦ ?_) c
      · intro hlt
        exact absurd hlt (lt_irrefl _)
      · intro _
        simp only [A, dirichletMatrix, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) kr
      · refine Fin.lastCases ?_ (fun kc ↦ ?_) c
        · intro hlt
          exact absurd hlt (not_lt.mpr (Fin.le_last _))
        · refine Fin.addCases (fun j' ↦ ?_) (fun i' ↦ ?_) kc
          · intro hlt
            have hne : j ≠ j' := by
              rintro rfl
              exact lt_irrefl _ hlt
            simp only [A, dirichletMatrix, Matrix.of_apply, Fin.lastCases_castSucc,
              Fin.addCases_left, hne, ↓reduceIte]
          · intro hlt
            exfalso
            have h1 : (Fin.castAdd d j).castSucc.val < (Fin.natAdd m i').castSucc.val := by
              simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd]
              omega
            exact not_lt.mpr h1.le hlt
      · refine Fin.lastCases ?_ (fun kc ↦ ?_) c
        · intro hlt
          exact absurd hlt (not_lt.mpr (Fin.le_last _))
        · refine Fin.addCases (fun j' ↦ ?_) (fun i' ↦ ?_) kc
          · intro _
            simp only [A, dirichletMatrix, Matrix.of_apply, Fin.lastCases_castSucc,
              Fin.addCases_right, Fin.addCases_left]
          · intro hlt
            have hne : i ≠ i' := by
              rintro rfl
              exact lt_irrefl _ hlt
            simp only [A, dirichletMatrix, Matrix.of_apply, Fin.lastCases_castSucc,
              Fin.addCases_right, hne, ↓reduceIte]
  have hdiag : ∀ r : Fin (m + d + 1), |A r r| = 1 := by
    intro r
    refine Fin.lastCases ?_ (fun kr ↦ ?_) r
    · simp only [A, dirichletMatrix, Matrix.of_apply, Fin.lastCases_last, abs_one]
    · refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) kr
      · simp only [A, dirichletMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.addCases_left,
          ↓reduceIte, abs_neg, abs_one]
      · simp only [A, dirichletMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.addCases_right,
          ↓reduceIte, abs_neg, abs_one]
  have hdet : |A.det| = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri, Finset.abs_prod]
    simp only [hdiag, Finset.prod_const_one]
  exact ⟨hdet, fun h0 ↦ by rw [h0, abs_zero] at hdet; exact zero_ne_one hdet⟩

private lemma euclideanSpace_eq_sum_single {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [Pi.single_apply]

private lemma fderiv_coord_eq_sum_single {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    (fderiv ℝ f x w) j =
      ∑ i : Fin d, w i * (fderiv ℝ f x (EuclideanSpace.single i 1)) j := by
  change EuclideanSpace.proj j (fderiv ℝ f x w) = _
  conv_lhs => rw [euclideanSpace_eq_sum_single w]
  rw [map_sum, map_sum]
  simp

private lemma dirichletMatrix_forms_eval {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (z : Fin (m + d + 1) → ℤ) :
    (∀ j : Fin m,
      ∑ l, dirichletMatrix f x (Fin.castAdd d j).castSucc l * (z l : ℝ) =
        (z (Fin.last (m + d)) : ℝ) * (f x j - (fderiv ℝ f x x) j) +
          (∑ i : Fin d, (z (Fin.natAdd m i).castSucc : ℝ) *
            (fderiv ℝ f x (EuclideanSpace.single i 1)) j) -
          (z (Fin.castAdd d j).castSucc : ℝ)) ∧
    (∀ i : Fin d,
      ∑ l, dirichletMatrix f x (Fin.natAdd m i).castSucc l * (z l : ℝ) =
        (z (Fin.last (m + d)) : ℝ) * x i - (z (Fin.natAdd m i).castSucc : ℝ)) ∧
    (∑ l, dirichletMatrix f x (Fin.last (m + d)) l * (z l : ℝ) =
      (z (Fin.last (m + d)) : ℝ)) := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
    simp only [dirichletMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
      Fin.addCases_left, Fin.addCases_right, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hcomm : ∑ i : Fin d,
        (fderiv ℝ f x (EuclideanSpace.single i 1)) j * (z (Fin.natAdd m i).castSucc : ℝ) =
        ∑ i : Fin d,
        (z (Fin.natAdd m i).castSucc : ℝ) * (fderiv ℝ f x (EuclideanSpace.single i 1)) j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
    simp only [dirichletMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
      Fin.addCases_left, Fin.addCases_right, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  · rw [Fin.sum_univ_castSucc]
    simp only [dirichletMatrix, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      zero_mul, Finset.sum_const_zero, zero_add, one_mul]

private lemma prod_dirichletBounds_eq_one {d m : ℕ} (hd : 1 ≤ d)
    {τ : Fin (d + m) → ℝ} {a : Fin d → ℝ}
    (ha_cond : (∑ i : Fin d, (a i - 1)) + ∑ j : Fin m, τ (Fin.natAdd d j) = 1)
    {Q : ℕ} (hQ : 1 ≤ Q) :
    (∏ idx : Fin (m + d + 1),
      Fin.lastCases (motive := fun _ ↦ ℝ) (Q : ℝ)
        (fun k ↦ Fin.addCases (motive := fun _ ↦ ℝ)
          (fun j ↦ (Q : ℝ) ^ (-τ (Fin.natAdd d j)) / 4)
          (fun i ↦ (4 : ℝ) ^ ((m : ℝ) / (d : ℝ)) / (Q : ℝ) ^ (a i - 1))
          k)
        idx) = 1 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_add]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.addCases_left, Fin.addCases_right]
  have hprod_m : ∏ j : Fin m, (Q : ℝ) ^ (-τ (Fin.natAdd d j)) / 4 =
      (Q : ℝ) ^ (-(∑ j : Fin m, τ (Fin.natAdd d j))) * ((4 : ℝ) ^ m)⁻¹ := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
      ← Real.rpow_sum_of_pos hQ_pos, Finset.sum_neg_distrib, div_eq_mul_inv]
  have hprod_d : ∏ i : Fin d, (4 : ℝ) ^ ((m : ℝ) / (d : ℝ)) / (Q : ℝ) ^ (a i - 1) =
      (4 : ℝ) ^ m * (Q : ℝ) ^ (-(∑ i : Fin d, (a i - 1))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
      ← Real.rpow_natCast ((4 : ℝ) ^ ((m : ℝ) / (d : ℝ))) d,
      ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hd_pos.ne', Real.rpow_natCast,
      ← Real.rpow_sum_of_pos hQ_pos, div_eq_mul_inv, ← Real.rpow_neg hQ_pos.le]
  rw [hprod_m, hprod_d]
  have h4_ne : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  calc ((Q : ℝ) ^ (-(∑ j : Fin m, τ (Fin.natAdd d j))) * ((4 : ℝ) ^ m)⁻¹ *
          ((4 : ℝ) ^ m * (Q : ℝ) ^ (-(∑ i : Fin d, (a i - 1))))) * (Q : ℝ)
      = (((4 : ℝ) ^ m)⁻¹ * (4 : ℝ) ^ m) *
          ((Q : ℝ) ^ (-(∑ j : Fin m, τ (Fin.natAdd d j))) *
            (Q : ℝ) ^ (-(∑ i : Fin d, (a i - 1))) * (Q : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        ring
    _ = (Q : ℝ) ^ (-(∑ j : Fin m, τ (Fin.natAdd d j)) + -(∑ i : Fin d, (a i - 1)) + 1) := by
        rw [inv_mul_cancel₀ h4_ne, one_mul, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
    _ = 1 := by
        have hexp : -(∑ j : Fin m, τ (Fin.natAdd d j)) + -(∑ i : Fin d, (a i - 1)) + 1 = 0 := by
          linarith
        rw [hexp, Real.rpow_zero]

private lemma abs_sub_div_eq_div {u v q : ℝ} (hq : 0 < q) :
    |u - v / q| = |q * u - v| / q := by
  have heq : u - v / q = (q * u - v) / q := by field_simp [hq.ne']
  rw [heq, abs_div, abs_of_pos hq]

private lemma rpow_div_lt_of_rpow_lt {c ε e R : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (he : 0 < e)
    (hR : 0 < R) (hpow : (c / ε) ^ (1 / e) < R) :
    c / R ^ e < ε := by
  have hlt := Real.rpow_lt_rpow (by positivity) hpow he
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one] at hlt
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos hR _)).mpr
    ((div_lt_iff₀ hε).mp hlt |>.trans_eq (mul_comm _ _))

private lemma exists_pos_den_dirichletMatrix_sol {d m : ℕ} (hd : 1 ≤ d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d))
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    {a : Fin d → ℝ}
    (ha_cond : (∑ i : Fin d, (a i - 1)) + ∑ j : Fin m, τ (Fin.natAdd d j) = 1)
    {Q : ℕ} (hQ_ge_one : 1 ≤ Q) (hQ_gt_one : (1 : ℝ) < (Q : ℝ))
    (hi_lt_one : ∀ i : Fin d, (4 : ℝ) ^ ((m : ℝ) / (d : ℝ)) / (Q : ℝ) ^ (a i - 1) < 1) :
    ∃ (p : Fin (d + m) → ℤ) (q : ℕ),
      1 ≤ q ∧ q ≤ Q ∧
      (∀ i : Fin d,
        |(q : ℝ) * x i - (p (Fin.castAdd m i) : ℝ)| <
          (4 : ℝ) ^ ((m : ℝ) / (d : ℝ)) / (Q : ℝ) ^ (a i - 1)) ∧
      (∀ j : Fin m,
        |(q : ℝ) * (f x j - (fderiv ℝ f x x) j) +
          (∑ i : Fin d, (p (Fin.castAdd m i) : ℝ) *
            (fderiv ℝ f x (EuclideanSpace.single i 1)) j) -
          (p (Fin.natAdd d j) : ℝ)| <
          (Q : ℝ) ^ (-τ (Fin.natAdd d j)) / 4) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := zero_lt_one.trans hQ_gt_one
  let c₄ : ℝ := (4 : ℝ) ^ ((m : ℝ) / (d : ℝ))
  have hc₄_pos : 0 < c₄ := Real.rpow_pos_of_pos (by norm_num) _
  let b : Fin (m + d + 1) → ℝ := fun idx ↦
    Fin.lastCases (motive := fun _ ↦ ℝ) (Q : ℝ)
      (fun k ↦ Fin.addCases (motive := fun _ ↦ ℝ)
        (fun j ↦ (Q : ℝ) ^ (-τ (Fin.natAdd d j)) / 4)
        (fun i ↦ c₄ / (Q : ℝ) ^ (a i - 1))
        k)
      idx
  have hb_pos : ∀ idx, 0 < b idx := by
    intro idx
    refine Fin.lastCases (motive := fun idx ↦ 0 < b idx) ?_
      (fun k ↦ Fin.addCases (motive := fun k ↦ 0 < b k.castSucc) (fun j ↦ ?_) (fun i ↦ ?_) k) idx
    · simp only [b, Fin.lastCases_last]
      exact hQ_pos
    · simp only [b, Fin.lastCases_castSucc, Fin.addCases_left]
      exact div_pos (Real.rpow_pos_of_pos hQ_pos _) (by norm_num)
    · simp only [b, Fin.lastCases_castSucc, Fin.addCases_right]
      exact div_pos hc₄_pos (Real.rpow_pos_of_pos hQ_pos _)
  obtain ⟨hAdet_eq, hAdet_ne⟩ := abs_det_dirichletMatrix f x
  have hprod_one : ∏ idx, b idx = 1 := prod_dirichletBounds_eq_one hd ha_cond hQ_ge_one
  obtain ⟨z₀, hz₀_ne, hz₀_lt, hz₀_le⟩ :=
    exists_ne_zero_int_abs_sum_mul_lt_and_le (dirichletMatrix f x) hAdet_ne hb_pos
      (by rw [hAdet_eq, hprod_one])
  have hforms₀ := dirichletMatrix_forms_eval f x z₀
  have hq₀_ne : z₀ (Fin.last (m + d)) ≠ 0 := by
    intro hq0
    have hpi_zero : ∀ i : Fin d, z₀ (Fin.natAdd m i).castSucc = 0 := by
      intro i
      have hi := hz₀_lt (Fin.natAdd m i)
      rw [hforms₀.2.1 i, hq0] at hi
      simp only [b, Fin.lastCases_castSucc, Fin.addCases_right, Int.cast_zero, zero_mul,
        zero_sub, abs_neg] at hi
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast hi.trans (hi_lt_one i))
    apply hz₀_ne
    ext idx
    refine Fin.lastCases hq0 (fun k ↦ Fin.addCases (fun j ↦ ?_) hpi_zero k) idx
    have hj := hz₀_lt (Fin.castAdd d j)
    rw [hforms₀.1 j, hq0] at hj
    simp only [hpi_zero, b, Fin.lastCases_castSucc, Fin.addCases_left, Int.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_sub, abs_neg] at hj
    have hQ_rpow_le : (Q : ℝ) ^ (-τ (Fin.natAdd d j)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hQ_gt_one.le
        (neg_nonpos.mpr (hτ_pos (Fin.natAdd d j)).le)
    have hj1 : |(z₀ (Fin.castAdd d j).castSucc : ℝ)| < 1 := by linarith
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hj1)
  let z : Fin (m + d + 1) → ℤ := if 0 ≤ z₀ (Fin.last (m + d)) then z₀ else -z₀
  have hz_abs_eq : ∀ r : Fin (m + d + 1),
      |∑ l, dirichletMatrix f x r l * (z l : ℝ)| =
        |∑ l, dirichletMatrix f x r l * (z₀ l : ℝ)| := by
    intro r
    by_cases hsign : 0 ≤ z₀ (Fin.last (m + d))
    · simp [z, hsign]
    · simp only [z, hsign, ↓reduceIte, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
        abs_neg]
  have hq_int_pos : 0 < z (Fin.last (m + d)) := by
    by_cases hsign : 0 ≤ z₀ (Fin.last (m + d))
    · simp only [z, hsign, ↓reduceIte]
      exact lt_of_le_of_ne hsign hq₀_ne.symm
    · simp only [z, hsign, ↓reduceIte, Pi.neg_apply]
      omega
  let q : ℕ := (z (Fin.last (m + d))).toNat
  have hq_coe : (q : ℤ) = z (Fin.last (m + d)) := Int.toNat_of_nonneg hq_int_pos.le
  have hq_ge_one : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_ge_one
  have hforms := dirichletMatrix_forms_eval f x z
  have hq_le_Q : q ≤ Q := by
    have hlast : |∑ l, dirichletMatrix f x (Fin.last (m + d)) l * (z l : ℝ)| ≤ (Q : ℝ) := by
      rw [hz_abs_eq]
      simpa only [b, Fin.lastCases_last] using hz₀_le
    rw [hforms.2.2, ← hq_coe, Int.cast_natCast, abs_of_nonneg hq_pos.le] at hlast
    exact_mod_cast hlast
  let p : Fin (d + m) → ℤ := fun idx ↦
    Fin.addCases
      (fun i ↦ z (Fin.natAdd m i).castSucc)
      (fun j ↦ z (Fin.castAdd d j).castSucc)
      idx
  refine ⟨p, q, hq_ge_one, hq_le_Q, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi : |∑ l, dirichletMatrix f x (Fin.natAdd m i).castSucc l * (z l : ℝ)| <
        c₄ / (Q : ℝ) ^ (a i - 1) := by
      rw [hz_abs_eq]
      simpa only [b, Fin.lastCases_castSucc, Fin.addCases_right] using hz₀_lt (Fin.natAdd m i)
    rw [hforms.2.1 i, ← hq_coe, Int.cast_natCast] at hi
    simpa only [p, Fin.addCases_left] using hi
  · have hj : |∑ l, dirichletMatrix f x (Fin.castAdd d j).castSucc l * (z l : ℝ)| <
        (Q : ℝ) ^ (-τ (Fin.natAdd d j)) / 4 := by
      rw [hz_abs_eq]
      simpa only [b, Fin.lastCases_castSucc, Fin.addCases_left] using hz₀_lt (Fin.castAdd d j)
    rw [hforms.1 j, ← hq_coe, Int.cast_natCast] at hj
    simpa only [p, Fin.addCases_left, Fin.addCases_right] using hj

/-- **Dirichlet-type weighted rational approximation theorem on $C^2$ manifolds (finite-scale
version).** Let $U \subseteq \mathbb{R}^d$ ($d \ge 1$) be open, let $f : U \to \mathbb{R}^m$ be
$C^2$ on $U$, let $\tau \in \mathbb{R}_{>0}^{d+m}$ satisfy $\sum_{j=1}^m \tau_{d+j} < 1$, and let
$a \in \mathbb{R}_{>1}^d$ satisfy $\sum_{i=1}^d (a_i - 1) + \sum_{j=1}^m \tau_{d+j} = 1$. Then for
every $x \in U$, there exists an integer $Q_0$ such that for every natural number $Q$ with
$Q_0 < Q$, there exist $p \in \mathbb{Z}^{d+m}$ and $q \in \mathbb{N}$ with $1 \le q \le Q$ and
$(p_1/q, \dots, p_d/q) \in U$ satisfying
$|x_i - p_i / q| < 4^{m/d} / (q Q^{a_i - 1})$ for all $1 \le i \le d$ and
$|f_j(p_1/q, \dots, p_d/q) - p_{d+j}/q| < 1 / (2 q^{\tau_{d+j} + 1})$ for all $1 \le j \le m$. -/
theorem exists_dirichlet_manifold_approx {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_sum : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    {a : Fin d → ℝ} (ha : ∀ i, 1 < a i)
    (ha_cond : (∑ i : Fin d, (a i - 1)) + ∑ j : Fin m, τ (Fin.natAdd d j) = 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    ∃ Q₀ : ℤ, ∀ Q : ℕ, Q₀ < (Q : ℤ) →
      ∃ (p : Fin (d + m) → ℤ) (q : ℕ),
        1 ≤ q ∧ q ≤ Q ∧
        WithLp.toLp 2 (fun i : Fin d ↦ (p (Fin.castAdd m i) : ℝ) / (q : ℝ)) ∈ U ∧
        (∀ i : Fin d,
          |x i - (p (Fin.castAdd m i) : ℝ) / (q : ℝ)| <
            (4 : ℝ) ^ ((m : ℝ) / (d : ℝ)) / ((q : ℝ) * (Q : ℝ) ^ (a i - 1))) ∧
        (∀ j : Fin m,
          |f (WithLp.toLp 2 (fun i : Fin d ↦ (p (Fin.castAdd m i) : ℝ) / (q : ℝ))) j -
              (p (Fin.natAdd d j) : ℝ) / (q : ℝ)| <
            1 / (2 * (q : ℝ) ^ (τ (Fin.natAdd d j) + 1))) := by
  obtain ⟨r, hr, C, hC_nn, _, _, hrU, _, hC⟩ :=
    exists_closedBall_contDiffOn_two_bounds hU hf hx
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty a
  have ha_min_gt : 1 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha i
  have ha_sub_pos : 0 < a_min - 1 := sub_pos.mpr ha_min_gt
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let C₁ : ℝ := C + 1
  have hC₁_pos : 0 < C₁ := by linarith
  let ε : ℝ := min 1 (min (r / (d : ℝ)) (Real.sqrt (1 / (2 * C₁ * (d : ℝ)))))
  have hε_pos : 0 < ε := by
    refine lt_min zero_lt_one (lt_min (div_pos hr hd_pos) ?_)
    exact Real.sqrt_pos.mpr (div_pos zero_lt_one (by positivity))
  let c₄ : ℝ := (4 : ℝ) ^ ((m : ℝ) / (d : ℝ))
  have hc₄_pos : 0 < c₄ := Real.rpow_pos_of_pos (by norm_num) _
  let B : ℝ := max 1 ((c₄ / ε) ^ (1 / (a_min - 1)))
  refine ⟨(⌈B⌉₊ : ℤ), fun Q hQ₀ ↦ ?_⟩
  have hBQ : B < (Q : ℝ) :=
    (Nat.le_ceil B).trans_lt (by exact_mod_cast hQ₀ : ((⌈B⌉₊ : ℤ) : ℝ) < (Q : ℝ))
  have hQ_gt_one : (1 : ℝ) < (Q : ℝ) := (le_max_left _ _).trans_lt hBQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := zero_lt_one.trans hQ_gt_one
  have hQ_ge_one : 1 ≤ Q := by
    have h1Q : (1 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_gt_one
    omega
  let MQ : ℝ := c₄ / (Q : ℝ) ^ (a_min - 1)
  have hMQ_lt_ε : MQ < ε :=
    rpow_div_lt_of_rpow_lt hc₄_pos.le hε_pos ha_sub_pos hQ_pos ((le_max_right _ _).trans_lt hBQ)
  have hbi_le_MQ : ∀ i : Fin d, c₄ / (Q : ℝ) ^ (a i - 1) ≤ MQ := fun i ↦
    div_le_div_of_nonneg_left hc₄_pos.le (Real.rpow_pos_of_pos hQ_pos _)
      (Real.rpow_le_rpow_of_exponent_le hQ_gt_one.le
        (sub_le_sub_right (Finset.inf'_le a (Finset.mem_univ i)) 1))
  obtain ⟨p, q, hq_ge_one, hq_le_Q, hform_i, hform_j⟩ :=
    exists_pos_den_dirichletMatrix_sol hd f x hτ_pos ha_cond hQ_ge_one hQ_gt_one
      (fun i ↦ (hbi_le_MQ i).trans_lt (hMQ_lt_ε.trans_le (min_le_left _ _)))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_ge_one
  let y : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ (p (Fin.castAdd m i) : ℝ) / (q : ℝ))
  have h_dir1 : ∀ i : Fin d,
      |x i - (p (Fin.castAdd m i) : ℝ) / (q : ℝ)| < c₄ / ((q : ℝ) * (Q : ℝ) ^ (a i - 1)) := by
    intro i
    rw [abs_sub_div_eq_div hq_pos]
    exact (div_lt_div_iff_of_pos_right hq_pos).mpr (hform_i i) |>.trans_eq (by ring)
  have hMQ_nn : 0 ≤ MQ := div_nonneg hc₄_pos.le (Real.rpow_nonneg hQ_pos.le _)
  have hnorm_sq_le : ‖y - x‖ ^ 2 ≤ (d : ℝ) * (MQ / (q : ℝ)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin d, ((y - x) i) ^ 2
        = ∑ i : Fin d, |y i - x i| ^ 2 := by simp [sq_abs]
      _ ≤ ∑ _i : Fin d, (MQ / (q : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr (by
          rw [abs_abs, abs_of_nonneg (div_nonneg hMQ_nn hq_pos.le)]
          have hyi : y i = (p (Fin.castAdd m i) : ℝ) / (q : ℝ) := rfl
          rw [hyi, abs_sub_comm]
          refine (h_dir1 i).le.trans ?_
          rw [div_mul_eq_div_div_swap]
          exact div_le_div_of_nonneg_right (hbi_le_MQ i) hq_pos.le)
      _ = (d : ℝ) * (MQ / (q : ℝ)) ^ 2 := by simp
  have hq_ge_one_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_ge_one
  have hy_ball : y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiv_le : MQ / (q : ℝ) ≤ MQ := div_le_self hMQ_nn hq_ge_one_r
    have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hsq : ‖y - x‖ ^ 2 ≤ ((d : ℝ) * MQ) ^ 2 := by
      calc ‖y - x‖ ^ 2
          ≤ (d : ℝ) * (MQ / (q : ℝ)) ^ 2 := hnorm_sq_le
        _ ≤ (d : ℝ) * MQ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hMQ_nn hq_pos.le) hdiv_le 2)
            hd_pos.le
        _ ≤ (d : ℝ) ^ 2 * MQ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg MQ)
        _ = ((d : ℝ) * MQ) ^ 2 := by ring
    have hMQ_r : MQ < r / (d : ℝ) := hMQ_lt_ε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq).trans
      (((lt_div_iff₀ hd_pos).mp hMQ_r |>.trans_eq' (mul_comm _ _)).le)
  have h_dir2 : ∀ j : Fin m,
      |f y j - (p (Fin.natAdd d j) : ℝ) / (q : ℝ)| <
        1 / (2 * (q : ℝ) ^ (τ (Fin.natAdd d j) + 1)) := by
    intro j
    have hrem := abs_sub_fderiv_coord_le_of_contDiffOn_two hU hrU (convex_closedBall x r) hf
      hC₁_pos.le (fun w hw ↦ (hC w hw).trans (by linarith)) (Metric.mem_closedBall_self hr.le)
      hy_ball j
    have hMQ_sq : C₁ * (d : ℝ) / 2 * MQ ^ 2 < 1 / 4 := by
      have hMQ_sqrt : MQ < Real.sqrt (1 / (2 * C₁ * (d : ℝ))) :=
        hMQ_lt_ε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hsq_lt : MQ ^ 2 < 1 / (2 * C₁ * (d : ℝ)) := by
        have h1 := pow_lt_pow_left₀ hMQ_sqrt hMQ_nn two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at h1
      refine (mul_lt_mul_of_pos_left hsq_lt (by positivity : 0 < C₁ * (d : ℝ) / 2)).trans_eq ?_
      field_simp [hC₁_pos.ne', hd_pos.ne']
      norm_num
    have hτj_lt_one : τ (Fin.natAdd d j) < 1 :=
      (Finset.single_le_sum (fun j' _ ↦ (hτ_pos (Fin.natAdd d j')).le)
        (Finset.mem_univ j)).trans_lt hτ_sum
    have hq_inv_le : (q : ℝ)⁻¹ ≤ (q : ℝ) ^ (-τ (Fin.natAdd d j)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge_one_r (by linarith)
    have hq_rem_lt : |(q : ℝ) * (f y j - f x j - (fderiv ℝ f x (y - x)) j)| <
        (q : ℝ) ^ (-τ (Fin.natAdd d j)) / 4 := by
      rw [abs_mul, abs_of_pos hq_pos]
      calc (q : ℝ) * |f y j - f x j - (fderiv ℝ f x (y - x)) j|
          ≤ (q : ℝ) * (C₁ / 2 * ((d : ℝ) * (MQ / (q : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (hrem.trans (mul_le_mul_of_nonneg_left hnorm_sq_le (by positivity))) hq_pos.le
        _ = (C₁ * (d : ℝ) / 2 * MQ ^ 2) * (q : ℝ)⁻¹ := by field_simp [hq_pos.ne']
        _ < (1 / 4) * (q : ℝ)⁻¹ := mul_lt_mul_of_pos_right hMQ_sq (inv_pos.mpr hq_pos)
        _ ≤ (q : ℝ) ^ (-τ (Fin.natAdd d j)) / 4 := by linarith
    have hsum_y : ∑ i : Fin d, (p (Fin.castAdd m i) : ℝ) *
        (fderiv ℝ f x (EuclideanSpace.single i 1)) j = (q : ℝ) * (fderiv ℝ f x y) j := by
      rw [fderiv_coord_eq_sum_single f x y j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hyi : y i = (p (Fin.castAdd m i) : ℝ) / (q : ℝ) := rfl
      rw [hyi]
      field_simp [hq_pos.ne']
    have h_alg : (q : ℝ) * f y j - (p (Fin.natAdd d j) : ℝ) =
        ((q : ℝ) * (f x j - (fderiv ℝ f x x) j) +
          (∑ i : Fin d, (p (Fin.castAdd m i) : ℝ) *
            (fderiv ℝ f x (EuclideanSpace.single i 1)) j) -
          (p (Fin.natAdd d j) : ℝ)) +
        (q : ℝ) * (f y j - f x j - (fderiv ℝ f x (y - x)) j) := by
      have hlin_sub : (fderiv ℝ f x y) j - (fderiv ℝ f x x) j = (fderiv ℝ f x (y - x)) j := by
        rw [map_sub]; rfl
      rw [hsum_y, ← hlin_sub]
      ring
    have hQ_le_q_rpow : (Q : ℝ) ^ (-τ (Fin.natAdd d j)) ≤ (q : ℝ) ^ (-τ (Fin.natAdd d j)) :=
      Real.rpow_le_rpow_of_nonpos hq_pos (Nat.cast_le.mpr hq_le_Q)
        (neg_nonpos.mpr (hτ_pos (Fin.natAdd d j)).le)
    have hnum_lt : |(q : ℝ) * f y j - (p (Fin.natAdd d j) : ℝ)| <
        (q : ℝ) ^ (-τ (Fin.natAdd d j)) / 2 := by
      rw [h_alg]
      exact (abs_add_le _ _).trans_lt ((add_lt_add (hform_j j) hq_rem_lt).trans_le (by linarith))
    rw [abs_sub_div_eq_div hq_pos]
    refine ((div_lt_div_iff_of_pos_right hq_pos).mpr hnum_lt).trans_eq ?_
    rw [Real.rpow_neg hq_pos.le, Real.rpow_add hq_pos, Real.rpow_one]
    have hqτ_pos : 0 < (q : ℝ) ^ τ (Fin.natAdd d j) := Real.rpow_pos_of_pos hq_pos _
    field_simp [hq_pos.ne', hqτ_pos.ne']
  exact ⟨p, q, hq_ge_one, hq_le_Q, hrU hy_ball, h_dir1, h_dir2⟩

/-- **Dirichlet-type weighted rational approximation theorem on $C^2$ manifolds (infinitely many
solutions).** Under the hypotheses of `exists_dirichlet_manifold_approx`, if
$x \in U \setminus \mathbb{Q}^d$, then there exist infinitely many pairs
$(p, q) \in \mathbb{Z}^{d+m} \times \mathbb{N}$ with $q \ge 1$ and $(p_1/q, \dots, p_d/q) \in U$
satisfying $|f_j(p_1/q, \dots, p_d/q) - p_{d+j}/q| < 1 / (2 q^{\tau_{d+j} + 1})$ for all
$1 \le j \le m$ and $|x_i - p_i / q| < 4^{m/d} / q^{a_i}$ for all $1 \le i \le d$. -/
theorem infinite_dirichlet_manifold_approx {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContDiffOn ℝ 2 f U)
    {τ : Fin (d + m) → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_sum : ∑ j : Fin m, τ (Fin.natAdd d j) < 1)
    {a : Fin d → ℝ} (ha : ∀ i, 1 < a i)
    (ha_cond : (∑ i : Fin d, (a i - 1)) + ∑ j : Fin m, τ (Fin.natAdd d j) = 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hx_irr : ¬ ∃ r : Fin d → ℚ, ∀ i : Fin d, x i = (r i : ℝ)) :
    {pq : (Fin (d + m) → ℤ) × ℕ |
      1 ≤ pq.2 ∧
      WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 (Fin.castAdd m i) : ℝ) / (pq.2 : ℝ)) ∈ U ∧
      (∀ j : Fin m,
        |f (WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 (Fin.castAdd m i) : ℝ) / (pq.2 : ℝ))) j -
            (pq.1 (Fin.natAdd d j) : ℝ) / (pq.2 : ℝ)| <
          1 / (2 * (pq.2 : ℝ) ^ (τ (Fin.natAdd d j) + 1))) ∧
      (∀ i : Fin d,
        |x i - (pq.1 (Fin.castAdd m i) : ℝ) / (pq.2 : ℝ)| <
          (4 : ℝ) ^ ((m : ℝ) / (d : ℝ)) / (pq.2 : ℝ) ^ (a i))}.Infinite := by
  classical
  let S : Set ((Fin (d + m) → ℤ) × ℕ) :=
    {pq |
      1 ≤ pq.2 ∧
      WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 (Fin.castAdd m i) : ℝ) / (pq.2 : ℝ)) ∈ U ∧
      (∀ j : Fin m,
        |f (WithLp.toLp 2 (fun i : Fin d ↦ (pq.1 (Fin.castAdd m i) : ℝ) / (pq.2 : ℝ))) j -
            (pq.1 (Fin.natAdd d j) : ℝ) / (pq.2 : ℝ)| <
          1 / (2 * (pq.2 : ℝ) ^ (τ (Fin.natAdd d j) + 1))) ∧
      (∀ i : Fin d,
        |x i - (pq.1 (Fin.castAdd m i) : ℝ) / (pq.2 : ℝ)| <
          (4 : ℝ) ^ ((m : ℝ) / (d : ℝ)) / (pq.2 : ℝ) ^ (a i))}
  change S.Infinite
  obtain ⟨Q₀, hQ₀⟩ :=
    exists_dirichlet_manifold_approx hd hU hf hτ_pos hτ_sum ha ha_cond hx
  have hmem_of_gt : ∀ Q : ℕ, Q₀ < (Q : ℤ) →
      ∃ pq ∈ S, ∀ i : Fin d,
        |(pq.2 : ℝ) * x i - (pq.1 (Fin.castAdd m i) : ℝ)| <
          (4 : ℝ) ^ ((m : ℝ) / (d : ℝ)) / (Q : ℝ) ^ (a i - 1) := by
    intro Q hQ
    obtain ⟨p, q, hq1, hqQ, hyU, hdir1, hdir2⟩ := hQ₀ Q hQ
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hdir3 : ∀ i : Fin d,
        |x i - (p (Fin.castAdd m i) : ℝ) / (q : ℝ)| <
          (4 : ℝ) ^ ((m : ℝ) / (d : ℝ)) / (q : ℝ) ^ (a i) := by
      intro i
      refine (hdir1 i).trans_le ?_
      have hqQ_rpow : (q : ℝ) ^ (a i - 1) ≤ (Q : ℝ) ^ (a i - 1) :=
        Real.rpow_le_rpow hq_pos.le (Nat.cast_le.mpr hqQ) (sub_nonneg.mpr (ha i).le)
      have hqa : (q : ℝ) ^ (a i) = (q : ℝ) * (q : ℝ) ^ (a i - 1) := by
        conv_lhs => rw [show a i = 1 + (a i - 1) by ring]
        rw [Real.rpow_add hq_pos, Real.rpow_one]
      rw [hqa]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _)
        (mul_pos hq_pos (Real.rpow_pos_of_pos hq_pos _))
        (mul_le_mul_of_nonneg_left hqQ_rpow hq_pos.le)
    refine ⟨(p, q), ⟨hq1, hyU, hdir2, hdir3⟩, fun i ↦ ?_⟩
    have hdiv_lt : |(q : ℝ) * x i - (p (Fin.castAdd m i) : ℝ)| / (q : ℝ) <
        ((4 : ℝ) ^ ((m : ℝ) / (d : ℝ)) / (Q : ℝ) ^ (a i - 1)) / (q : ℝ) := by
      rw [← abs_sub_div_eq_div hq_pos]
      exact (hdir1 i).trans_eq (by ring)
    exact (div_lt_div_iff_of_pos_right hq_pos).mp hdiv_lt
  have hk_irr : ∃ k : Fin d, ∀ r : ℚ, x k ≠ (r : ℝ) := by
    by_contra! hall
    exact hx_irr ⟨fun i ↦ (hall i).choose, fun i ↦ (hall i).choose_spec⟩
  obtain ⟨k, hk⟩ := hk_irr
  by_contra hnot_inf
  have hS_fin : S.Finite := not_infinite.mp hnot_inf
  let Q₁ : ℕ := (max Q₀ 0).toNat + 1
  have hQ₁_gt : Q₀ < (Q₁ : ℤ) := by omega
  obtain ⟨pq₁, hpq₁S, -⟩ := hmem_of_gt Q₁ hQ₁_gt
  have hne : hS_fin.toFinset.Nonempty := ⟨pq₁, hS_fin.mem_toFinset.mpr hpq₁S⟩
  let g : (Fin (d + m) → ℤ) × ℕ → ℝ :=
    fun pq ↦ |(pq.2 : ℝ) * x k - (pq.1 (Fin.castAdd m k) : ℝ)|
  let δ : ℝ := hS_fin.toFinset.inf' hne g
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_inf'_iff hne).mpr fun pq hpq ↦ abs_pos.mpr ?_
    have hpqS : pq ∈ S := hS_fin.mem_toFinset.mp hpq
    have hq_ne : (pq.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpqS.1).ne'
    intro hsub
    have hxk_eq : x k = (pq.1 (Fin.castAdd m k) : ℝ) / (pq.2 : ℝ) :=
      eq_div_iff hq_ne |>.mpr (mul_comm (x k) (pq.2 : ℝ) ▸ sub_eq_zero.mp hsub)
    exact hk ((pq.1 (Fin.castAdd m k) : ℚ) / (pq.2 : ℚ)) (by simpa using hxk_eq)
  let c₄ : ℝ := (4 : ℝ) ^ ((m : ℝ) / (d : ℝ))
  have hc₄_pos : 0 < c₄ := Real.rpow_pos_of_pos (by norm_num) _
  have hak_pos : 0 < a k - 1 := sub_pos.mpr (ha k)
  let B₂ : ℝ := max (Q₀ : ℝ) ((c₄ / δ) ^ (1 / (a k - 1)))
  let Q₂ : ℕ := ⌈B₂⌉₊ + 1
  have hB₂_lt : B₂ < (Q₂ : ℝ) := by
    calc B₂
        ≤ (⌈B₂⌉₊ : ℝ) := Nat.le_ceil B₂
      _ < (Q₂ : ℝ) := by simp [Q₂]
  have hQ₂_gt : Q₀ < (Q₂ : ℤ) := by
    have : (Q₀ : ℝ) < (Q₂ : ℝ) := (le_max_left _ _).trans_lt hB₂_lt
    exact_mod_cast this
  obtain ⟨pq, hpqS, hpq_lt⟩ := hmem_of_gt Q₂ hQ₂_gt
  have hδ_le : δ ≤ g pq := hS_fin.toFinset.inf'_le g (hS_fin.mem_toFinset.mpr hpqS)
  have hQ₂_pos : (0 : ℝ) < (Q₂ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hbound_lt_δ : c₄ / (Q₂ : ℝ) ^ (a k - 1) < δ :=
    rpow_div_lt_of_rpow_lt hc₄_pos.le hδ_pos hak_pos hQ₂_pos
      ((le_max_right _ _).trans_lt hB₂_lt)
  exact not_lt_of_ge hδ_le ((hpq_lt k).trans hbound_lt_δ)

end Papers.arxiv_2103_06822

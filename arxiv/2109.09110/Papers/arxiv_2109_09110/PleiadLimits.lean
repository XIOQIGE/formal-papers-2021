module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Moczurad, Piotr Zgliczyński,
   "Central configurations on the plane with $N$ heavy and $k$ light bodies", arXiv:2109.09110
   (v1), https://arxiv.org/abs/2109.09110, DOI: https://doi.org/10.1016/j.cnsns.2022.106533.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09110.AnisotropicBounds
public import Papers.arxiv_2109_09110.RestrictedPotential

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Vanishing-Mass Pleiad Limits and Anisotropic Diagonalization Bridge

This module formalizes the vanishing-mass limit theory of normalized central configurations with
$N$ heavy and $k$ light planar bodies (pleiad clustering, heavy-heavy and heavy-light collision
exclusion, convergence of the heavy subsystem to a normalized central configuration and of each
light-body pleiad to a relative normalized central configuration of the restricted $(N + 1)$-body
problem, and sequential compactness extraction) together with the rotational diagonalization bridge
identifying central configurations of the induced cluster potential $\widetilde{W}$ with central
configurations in anisotropic space, corresponding to Section 4.2 and the opening of Section 5 of
Moczurad and Zgliczyński, *Central configurations on the plane with $N$ heavy and $k$ light bodies*
(`arXiv:2109.09110v1`).

## Main declarations

- `pleiadOf`, `mem_pleiadOf`, `self_mem_pleiadOf`,
  `pleiadOf_nonempty`, `disjoint_pleiadOf`: index cluster (pleiad) of light
  bodies sharing a common limit point.
- `norm_sub_limit_heavy_ge`, `exists_heavy_separation_of_tendsto`,
  `isCollisionFree_limit_heavy`,
  `exists_heavy_separation_of_tendsto_nhdsWithin_zero`: uniform positive mutual-distance
  lower bound for the heavy subsystem along any nontrivial filter and as $\varepsilon \to 0^+$.
- `ne_limit_heavy_light`, `exists_heavy_light_separation_of_tendsto`,
  `exists_heavy_light_separation_of_tendsto_nhdsWithin_zero`: exclusion of heavy-light
  collisions in the vanishing-mass limit via projection along the furthest light body in a pleiad.
- `isNormalizedCC_and_isRestrictedCC_of_tendsto`,
  `isNormalizedCC_and_isRestrictedCC_of_tendsto_nhdsWithin_zero`,
  `exists_subseq_tendsto_isNormalizedCC_and_isRestrictedCC`: vanishing-mass limit theorem
  along arbitrary nontrivial filters, right-limit specialization to $\varepsilon \to 0^+$, and
  Bolzano–Weierstrass subsequence extraction from the a-priori size bound.
- `eulerPleiadRadius`, `eulerPleiadHeavy`, `isNormalizedCC_eulerPleiad`,
  `isNormalizedCC_and_isRestrictedCC_eulerPleiad_limit`: explicit moving $(2 + 1)$-body
  collinear Euler-pleiad family inhabiting all hypotheses of the vanishing-mass limit theorem.
- `inducedPotential_eq_anisotropicPotential`,
  `inducedResidual_eq_anisotropicResidual`,
  `isInducedCC_iff_isAnisotropicCC`,
  `isNonDegenerateInducedCC_iff_anisotropic`,
  `bijective_restrictedHessian_iff_ne_zero`,
  `exists_planarRot_restrictedHessian_eq_planarVec`,
  `exists_planarRot_isInducedCC_iff_isAnisotropicCC`,
  `exists_linearIsometryEquiv_isInducedCC_iff_isAnisotropicCC`: diagonal-Hessian and
  general $\mathrm{SO}(2)$-rotated equivalence between `IsInducedCC` and
  `IsAnisotropicCC`.

## Source correspondence

From `loc-pot-main.tex`:
- `` (Section 4.2, line 676 compactness extraction and lines 697–708 pleiad
  decomposition): `pleiadOf`,
  `exists_subseq_tendsto_isNormalizedCC_and_isRestrictedCC`.
- `` (``, ``, Section 4.2):
  `norm_sub_limit_heavy_ge`, `exists_heavy_separation_of_tendsto`,
  `isCollisionFree_limit_heavy`,
  `exists_heavy_separation_of_tendsto_nhdsWithin_zero`.
- `` (``, Section 4.2):
  `ne_limit_heavy_light`, `exists_heavy_light_separation_of_tendsto`,
  `exists_heavy_light_separation_of_tendsto_nhdsWithin_zero`.
- `` (Section 4.2):
  `isNormalizedCC_and_isRestrictedCC_of_tendsto`,
  `isNormalizedCC_and_isRestrictedCC_of_tendsto_nhdsWithin_zero`.
- `` (``, ``, Section 5,
  lines 1264–1283): `inducedPotential_eq_anisotropicPotential`,
  `inducedResidual_eq_anisotropicResidual`,
  `isInducedCC_iff_isAnisotropicCC`,
  `isNonDegenerateInducedCC_iff_anisotropic`,
  `exists_planarRot_restrictedHessian_eq_planarVec`,
  `exists_planarRot_isInducedCC_iff_isAnisotropicCC`,
  `exists_linearIsometryEquiv_isInducedCC_iff_isAnisotropicCC`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09110

open Dynamics

open scoped InnerProductSpace

/-! ### Light-body pleiad clusters -/

section PleiadClusters

variable {k : ℕ}

/-- The **pleiad** (index cluster of light bodies) associated with a limit position
$x \in \mathbb{R}^2$ under a limiting light-body configuration $\bar{P} : \mathrm{Fin}\, k \to
\mathbb{R}^2$, consisting of all light-body indices $j$ with $\bar{P}_j = x$. -/
noncomputable def pleiadOf (PBar : Fin k → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Finset (Fin k) :=
  @Finset.filter (Fin k) (fun j ↦ PBar j = x) (Classical.decPred _) Finset.univ

lemma pleiadOf_def (PBar : Fin k → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    pleiadOf PBar x =
      @Finset.filter (Fin k) (fun j ↦ PBar j = x) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
lemma mem_pleiadOf {PBar : Fin k → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    {j : Fin k} :
    j ∈ pleiadOf PBar x ↔ PBar j = x := by
  rw [pleiadOf_def]
  exact @Finset.mem_filter (Fin k) (fun j ↦ PBar j = x) (Classical.decPred _) Finset.univ j
    |>.trans (and_iff_right (Finset.mem_univ j))

/-- Every light-body index belongs to the pleiad of its own limit point. -/
lemma self_mem_pleiadOf (PBar : Fin k → EuclideanSpace ℝ (Fin 2)) (j : Fin k) :
    j ∈ pleiadOf PBar (PBar j) :=
  mem_pleiadOf.mpr rfl

/-- The pleiad of $\bar{P}_j$ is nonempty, as it contains $j$. -/
lemma pleiadOf_nonempty (PBar : Fin k → EuclideanSpace ℝ (Fin 2)) (j : Fin k) :
    (pleiadOf PBar (PBar j)).Nonempty :=
  ⟨j, self_mem_pleiadOf PBar j⟩

lemma eq_of_mem_pleiadOf {PBar : Fin k → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    {j : Fin k} (hj : j ∈ pleiadOf PBar x) :
    PBar j = x :=
  mem_pleiadOf.mp hj

lemma ne_of_notMem_pleiadOf {PBar : Fin k → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    {j : Fin k} (hj : j ∉ pleiadOf PBar x) :
    PBar j ≠ x :=
  fun h ↦ hj (mem_pleiadOf.mpr h)

/-- Pleiads corresponding to distinct limit points are disjoint. -/
theorem disjoint_pleiadOf (PBar : Fin k → EuclideanSpace ℝ (Fin 2))
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Disjoint (pleiadOf PBar x) (pleiadOf PBar y) :=
  Finset.disjoint_left.mpr fun _ hx hy ↦ hxy ((mem_pleiadOf.mp hx).symm.trans (mem_pleiadOf.mp hy))

end PleiadClusters

/-! ### Section 4.2: Vanishing-mass pleiad limit theorems -/

section PleiadLimits

private lemma append_pos {N k : ℕ} {m : Fin N → ℝ} {μ : Fin k → ℝ}
    (hm : ∀ i, 0 < m i) (hμ : ∀ j, 0 < μ j) (a : Fin (N + k)) :
    0 < Fin.append m μ a :=
  Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hm i)
    (fun j ↦ by simpa [Fin.append_right] using hμ j) a

private lemma tendsto_sum_finset {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter ι} (s : Finset α) {f : ι → α → E} {g : α → E}
    (hf : ∀ a ∈ s, Filter.Tendsto (fun ε ↦ f ε a) l (nhds (g a))) :
    Filter.Tendsto (fun ε ↦ ∑ a ∈ s, f ε a) l (nhds (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_sum_zero_finset {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter ι} (s : Finset α) {f : ι → α → E}
    (hf : ∀ a ∈ s, Filter.Tendsto (fun ε ↦ f ε a) l (nhds 0)) :
    Filter.Tendsto (fun ε ↦ ∑ a ∈ s, f ε a) l (nhds 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_sum_finset s hf

private lemma totalMass_append {N k : ℕ} (m : Fin N → ℝ) (μ : Fin k → ℝ) :
    totalMass (Fin.append m μ) = totalMass m + totalMass μ := by
  simp only [totalMass_def, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private lemma tendsto_totalMass_append {ι : Type*} {l : Filter ι} {N k : ℕ}
    {m : ι → Fin N → ℝ} {μ : ι → Fin k → ℝ} {mBar : Fin N → ℝ}
    (hm_lim : ∀ i, Filter.Tendsto (fun ε ↦ m ε i) l (nhds (mBar i)))
    (hμ_lim : ∀ j, Filter.Tendsto (fun ε ↦ μ ε j) l (nhds 0)) :
    Filter.Tendsto (fun ε ↦ totalMass (Fin.append (m ε) (μ ε))) l (nhds (totalMass mBar)) := by
  have hm_sum : Filter.Tendsto (fun ε ↦ totalMass (m ε)) l (nhds (totalMass mBar)) := by
    simp only [totalMass_def]
    exact tendsto_sum_finset Finset.univ fun i _ ↦ hm_lim i
  have hμ_sum : Filter.Tendsto (fun ε ↦ totalMass (μ ε)) l (nhds 0) := by
    simp only [totalMass_def]
    exact tendsto_sum_zero_finset Finset.univ fun j _ ↦ hμ_lim j
  simpa [totalMass_append, add_zero] using hm_sum.add hμ_sum

private lemma tendsto_inv_cube_smul_sub {ι : Type*} {l : Filter ι}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ι → E} {a b : E} {c : ι → ℝ} {cBar : ℝ}
    (hc : Filter.Tendsto c l (nhds cBar))
    (hf : Filter.Tendsto f l (nhds a)) (hg : Filter.Tendsto g l (nhds b)) (hab : a ≠ b) :
    Filter.Tendsto (fun ε ↦ (c ε / ‖f ε - g ε‖ ^ 3) • (f ε - g ε)) l
      (nhds ((cBar / ‖a - b‖ ^ 3) • (a - b))) := by
  have hdiff : Filter.Tendsto (fun ε ↦ f ε - g ε) l (nhds (a - b)) := hf.sub hg
  have hden : ‖a - b‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab))
  exact (hc.div (hdiff.norm.pow 3) hden).smul hdiff

private lemma tendsto_convex_sum_smul {ι α : Type*} {l : Filter ι}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Finset α) {w : ι → α → ℝ} {f : ι → α → E} {y : E}
    (hw_nonneg : ∀ᶠ ε in l, ∀ j ∈ C, 0 ≤ w ε j)
    (hw_sum : ∀ᶠ ε in l, ∑ j ∈ C, w ε j = 1)
    (hf : ∀ j ∈ C, Filter.Tendsto (fun ε ↦ f ε j) l (nhds y)) :
    Filter.Tendsto (fun ε ↦ ∑ j ∈ C, w ε j • f ε j) l (nhds y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ ε in l, ‖(∑ j ∈ C, w ε j • f ε j) - y‖ ≤ ∑ j ∈ C, ‖f ε j - y‖ := by
    filter_upwards [hw_nonneg, hw_sum] with ε hnn hsum
    have hrew : (∑ j ∈ C, w ε j • f ε j) - y = ∑ j ∈ C, w ε j • (f ε j - y) := by
      nth_rw 1 [← one_smul ℝ y]
      rw [← hsum, Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_sub (w ε j) (f ε j) y).symm
    rw [hrew]
    refine (norm_sum_le C _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hw_le : w ε j ≤ 1 := by
      rw [← hsum]; exact Finset.single_le_sum (fun j' hj' ↦ hnn j' hj') hj
    rw [norm_smul, Real.norm_of_nonneg (hnn j hj)]
    exact mul_le_of_le_one_left (norm_nonneg _) hw_le
  have hzero : Filter.Tendsto (fun ε ↦ ∑ j ∈ C, ‖f ε j - y‖) l (nhds 0) :=
    tendsto_sum_zero_finset C fun j hj ↦ tendsto_iff_norm_sub_tendsto_zero.mp (hf j hj)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero

private lemma exists_Ioc_of_eventually_nhdsWithin_zero {P : ℝ → Prop}
    (hP : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), P ε) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀, P ε := by
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hP
  obtain ⟨δ, hδ_pos, hδ⟩ := hP
  refine ⟨δ / 2, half_pos hδ_pos, fun ε hε ↦ hδ ⟨?_, hε.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
  linarith [hε.2]

section FilterLimits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N k : ℕ}

/-- **Explicit heavy-body mutual-distance lower bound in the vanishing-mass limit**: for distinct
heavy bodies $i \ne j$, the limiting positions satisfy
$\bar{m}_i \bar{m}_j / (\bar{M}^{5/3} (N + k - 1)^2) \le \|\bar{Q}_i - \bar{Q}_j\|$. -/
theorem norm_sub_limit_heavy_ge {m : ι → Fin N → ℝ} {μ : ι → Fin k → ℝ}
    {Q : ι → Fin N → EuclideanSpace ℝ (Fin 2)} {P : ι → Fin k → EuclideanSpace ℝ (Fin 2)}
    {mBar : Fin N → ℝ} {QBar : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hm_pos : ∀ᶠ ε in l, ∀ i, 0 < m ε i) (hμ_pos : ∀ᶠ ε in l, ∀ j, 0 < μ ε j)
    (hcc : ∀ᶠ ε in l, IsNormalizedCC (Fin.append (m ε) (μ ε)) (Fin.append (Q ε) (P ε)))
    (hm_lim : ∀ i, Filter.Tendsto (fun ε ↦ m ε i) l (nhds (mBar i)))
    (hmBar_pos : ∀ i, 0 < mBar i)
    (hμ_lim : ∀ j, Filter.Tendsto (fun ε ↦ μ ε j) l (nhds 0))
    (hQ_lim : ∀ i, Filter.Tendsto (fun ε ↦ Q ε i) l (nhds (QBar i)))
    {i j : Fin N} (hij : i ≠ j) :
    mBar i * mBar j / ((totalMass mBar) ^ ((5 : ℝ) / 3) * ((N + k : ℕ) - 1 : ℝ) ^ 2) ≤
      ‖QBar i - QBar j‖ := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hi := i.isLt; have hj := j.isLt
    exact hij (Fin.ext (by omega))
  have hNk : 2 ≤ N + k := by omega
  have hMBar_pos : 0 < totalMass mBar := totalMass_pos (by omega) hmBar_pos
  have hNk1_pos : (0 : ℝ) < ((N + k : ℕ) - 1 : ℝ) := by
    have : (1 : ℝ) < (N + k : ℕ) := by exact_mod_cast (by omega : 1 < N + k)
    linarith
  let denom : ℝ → ℝ := fun M ↦ M * (M ^ ((1 : ℝ) / 3) * ((N + k : ℕ) - 1 : ℝ)) ^ 2
  have hdenom_eq : denom (totalMass mBar) =
      (totalMass mBar) ^ ((5 : ℝ) / 3) * ((N + k : ℕ) - 1 : ℝ) ^ 2 := by
    dsimp only [denom]
    rw [mul_pow, ← Real.rpow_natCast (totalMass mBar ^ ((1 : ℝ) / 3)) 2,
      ← Real.rpow_mul hMBar_pos.le, ← mul_assoc]
    congr 1
    nth_rw 1 [← Real.rpow_one (totalMass mBar)]
    rw [← Real.rpow_add hMBar_pos]
    congr 1; norm_num
  have hdenom_pos : 0 < denom (totalMass mBar) := by rw [hdenom_eq]; positivity
  have hM_lim := tendsto_totalMass_append hm_lim hμ_lim
  have hdenom_lim : Filter.Tendsto (fun ε ↦ denom (totalMass (Fin.append (m ε) (μ ε)))) l
      (nhds (denom (totalMass mBar))) :=
    hM_lim.mul (((hM_lim.rpow_const (Or.inl hMBar_pos.ne')).mul_const _).pow 2)
  have hlb_lim : Filter.Tendsto
      (fun ε ↦ m ε i * m ε j / denom (totalMass (Fin.append (m ε) (μ ε)))) l
      (nhds (mBar i * mBar j / denom (totalMass mBar))) :=
    ((hm_lim i).mul (hm_lim j)).div hdenom_lim hdenom_pos.ne'
  have hev_le : ∀ᶠ ε in l,
      m ε i * m ε j / denom (totalMass (Fin.append (m ε) (μ ε))) ≤ ‖Q ε i - Q ε j‖ := by
    filter_upwards [hm_pos, hμ_pos, hcc] with ε hm hμ hcc_ε
    have hmTot := append_pos hm hμ
    have hR := norm_le_of_isNormalizedCC hNk hmTot hcc_ε
    have hcast_ne : Fin.castAdd k i ≠ Fin.castAdd k j :=
      fun h ↦ hij (Fin.ext (by simpa only [Fin.ext_iff, Fin.val_castAdd] using h))
    simpa [denom, Fin.append_left] using dist_ge_of_isNormalizedCC hmTot hcc_ε hR hcast_ne
  rw [← hdenom_eq]
  exact le_of_tendsto_of_tendsto hlb_lim ((hQ_lim i).sub (hQ_lim j)).norm hev_le

/-- **Heavy-body uniform separation in the vanishing-mass limit**: under the vanishing-mass central
configuration hypotheses along a nontrivial filter $l$, there exists $r_H > 0$ bounding all distinct
heavy-body distances $\|\bar{Q}_i - \bar{Q}_j\|$ from below both in the limit and eventually along
$l$. -/
theorem exists_heavy_separation_of_tendsto {m : ι → Fin N → ℝ} {μ : ι → Fin k → ℝ}
    {Q : ι → Fin N → EuclideanSpace ℝ (Fin 2)} {P : ι → Fin k → EuclideanSpace ℝ (Fin 2)}
    {mBar : Fin N → ℝ} {QBar : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hm_pos : ∀ᶠ ε in l, ∀ i, 0 < m ε i) (hμ_pos : ∀ᶠ ε in l, ∀ j, 0 < μ ε j)
    (hcc : ∀ᶠ ε in l, IsNormalizedCC (Fin.append (m ε) (μ ε)) (Fin.append (Q ε) (P ε)))
    (hm_lim : ∀ i, Filter.Tendsto (fun ε ↦ m ε i) l (nhds (mBar i)))
    (hmBar_pos : ∀ i, 0 < mBar i)
    (hμ_lim : ∀ j, Filter.Tendsto (fun ε ↦ μ ε j) l (nhds 0))
    (hQ_lim : ∀ i, Filter.Tendsto (fun ε ↦ Q ε i) l (nhds (QBar i))) :
    ∃ rH > 0, (∀ i j : Fin N, i ≠ j → rH ≤ ‖QBar i - QBar j‖) ∧
      ∀ᶠ ε in l, ∀ i j : Fin N, i ≠ j → rH ≤ ‖Q ε i - Q ε j‖ := by
  by_cases hN2 : 2 ≤ N
  · have hne_univ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_univ _⟩
    let f : Fin N × Fin N → ℝ := fun p ↦ if p.1 = p.2 then 1 else ‖QBar p.1 - QBar p.2‖
    have hf_pos : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin N)), 0 < f p := by
      intro p _
      dsimp only [f]
      split_ifs with hij
      · exact zero_lt_one
      · have hMBar_pos : 0 < totalMass mBar := totalMass_pos (by omega) hmBar_pos
        have hNk1_pos : (0 : ℝ) < ((N + k : ℕ) - 1 : ℝ) := by
          have : (1 : ℝ) < (N + k : ℕ) := by exact_mod_cast (by omega : 1 < N + k)
          linarith
        have hlb_pos : 0 < mBar p.1 * mBar p.2 /
            ((totalMass mBar) ^ ((5 : ℝ) / 3) * ((N + k : ℕ) - 1 : ℝ) ^ 2) :=
          div_pos (mul_pos (hmBar_pos p.1) (hmBar_pos p.2)) (by positivity)
        exact hlb_pos.trans_le
          (norm_sub_limit_heavy_ge hm_pos hμ_pos hcc hm_lim hmBar_pos hμ_lim hQ_lim hij)
    set dMin : ℝ := Finset.univ.inf' hne_univ f
    have hdMin_pos : 0 < dMin := (Finset.lt_inf'_iff hne_univ).mpr hf_pos
    refine ⟨dMin / 2, half_pos hdMin_pos, fun i j hij ↦ ?_, ?_⟩
    · have hle : dMin ≤ f (i, j) := Finset.inf'_le f (Finset.mem_univ (i, j))
      simpa only [f, hij, ↓reduceIte] using (half_le_self hdMin_pos.le).trans hle
    · have hev_all :
          ∀ᶠ ε in l, ∀ p : Fin N × Fin N, p.1 ≠ p.2 → dMin / 2 ≤ ‖Q ε p.1 - Q ε p.2‖ := by
        refine Filter.eventually_all.mpr fun p ↦ ?_
        by_cases hij : p.1 = p.2
        · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hij hne
        · have hle : dMin ≤ ‖QBar p.1 - QBar p.2‖ := by
            simpa only [f, hij, ↓reduceIte] using Finset.inf'_le f (Finset.mem_univ p)
          have hlt : dMin / 2 < ‖QBar p.1 - QBar p.2‖ := (half_lt_self hdMin_pos).trans_le hle
          exact (((hQ_lim p.1).sub (hQ_lim p.2)).norm.eventually (eventually_gt_nhds hlt)).mono
            fun _ h _ ↦ h.le
      filter_upwards [hev_all] with ε hε i j hij
      exact hε (i, j) hij
  · refine ⟨1, zero_lt_one, fun i j hij ↦ ?_,
      Filter.Eventually.of_forall fun _ i j hij ↦ ?_⟩
    · have hi := i.isLt; have hj := j.isLt; exact absurd (Fin.ext (by omega)) hij
    · have hi := i.isLt; have hj := j.isLt; exact absurd (Fin.ext (by omega)) hij

/-- **Collision-freeness of the limiting heavy configuration** in the vanishing-mass limit. -/
theorem isCollisionFree_limit_heavy {m : ι → Fin N → ℝ} {μ : ι → Fin k → ℝ}
    {Q : ι → Fin N → EuclideanSpace ℝ (Fin 2)} {P : ι → Fin k → EuclideanSpace ℝ (Fin 2)}
    {mBar : Fin N → ℝ} {QBar : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hm_pos : ∀ᶠ ε in l, ∀ i, 0 < m ε i) (hμ_pos : ∀ᶠ ε in l, ∀ j, 0 < μ ε j)
    (hcc : ∀ᶠ ε in l, IsNormalizedCC (Fin.append (m ε) (μ ε)) (Fin.append (Q ε) (P ε)))
    (hm_lim : ∀ i, Filter.Tendsto (fun ε ↦ m ε i) l (nhds (mBar i)))
    (hmBar_pos : ∀ i, 0 < mBar i)
    (hμ_lim : ∀ j, Filter.Tendsto (fun ε ↦ μ ε j) l (nhds 0))
    (hQ_lim : ∀ i, Filter.Tendsto (fun ε ↦ Q ε i) l (nhds (QBar i))) :
    IsCollisionFree QBar := by
  obtain ⟨rH, hrH_pos, hrH_lim, _⟩ :=
    exists_heavy_separation_of_tendsto hm_pos hμ_pos hcc hm_lim hmBar_pos hμ_lim hQ_lim
  rw [isCollisionFree_iff]
  intro i j hij heq
  have hle := hrH_lim i j hij
  rw [heq, sub_self, norm_zero] at hle
  linarith

private lemma single_step_furthest_pleiad_bound {m : Fin N → ℝ} {μ : Fin k → ℝ}
    {Q : Fin N → EuclideanSpace ℝ (Fin 2)} {P : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hm : ∀ i, 0 < m i) (hμ : ∀ j, 0 < μ j)
    (hcc : IsNormalizedCC (Fin.append m μ) (Fin.append Q P))
    (i₀ : Fin N) (C : Finset (Fin k)) {j₀ : Fin k} (hj₀_mem : j₀ ∈ C)
    (hj₀_max : ∀ j ∈ C, ‖P j - Q i₀‖ ≤ ‖P j₀ - Q i₀‖) :
    0 < ‖P j₀ - Q i₀‖ ∧
      m i₀ / ‖P j₀ - Q i₀‖ ^ 2 ≤
        ‖P j₀‖ + (∑ i ∈ Finset.univ.erase i₀, m i / ‖P j₀ - Q i‖ ^ 2) +
          ∑ j ∈ Finset.univ \ C, μ j / ‖P j₀ - P j‖ ^ 2 := by
  have hQP_ne : ∀ i j, Q i ≠ P j := (isCollisionFree_append_iff.mp hcc.isCollisionFree).2.2
  set d : ℝ := ‖P j₀ - Q i₀‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (hQP_ne i₀ j₀).symm)
  set u : EuclideanSpace ℝ (Fin 2) := d⁻¹ • (P j₀ - Q i₀)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  have hu_self : ⟪P j₀ - Q i₀, u⟫_ℝ = d := by
    dsimp only [u]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    change d⁻¹ * d ^ 2 = d
    field_simp [hd_pos.ne']
  have hu_pleiad_nonneg : ∀ j ∈ C, 0 ≤ ⟪P j₀ - P j, u⟫_ℝ := by
    intro j hj
    have hcs : ⟪P j - Q i₀, u⟫_ℝ ≤ d := by
      calc ⟪P j - Q i₀, u⟫_ℝ
          ≤ ‖P j - Q i₀‖ * ‖u‖ := real_inner_le_norm _ _
        _ = ‖P j - Q i₀‖ := by rw [hu_norm, mul_one]
        _ ≤ d := hj₀_max j hj
    have hsub : P j₀ - P j = (P j₀ - Q i₀) - (P j - Q i₀) := by abel
    rw [hsub, inner_sub_left, hu_self]
    linarith
  have hlight0 : restrictedGrad m Q (P j₀) + newtonianGrad μ P j₀ = 0 := by
    have hF : ccVectorField (Fin.append m μ) (Fin.append Q P) (Fin.natAdd N j₀) = 0 :=
      congr_fun (isNormalizedCC_iff_ccVectorField_eq_zero.mp hcc).2 (Fin.natAdd N j₀)
    rwa [ccVectorField_append_light] at hF
  have hP_eq : P j₀ =
      (∑ i : Fin N, (m i / ‖P j₀ - Q i‖ ^ 3) • (P j₀ - Q i)) +
        ∑ j ∈ Finset.univ.erase j₀, (μ j / ‖P j₀ - P j‖ ^ 3) • (P j₀ - P j) := by
    rw [restrictedGrad_def, newtonianGrad_apply] at hlight0
    have hneg : (∑ j ∈ Finset.univ.erase j₀, (μ j / ‖P j₀ - P j‖ ^ 3) • (P j - P j₀)) =
        -∑ j ∈ Finset.univ.erase j₀, (μ j / ‖P j₀ - P j‖ ^ 3) • (P j₀ - P j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_neg, neg_sub]
    rw [hneg, ← sub_eq_add_neg, sub_sub, sub_eq_zero] at hlight0
    exact hlight0
  have hsplit_N : (∑ i : Fin N, (m i / ‖P j₀ - Q i‖ ^ 3) • (P j₀ - Q i)) =
      (m i₀ / d ^ 3) • (P j₀ - Q i₀) +
        ∑ i ∈ Finset.univ.erase i₀, (m i / ‖P j₀ - Q i‖ ^ 3) • (P j₀ - Q i) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
  have hsplit_k : (∑ j ∈ Finset.univ.erase j₀, (μ j / ‖P j₀ - P j‖ ^ 3) • (P j₀ - P j)) =
      (∑ j ∈ C.erase j₀, (μ j / ‖P j₀ - P j‖ ^ 3) • (P j₀ - P j)) +
        ∑ j ∈ Finset.univ \ C, (μ j / ‖P j₀ - P j‖ ^ 3) • (P j₀ - P j) := by
    have hunion : Finset.univ.erase j₀ = C.erase j₀ ∪ (Finset.univ \ C) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff,
        true_and]
      by_cases hjC : j ∈ C
      · simp [hjC]
      · have hne : j ≠ j₀ := fun h ↦ hjC (h ▸ hj₀_mem); simp [hjC, hne]
    have hdisj : Disjoint (C.erase j₀) (Finset.univ \ C) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_erase.mp h1).2
    rw [hunion, Finset.sum_union hdisj]
  have hbal : (m i₀ / d ^ 3) • (P j₀ - Q i₀) +
        (∑ j ∈ C.erase j₀, (μ j / ‖P j₀ - P j‖ ^ 3) • (P j₀ - P j)) =
      P j₀ - (∑ i ∈ Finset.univ.erase i₀, (m i / ‖P j₀ - Q i‖ ^ 3) • (P j₀ - Q i)) -
        ∑ j ∈ Finset.univ \ C, (μ j / ‖P j₀ - P j‖ ^ 3) • (P j₀ - P j) := by
    rw [hsplit_N, hsplit_k] at hP_eq
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    conv_rhs => rw [hP_eq]
    abel
  have hlhs_ge : m i₀ / d ^ 2 ≤
      ⟪(m i₀ / d ^ 3) • (P j₀ - Q i₀) +
        ∑ j ∈ C.erase j₀, (μ j / ‖P j₀ - P j‖ ^ 3) • (P j₀ - P j), u⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, hu_self, sum_inner]
    have hfirst : m i₀ / d ^ 3 * d = m i₀ / d ^ 2 := by field_simp [hd_pos.ne']
    have hsum_nn : 0 ≤ ∑ j ∈ C.erase j₀, ⟪(μ j / ‖P j₀ - P j‖ ^ 3) • (P j₀ - P j), u⟫_ℝ := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [real_inner_smul_left]
      exact mul_nonneg (div_nonneg (hμ j).le (pow_nonneg (norm_nonneg _) 3))
        (hu_pleiad_nonneg j (Finset.mem_of_mem_erase hj))
    linarith
  have hterm_norm : ∀ (c : ℝ) (hc : 0 ≤ c) (v : EuclideanSpace ℝ (Fin 2)),
      ‖(c / ‖v‖ ^ 3) • v‖ ≤ c / ‖v‖ ^ 2 := by
    intro c hc v
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc (pow_nonneg (norm_nonneg v) 3))]
    by_cases hv : ‖v‖ = 0
    · simp [hv]
    · exact le_of_eq (by field_simp [hv])
  have hrhs_le :
      ⟪P j₀ - (∑ i ∈ Finset.univ.erase i₀, (m i / ‖P j₀ - Q i‖ ^ 3) • (P j₀ - Q i)) -
        ∑ j ∈ Finset.univ \ C, (μ j / ‖P j₀ - P j‖ ^ 3) • (P j₀ - P j), u⟫_ℝ ≤
        ‖P j₀‖ + (∑ i ∈ Finset.univ.erase i₀, m i / ‖P j₀ - Q i‖ ^ 2) +
          ∑ j ∈ Finset.univ \ C, μ j / ‖P j₀ - P j‖ ^ 2 := by
    set s₁ := ∑ i ∈ Finset.univ.erase i₀, (m i / ‖P j₀ - Q i‖ ^ 3) • (P j₀ - Q i)
    set s₂ := ∑ j ∈ Finset.univ \ C, (μ j / ‖P j₀ - P j‖ ^ 3) • (P j₀ - P j)
    have hcs : ⟪P j₀ - s₁ - s₂, u⟫_ℝ ≤ ‖P j₀ - s₁ - s₂‖ := by
      simpa [hu_norm] using real_inner_le_norm (P j₀ - s₁ - s₂) u
    have htri : ‖P j₀ - s₁ - s₂‖ ≤ ‖P j₀‖ + ‖s₁‖ + ‖s₂‖ := by
      linarith [norm_sub_le (P j₀ - s₁) s₂, norm_sub_le (P j₀) s₁]
    have hs₁ : ‖s₁‖ ≤ ∑ i ∈ Finset.univ.erase i₀, m i / ‖P j₀ - Q i‖ ^ 2 :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm_norm (m i) (hm i).le _)
    have hs₂ : ‖s₂‖ ≤ ∑ j ∈ Finset.univ \ C, μ j / ‖P j₀ - P j‖ ^ 2 :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_norm (μ j) (hμ j).le _)
    linarith
  refine ⟨hd_pos, ?_⟩
  rw [hbal] at hlhs_ge
  exact hlhs_ge.trans hrhs_le

/-- **Exclusion of heavy-light collisions in the vanishing-mass limit**: no light body can converge
to the limit position of any heavy body ($\bar{Q}_i \ne \bar{P}_j$ for all $i, j$). -/
theorem ne_limit_heavy_light {m : ι → Fin N → ℝ} {μ : ι → Fin k → ℝ}
    {Q : ι → Fin N → EuclideanSpace ℝ (Fin 2)} {P : ι → Fin k → EuclideanSpace ℝ (Fin 2)}
    {mBar : Fin N → ℝ} {QBar : Fin N → EuclideanSpace ℝ (Fin 2)}
    {PBar : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hm_pos : ∀ᶠ ε in l, ∀ i, 0 < m ε i) (hμ_pos : ∀ᶠ ε in l, ∀ j, 0 < μ ε j)
    (hcc : ∀ᶠ ε in l, IsNormalizedCC (Fin.append (m ε) (μ ε)) (Fin.append (Q ε) (P ε)))
    (hm_lim : ∀ i, Filter.Tendsto (fun ε ↦ m ε i) l (nhds (mBar i)))
    (hmBar_pos : ∀ i, 0 < mBar i)
    (hμ_lim : ∀ j, Filter.Tendsto (fun ε ↦ μ ε j) l (nhds 0))
    (hQ_lim : ∀ i, Filter.Tendsto (fun ε ↦ Q ε i) l (nhds (QBar i)))
    (hP_lim : ∀ j, Filter.Tendsto (fun ε ↦ P ε j) l (nhds (PBar j)))
    (i₀ : Fin N) (j₁ : Fin k) :
    QBar i₀ ≠ PBar j₁ := by
  intro hcoll
  have hQBar_cf : IsCollisionFree QBar :=
    isCollisionFree_limit_heavy hm_pos hμ_pos hcc hm_lim hmBar_pos hμ_lim hQ_lim
  let C : Finset (Fin k) := pleiadOf PBar (QBar i₀)
  have hj₁_mem : j₁ ∈ C := mem_pleiadOf.mpr hcoll.symm
  have hC_ne : C.Nonempty := ⟨j₁, hj₁_mem⟩
  let B : ι → Fin k → ℝ := fun ε j' ↦
    ‖P ε j'‖ + (∑ i ∈ Finset.univ.erase i₀, m ε i / ‖P ε j' - Q ε i‖ ^ 2) +
      ∑ j ∈ Finset.univ \ C, μ ε j / ‖P ε j' - P ε j‖ ^ 2
  let L : ℝ := ‖QBar i₀‖ + ∑ i ∈ Finset.univ.erase i₀, mBar i / ‖QBar i₀ - QBar i‖ ^ 2
  have hL_nonneg : 0 ≤ L := add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (hmBar_pos i).le (sq_nonneg _))
  have hB_lim : ∀ j' ∈ C, Filter.Tendsto (fun ε ↦ B ε j') l (nhds L) := by
    intro j' hj'
    have hPj' : Filter.Tendsto (fun ε ↦ P ε j') l (nhds (QBar i₀)) := by
      rw [← eq_of_mem_pleiadOf hj']
      exact hP_lim j'
    have h1 : Filter.Tendsto (fun ε ↦ ‖P ε j'‖) l (nhds ‖QBar i₀‖) := hPj'.norm
    have h2 : Filter.Tendsto
        (fun ε ↦ ∑ i ∈ Finset.univ.erase i₀, m ε i / ‖P ε j' - Q ε i‖ ^ 2) l
        (nhds (∑ i ∈ Finset.univ.erase i₀, mBar i / ‖QBar i₀ - QBar i‖ ^ 2)) := by
      refine tendsto_sum_finset _ fun i hi ↦ ?_
      have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hden : ‖QBar i₀ - QBar i‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (hQBar_cf.norm_sub_ne_zero hi_ne.symm)
      exact (hm_lim i).div (((hPj'.sub (hQ_lim i)).norm).pow 2) hden
    have h3 : Filter.Tendsto
        (fun ε ↦ ∑ j ∈ Finset.univ \ C, μ ε j / ‖P ε j' - P ε j‖ ^ 2) l (nhds 0) :=
      tendsto_sum_zero_finset (Finset.univ \ C) fun j hj ↦ by
        have hj_not : j ∉ C := (Finset.mem_sdiff.mp hj).2
        have hp_ne : QBar i₀ ≠ PBar j := (ne_of_notMem_pleiadOf hj_not).symm
        have hden : ‖QBar i₀ - PBar j‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp_ne))
        have hdiv := (hμ_lim j).div (((hPj'.sub (hP_lim j)).norm).pow 2) hden
        rwa [zero_div] at hdiv
    simpa [B, L, add_zero] using (h1.add h2).add h3
  have hev_B : ∀ᶠ ε in l, ∀ j' ∈ C, B ε j' < L + 1 :=
    (Filter.eventually_all_finset C).mpr fun j' hj' ↦
      (hB_lim j' hj').eventually (eventually_lt_nhds (by linarith))
  have hL1_pos : 0 < L + 1 := by linarith
  set η : ℝ := Real.sqrt (mBar i₀ / (4 * (L + 1)))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos (hmBar_pos i₀) (by positivity))
  have hη_sq : η ^ 2 = mBar i₀ / (4 * (L + 1)) :=
    Real.sq_sqrt (div_nonneg (hmBar_pos i₀).le (by positivity))
  have hev_dist : ∀ᶠ ε in l, ∀ j' ∈ C, ‖P ε j' - Q ε i₀‖ < η := by
    refine (Filter.eventually_all_finset C).mpr fun j' hj' ↦ ?_
    have hlim0 : Filter.Tendsto (fun ε ↦ ‖P ε j' - Q ε i₀‖) l (nhds 0) := by
      have hp : PBar j' = QBar i₀ := eq_of_mem_pleiadOf hj'
      simpa [hp] using ((hP_lim j').sub (hQ_lim i₀)).norm
    exact hlim0.eventually (eventually_lt_nhds hη_pos)
  have hev_m : ∀ᶠ ε in l, mBar i₀ / 2 < m ε i₀ :=
    (hm_lim i₀).eventually (eventually_gt_nhds (half_lt_self (hmBar_pos i₀)))
  obtain ⟨ε, ⟨⟨⟨⟨hm_ε, hμ_ε⟩, hcc_ε⟩, hB_ε⟩, hdist_ε⟩, hm_gt⟩ :=
    ((((hm_pos.and hμ_pos).and hcc).and hev_B).and hev_dist |>.and hev_m).exists
  obtain ⟨j₀, hj₀_mem, hj₀_sup⟩ := Finset.exists_mem_eq_sup' hC_ne (fun j' ↦ ‖P ε j' - Q ε i₀‖)
  have hj₀_max : ∀ j ∈ C, ‖P ε j - Q ε i₀‖ ≤ ‖P ε j₀ - Q ε i₀‖ := fun j hj ↦
    hj₀_sup ▸ Finset.le_sup' (fun j' ↦ ‖P ε j' - Q ε i₀‖) hj
  obtain ⟨hd_pos, hineq⟩ :=
    single_step_furthest_pleiad_bound hm_ε hμ_ε hcc_ε i₀ C hj₀_mem hj₀_max
  have hd_lt : ‖P ε j₀ - Q ε i₀‖ < η := hdist_ε j₀ hj₀_mem
  have hd_sq_lt : ‖P ε j₀ - Q ε i₀‖ ^ 2 < η ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos hd_pos, abs_of_pos hη_pos])
  have hB_lt : B ε j₀ < L + 1 := hB_ε j₀ hj₀_mem
  have hm_le : m ε i₀ ≤ B ε j₀ * ‖P ε j₀ - Q ε i₀‖ ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hd_pos)).mp hineq
  have hprod_lt : B ε j₀ * ‖P ε j₀ - Q ε i₀‖ ^ 2 < (L + 1) * η ^ 2 := by
    have hB_nn : 0 ≤ B ε j₀ := le_trans (div_nonneg (hm_ε i₀).le (sq_nonneg _)) hineq
    nlinarith [sq_pos_of_pos hd_pos]
  have hquarter : (L + 1) * η ^ 2 = mBar i₀ / 4 := by
    rw [hη_sq]
    field_simp [hL1_pos.ne']
  linarith [hmBar_pos i₀]

/-- **Heavy-light uniform separation in the vanishing-mass limit**: under the vanishing-mass central
configuration hypotheses along a nontrivial filter $l$, there exists $r > 0$ bounding all
heavy-light distances $\|\bar{Q}_i - \bar{P}_j\|$ from below both in the limit and eventually along
$l$. -/
theorem exists_heavy_light_separation_of_tendsto {m : ι → Fin N → ℝ} {μ : ι → Fin k → ℝ}
    {Q : ι → Fin N → EuclideanSpace ℝ (Fin 2)} {P : ι → Fin k → EuclideanSpace ℝ (Fin 2)}
    {mBar : Fin N → ℝ} {QBar : Fin N → EuclideanSpace ℝ (Fin 2)}
    {PBar : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hm_pos : ∀ᶠ ε in l, ∀ i, 0 < m ε i) (hμ_pos : ∀ᶠ ε in l, ∀ j, 0 < μ ε j)
    (hcc : ∀ᶠ ε in l, IsNormalizedCC (Fin.append (m ε) (μ ε)) (Fin.append (Q ε) (P ε)))
    (hm_lim : ∀ i, Filter.Tendsto (fun ε ↦ m ε i) l (nhds (mBar i)))
    (hmBar_pos : ∀ i, 0 < mBar i)
    (hμ_lim : ∀ j, Filter.Tendsto (fun ε ↦ μ ε j) l (nhds 0))
    (hQ_lim : ∀ i, Filter.Tendsto (fun ε ↦ Q ε i) l (nhds (QBar i)))
    (hP_lim : ∀ j, Filter.Tendsto (fun ε ↦ P ε j) l (nhds (PBar j))) :
    ∃ r > 0, (∀ (i : Fin N) (j : Fin k), r ≤ ‖QBar i - PBar j‖) ∧
      ∀ᶠ ε in l, ∀ (i : Fin N) (j : Fin k), r ≤ ‖Q ε i - P ε j‖ := by
  by_cases hNk_ne : 0 < N ∧ 0 < k
  · rcases hNk_ne with ⟨hN_pos, hk_pos⟩
    have hne_univ : (Finset.univ : Finset (Fin N × Fin k)).Nonempty :=
      ⟨(⟨0, hN_pos⟩, ⟨0, hk_pos⟩), Finset.mem_univ _⟩
    have hpos_pair : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin k)),
        0 < ‖QBar p.1 - PBar p.2‖ := fun p _ ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr
        (ne_limit_heavy_light hm_pos hμ_pos hcc hm_lim hmBar_pos hμ_lim hQ_lim hP_lim p.1 p.2))
    set dMin : ℝ := Finset.univ.inf' hne_univ (fun p : Fin N × Fin k ↦ ‖QBar p.1 - PBar p.2‖)
    have hdMin_pos : 0 < dMin := (Finset.lt_inf'_iff hne_univ).mpr hpos_pair
    refine ⟨dMin / 2, half_pos hdMin_pos, fun i j ↦ ?_, ?_⟩
    · exact (half_le_self hdMin_pos.le).trans
        (Finset.inf'_le (fun p : Fin N × Fin k ↦ ‖QBar p.1 - PBar p.2‖) (Finset.mem_univ (i, j)))
    · have hev_all : ∀ᶠ ε in l, ∀ p : Fin N × Fin k, dMin / 2 ≤ ‖Q ε p.1 - P ε p.2‖ := by
        refine Filter.eventually_all.mpr fun p ↦ ?_
        have hlt : dMin / 2 < ‖QBar p.1 - PBar p.2‖ :=
          (half_lt_self hdMin_pos).trans_le
            (Finset.inf'_le (fun q : Fin N × Fin k ↦ ‖QBar q.1 - PBar q.2‖) (Finset.mem_univ p))
        exact (((hQ_lim p.1).sub (hP_lim p.2)).norm.eventually (eventually_gt_nhds hlt)).mono
          fun _ h ↦ h.le
      filter_upwards [hev_all] with ε hε i j
      exact hε (i, j)
  · refine ⟨1, zero_lt_one, fun i j ↦ ?_, Filter.Eventually.of_forall fun _ i j ↦ ?_⟩
    · exfalso; exact hNk_ne ⟨lt_of_le_of_lt (Nat.zero_le _) i.isLt,
        lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩
    · exfalso; exact hNk_ne ⟨lt_of_le_of_lt (Nat.zero_le _) i.isLt,
        lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩

private lemma pleiad_barycenter_balance {m : Fin N → ℝ} {μ : Fin k → ℝ}
    {Q : Fin N → EuclideanSpace ℝ (Fin 2)} {P : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hcc : IsNormalizedCC (Fin.append m μ) (Fin.append Q P))
    {C : Finset (Fin k)} (hΘ : ∑ j ∈ C, μ j ≠ 0) :
    (∑ j ∈ C, (μ j / ∑ j' ∈ C, μ j') • P j) =
      (∑ i : Fin N, m i •
        ∑ j ∈ C, (μ j / ∑ j' ∈ C, μ j') • ((1 / ‖P j - Q i‖ ^ 3) • (P j - Q i))) +
      ∑ l ∈ Finset.univ \ C, μ l •
        ∑ j ∈ C, (μ j / ∑ j' ∈ C, μ j') • ((1 / ‖P j - P l‖ ^ 3) • (P j - P l)) := by
  set Θ : ℝ := ∑ j' ∈ C, μ j'
  have hrow : ∀ j ∈ C, μ j • P j =
      (∑ i : Fin N, (μ j * m i / ‖P j - Q i‖ ^ 3) • (P j - Q i)) +
      (∑ l ∈ C.erase j, (μ j * μ l / ‖P j - P l‖ ^ 3) • (P j - P l)) +
      ∑ l ∈ Finset.univ \ C, (μ j * μ l / ‖P j - P l‖ ^ 3) • (P j - P l) := by
    intro j hj
    have hF : ccVectorField (Fin.append m μ) (Fin.append Q P) (Fin.natAdd N j) = 0 :=
      congr_fun (isNormalizedCC_iff_ccVectorField_eq_zero.mp hcc).2 (Fin.natAdd N j)
    rw [ccVectorField_append_light, restrictedGrad_def, newtonianGrad_apply] at hF
    have hsmul : μ j • (P j - (∑ i : Fin N, (m i / ‖P j - Q i‖ ^ 3) • (P j - Q i)) +
        ∑ l ∈ Finset.univ.erase j, (μ l / ‖P j - P l‖ ^ 3) • (P l - P j)) = 0 := by
      rw [hF, smul_zero]
    rw [smul_add, smul_sub, Finset.smul_sum, Finset.smul_sum] at hsmul
    have hN_rw : (∑ i : Fin N, μ j • (m i / ‖P j - Q i‖ ^ 3) • (P j - Q i)) =
        ∑ i : Fin N, (μ j * m i / ‖P j - Q i‖ ^ 3) • (P j - Q i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_assoc]
    have hk_neg : (∑ l ∈ Finset.univ.erase j, μ j • (μ l / ‖P j - P l‖ ^ 3) • (P l - P j)) =
        -∑ l ∈ Finset.univ.erase j, (μ j * μ l / ‖P j - P l‖ ^ 3) • (P j - P l) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul, mul_div_assoc, ← smul_neg, neg_sub]
    have hunion : Finset.univ.erase j = C.erase j ∪ (Finset.univ \ C) := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff,
        true_and]
      by_cases hlC : l ∈ C
      · simp [hlC]
      · have hne : l ≠ j := fun h ↦ hlC (h ▸ hj); simp [hlC, hne]
    have hdisj : Disjoint (C.erase j) (Finset.univ \ C) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_erase.mp h1).2
    rw [hN_rw, hk_neg, hunion, Finset.sum_union hdisj, ← sub_eq_add_neg, sub_sub,
      sub_eq_zero] at hsmul
    rw [hsmul]; abel
  have hinternal :
      ∑ j ∈ C, ∑ l ∈ C.erase j, (μ j * μ l / ‖P j - P l‖ ^ 3) • (P j - P l) = 0 := by
    let T : Fin k → Fin k → EuclideanSpace ℝ (Fin 2) :=
      fun j l ↦ (μ j * μ l / ‖P j - P l‖ ^ 3) • (P j - P l)
    have hdiag : ∀ j, T j j = 0 := fun j ↦ by simp [T]
    have hskew : ∀ j l, T l j = -T j l := fun j l ↦ by
      dsimp only [T]
      rw [mul_comm (μ l) (μ j), norm_sub_rev (P l) (P j), ← smul_neg, neg_sub]
    have hfull : (∑ j ∈ C, ∑ l ∈ C.erase j, T j l) = ∑ j ∈ C, ∑ l ∈ C, T j l := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.add_sum_erase C (fun l ↦ T j l) hj, hdiag j, zero_add]
    rw [hfull]
    have hneg : (∑ j ∈ C, ∑ l ∈ C, T j l) = -∑ j ∈ C, ∑ l ∈ C, T j l := by
      calc ∑ j ∈ C, ∑ l ∈ C, T j l
          = ∑ l ∈ C, ∑ j ∈ C, T j l := Finset.sum_comm
        _ = ∑ l ∈ C, ∑ j ∈ C, -T l j :=
            Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ hskew l j
        _ = -∑ l ∈ C, ∑ j ∈ C, T l j := by simp only [Finset.sum_neg_distrib]
    ext c
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v c) hneg
    simp only [PiLp.neg_apply, PiLp.zero_apply] at hc ⊢
    linarith
  have hsum_C : ∑ j ∈ C, μ j • P j =
      (∑ j ∈ C, ∑ i : Fin N, (μ j * m i / ‖P j - Q i‖ ^ 3) • (P j - Q i)) +
      ∑ j ∈ C, ∑ l ∈ Finset.univ \ C, (μ j * μ l / ‖P j - P l‖ ^ 3) • (P j - P l) := by
    calc ∑ j ∈ C, μ j • P j
        = ∑ j ∈ C, ((∑ i : Fin N, (μ j * m i / ‖P j - Q i‖ ^ 3) • (P j - Q i)) +
            (∑ l ∈ C.erase j, (μ j * μ l / ‖P j - P l‖ ^ 3) • (P j - P l)) +
            ∑ l ∈ Finset.univ \ C, (μ j * μ l / ‖P j - P l‖ ^ 3) • (P j - P l)) :=
          Finset.sum_congr rfl fun j hj ↦ hrow j hj
      _ = (∑ j ∈ C, ∑ i : Fin N, (μ j * m i / ‖P j - Q i‖ ^ 3) • (P j - Q i)) +
          (∑ j ∈ C, ∑ l ∈ C.erase j, (μ j * μ l / ‖P j - P l‖ ^ 3) • (P j - P l)) +
          ∑ j ∈ C, ∑ l ∈ Finset.univ \ C, (μ j * μ l / ‖P j - P l‖ ^ 3) • (P j - P l) := by
          simp only [Finset.sum_add_distrib]
      _ = _ := by rw [hinternal, add_zero]
  have hdiv := congr_arg (Θ⁻¹ • ·) hsum_C
  have hlhs : Θ⁻¹ • (∑ j ∈ C, μ j • P j) = ∑ j ∈ C, (μ j / Θ) • P j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, div_eq_inv_mul]
  have hrhs1 : Θ⁻¹ • (∑ j ∈ C, ∑ i : Fin N, (μ j * m i / ‖P j - Q i‖ ^ 3) • (P j - Q i)) =
      ∑ i : Fin N, m i • ∑ j ∈ C, (μ j / Θ) • ((1 / ‖P j - Q i‖ ^ 3) • (P j - Q i)) := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1; field_simp [hΘ]
  have hrhs2 :
      Θ⁻¹ • (∑ j ∈ C, ∑ l ∈ Finset.univ \ C, (μ j * μ l / ‖P j - P l‖ ^ 3) • (P j - P l)) =
      ∑ l ∈ Finset.univ \ C, μ l • ∑ j ∈ C, (μ j / Θ) • ((1 / ‖P j - P l‖ ^ 3) • (P j - P l)) := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1; field_simp [hΘ]
  rw [smul_add, hlhs, hrhs1, hrhs2] at hdiv
  exact hdiv

/-- **Vanishing-mass pleiad limit theorem (filter form)**: if a family of normalized $(N + k)$-body
central configurations with positive masses $(m(\varepsilon), \mu(\varepsilon))$ satisfies
$m_i(\varepsilon) \to \bar{m}_i > 0$, $\mu_j(\varepsilon) \to 0$, $Q_i(\varepsilon) \to \bar{Q}_i$,
and $P_j(\varepsilon) \to \bar{P}_j$ along a nontrivial filter $l$, then:
1. $\bar{Q}$ is a normalized central configuration for the limiting heavy masses $\bar{m}$;
2. every limiting light-body position $\bar{P}_j$ is a relative normalized central configuration of
   the restricted $(N + 1)$-body problem for $(\bar{m}, \bar{Q})$. -/
theorem isNormalizedCC_and_isRestrictedCC_of_tendsto {m : ι → Fin N → ℝ} {μ : ι → Fin k → ℝ}
    {Q : ι → Fin N → EuclideanSpace ℝ (Fin 2)} {P : ι → Fin k → EuclideanSpace ℝ (Fin 2)}
    {mBar : Fin N → ℝ} {QBar : Fin N → EuclideanSpace ℝ (Fin 2)}
    {PBar : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hm_pos : ∀ᶠ ε in l, ∀ i, 0 < m ε i) (hμ_pos : ∀ᶠ ε in l, ∀ j, 0 < μ ε j)
    (hcc : ∀ᶠ ε in l, IsNormalizedCC (Fin.append (m ε) (μ ε)) (Fin.append (Q ε) (P ε)))
    (hm_lim : ∀ i, Filter.Tendsto (fun ε ↦ m ε i) l (nhds (mBar i)))
    (hmBar_pos : ∀ i, 0 < mBar i)
    (hμ_lim : ∀ j, Filter.Tendsto (fun ε ↦ μ ε j) l (nhds 0))
    (hQ_lim : ∀ i, Filter.Tendsto (fun ε ↦ Q ε i) l (nhds (QBar i)))
    (hP_lim : ∀ j, Filter.Tendsto (fun ε ↦ P ε j) l (nhds (PBar j))) :
    IsNormalizedCC mBar QBar ∧ ∀ j : Fin k, IsRestrictedCC mBar QBar (PBar j) := by
  have hQBar_cf : IsCollisionFree QBar :=
    isCollisionFree_limit_heavy hm_pos hμ_pos hcc hm_lim hmBar_pos hμ_lim hQ_lim
  have hQP_ne : ∀ (i : Fin N) (j : Fin k), QBar i ≠ PBar j :=
    ne_limit_heavy_light hm_pos hμ_pos hcc hm_lim hmBar_pos hμ_lim hQ_lim hP_lim
  refine ⟨isNormalizedCC_iff_ccVectorField_eq_zero.mpr ⟨hQBar_cf, funext fun i ↦ ?_⟩,
    fun j₁ ↦ isRestrictedCC_iff_eq_sum.mpr ⟨fun i ↦ (hQP_ne i j₁).symm, ?_⟩⟩
  · -- Part (A): Pass the i-th heavy central-configuration equation to the limit
    let g : ι → EuclideanSpace ℝ (Fin 2) :=
      fun ε ↦ ccVectorField (Fin.append (m ε) (μ ε)) (Fin.append (Q ε) (P ε)) (Fin.castAdd k i)
    have hg_zero : Filter.Tendsto g l (nhds 0) :=
      tendsto_const_nhds.congr' (hcc.mono fun ε hcc_ε ↦
        (congr_fun (isNormalizedCC_iff_ccVectorField_eq_zero.mp hcc_ε).2 (Fin.castAdd k i)).symm)
    have hF_heavy : Filter.Tendsto (fun ε ↦ ccVectorField (m ε) (Q ε) i) l
        (nhds (ccVectorField mBar QBar i)) := by
      simp only [ccVectorField_apply, newtonianGrad_apply]
      refine (hQ_lim i).add (tendsto_sum_finset _ fun i' hi' ↦ ?_)
      have hi'_ne : i' ≠ i := (Finset.mem_erase.mp hi').1
      have hterm := tendsto_inv_cube_smul_sub (hm_lim i') (hQ_lim i') (hQ_lim i)
        (hQBar_cf.ne hi'_ne)
      simpa [norm_sub_rev] using hterm
    have hlight_pert : Filter.Tendsto
        (fun ε ↦ ∑ j : Fin k, (μ ε j / ‖Q ε i - P ε j‖ ^ 3) • (Q ε i - P ε j)) l (nhds 0) :=
      tendsto_sum_zero_finset Finset.univ fun j _ ↦ by
        simpa using tendsto_inv_cube_smul_sub (hμ_lim j) (hQ_lim i) (hP_lim j) (hQP_ne i j)
    have hg_lim : Filter.Tendsto g l (nhds (ccVectorField mBar QBar i)) := by
      have hsub := hF_heavy.sub hlight_pert
      rw [sub_zero] at hsub
      exact hsub.congr fun ε ↦ (ccVectorField_append_heavy (m ε) (Q ε) (μ ε) (P ε) i).symm
    exact tendsto_nhds_unique hg_lim hg_zero
  · -- Part (B): Average the light-body equations over the pleiad of PBar j₁
    set pStar : EuclideanSpace ℝ (Fin 2) := PBar j₁
    let C : Finset (Fin k) := pleiadOf PBar pStar
    have hC_ne : C.Nonempty := pleiadOf_nonempty PBar j₁
    let Θ : ι → ℝ := fun ε ↦ ∑ j' ∈ C, μ ε j'
    let w : ι → Fin k → ℝ := fun ε j ↦ μ ε j / Θ ε
    have hev_Θ_pos : ∀ᶠ ε in l, 0 < Θ ε :=
      hμ_pos.mono fun ε hμ ↦ Finset.sum_pos (fun j _ ↦ hμ j) hC_ne
    have hw_nonneg : ∀ᶠ ε in l, ∀ j ∈ C, 0 ≤ w ε j :=
      (hμ_pos.and hev_Θ_pos).mono fun ε ⟨hμ, hΘ⟩ j _ ↦ div_nonneg (hμ j).le hΘ.le
    have hw_sum : ∀ᶠ ε in l, ∑ j ∈ C, w ε j = 1 :=
      hev_Θ_pos.mono fun ε hΘ ↦ by
        dsimp only [w]
        rw [← Finset.sum_div, div_self hΘ.ne']
    have hc_lim : Filter.Tendsto (fun ε ↦ ∑ j ∈ C, w ε j • P ε j) l (nhds pStar) :=
      tendsto_convex_sum_smul C hw_nonneg hw_sum fun j hj ↦ by
        rw [← eq_of_mem_pleiadOf hj]
        exact hP_lim j
    have hheavy_lim : Filter.Tendsto
        (fun ε ↦ ∑ i : Fin N, m ε i •
          ∑ j ∈ C, w ε j • ((1 / ‖P ε j - Q ε i‖ ^ 3) • (P ε j - Q ε i))) l
        (nhds (∑ i : Fin N, (mBar i / ‖pStar - QBar i‖ ^ 3) • (pStar - QBar i))) := by
      refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
      have hconv_i : Filter.Tendsto
          (fun ε ↦ ∑ j ∈ C, w ε j • ((1 / ‖P ε j - Q ε i‖ ^ 3) • (P ε j - Q ε i))) l
          (nhds ((1 / ‖pStar - QBar i‖ ^ 3) • (pStar - QBar i))) :=
        tendsto_convex_sum_smul C hw_nonneg hw_sum fun j hj ↦ by
          have hpj : Filter.Tendsto (fun ε ↦ P ε j) l (nhds pStar) := by
            rw [← eq_of_mem_pleiadOf hj]
            exact hP_lim j
          exact tendsto_inv_cube_smul_sub tendsto_const_nhds hpj (hQ_lim i) (hQP_ne i j₁).symm
      have hsmul := (hm_lim i).smul hconv_i
      rwa [smul_smul, mul_one_div] at hsmul
    have hother_lim : Filter.Tendsto
        (fun ε ↦ ∑ j' ∈ Finset.univ \ C, μ ε j' •
          ∑ j ∈ C, w ε j • ((1 / ‖P ε j - P ε j'‖ ^ 3) • (P ε j - P ε j'))) l
        (nhds 0) :=
      tendsto_sum_zero_finset (Finset.univ \ C) fun j' hj' ↦ by
        have hj'_not : j' ∉ C := (Finset.mem_sdiff.mp hj').2
        have hp_ne : pStar ≠ PBar j' := (ne_of_notMem_pleiadOf hj'_not).symm
        have hconv_j' : Filter.Tendsto
            (fun ε ↦ ∑ j ∈ C, w ε j • ((1 / ‖P ε j - P ε j'‖ ^ 3) • (P ε j - P ε j'))) l
            (nhds ((1 / ‖pStar - PBar j'‖ ^ 3) • (pStar - PBar j'))) :=
          tendsto_convex_sum_smul C hw_nonneg hw_sum fun j hj ↦ by
            have hpj : Filter.Tendsto (fun ε ↦ P ε j) l (nhds pStar) := by
              rw [← eq_of_mem_pleiadOf hj]
              exact hP_lim j
            exact tendsto_inv_cube_smul_sub tendsto_const_nhds hpj (hP_lim j') hp_ne
        simpa using (hμ_lim j').smul hconv_j'
    have hrhs_lim : Filter.Tendsto
        (fun ε ↦ (∑ i : Fin N, m ε i •
            ∑ j ∈ C, w ε j • ((1 / ‖P ε j - Q ε i‖ ^ 3) • (P ε j - Q ε i))) +
          ∑ j' ∈ Finset.univ \ C, μ ε j' •
            ∑ j ∈ C, w ε j • ((1 / ‖P ε j - P ε j'‖ ^ 3) • (P ε j - P ε j'))) l
        (nhds (∑ i : Fin N, (mBar i / ‖pStar - QBar i‖ ^ 3) • (pStar - QBar i))) := by
      simpa [add_zero] using hheavy_lim.add hother_lim
    have hev_eq : (fun ε ↦ ∑ j ∈ C, w ε j • P ε j) =ᶠ[l]
        fun ε ↦ (∑ i : Fin N, m ε i •
            ∑ j ∈ C, w ε j • ((1 / ‖P ε j - Q ε i‖ ^ 3) • (P ε j - Q ε i))) +
          ∑ j' ∈ Finset.univ \ C, μ ε j' •
            ∑ j ∈ C, w ε j • ((1 / ‖P ε j - P ε j'‖ ^ 3) • (P ε j - P ε j')) :=
      (hcc.and hev_Θ_pos).mono fun ε ⟨hcc_ε, hΘ_ε⟩ ↦ pleiad_barycenter_balance hcc_ε hΘ_ε.ne'
    exact tendsto_nhds_unique hc_lim (hrhs_lim.congr' hev_eq.symm)

end FilterLimits

section ContinuousRightZeroLimits

variable {N k : ℕ}

/-- **Heavy-body uniform separation as $\varepsilon \to 0^+$**: concrete right-neighborhood
specialization producing $r_H > 0$ and $\varepsilon_0 > 0$ such that
$\|\bar{Q}_i - \bar{Q}_j\| \ge r_H$ and $\|Q_i(\varepsilon) - Q_j(\varepsilon)\| \ge r_H$ for all
$i \ne j$ and $0 < \varepsilon \le \varepsilon_0$. -/
theorem exists_heavy_separation_of_tendsto_nhdsWithin_zero {m : ℝ → Fin N → ℝ}
    {μ : ℝ → Fin k → ℝ} {Q : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)}
    {P : ℝ → Fin k → EuclideanSpace ℝ (Fin 2)} {mBar : Fin N → ℝ}
    {QBar : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hm_pos : ∀ ε > 0, ∀ i, 0 < m ε i) (hμ_pos : ∀ ε > 0, ∀ j, 0 < μ ε j)
    (hcc : ∀ ε > 0, IsNormalizedCC (Fin.append (m ε) (μ ε)) (Fin.append (Q ε) (P ε)))
    (hm_lim : ∀ i, Filter.Tendsto (fun ε ↦ m ε i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (mBar i)))
    (hmBar_pos : ∀ i, 0 < mBar i)
    (hμ_lim : ∀ j, Filter.Tendsto (fun ε ↦ μ ε j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hQ_lim : ∀ i, Filter.Tendsto (fun ε ↦ Q ε i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (QBar i))) :
    ∃ rH > 0, ∃ ε₀ > 0, (∀ i j : Fin N, i ≠ j → rH ≤ ‖QBar i - QBar j‖) ∧
      ∀ ε ∈ Set.Ioc 0 ε₀, ∀ i j : Fin N, i ≠ j → rH ≤ ‖Q ε i - Q ε j‖ := by
  obtain ⟨rH, hrH_pos, hrH_lim, hrH_ev⟩ := exists_heavy_separation_of_tendsto
    (eventually_nhdsWithin_of_forall hm_pos)
    (eventually_nhdsWithin_of_forall hμ_pos)
    (eventually_nhdsWithin_of_forall hcc)
    hm_lim hmBar_pos hμ_lim hQ_lim
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := exists_Ioc_of_eventually_nhdsWithin_zero hrH_ev
  exact ⟨rH, hrH_pos, ε₀, hε₀_pos, hrH_lim, hε₀⟩

/-- **Heavy-light uniform separation as $\varepsilon \to 0^+$**: concrete right-neighborhood
specialization producing $r > 0$ and $\varepsilon_0 > 0$ such that
$\|\bar{Q}_i - \bar{P}_j\| \ge r$ and $\|Q_i(\varepsilon) - P_j(\varepsilon)\| \ge r$ for all
$i, j$ and $0 < \varepsilon \le \varepsilon_0$. -/
theorem exists_heavy_light_separation_of_tendsto_nhdsWithin_zero {m : ℝ → Fin N → ℝ}
    {μ : ℝ → Fin k → ℝ} {Q : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)}
    {P : ℝ → Fin k → EuclideanSpace ℝ (Fin 2)} {mBar : Fin N → ℝ}
    {QBar : Fin N → EuclideanSpace ℝ (Fin 2)} {PBar : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hm_pos : ∀ ε > 0, ∀ i, 0 < m ε i) (hμ_pos : ∀ ε > 0, ∀ j, 0 < μ ε j)
    (hcc : ∀ ε > 0, IsNormalizedCC (Fin.append (m ε) (μ ε)) (Fin.append (Q ε) (P ε)))
    (hm_lim : ∀ i, Filter.Tendsto (fun ε ↦ m ε i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (mBar i)))
    (hmBar_pos : ∀ i, 0 < mBar i)
    (hμ_lim : ∀ j, Filter.Tendsto (fun ε ↦ μ ε j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hQ_lim : ∀ i, Filter.Tendsto (fun ε ↦ Q ε i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (QBar i)))
    (hP_lim : ∀ j, Filter.Tendsto (fun ε ↦ P ε j) (nhdsWithin 0 (Set.Ioi 0)) (nhds (PBar j))) :
    ∃ r > 0, ∃ ε₀ > 0, (∀ (i : Fin N) (j : Fin k), r ≤ ‖QBar i - PBar j‖) ∧
      ∀ ε ∈ Set.Ioc 0 ε₀, ∀ (i : Fin N) (j : Fin k), r ≤ ‖Q ε i - P ε j‖ := by
  obtain ⟨r, hr_pos, hr_lim, hr_ev⟩ := exists_heavy_light_separation_of_tendsto
    (eventually_nhdsWithin_of_forall hm_pos)
    (eventually_nhdsWithin_of_forall hμ_pos)
    (eventually_nhdsWithin_of_forall hcc)
    hm_lim hmBar_pos hμ_lim hQ_lim hP_lim
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := exists_Ioc_of_eventually_nhdsWithin_zero hr_ev
  exact ⟨r, hr_pos, ε₀, hε₀_pos, hr_lim, hε₀⟩

/-- **Vanishing-mass pleiad limit theorem as $\varepsilon \to 0^+$**: for any continuous
one-parameter family $(m(\varepsilon), \mu(\varepsilon), Q(\varepsilon), P(\varepsilon))$ of
normalized $(N + k)$-body central configurations defined for $\varepsilon > 0$ with positive masses,
$m_i(\varepsilon) \to \bar{m}_i > 0$, $\mu_j(\varepsilon) \to 0$, $Q_i(\varepsilon) \to \bar{Q}_i$,
and $P_j(\varepsilon) \to \bar{P}_j$ as $\varepsilon \to 0^+$, the heavy limit $\bar{Q}$ is a
normalized central configuration for $\bar{m}$ and each light limit $\bar{P}_j$ belongs to
$\mathrm{RE}(\bar{Q}_N^{\bar{m}})$. -/
theorem isNormalizedCC_and_isRestrictedCC_of_tendsto_nhdsWithin_zero {m : ℝ → Fin N → ℝ}
    {μ : ℝ → Fin k → ℝ} {Q : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)}
    {P : ℝ → Fin k → EuclideanSpace ℝ (Fin 2)} {mBar : Fin N → ℝ}
    {QBar : Fin N → EuclideanSpace ℝ (Fin 2)} {PBar : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hm_pos : ∀ ε > 0, ∀ i, 0 < m ε i) (hμ_pos : ∀ ε > 0, ∀ j, 0 < μ ε j)
    (hcc : ∀ ε > 0, IsNormalizedCC (Fin.append (m ε) (μ ε)) (Fin.append (Q ε) (P ε)))
    (hm_lim : ∀ i, Filter.Tendsto (fun ε ↦ m ε i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (mBar i)))
    (hmBar_pos : ∀ i, 0 < mBar i)
    (hμ_lim : ∀ j, Filter.Tendsto (fun ε ↦ μ ε j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hQ_lim : ∀ i, Filter.Tendsto (fun ε ↦ Q ε i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (QBar i)))
    (hP_lim : ∀ j, Filter.Tendsto (fun ε ↦ P ε j) (nhdsWithin 0 (Set.Ioi 0)) (nhds (PBar j))) :
    IsNormalizedCC mBar QBar ∧ ∀ j : Fin k, IsRestrictedCC mBar QBar (PBar j) :=
  isNormalizedCC_and_isRestrictedCC_of_tendsto
    (eventually_nhdsWithin_of_forall hm_pos)
    (eventually_nhdsWithin_of_forall hμ_pos)
    (eventually_nhdsWithin_of_forall hcc)
    hm_lim hmBar_pos hμ_lim hQ_lim hP_lim

/-- **Subsequence extraction and pleiad limit characterization**: for any sequence of normalized
$(N + k)$-body central configurations ($N + k \ge 2$) whose heavy masses converge to positive limits
$\bar{m}_i > 0$ and whose light masses converge to $0$, the a-priori size bound yields a strictly
increasing index subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ along which $(Q \circ \varphi,
P \circ \varphi)$ converges to $(\bar{Q}, \bar{P})$ with `IsNormalizedCC mBar QBar` and
`IsRestrictedCC mBar QBar (PBar j)` for all $j$. -/
theorem exists_subseq_tendsto_isNormalizedCC_and_isRestrictedCC {m : ℕ → Fin N → ℝ}
    {μ : ℕ → Fin k → ℝ} {Q : ℕ → Fin N → EuclideanSpace ℝ (Fin 2)}
    {P : ℕ → Fin k → EuclideanSpace ℝ (Fin 2)} {mBar : Fin N → ℝ}
    (hNk : 2 ≤ N + k)
    (hm_pos : ∀ s i, 0 < m s i) (hμ_pos : ∀ s j, 0 < μ s j)
    (hcc : ∀ s, IsNormalizedCC (Fin.append (m s) (μ s)) (Fin.append (Q s) (P s)))
    (hm_lim : ∀ i, Filter.Tendsto (fun s ↦ m s i) Filter.atTop (nhds (mBar i)))
    (hmBar_pos : ∀ i, 0 < mBar i)
    (hμ_lim : ∀ j, Filter.Tendsto (fun s ↦ μ s j) Filter.atTop (nhds 0)) :
    ∃ (φ : ℕ → ℕ) (QBar : Fin N → EuclideanSpace ℝ (Fin 2))
        (PBar : Fin k → EuclideanSpace ℝ (Fin 2)),
      StrictMono φ ∧
        Filter.Tendsto (Q ∘ φ) Filter.atTop (nhds QBar) ∧
        Filter.Tendsto (P ∘ φ) Filter.atTop (nhds PBar) ∧
        IsNormalizedCC mBar QBar ∧
        ∀ j : Fin k, IsRestrictedCC mBar QBar (PBar j) := by
  have hM_lim := tendsto_totalMass_append hm_lim hμ_lim
  have hM_bdd : Bornology.IsBounded (Set.range fun s ↦ totalMass (Fin.append (m s) (μ s))) :=
    Metric.isBounded_range_of_tendsto _ hM_lim
  obtain ⟨B, hB_le⟩ := hM_bdd.subset_closedBall 0
  have hB_nonneg : 0 ≤ B := by
    have h0 : totalMass (Fin.append (m 0) (μ 0)) ∈
        Set.range fun s ↦ totalMass (Fin.append (m s) (μ s)) := ⟨0, rfl⟩
    have hmem := hB_le h0
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact (norm_nonneg _).trans hmem
  set RMax : ℝ := B ^ ((1 : ℝ) / 3) * ((N + k : ℕ) - 1 : ℝ)
  have hNk1_nonneg : (0 : ℝ) ≤ ((N + k : ℕ) - 1 : ℝ) := by
    have : (1 : ℝ) ≤ (N + k : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + k)
    linarith
  have hRMax_nonneg : 0 ≤ RMax := mul_nonneg (Real.rpow_nonneg hB_nonneg _) hNk1_nonneg
  have hQP_in_ball : ∀ s : ℕ, (Q s, P s) ∈
      Metric.closedBall
        (0 : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin k → EuclideanSpace ℝ (Fin 2))) RMax := by
    intro s
    have hmTot := append_pos (hm_pos s) (hμ_pos s)
    have hMs_nn : 0 ≤ totalMass (Fin.append (m s) (μ s)) :=
      totalMass_nonneg fun a ↦ (hmTot a).le
    have hMs_le_B : totalMass (Fin.append (m s) (μ s)) ≤ B := by
      have hmem := hB_le ⟨s, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hMs_nn] at hmem
    have hbody_le : ∀ a : Fin (N + k), ‖Fin.append (Q s) (P s) a‖ ≤ RMax := by
      intro a
      refine (norm_le_of_isNormalizedCC hNk hmTot (hcc s) a).trans ?_
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hMs_nn hMs_le_B (by positivity)) hNk1_nonneg
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le
      ((pi_norm_le_iff_of_nonneg hRMax_nonneg).mpr fun i ↦ by
        simpa [Fin.append_left] using hbody_le (Fin.castAdd k i))
      ((pi_norm_le_iff_of_nonneg hRMax_nonneg).mpr fun j ↦ by
        simpa [Fin.append_right] using hbody_le (Fin.natAdd N j))
  obtain ⟨⟨QBar, PBar⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hQP_in_ball
  have hQ_sub : Filter.Tendsto (Q ∘ φ) Filter.atTop (nhds QBar) := hφ_lim.fst_nhds
  have hP_sub : Filter.Tendsto (P ∘ φ) Filter.atTop (nhds PBar) := hφ_lim.snd_nhds
  have hres := isNormalizedCC_and_isRestrictedCC_of_tendsto
    (l := Filter.atTop)
    (m := fun s ↦ m (φ s)) (μ := fun s ↦ μ (φ s))
    (Q := Q ∘ φ) (P := P ∘ φ)
    (Filter.Eventually.of_forall fun s ↦ hm_pos (φ s))
    (Filter.Eventually.of_forall fun s ↦ hμ_pos (φ s))
    (Filter.Eventually.of_forall fun s ↦ hcc (φ s))
    (fun i ↦ (hm_lim i).comp hφ_mono.tendsto_atTop)
    hmBar_pos
    (fun j ↦ (hμ_lim j).comp hφ_mono.tendsto_atTop)
    (tendsto_pi_nhds.mp hQ_sub)
    (tendsto_pi_nhds.mp hP_sub)
  exact ⟨φ, QBar, PBar, hφ_mono, hQ_sub, hP_sub, hres.1, hres.2⟩

end ContinuousRightZeroLimits

end PleiadLimits

/-! ### Intended-domain benchmark: moving $(2 + 1)$-body collinear Euler pleiad -/

section EulerPleiadBenchmark

/-- Primary orbital radius $r(\varepsilon) = (1/8 + \varepsilon)^{1/3}$ for two heavy bodies of
mass $1/2$ flanking a light body of mass $\varepsilon > 0$ at the origin. -/
noncomputable def eulerPleiadRadius (ε : ℝ) : ℝ :=
  (1 / 8 + ε) ^ ((1 : ℝ) / 3)

lemma eulerPleiadRadius_def (ε : ℝ) :
    eulerPleiadRadius ε = (1 / 8 + ε) ^ ((1 : ℝ) / 3) := by rfl

/-- Heavy-body positions $((-r(\varepsilon), 0), (r(\varepsilon), 0))$ of the $(2 + 1)$-body
collinear Euler-pleiad family. -/
noncomputable def eulerPleiadHeavy (ε : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![planarVec (-eulerPleiadRadius ε) 0, planarVec (eulerPleiadRadius ε) 0]

lemma eulerPleiadHeavy_def (ε : ℝ) :
    eulerPleiadHeavy ε =
      ![planarVec (-eulerPleiadRadius ε) 0, planarVec (eulerPleiadRadius ε) 0] := by rfl

@[simp, grind =]
lemma eulerPleiadHeavy_zero (ε : ℝ) :
    eulerPleiadHeavy ε 0 = planarVec (-eulerPleiadRadius ε) 0 := by rfl

@[simp, grind =]
lemma eulerPleiadHeavy_one (ε : ℝ) :
    eulerPleiadHeavy ε 1 = planarVec (eulerPleiadRadius ε) 0 := by rfl

private lemma eulerPleiadRadius_pos {ε : ℝ} (hε : 0 < ε) : 0 < eulerPleiadRadius ε :=
  Real.rpow_pos_of_pos (by linarith) _

private lemma eulerPleiadRadius_cube {ε : ℝ} (hε : 0 < ε) :
    eulerPleiadRadius ε ^ 3 = 1 / 8 + ε :=
  rpow_one_third_cube (by linarith)

/-- **Moving $(2 + 1)$-body normalized central configuration**: for every $\varepsilon > 0$, two
heavy bodies of mass $1/2$ at $(\pm (1/8 + \varepsilon)^{1/3}, 0)$ together with one light body of
mass $\varepsilon$ at $(0, 0)$ form a planar normalized central configuration. -/
theorem isNormalizedCC_eulerPleiad {ε : ℝ} (hε : 0 < ε) :
    IsNormalizedCC (Fin.append twoBodyEqualMass (fun _ : Fin 1 ↦ ε))
      (Fin.append (eulerPleiadHeavy ε) (fun _ : Fin 1 ↦ 0)) := by
  set r : ℝ := eulerPleiadRadius ε
  have hr_pos : 0 < r := eulerPleiadRadius_pos hε
  have hr_cube : r ^ 3 = 1 / 8 + ε := eulerPleiadRadius_cube hε
  have hdist01 : ‖eulerPleiadHeavy ε 0 - eulerPleiadHeavy ε 1‖ = 2 * r := by
    rw [eulerPleiadHeavy_zero, eulerPleiadHeavy_one, planarVec_sub, norm_planarVec]
    have hsq : (-r - r) ^ 2 + (0 - 0) ^ 2 = (2 * r) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hdist10 : ‖eulerPleiadHeavy ε 1 - eulerPleiadHeavy ε 0‖ = 2 * r := by
    rw [norm_sub_rev, hdist01]
  have hdist0L : ‖eulerPleiadHeavy ε 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ = r := by
    rw [sub_zero, eulerPleiadHeavy_zero, norm_planarVec]
    have hsq : (-r) ^ 2 + 0 ^ 2 = r ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hr_pos.le]
  have hdist1L : ‖eulerPleiadHeavy ε 1 - (0 : EuclideanSpace ℝ (Fin 2))‖ = r := by
    rw [sub_zero, eulerPleiadHeavy_one, norm_planarVec]
    have hsq : r ^ 2 + 0 ^ 2 = r ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hr_pos.le]
  have hcf : IsCollisionFree (Fin.append (eulerPleiadHeavy ε) (fun _ : Fin 1 ↦ 0)) := by
    rw [isCollisionFree_append_iff]
    refine ⟨isCollisionFree_iff.mpr (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
      ⟨fun h ↦ absurd rfl h, fun _ h ↦ ?_⟩, Fin.forall_fin_two.mpr
      ⟨fun _ h ↦ ?_, fun h ↦ absurd rfl h⟩⟩),
      isCollisionFree_iff.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      Fin.forall_fin_two.mpr ⟨fun _ h ↦ ?_, fun _ h ↦ ?_⟩⟩
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      rw [eulerPleiadHeavy_zero, eulerPleiadHeavy_one, planarVec_apply_zero,
        planarVec_apply_zero] at h0
      linarith
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      rw [eulerPleiadHeavy_zero, eulerPleiadHeavy_one, planarVec_apply_zero,
        planarVec_apply_zero] at h0
      linarith
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      rw [eulerPleiadHeavy_zero, planarVec_apply_zero, PiLp.zero_apply] at h0
      linarith
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      rw [eulerPleiadHeavy_one, planarVec_apply_zero, PiLp.zero_apply] at h0
      linarith
  have hF_eq : ∀ a : Fin (2 + 1),
      ccVectorField (Fin.append twoBodyEqualMass (fun _ : Fin 1 ↦ ε))
        (Fin.append (eulerPleiadHeavy ε) (fun _ : Fin 1 ↦ 0)) a = 0 := by
    refine fun a ↦ Fin.addCases ?_ ?_ a
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [ccVectorField_append_heavy, Fin.sum_univ_one, ccVectorField_apply,
          newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_two, sub_self, smul_zero, zero_add,
          hdist01, hdist0L, twoBodyEqualMass_apply, eulerPleiadHeavy_zero, eulerPleiadHeavy_one,
          sub_zero, planarVec_sub, planarVec_smul, planarVec_smul, planarVec_add, planarVec_sub,
          ← planarVec_zero, planarVec_ext_iff]
        refine ⟨?_, by ring⟩
        have hcalc : -r + (1 / 2 : ℝ) / (2 * r) ^ 3 * (r - -r) - ε / r ^ 3 * -r =
            -r * (r ^ 3 - (1 / 8 + ε)) / r ^ 3 := by field_simp [hr_pos.ne']; ring
        rw [hcalc, hr_cube, sub_self, mul_zero, zero_div]
      · rw [ccVectorField_append_heavy, Fin.sum_univ_one, ccVectorField_apply,
          newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_two, sub_self, smul_zero, add_zero,
          hdist10, hdist1L, twoBodyEqualMass_apply, eulerPleiadHeavy_zero, eulerPleiadHeavy_one,
          sub_zero, planarVec_sub, planarVec_smul, planarVec_smul, planarVec_add, planarVec_sub,
          ← planarVec_zero, planarVec_ext_iff]
        refine ⟨?_, by ring⟩
        have hcalc : r + (1 / 2 : ℝ) / (2 * r) ^ 3 * (-r - r) - ε / r ^ 3 * r =
            r * (r ^ 3 - (1 / 8 + ε)) / r ^ 3 := by field_simp [hr_pos.ne']; ring
        rw [hcalc, hr_cube, sub_self, mul_zero, zero_div]
    · intro j
      rw [Subsingleton.elim j 0, ccVectorField_append_light, restrictedGrad_def,
        newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_one, sub_self, smul_zero, add_zero,
        Fin.sum_univ_two, norm_sub_rev 0 (eulerPleiadHeavy ε 0),
        norm_sub_rev 0 (eulerPleiadHeavy ε 1), hdist0L, hdist1L, twoBodyEqualMass_apply,
        twoBodyEqualMass_apply, zero_sub, zero_sub, zero_sub, eulerPleiadHeavy_zero,
        eulerPleiadHeavy_one, planarVec_neg, planarVec_neg, planarVec_smul, planarVec_smul,
        planarVec_add, planarVec_neg, ← planarVec_zero, planarVec_ext_iff]
      exact ⟨by ring, by ring⟩
  exact isNormalizedCC_iff_ccVectorField_eq_zero.mpr ⟨hcf, funext hF_eq⟩

/-- **Intended-domain limit benchmark**: applying
`isNormalizedCC_and_isRestrictedCC_of_tendsto_nhdsWithin_zero` to the moving $(2 + 1)$-body
Euler-pleiad family recovers `IsNormalizedCC twoBodyEqualMass twoBodyPrimaryConfig` and
`IsRestrictedCC twoBodyEqualMass twoBodyPrimaryConfig 0` at the collinear $L_1$ origin. -/
theorem isNormalizedCC_and_isRestrictedCC_eulerPleiad_limit :
    IsNormalizedCC twoBodyEqualMass twoBodyPrimaryConfig ∧
      IsRestrictedCC twoBodyEqualMass twoBodyPrimaryConfig 0 := by
  have hr_lim : Filter.Tendsto eulerPleiadRadius (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
    have h18 : ((1 / 8 : ℝ) + 0) ^ ((1 : ℝ) / 3) = (1 / 2 : ℝ) := by
      rw [show (1 / 8 : ℝ) + 0 = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hcont : Filter.Tendsto (fun ε : ℝ ↦ (1 / 8 + ε) ^ ((1 : ℝ) / 3)) (nhds 0)
        (nhds (((1 / 8 : ℝ) + 0) ^ ((1 : ℝ) / 3))) :=
      (tendsto_const_nhds.add Filter.tendsto_id).rpow_const (Or.inl (by norm_num))
    rw [h18] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hvec_lim : ∀ s : ℝ,
      Filter.Tendsto (fun ε ↦ planarVec (s * eulerPleiadRadius ε) 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (planarVec (s * (1 / 2)) 0)) := by
    intro s
    have hrew : (fun ε ↦ planarVec (s * eulerPleiadRadius ε) 0) =
        fun ε ↦ (s * eulerPleiadRadius ε) • planarVec 1 0 := by
      ext ε c; fin_cases c <;> simp
    have hrew0 : planarVec (s * (1 / 2)) 0 = (s * (1 / 2)) • planarVec 1 0 := by
      ext c; fin_cases c <;> simp
    rw [hrew, hrew0]
    exact (hr_lim.const_mul s).smul_const (planarVec 1 0)
  have hQ_lim : ∀ i : Fin 2,
      Filter.Tendsto (fun ε ↦ eulerPleiadHeavy ε i) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (twoBodyPrimaryConfig i)) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have h0 := hvec_lim (-1)
      have heq : (-1 : ℝ) * (1 / 2) = -1 / 2 := by ring
      rw [heq, ← twoBodyPrimaryConfig_zero] at h0
      exact h0.congr fun ε ↦ by simp [eulerPleiadHeavy_zero]
    · have h1 := hvec_lim 1
      rw [one_mul, ← twoBodyPrimaryConfig_one] at h1
      exact h1.congr fun ε ↦ by simp [eulerPleiadHeavy_one]
  have hres := isNormalizedCC_and_isRestrictedCC_of_tendsto_nhdsWithin_zero
    (m := fun _ ↦ twoBodyEqualMass) (μ := fun ε _ ↦ ε)
    (Q := eulerPleiadHeavy) (P := fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
    (mBar := twoBodyEqualMass) (QBar := twoBodyPrimaryConfig)
    (PBar := fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 2)))
    (fun _ _ i ↦ by rw [twoBodyEqualMass_apply]; norm_num)
    (fun ε hε _ ↦ hε)
    (fun _ hε ↦ isNormalizedCC_eulerPleiad hε)
    (fun _ ↦ tendsto_const_nhds)
    (fun i ↦ by rw [twoBodyEqualMass_apply]; norm_num)
    (fun _ ↦ tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id)
    hQ_lim
    (fun _ ↦ tendsto_const_nhds)
  exact ⟨hres.1, hres.2 0⟩

end EulerPleiadBenchmark

/-! ### Section 5: Rotational diagonalization bridge (`IsInducedCC` ↔ `IsAnisotropicCC`) -/

section DiagonalizationBridge

variable {N k : ℕ}

/-- **Potential identification under a diagonal restricted Hessian**: when
$\nabla_p^2 V_{\mathrm{res}}(Q_N^m, x)(v) = (a v_0, b v_1)$, the induced cluster potential
$\widetilde{W}$ coincides with `anisotropicPotential μ a b`. -/
theorem inducedPotential_eq_anisotropicPotential {m : Fin N → ℝ}
    {Q : Fin N → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hH : ∀ v : EuclideanSpace ℝ (Fin 2),
      restrictedHessian m Q x v = planarVec (a * v 0) (b * v 1))
    (μ : Fin k → ℝ) (P : Fin k → EuclideanSpace ℝ (Fin 2)) :
    inducedPotential m Q x μ P = anisotropicPotential μ a b P := by
  rw [inducedPotential_def, anisotropicPotential_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hH (P j)]
  nth_rw 3 [← planarVec_eta (P j)]
  rw [inner_planarVec]
  ring

/-- **Residual identification under a diagonal restricted Hessian**: when
$\nabla_p^2 V_{\mathrm{res}}(Q_N^m, x)(v) = (a v_0, b v_1)$, the Euclidean partial-derivative
residual `inducedResidual m Q x μ` coincides identically with
`anisotropicResidual μ a b`. -/
theorem inducedResidual_eq_anisotropicResidual {m : Fin N → ℝ}
    {Q : Fin N → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hH : ∀ v : EuclideanSpace ℝ (Fin 2),
      restrictedHessian m Q x v = planarVec (a * v 0) (b * v 1))
    (μ : Fin k → ℝ) (P : Fin k → EuclideanSpace ℝ (Fin 2)) :
    inducedResidual m Q x μ P = anisotropicResidual μ a b P := by
  ext j c
  rw [inducedResidual_apply, inducedGrad_apply, hH (P j), smul_add, planarVec_smul,
    anisotropicResidual_apply, gravForce_eq_neg_smul_newtonianGrad, sub_neg_eq_add]
  fin_cases c <;> simp [mul_assoc]

/-- **Equivalence between `IsInducedCC` and `IsAnisotropicCC`** when
$\nabla_p^2 V_{\mathrm{res}}(Q_N^m, x)$ is diagonal with eigenvalues $(a, b)$. -/
theorem isInducedCC_iff_isAnisotropicCC {m : Fin N → ℝ}
    {Q : Fin N → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hH : ∀ v : EuclideanSpace ℝ (Fin 2),
      restrictedHessian m Q x v = planarVec (a * v 0) (b * v 1))
    {μ : Fin k → ℝ} {P : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsInducedCC m Q x μ P ↔ IsAnisotropicCC μ a b P := by
  rw [isInducedCC_iff_inducedResidual_eq_zero, isAnisotropicCC_iff_anisotropicResidual_eq_zero,
    inducedResidual_eq_anisotropicResidual hH]

/-- **Non-degeneracy equivalence under a diagonal restricted Hessian**:
`IsNonDegenerateInducedCC m Q x μ P` holds if and only if `IsAnisotropicCC μ a b P` holds
and `fderiv ℝ (anisotropicResidual μ a b) P` is bijective. -/
theorem isNonDegenerateInducedCC_iff_anisotropic {m : Fin N → ℝ}
    {Q : Fin N → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hH : ∀ v : EuclideanSpace ℝ (Fin 2),
      restrictedHessian m Q x v = planarVec (a * v 0) (b * v 1))
    {μ : Fin k → ℝ} {P : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsNonDegenerateInducedCC m Q x μ P ↔
      IsAnisotropicCC μ a b P ∧ Function.Bijective (fderiv ℝ (anisotropicResidual μ a b) P) := by
  have hfun : inducedResidual m Q x μ = anisotropicResidual μ a b :=
    funext (inducedResidual_eq_anisotropicResidual hH μ)
  rw [isNonDegenerateInducedCC_iff, isInducedCC_iff_isAnisotropicCC hH, hfun]

/-- Under a diagonal restricted Hessian $v \mapsto (a v_0, b v_1)$, bijectivity of
`restrictedHessian m Q x` is equivalent to $a \ne 0$ and $b \ne 0$. -/
theorem bijective_restrictedHessian_iff_ne_zero {m : Fin N → ℝ}
    {Q : Fin N → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hH : ∀ v : EuclideanSpace ℝ (Fin 2),
      restrictedHessian m Q x v = planarVec (a * v 0) (b * v 1)) :
    Function.Bijective (restrictedHessian m Q x) ↔ a ≠ 0 ∧ b ≠ 0 := by
  refine ⟨fun hbij ↦ ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩, fun ⟨ha, hb⟩ ↦ ⟨?_, ?_⟩⟩
  · have heq : restrictedHessian m Q x (planarVec 1 0) = restrictedHessian m Q x 0 := by
      rw [map_zero, hH, planarVec_apply_zero, planarVec_apply_one, ha, zero_mul, mul_zero,
        planarVec_zero]
    have h10 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hbij.1 heq)
    simp at h10
  · have heq : restrictedHessian m Q x (planarVec 0 1) = restrictedHessian m Q x 0 := by
      rw [map_zero, hH, planarVec_apply_zero, planarVec_apply_one, hb, zero_mul, mul_zero,
        planarVec_zero]
    have h01 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hbij.1 heq)
    simp at h01
  · intro u v huv
    rw [hH u, hH v, planarVec_ext_iff] at huv
    rw [← planarVec_eta u, ← planarVec_eta v, planarVec_ext_iff]
    exact ⟨mul_left_cancel₀ ha huv.1, mul_left_cancel₀ hb huv.2⟩
  · intro w
    refine ⟨planarVec (a⁻¹ * w 0) (b⁻¹ * w 1), ?_⟩
    rw [hH, planarVec_apply_zero, planarVec_apply_one, mul_inv_cancel_left₀ ha,
      mul_inv_cancel_left₀ hb, planarVec_eta]

private lemma exists_planarRot_symmOp_eq_planarVec
    (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hsym : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ) :
    ∃ θ a b : ℝ, ∀ v : EuclideanSpace ℝ (Fin 2),
      planarRot θ (H ((planarRot θ).symm v)) = planarVec (a * v 0) (b * v 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := planarVec 1 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := planarVec 0 1
  have hbasis : ∀ w : EuclideanSpace ℝ (Fin 2), w = w 0 • e₀ + w 1 • e₁ := fun w ↦ by
    ext c; fin_cases c <;> simp [e₀, e₁]
  have hcoord0 : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪w, e₀⟫_ℝ = w 0 := fun w ↦ by
    nth_rw 1 [← planarVec_eta w]; rw [inner_planarVec]; ring
  have hcoord1 : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪w, e₁⟫_ℝ = w 1 := fun w ↦ by
    nth_rw 1 [← planarVec_eta w]; rw [inner_planarVec]; ring
  set α : ℝ := H e₀ 0
  set β : ℝ := H e₀ 1
  set γ : ℝ := H e₁ 1
  have hHe1_0 : H e₁ 0 = β := by
    rw [← hcoord0 (H e₁), hsym e₁ e₀, real_inner_comm, hcoord1 (H e₀)]
  obtain ⟨φ, hφ⟩ := exists_planarRot_eq_planarVec_norm (planarVec (α - γ) (2 * β))
  have hφ1 : Real.sin φ * (α - γ) + Real.cos φ * (2 * β) = 0 := by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hφ
    simpa only [planarRot_apply_one, planarVec_apply_zero, planarVec_apply_one] using h
  set θ : ℝ := φ / 2
  have h2θ : 2 * θ = φ := by ring
  let M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ planarRot θ (H ((planarRot θ).symm v))
  have hM_sym : ∀ u v, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ := by
    intro u v
    dsimp only [M]
    nth_rw 1 [← (planarRot θ).apply_symm_apply v]
    rw [(planarRot θ).inner_map_map, hsym]
    nth_rw 2 [← (planarRot θ).apply_symm_apply u]
    rw [(planarRot θ).inner_map_map]
  have hMe0_1 : M e₀ 1 = 0 := by
    have hsymm_e0 : (planarRot θ).symm e₀ = Real.cos θ • e₀ + (-Real.sin θ) • e₁ := by
      rw [planarRot_symm, hbasis (planarRot (-θ) e₀)]; simp [e₀]
    have hH_apply : H ((planarRot θ).symm e₀) = Real.cos θ • H e₀ + (-Real.sin θ) • H e₁ := by
      rw [hsymm_e0, map_add, map_smul, map_smul]
    dsimp only [M]
    rw [hH_apply, planarRot_apply_one]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hHe1_0]
    change Real.sin θ * (Real.cos θ * α + -Real.sin θ * β) +
      Real.cos θ * (Real.cos θ * β + -Real.sin θ * γ) = 0
    have htrig : Real.sin θ * (Real.cos θ * α + -Real.sin θ * β) +
          Real.cos θ * (Real.cos θ * β + -Real.sin θ * γ) =
        (1 / 2) * ((2 * Real.sin θ * Real.cos θ) * (α - γ) +
          (Real.cos θ ^ 2 - Real.sin θ ^ 2) * (2 * β)) := by ring
    rw [htrig, ← Real.sin_two_mul, ← Real.cos_two_mul', h2θ, hφ1, mul_zero]
  have hMe1_0 : M e₁ 0 = 0 := by
    rw [← hcoord0 (M e₁), hM_sym e₁ e₀, real_inner_comm, hcoord1 (M e₀), hMe0_1]
  refine ⟨θ, M e₀ 0, M e₁ 1, fun v ↦ ?_⟩
  have hlin : M v = v 0 • M e₀ + v 1 • M e₁ := by
    dsimp only [M]; nth_rw 1 [hbasis v]; simp only [map_add, map_smul]
  change M v = _
  rw [hlin, ← planarVec_eta (M e₀), ← planarVec_eta (M e₁), hMe0_1, hMe1_0]
  simp [mul_comm]

/-- **Planar $\mathrm{SO}(2)$ diagonalization of `restrictedHessian`**: for any heavy-body
masses $m$, planar configuration $Q$, and evaluation point $x \in \mathbb{R}^2$, there exist a
rotation angle $\theta \in \mathbb{R}$ and real eigenvalues $a, b \in \mathbb{R}$ such that
conjugating `restrictedHessian m Q x` by `planarRot θ` produces the diagonal operator
$v \mapsto (a v_0, b v_1)$. -/
theorem exists_planarRot_restrictedHessian_eq_planarVec (m : Fin N → ℝ)
    (Q : Fin N → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ a b : ℝ, ∀ v : EuclideanSpace ℝ (Fin 2),
      planarRot θ (restrictedHessian m Q x ((planarRot θ).symm v)) =
        planarVec (a * v 0) (b * v 1) :=
  exists_planarRot_symmOp_eq_planarVec (restrictedHessian m Q x)
    (inner_restrictedHessian_left m Q x)

/-- **Rotational reduction from `IsInducedCC` to `IsAnisotropicCC`**: for any
planar heavy-body configuration $(m, Q)$ and point $x \in \mathbb{R}^2$, there exist a planar
rotation angle $\theta \in \mathbb{R}$ and anisotropy parameters $a, b \in \mathbb{R}$ diagonalizing
$\nabla_p^2 V_{\mathrm{res}}(Q_N^m, x)$ and reducing `inducedPotential`, `IsInducedCC`, and
`IsNonDegenerateInducedCC` at $(m, Q, x)$ to `anisotropicPotential`, `IsAnisotropicCC`, and
bijectivity of `fderiv ℝ (anisotropicResidual μ a b)` along the rotated light configuration
`planarRot θ ∘ P`. -/
theorem exists_planarRot_isInducedCC_iff_isAnisotropicCC (m : Fin N → ℝ)
    (Q : Fin N → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ a b : ℝ,
      (∀ v : EuclideanSpace ℝ (Fin 2),
        planarRot θ (restrictedHessian m Q x ((planarRot θ).symm v)) =
          planarVec (a * v 0) (b * v 1)) ∧
      ∀ {k : ℕ} (μ : Fin k → ℝ) (P : Fin k → EuclideanSpace ℝ (Fin 2)),
        inducedPotential m Q x μ P = anisotropicPotential μ a b (planarRot θ ∘ P) ∧
        (IsInducedCC m Q x μ P ↔ IsAnisotropicCC μ a b (planarRot θ ∘ P)) ∧
        (IsNonDegenerateInducedCC m Q x μ P ↔
          IsAnisotropicCC μ a b (planarRot θ ∘ P) ∧
            Function.Bijective (fderiv ℝ (anisotropicResidual μ a b) (planarRot θ ∘ P))) := by
  obtain ⟨θ, a, b, hdiag⟩ := exists_planarRot_restrictedHessian_eq_planarVec m Q x
  have hH_rot : ∀ v : EuclideanSpace ℝ (Fin 2),
      restrictedHessian m (planarRot θ ∘ Q) (planarRot θ x) v =
        planarVec (a * v 0) (b * v 1) := fun v ↦ by
    rw [restrictedHessian_comp_linearIsometryEquiv_apply (planarRot θ) m Q x v, hdiag v]
  refine ⟨θ, a, b, hdiag, fun μ P ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [← inducedPotential_comp_linearIsometry (planarRot θ) m Q x μ P,
      inducedPotential_eq_anisotropicPotential hH_rot]
  · rw [← isInducedCC_comp_linearIsometry_iff (planarRot θ),
      isInducedCC_iff_isAnisotropicCC hH_rot]
  · rw [← isNonDegenerateInducedCC_comp_linearIsometry_iff (planarRot θ),
      isNonDegenerateInducedCC_iff_anisotropic hH_rot]

/-- **Orthogonal-frame reduction from `IsInducedCC` to `IsAnisotropicCC`**:
packaging the $\mathrm{SO}(2)$ diagonalization rotation as a real linear isometric equivalence
$O : \mathbb{R}^2 \simeq_{\ell_i} \mathbb{R}^2$. -/
theorem exists_linearIsometryEquiv_isInducedCC_iff_isAnisotropicCC (m : Fin N → ℝ)
    (Q : Fin N → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      (∀ v : EuclideanSpace ℝ (Fin 2),
        O (restrictedHessian m Q x (O.symm v)) = planarVec (a * v 0) (b * v 1)) ∧
      ∀ {k : ℕ} (μ : Fin k → ℝ) (P : Fin k → EuclideanSpace ℝ (Fin 2)),
        inducedPotential m Q x μ P = anisotropicPotential μ a b (O ∘ P) ∧
        (IsInducedCC m Q x μ P ↔ IsAnisotropicCC μ a b (O ∘ P)) ∧
        (IsNonDegenerateInducedCC m Q x μ P ↔
          IsAnisotropicCC μ a b (O ∘ P) ∧
            Function.Bijective (fderiv ℝ (anisotropicResidual μ a b) (O ∘ P))) := by
  obtain ⟨θ, a, b, hdiag, hred⟩ := exists_planarRot_isInducedCC_iff_isAnisotropicCC m Q x
  exact ⟨planarRot θ, a, b, hdiag, hred⟩

end DiagonalizationBridge

end Papers.arxiv_2109_09110

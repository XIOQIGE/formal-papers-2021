module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amra Rekić-Vuković, Nermin Okičić,
   "Another look at the continuity of moduli of noncompact convexity", arXiv:2111.12407v1,
   https://arxiv.org/abs/2111.12407. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12407.DaySpaces

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Minimal-Set Moduli, Separations, and Non-Minimalizability in $\ell_p(\mathbb{N}, \mathbb{R})$

This module formalizes the sequence-space evaluations, strict moduli separations, subhomogeneity
estimates, boundary counterexamples, and non-minimalizability consequences of Section 2 of Amra
Rekić-Vuković and Nermin Okičić, *"Another look at the continuity of moduli of noncompact
convexity"* (`arXiv:2111.12407v1`), building on `Papers.arxiv_2111_12407.MinimalModulus` and
`Papers.arxiv_2111_12407.DaySpaces`:

* **$\alpha$-to-$\chi$ minimal-set transfer** (Lemma 2.7 / `L7`, lines 202–208):
  `lp_isMinimalFor_hausdorff_of_kuratowski` proves that for $1 \le p < \infty$, every bounded
  $\alpha$-minimal subset $A \subseteq \ell_p(\mathbb{N}, \mathbb{R})$ is $\chi$-minimal and
  satisfies $\alpha(A) = 2^{1/p}\chi(A)$.
* **Exact closed-form minimal-set moduli in $\ell_p(\mathbb{N}, \mathbb{R})$** ($1 < p < \infty$):
  `lp_minimalHausdorffModulus`, `lp_minimalIstratescuModulus`, and `lp_minimalKuratowskiModulus`
  evaluate $\Delta'_{\ell_p, \chi}(\varepsilon) = 1 - (1 - \varepsilon^p)^{1/p}$ on $[0, 1]$ and
  $\Delta'_{\ell_p, \beta}(\varepsilon) = \Delta'_{\ell_p, \alpha}(\varepsilon) =
  1 - (1 - \varepsilon^p / 2)^{1/p}$ on $[0, 2^{1/p}]$.
* **Strict classical-vs-minimal separation** (lines 116–124):
  `lp_kuratowskiModulus_lt_minimalModulus_of_one_lt` and `lp_kuratowskiModulus_lt_minimalModulus`
  establish $\Delta_{\ell_p, \alpha}(\varepsilon) < \Delta'_{\ell_p, \alpha}(\varepsilon)$ on
  $\varepsilon \in (0, 2^{1/p}]$, paired with `lp_kuratowskiModulus_eq_minimalModulus_at_zero`.
* **Subhomogeneity, scaling, and $\alpha$-vs-$\chi$ minimal-modulus separation** (lines 210–218):
  `lp_hausdorffModulus_mul_le` and `lp_minimalHausdorffModulus_mul_le` prove Banaś's subhomogeneity
  inequality $\Delta'_{\ell_p, \chi}(c\varepsilon) \le c\,\Delta'_{\ell_p, \chi}(\varepsilon)$ for
  $c \in [0, 1]$ and $\varepsilon \in [0, 1]$, yielding the chain
  $\Delta'_{\ell_p, \alpha}(\varepsilon) = \Delta'_{\ell_p, \chi}(2^{-1/p}\varepsilon) \le
  2^{-1/p}\Delta'_{\ell_p, \chi}(\varepsilon) < \Delta'_{\ell_p, \chi}(\varepsilon)$
  (`lp_minimalKuratowskiModulus_eq_minimalHausdorffModulus_scaled`,
  `lp_minimalKuratowskiModulus_le_two_neg_rpow_minimalHausdorffModulus`,
  `lp_minimalKuratowskiModulus_lt_minimalHausdorffModulus`), together with the counterexample
  `not_forall_lp_kuratowski_eq_two_rpow_hausdorff` on $\ell_2(\mathbb{N}, \mathbb{R})$ and the
  boundary equalities at $\varepsilon = 0$, for $\varepsilon \ge 2^{1/p}$, and on
  $\ell_1(\mathbb{N}, \mathbb{R})$.
* **Non-minimalizability of $\alpha$ on $\ell_p(\mathbb{N}, \mathbb{R})$** (lines 235–237):
  `not_isMinimalizable_kuratowski_lp` and `not_isMinimalizable_kuratowski_lp_of_two_le`, plus the
  assumption-free joint witness `intended_domain_sanity_witness` on $\ell_2(\mathbb{N}, \mathbb{R})$
  and `DayD1`.

## Main declarations

* `Papers.arxiv_2111_12407.lp_isMinimalFor_hausdorff_of_kuratowski`.
* `Papers.arxiv_2111_12407.lp_minimalHausdorffModulus`,
  `Papers.arxiv_2111_12407.lp_minimalIstratescuModulus`,
  `Papers.arxiv_2111_12407.lp_minimalKuratowskiModulus`.
* `Papers.arxiv_2111_12407.lp_kuratowskiModulus_lt_minimalModulus_of_one_lt`,
  `Papers.arxiv_2111_12407.lp_kuratowskiModulus_lt_minimalModulus`,
  `Papers.arxiv_2111_12407.lp_kuratowskiModulus_eq_minimalModulus_at_zero`.
* `Papers.arxiv_2111_12407.lp_hausdorffModulus_mul_le`,
  `Papers.arxiv_2111_12407.lp_minimalHausdorffModulus_mul_le`,
  `Papers.arxiv_2111_12407.lp_minimalKuratowskiModulus_eq_minimalHausdorffModulus_scaled`,
  `Papers.arxiv_2111_12407.lp_minimalKuratowskiModulus_le_two_neg_rpow_minimalHausdorffModulus`,
  `Papers.arxiv_2111_12407.lp_minimalKuratowskiModulus_lt_minimalHausdorffModulus`.
* `Papers.arxiv_2111_12407.not_forall_lp_kuratowski_eq_two_rpow_hausdorff`,
  `Papers.arxiv_2111_12407.lp_minimalKuratowskiModulus_eq_minimalHausdorffModulus_at_zero`,
  `Papers.arxiv_2111_12407.lp_minimalKuratowskiModulus_eq_minimalHausdorffModulus_of_ge`,
  `Papers.arxiv_2111_12407.lp_one_minimalKuratowskiModulus_eq_minimalHausdorffModulus`.
* `Papers.arxiv_2111_12407.not_isMinimalizable_kuratowski_lp`,
  `Papers.arxiv_2111_12407.not_isMinimalizable_kuratowski_lp_of_two_le`,
  `Papers.arxiv_2111_12407.intended_domain_sanity_witness`.

## Source correspondence

* Section 2 of `arXiv:2111.12407v1`: $\ell_p$ strict inequality display (lines 116–124), Lemma 2.7
  (`L7`, lines 202–208), subhomogeneity and strict minimal-modulus display (lines 210–218), and
  $\ell_p$ non-minimalizability (lines 235–237).

## Formalization Notes

* Line 210 states that `α(A) = 2 ^ (1 / p) * χ(A)` holds for all `A ⊂ ℓ_p` (`1 ≤ p < ∞`); this
  proportionality holds for `α`-minimal bounded sets, whereas for `A = closedBall 0 1 ⊆ ℓ_2(ℕ, ℝ)`
  one has `α(A) = 2 ≠ √2 = 2 ^ (1 / 2) * χ(A)` (`not_forall_lp_kuratowski_eq_two_rpow_hausdorff`).
* Subhomogeneity `Δ'_{ℓ_p, χ}(c * ε) ≤ c * Δ'_{ℓ_p, χ}(ε)` (`c ∈ [0, 1]`) holds on `[0, 1]`, and
  strict inequalities between moduli in `ℓ_p` (lines 118–123, 212–217, 236) hold on
  `ε ∈ (0, 2 ^ (1 / p))` (or `(0, 2 ^ (1 / p)]` for `Δ_{ℓ_p, α} < Δ'_{ℓ_p, α}`) for `1 < p < ∞`,
  while equality holds at `ε = 0`, for `ε ≥ 2 ^ (1 / p)` (or `ε ≥ 2`), and on `ℓ_1(ℕ, ℝ)` across
  `[0, 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2111_12407

open Set Metric Bornology Filter Topology
open scoped ENNReal

private local instance instFactOneLeOfRealTwoModuli : Fact (1 ≤ ENNReal.ofReal 2) :=
  ⟨by norm_num⟩

section LinearIsometryTransport

private lemma eKuratowskiMeasure_image_le_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (S : Set E) :
    Metric.eKuratowskiMeasure (e '' S) ≤ Metric.eKuratowskiMeasure S := by
  simpa using e.isometry.lipschitzWith.eKuratowskiMeasure_image_le S

private lemma kuratowskiMeasure_image_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (A : Set E) :
    Metric.kuratowskiMeasure (e '' A) = Metric.kuratowskiMeasure A := by
  have he : Metric.eKuratowskiMeasure (e '' A) = Metric.eKuratowskiMeasure A := by
    refine le_antisymm (eKuratowskiMeasure_image_le_linearIsometryEquiv e A) ?_
    have himg : e.symm '' (e '' A) = A := by ext x; simp
    simpa [himg] using eKuratowskiMeasure_image_le_linearIsometryEquiv e.symm (e '' A)
  simp [Metric.kuratowskiMeasure_def, he]

private lemma hausdorffNoncompactness_image_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (A : Set E) :
    Metric.hausdorffNoncompactness (e '' A) = Metric.hausdorffNoncompactness A :=
  e.toIsometryEquiv.hausdorffNoncompactness_image A

private lemma isMinimalFor_image_of_measure_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    {φE : Set E → ℝ} {φF : Set F → ℝ} (heq : ∀ S : Set E, φF (e '' S) = φE S) {A : Set E}
    (hmin : Metric.IsMinimalFor φE A) : Metric.IsMinimalFor φF (e '' A) := by
  refine ⟨hmin.1.image e.injective.injOn, e.isometry.lipschitzWith.isBounded_image hmin.2.1,
    fun B hB hB_inf ↦ ?_⟩
  have hpre_sub : e.symm '' B ⊆ A := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxA, rfl⟩ := hB hy
    simpa using hxA
  have himg_pre : e '' (e.symm '' B) = B := by ext y; simp
  rw [← himg_pre, heq, heq]
  exact hmin.2.2 _ hpre_sub (hB_inf.image e.symm.injective.injOn)

private lemma noncompactConvexityModulus_le_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {φE : Set E → ℝ} {φF : Set F → ℝ}
    (heq : ∀ S : Set E, φF (e '' S) = φE S) (ε : ℝ) :
    NormedSpace.noncompactConvexityModulus F φF ε ≤
      NormedSpace.noncompactConvexityModulus E φE ε := by
  refine NormedSpace.le_noncompactConvexityModulus_iff.mpr
    ⟨NormedSpace.noncompactConvexityModulus_le_one _ _ _, fun A hA hφA ↦ ?_⟩
  have himg_sub : e '' A ⊆ Metric.closedBall (0 : F) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, e.norm_map]
    exact mem_closedBall_zero_iff.mp (hA hx)
  have hconv : convexHull ℝ (e '' A) = e '' convexHull ℝ A :=
    (LinearMap.image_convexHull e.toLinearMap A).symm
  have hinf : Metric.infDist (0 : F) (convexHull ℝ (e '' A)) =
      Metric.infDist (0 : E) (convexHull ℝ A) := by
    rw [hconv, ← map_zero e, Metric.infDist_image e.isometry]
  have hmod := NormedSpace.noncompactConvexityModulus_le himg_sub ((heq A).symm ▸ hφA)
  rwa [hinf] at hmod

private lemma noncompactConvexityModulus_congr_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {φE : Set E → ℝ} {φF : Set F → ℝ}
    (heq : ∀ S : Set E, φF (e '' S) = φE S) (ε : ℝ) :
    NormedSpace.noncompactConvexityModulus E φE ε =
      NormedSpace.noncompactConvexityModulus F φF ε := by
  refine le_antisymm ?_ (noncompactConvexityModulus_le_linearIsometryEquiv e heq ε)
  refine noncompactConvexityModulus_le_linearIsometryEquiv e.symm (fun S ↦ ?_) ε
  have himg : e '' (e.symm '' S) = S := by ext y; simp
  rw [← heq (e.symm '' S), himg]

private lemma minimalModulus_le_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {φE : Set E → ℝ} {φF : Set F → ℝ}
    (heq : ∀ S : Set E, φF (e '' S) = φE S) (ε : ℝ) :
    minimalNoncompactConvexityModulus F φF ε ≤
      minimalNoncompactConvexityModulus E φE ε := by
  refine le_minimalNoncompactConvexityModulus_iff.mpr
    ⟨minimalNoncompactConvexityModulus_le_one _ _ _, fun A hA hAmin hφA ↦ ?_⟩
  have himg_sub : e '' A ⊆ Metric.closedBall (0 : F) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, e.norm_map]
    exact mem_closedBall_zero_iff.mp (hA hx)
  have hconv : convexHull ℝ (e '' A) = e '' convexHull ℝ A :=
    (LinearMap.image_convexHull e.toLinearMap A).symm
  have hinf : Metric.infDist (0 : F) (convexHull ℝ (e '' A)) =
      Metric.infDist (0 : E) (convexHull ℝ A) := by
    rw [hconv, ← map_zero e, Metric.infDist_image e.isometry]
  have hmod := minimalNoncompactConvexityModulus_le himg_sub
    (isMinimalFor_image_of_measure_eq e heq hAmin) ((heq A).symm ▸ hφA)
  rwa [hinf] at hmod

private lemma minimalModulus_congr_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {φE : Set E → ℝ} {φF : Set F → ℝ}
    (heq : ∀ S : Set E, φF (e '' S) = φE S) (ε : ℝ) :
    minimalNoncompactConvexityModulus E φE ε =
      minimalNoncompactConvexityModulus F φF ε := by
  refine le_antisymm ?_ (minimalModulus_le_linearIsometryEquiv e heq ε)
  refine minimalModulus_le_linearIsometryEquiv e.symm (fun S ↦ ?_) ε
  have himg : e '' (e.symm '' S) = S := by ext y; simp
  rw [← heq (e.symm '' S), himg]

private lemma isMinimalizable_kuratowski_congr_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F)
    (hmin : Metric.IsMinimalizable (Metric.kuratowskiMeasure : Set F → ℝ)) :
    Metric.IsMinimalizable (Metric.kuratowskiMeasure : Set E → ℝ) := by
  intro A hA_inf hA_bdd ε hε
  obtain ⟨B, hB_sub, hB_min, hB_ge⟩ := hmin (e '' A) (hA_inf.image e.injective.injOn)
    (e.isometry.lipschitzWith.isBounded_image hA_bdd) ε hε
  have himg_symm : ∀ S : Set F, Metric.kuratowskiMeasure (e.symm '' S) =
      Metric.kuratowskiMeasure S := kuratowskiMeasure_image_linearIsometryEquiv e.symm
  refine ⟨e.symm '' B, ?_, isMinimalFor_image_of_measure_eq e.symm himg_symm hB_min, ?_⟩
  · rintro _ ⟨y, hyB, rfl⟩
    obtain ⟨x, hxA, rfl⟩ := hB_sub hyB
    simpa using hxA
  · rw [kuratowskiMeasure_image_linearIsometryEquiv e.symm B]
    rwa [kuratowskiMeasure_image_linearIsometryEquiv e A] at hB_ge

private noncomputable def lpTwoEquiv :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2) ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x := ⟨x.1, by
    have hp2 : ENNReal.ofReal 2 = 2 := by norm_num
    exact hp2 ▸ x.2⟩
  invFun x := ⟨x.1, by
    have hp2 : ENNReal.ofReal 2 = 2 := by norm_num
    exact hp2.symm ▸ x.2⟩
  left_inv x := by ext n; rfl
  right_inv x := by ext n; rfl
  map_add' x y := by ext n; rfl
  map_smul' c x := by ext n; rfl
  norm_map' x := by
    have hp0 : (0 : ℝ) < (ENNReal.ofReal 2).toReal := by norm_num
    have hp0' : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have htr : (ENNReal.ofReal 2).toReal = (2 : ℝ≥0∞).toReal := by norm_num
    have hx := lp.hasSum_norm hp0 x
    rw [htr] at hx
    let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨x.1, by
      have hp2 : ENNReal.ofReal 2 = 2 := by norm_num
      exact hp2 ▸ x.2⟩
    have hy := lp.hasSum_norm hp0' y
    exact Real.rpow_left_injOn hp0'.ne' (norm_nonneg y) (norm_nonneg x) (hy.unique hx)

end LinearIsometryTransport

section MinimalModuliOnSequenceSpaces

/-- For `1 ≤ p < ∞`, every bounded `α`-minimal subset of `ℓ_p(ℕ, ℝ)` is `χ`-minimal and satisfies
`α(A) = 2 ^ (1 / p) * χ(A)`. -/
theorem lp_isMinimalFor_hausdorff_of_kuratowski (p : ℝ) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {A : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hA_bdd : IsBounded A)
    (hA_min : Metric.IsMinimalFor Metric.kuratowskiMeasure A) :
    Metric.IsMinimalFor Metric.hausdorffNoncompactness A ∧
      Metric.kuratowskiMeasure A =
        (2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness A := by
  have hA_prop : Metric.kuratowskiMeasure A =
      (2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness A :=
    NormedSpace.lp_kuratowskiMeasure_eq_two_rpow_hausdorff_of_isMinimalFor p hp hA_bdd hA_min
  refine ⟨⟨hA_min.1, hA_bdd, fun B hBA hB_inf ↦ ?_⟩, hA_prop⟩
  have hB_bdd : IsBounded B := hA_bdd.subset hBA
  have hαB : Metric.kuratowskiMeasure B = Metric.kuratowskiMeasure A := hA_min.2.2 B hBA hB_inf
  have hB_min : Metric.IsMinimalFor Metric.kuratowskiMeasure B :=
    ⟨hB_inf, hB_bdd, fun C hCB hC_inf ↦ (hA_min.2.2 C (hCB.trans hBA) hC_inf).trans hαB.symm⟩
  have hB_prop : Metric.kuratowskiMeasure B =
      (2 : ℝ) ^ (1 / p) * Metric.hausdorffNoncompactness B :=
    NormedSpace.lp_kuratowskiMeasure_eq_two_rpow_hausdorff_of_isMinimalFor p hp hB_bdd hB_min
  have h2_ne : ((2 : ℝ) ^ (1 / p)) ≠ 0 := by positivity
  exact mul_left_cancel₀ h2_ne (hB_prop.symm.trans (hαB.trans hA_prop))

/-- Closed-form Hausdorff minimal-set modulus on `ℓ_p(ℕ, ℝ)` (`1 < p`):
`Δ'_{ℓ_p, χ}(ε) = 1 - (1 - ε ^ p) ^ (1 / p)` for `ε ∈ [0, 1]`. -/
theorem lp_minimalHausdorffModulus (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.hausdorffNoncompactness ε = 1 - (1 - ε ^ p) ^ (1 / p) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
    NormedSpace.lp_separableSpace p hp.le
  rw [← hausdorffModulus_eq_minimalModulus_of_separableSpace _ hε.1,
    NormedSpace.lp_noncompactConvexityModulus_hausdorff p hp hε]

/-- Closed-form Istrăţescu minimal-set modulus on `ℓ_p(ℕ, ℝ)` (`1 < p`):
`Δ'_{ℓ_p, β}(ε) = 1 - (1 - ε ^ p / 2) ^ (1 / p)` for `ε ∈ [0, 2 ^ (1 / p)]`. -/
theorem lp_minimalIstratescuModulus (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (1 / p))) :
    minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.istratescuNoncompactness ε = 1 - (1 - ε ^ p / 2) ^ (1 / p) := by
  rw [← modulus_eq_minimalModulus_of_isMinimalizable _
      Metric.isMinimalizable_istratescuNoncompactness hε.1,
    NormedSpace.lp_noncompactConvexityModulus_istratescu p hp hε]

private noncomputable def lpMinimalWitnessSeq (p : ℝ) (hp : 1 ≤ p) (r : ℝ) (n : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
  (1 - r ^ p) ^ (1 / p) • NormedSpace.lpBasis p hp 0 + r • NormedSpace.lpBasis p hp (n + 1)

private lemma lpMinimalWitnessSeq_apply_zero (p : ℝ) (hp : 1 ≤ p) (r : ℝ) (n : ℕ) :
    lpMinimalWitnessSeq p hp r n 0 = (1 - r ^ p) ^ (1 / p) := by
  rw [lpMinimalWitnessSeq, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, NormedSpace.lpBasis_apply,
    NormedSpace.lpBasis_apply]
  simp

private lemma lpMinimalWitnessSeq_props (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let A := Set.range (lpMinimalWitnessSeq p hp r)
    A ⊆ Metric.closedBall 0 1 ∧
      Metric.IsMinimalFor Metric.kuratowskiMeasure A ∧
      Metric.kuratowskiMeasure A = r * (2 : ℝ) ^ (1 / p) ∧
      (1 - r ^ p) ^ (1 / p) ≤ Metric.infDist 0 (convexHull ℝ A) := by
  have hp0 : 0 < p := by linarith
  have h1r : 0 ≤ 1 - r ^ p := sub_nonneg.mpr (Real.rpow_le_one hr0.le hr1 hp0.le)
  have hnorm : ∀ n, ‖lpMinimalWitnessSeq p hp r n‖ = 1 := fun n ↦ by
    have hdisj : Disjoint (Function.support ((1 - r ^ p) ^ (1 / p) • NormedSpace.lpBasis p hp 0))
        (Function.support (r • NormedSpace.lpBasis p hp (n + 1))) := by
      refine Set.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
      simp only [Function.mem_support, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        NormedSpace.lpBasis_apply, ne_eq] at hk1 hk2
      split_ifs at hk1 hk2 <;> simp_all
    have hpow : ‖lpMinimalWitnessSeq p hp r n‖ ^ p = 1 := by
      rw [lpMinimalWitnessSeq, NormedSpace.norm_add_rpow_of_disjoint_support p hp hdisj,
        norm_smul, norm_smul, NormedSpace.norm_lpBasis, NormedSpace.norm_lpBasis, mul_one, mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg h1r _), Real.norm_of_nonneg hr0.le,
        ← Real.rpow_mul h1r, one_div_mul_cancel hp0.ne', Real.rpow_one, sub_add_cancel]
    have hinv : (‖lpMinimalWitnessSeq p hp r n‖ ^ p) ^ (1 / p) =
        ‖lpMinimalWitnessSeq p hp r n‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [← hinv, hpow, Real.one_rpow]
  set u := lpMinimalWitnessSeq p hp r
  have hsub_ball : Set.range u ⊆ Metric.closedBall 0 1 :=
    range_subset_iff.mpr fun n ↦ mem_closedBall_zero_iff.mpr (hnorm n).le
  have hbdd : IsBounded (Set.range u) := Metric.isBounded_closedBall.subset hsub_ball
  have hdist : ∀ {m n : ℕ}, m ≠ n → dist (u m) (u n) = r * (2 : ℝ) ^ (1 / p) := fun {m n} hmn ↦ by
    have hsub : u m - u n =
        r • (NormedSpace.lpBasis p hp (m + 1) - NormedSpace.lpBasis p hp (n + 1)) := by
      dsimp [u, lpMinimalWitnessSeq]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hr0.le,
      NormedSpace.norm_lpBasis_sub p hp (Nat.succ_ne_succ_iff.mpr hmn)]
  have hinj : Function.Injective u := fun m n heq ↦ by
    by_contra hmn
    have h1 := hdist hmn
    rw [heq, dist_self] at h1
    have hpos : 0 < r * (2 : ℝ) ^ (1 / p) := by positivity
    linarith
  have hα_sub : ∀ {B : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))},
      B ⊆ Set.range u → B.Infinite → Metric.kuratowskiMeasure B = r * (2 : ℝ) ^ (1 / p) := by
    intro B hB hB_inf
    have hBbdd : IsBounded B := hbdd.subset hB
    refine le_antisymm ?_ ?_
    · refine (Metric.kuratowskiMeasure_le_diam B).trans
        (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_)
      obtain ⟨m, rfl⟩ := hB hx
      obtain ⟨n, rfl⟩ := hB hy
      rcases eq_or_ne m n with rfl | hmn
      · rw [dist_self]; positivity
      · exact (hdist hmn).le
    · classical
      have hI_inf : {n : ℕ | u n ∈ B}.Infinite := fun hfin ↦
        hB_inf ((hfin.image u).subset fun x hx ↦ by
          obtain ⟨n, rfl⟩ := hB hx; exact ⟨n, hx, rfl⟩)
      have : Infinite {n : ℕ | u n ∈ B} := hI_inf.to_subtype
      let e := Nat.Subtype.orderIsoOfNat {n : ℕ | u n ∈ B}
      let f : ℕ → ℕ := fun k ↦ (e k : ℕ)
      have hf_mono : StrictMono f := fun _ _ hkl ↦ e.strictMono hkl
      have hf_mem : ∀ k, u (f k) ∈ B := fun k ↦ (e k).2
      refine (Metric.le_istratescuNoncompactness_of_isInfinitelySeparated hBbdd
        ⟨fun k ↦ u (f k), hinj.comp hf_mono.injective, hf_mem, fun i j hij ↦
          (hdist (hf_mono.injective.ne hij)).ge⟩).trans
        (Metric.istratescuNoncompactness_le_kuratowskiMeasure hBbdd)
  have hA_inf : (Set.range u).Infinite := Set.infinite_range_of_injective hinj
  have hinf : (1 - r ^ p) ^ (1 / p) ≤ Metric.infDist 0 (convexHull ℝ (Set.range u)) := by
    refine (Metric.le_infDist (convexHull_nonempty_iff.mpr ⟨_, mem_range_self 0⟩)).mpr fun z hz ↦ ?_
    have hconv : Convex ℝ {w : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) |
        w 0 = (1 - r ^ p) ^ (1 / p)} :=
      (convex_singleton ((1 - r ^ p) ^ (1 / p))).linear_preimage
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) 0).toLinearMap
    have hz0 : z 0 = (1 - r ^ p) ^ (1 / p) :=
      convexHull_min (range_subset_iff.mpr (lpMinimalWitnessSeq_apply_zero p hp r)) hconv hz
    rw [dist_zero_left]
    calc (1 - r ^ p) ^ (1 / p)
        = ‖z 0‖ := by rw [hz0, Real.norm_of_nonneg (Real.rpow_nonneg h1r _)]
      _ ≤ ‖z‖ := lp.norm_apply_le_norm (ENNReal.ofReal_pos.mpr hp0).ne' z 0
  exact ⟨hsub_ball, ⟨hA_inf, hbdd, fun B hB hB_inf ↦
      (hα_sub hB hB_inf).trans (hα_sub Subset.rfl hA_inf).symm⟩,
    hα_sub Subset.rfl hA_inf, hinf⟩

/-- Closed-form Kuratowski minimal-set modulus on `ℓ_p(ℕ, ℝ)` (`1 < p`):
`Δ'_{ℓ_p, α}(ε) = 1 - (1 - ε ^ p / 2) ^ (1 / p)` for `ε ∈ [0, 2 ^ (1 / p)]`. -/
theorem lp_minimalKuratowskiModulus (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ (1 / p))) :
    minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure ε = 1 - (1 - ε ^ p / 2) ^ (1 / p) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := by linarith
  refine le_antisymm ?_ ?_
  · rcases hε.2.eq_or_lt with rfl | hε2
    · have hpow : ((2 : ℝ) ^ (1 / p)) ^ p = 2 := by
        rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [hpow, div_self two_ne_zero, sub_self, Real.zero_rpow (one_div_ne_zero hp0.ne'), sub_zero]
      exact minimalNoncompactConvexityModulus_le_one _ _ _
    · have hcont : Continuous (fun t : ℝ ↦ 1 - (1 - t ^ p / 2) ^ (1 / p)) :=
        continuous_const.sub ((continuous_const.sub
          ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).div_const 2)).rpow_const
            fun _ ↦ Or.inr (by positivity))
      have hseq : Tendsto
          (fun n : ℕ ↦ ε + ((2 : ℝ) ^ (1 / p) - ε) / ((n : ℝ) + 2))
          atTop (𝓝 (ε + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hlim := hcont.continuousAt.tendsto.comp hseq
      rw [add_zero] at hlim
      refine ge_of_tendsto hlim (Eventually.of_forall fun n : ℕ ↦ ?_)
      set s := ε + ((2 : ℝ) ^ (1 / p) - ε) / ((n : ℝ) + 2)
      have hs_gt : ε < s := by
        have : 0 < ((2 : ℝ) ^ (1 / p) - ε) / ((n : ℝ) + 2) :=
          div_pos (sub_pos.mpr hε2) (by positivity)
        dsimp [s]; linarith
      have hs_lt : s < (2 : ℝ) ^ (1 / p) := by
        have : ((2 : ℝ) ^ (1 / p) - ε) / ((n : ℝ) + 2) < (2 : ℝ) ^ (1 / p) - ε :=
          div_lt_self (sub_pos.mpr hε2) (by linarith)
        dsimp [s]; linarith
      set r := (2 : ℝ) ^ (-1 / p) * s
      have hr0 : 0 < r := mul_pos (by positivity) (hε.1.trans_lt hs_gt)
      have hr1 : r < 1 := (mul_lt_mul_of_pos_left hs_lt (by positivity)).trans_eq
        (by rw [← Real.rpow_add two_pos, neg_div, neg_add_cancel, Real.rpow_zero])
      have hrs : r * (2 : ℝ) ^ (1 / p) = s := by
        dsimp [r]
        rw [mul_right_comm, ← Real.rpow_add two_pos, neg_div, neg_add_cancel,
          Real.rpow_zero, one_mul]
      have hrp : r ^ p = s ^ p / 2 := by
        dsimp [r]
        rw [Real.mul_rpow (by positivity) (hε.1.trans_lt hs_gt).le, ← Real.rpow_mul zero_le_two,
          neg_div, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one, inv_mul_eq_div]
      obtain ⟨hsub, hmin, hα, hinf⟩ := lpMinimalWitnessSeq_props p hp1 hr0 hr1.le
      refine (minimalNoncompactConvexityModulus_le hsub hmin (by linarith)).trans ?_
      change _ ≤ 1 - (1 - s ^ p / 2) ^ (1 / p)
      rw [← hrp]
      linarith
  · rw [← lp_minimalIstratescuModulus p hp hε]
    exact minimalIstratescuModulus_le_minimalKuratowskiModulus _ ε

end MinimalModuliOnSequenceSpaces

section SeparationsSubhomogeneityAndCounterexamples

/-- Strict inequality `Δ_{ℓ_p, α}(ε) < Δ'_{ℓ_p, α}(ε)` on `ℓ_p(ℕ, ℝ)` for `1 < p` and
`ε ∈ (0, 2 ^ (1 / p)]`. -/
theorem lp_kuratowskiModulus_lt_minimalModulus_of_one_lt (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (1 / p))) :
    NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure ε <
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.kuratowskiMeasure ε := by
  have hp0 : 0 < p := by linarith
  have h2p_lt_two : (2 : ℝ) ^ (1 / p) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_one hp0).mpr hp)
  rw [NormedSpace.lp_noncompactConvexityModulus_kuratowski p hp
      ⟨hε.1.le, hε.2.trans h2p_lt_two.le⟩,
    lp_minimalKuratowskiModulus p hp ⟨hε.1.le, hε.2⟩]
  have hεp_pos : 0 < ε ^ p := Real.rpow_pos_of_pos hε.1 p
  have hεp_le_two : ε ^ p ≤ 2 := by
    calc ε ^ p ≤ ((2 : ℝ) ^ (1 / p)) ^ p := Real.rpow_le_rpow hε.1.le hε.2 hp0.le
      _ = 2 := by rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hdiv_lt : (ε / 2) ^ p < ε ^ p / 2 := by
    rw [Real.div_rpow hε.1.le zero_le_two]
    have h2_gt : 2 < (2 : ℝ) ^ p := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
    exact div_lt_div_of_pos_left hεp_pos zero_lt_two h2_gt
  have hpow_lt : (1 - ε ^ p / 2) ^ (1 / p) < (1 - (ε / 2) ^ p) ^ (1 / p) :=
    Real.rpow_lt_rpow (by linarith) (by linarith) (by positivity)
  linarith

/-- Strict inequality `Δ_{ℓ_p, α}(ε) < Δ'_{ℓ_p, α}(ε)` on `ℓ_p(ℕ, ℝ)` for `2 ≤ p` and
`ε ∈ (0, 2 ^ (1 / p)]`. -/
theorem lp_kuratowskiModulus_lt_minimalModulus (p : ℝ) (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (1 / p))) :
    NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure ε <
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.kuratowskiMeasure ε :=
  lp_kuratowskiModulus_lt_minimalModulus_of_one_lt p (by linarith) hε

/-- Boundary equality at `ε = 0` on `ℓ_p(ℕ, ℝ)` (`1 < p`): both `Δ_{ℓ_p, α}(0)` and
`Δ'_{ℓ_p, α}(0)` equal `0`. -/
theorem lp_kuratowskiModulus_eq_minimalModulus_at_zero (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure 0 =
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.kuratowskiMeasure 0 := by
  have hp0 : p ≠ 0 := by linarith
  rw [NormedSpace.lp_noncompactConvexityModulus_kuratowski p hp ⟨le_rfl, zero_le_two⟩,
    lp_minimalKuratowskiModulus p hp ⟨le_rfl, by positivity⟩]
  simp [Real.zero_rpow hp0]

/-- Subhomogeneity of the Goebel–Sękowski Hausdorff modulus on `ℓ_p(ℕ, ℝ)` (`1 < p`):
`Δ_{ℓ_p, χ}(c * ε) ≤ c * Δ_{ℓ_p, χ}(ε)` for all `c ∈ [0, 1]` and `ε ∈ [0, 1]`. -/
theorem lp_hausdorffModulus_mul_le (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {c ε : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.hausdorffNoncompactness (c * ε) ≤
      c * NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.hausdorffNoncompactness ε := by
  have hp0 : 0 < p := by linarith
  have hcε : c * ε ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hc.1 hε.1, by nlinarith [hc.1, hc.2, hε.1, hε.2]⟩
  rw [NormedSpace.lp_noncompactConvexityModulus_hausdorff p hp hcε,
    NormedSpace.lp_noncompactConvexityModulus_hausdorff p hp hε]
  set y : ℝ := (1 - ε ^ p) ^ (1 / p)
  have h1εp : 0 ≤ 1 - ε ^ p := sub_nonneg.mpr (Real.rpow_le_one hε.1 hε.2 hp0.le)
  have hy0 : 0 ≤ y := Real.rpow_nonneg h1εp _
  have hyp : y ^ p = 1 - ε ^ p := by
    rw [← Real.rpow_mul h1εp, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hconv := (convexOn_rpow hp.le).2 (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hy0)
    (sub_nonneg.mpr hc.2) hc.1 (sub_add_cancel 1 c)
  simp only [smul_eq_mul, Real.one_rpow, mul_one, hyp] at hconv
  have hcp_le : c ^ p ≤ c := by
    rcases hc.1.eq_or_lt with rfl | hc_pos
    · simp [Real.zero_rpow hp0.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge hc_pos hc.2 hp.le
  have hcomb_nonneg : 0 ≤ (1 - c) + c * y := add_nonneg (sub_nonneg.mpr hc.2) (mul_nonneg hc.1 hy0)
  have hpow_le : ((1 - c) + c * y) ^ p ≤ 1 - (c * ε) ^ p := by
    calc ((1 - c) + c * y) ^ p
        ≤ (1 - c) + c * (1 - ε ^ p) := hconv
      _ = 1 - c * ε ^ p := by ring
      _ ≤ 1 - c ^ p * ε ^ p := by
          gcongr
          exact Real.rpow_nonneg hε.1 p
      _ = 1 - (c * ε) ^ p := by rw [Real.mul_rpow hc.1 hε.1]
  have hrpow_le : (1 - c) + c * y ≤ (1 - (c * ε) ^ p) ^ (1 / p) := by
    calc (1 - c) + c * y
        = (((1 - c) + c * y) ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul hcomb_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (1 - (c * ε) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hcomb_nonneg p) hpow_le (by positivity)
  linarith

/-- Subhomogeneity of the minimal-set Hausdorff modulus on `ℓ_p(ℕ, ℝ)` (`1 < p`):
`Δ'_{ℓ_p, χ}(c * ε) ≤ c * Δ'_{ℓ_p, χ}(ε)` for all `c ∈ [0, 1]` and `ε ∈ [0, 1]`. -/
theorem lp_minimalHausdorffModulus_mul_le (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {c ε : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.hausdorffNoncompactness (c * ε) ≤
      c * minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.hausdorffNoncompactness ε := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
    NormedSpace.lp_separableSpace p hp.le
  rw [← hausdorffModulus_eq_minimalModulus_of_separableSpace _ (mul_nonneg hc.1 hε.1),
    ← hausdorffModulus_eq_minimalModulus_of_separableSpace _ hε.1]
  exact lp_hausdorffModulus_mul_le p hp hc hε

/-- Scaling identity `Δ'_{ℓ_p, α}(ε) = Δ'_{ℓ_p, χ}(2 ^ (-1 / p) * ε)` on `ℓ_p(ℕ, ℝ)` (`1 < p`) for
all `ε ≥ 0`. -/
theorem lp_minimalKuratowskiModulus_eq_minimalHausdorffModulus_scaled (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {ε : ℝ} (hε : 0 ≤ ε) :
    minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure ε =
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.hausdorffNoncompactness ((2 : ℝ) ^ (-1 / p) * ε) := by
  have hp0 : 0 < p := by linarith
  by_cases hle : ε ≤ (2 : ℝ) ^ (1 / p)
  · have hscaled_nonneg : 0 ≤ (2 : ℝ) ^ (-1 / p) * ε := mul_nonneg (by positivity) hε
    have hscaled_le : (2 : ℝ) ^ (-1 / p) * ε ≤ 1 := by
      calc (2 : ℝ) ^ (-1 / p) * ε
          ≤ (2 : ℝ) ^ (-1 / p) * (2 : ℝ) ^ (1 / p) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 := by rw [← Real.rpow_add two_pos, neg_div, neg_add_cancel, Real.rpow_zero]
    rw [lp_minimalKuratowskiModulus p hp ⟨hε, hle⟩,
      lp_minimalHausdorffModulus p hp ⟨hscaled_nonneg, hscaled_le⟩]
    have hpow : ((2 : ℝ) ^ (-1 / p) * ε) ^ p = ε ^ p / 2 := by
      rw [Real.mul_rpow (by positivity) hε, ← Real.rpow_mul zero_le_two, neg_div, neg_mul,
        one_div_mul_cancel hp0.ne', Real.rpow_neg_one, inv_mul_eq_div]
    rw [hpow]
  · push Not at hle
    have hscaled_ge : 1 ≤ (2 : ℝ) ^ (-1 / p) * ε := by
      calc (1 : ℝ) = (2 : ℝ) ^ (-1 / p) * (2 : ℝ) ^ (1 / p) := by
            rw [← Real.rpow_add two_pos, neg_div, neg_add_cancel, Real.rpow_zero]
        _ ≤ (2 : ℝ) ^ (-1 / p) * ε := mul_le_mul_of_nonneg_left hle.le (by positivity)
    have hα_at : minimalNoncompactConvexityModulus
        (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.kuratowskiMeasure ((2 : ℝ) ^ (1 / p)) = 1 := by
      rw [lp_minimalKuratowskiModulus p hp ⟨by positivity, le_rfl⟩,
        ← Real.rpow_mul zero_le_two, one_div_mul_cancel hp0.ne', Real.rpow_one,
        div_self two_ne_zero, sub_self, Real.zero_rpow (one_div_ne_zero hp0.ne'), sub_zero]
    have hχ_at : minimalNoncompactConvexityModulus
        (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.hausdorffNoncompactness 1 = 1 := by
      rw [lp_minimalHausdorffModulus p hp ⟨zero_le_one, le_rfl⟩,
        Real.one_rpow, sub_self, Real.zero_rpow (one_div_ne_zero hp0.ne'), sub_zero]
    have hα1 : minimalNoncompactConvexityModulus
        (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) Metric.kuratowskiMeasure ε = 1 :=
      le_antisymm (minimalNoncompactConvexityModulus_le_one _ _ _)
        (hα_at.symm.trans_le (monotone_minimalNoncompactConvexityModulus _ _ hle.le))
    have hχ1 : minimalNoncompactConvexityModulus
        (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.hausdorffNoncompactness ((2 : ℝ) ^ (-1 / p) * ε) = 1 :=
      le_antisymm (minimalNoncompactConvexityModulus_le_one _ _ _)
        (hχ_at.symm.trans_le (monotone_minimalNoncompactConvexityModulus _ _ hscaled_ge))
    rw [hα1, hχ1]

/-- Subhomogeneous bound `Δ'_{ℓ_p, α}(ε) ≤ 2 ^ (-1 / p) * Δ'_{ℓ_p, χ}(ε)` on `ℓ_p(ℕ, ℝ)` (`1 < p`)
for `ε ∈ [0, 1]`. -/
theorem lp_minimalKuratowskiModulus_le_two_neg_rpow_minimalHausdorffModulus
    (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure ε ≤
      (2 : ℝ) ^ (-1 / p) *
        minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
          Metric.hausdorffNoncompactness ε := by
  have hp0 : 0 < p := by linarith
  have hneg : -1 / p ≤ 0 := by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg zero_le_one hp0.le)
  have hc : (2 : ℝ) ^ (-1 / p) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos one_le_two hneg⟩
  rw [lp_minimalKuratowskiModulus_eq_minimalHausdorffModulus_scaled p hp hε.1]
  exact lp_minimalHausdorffModulus_mul_le p hp hc hε

/-- Strict inequality `Δ'_{ℓ_p, α}(ε) < Δ'_{ℓ_p, χ}(ε)` on `ℓ_p(ℕ, ℝ)` for `1 < p < ∞` and
`ε ∈ (0, 2 ^ (1 / p))`. -/
theorem lp_minimalKuratowskiModulus_lt_minimalHausdorffModulus (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (1 / p))) :
    minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure ε <
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.hausdorffNoncompactness ε := by
  have hp0 : 0 < p := by linarith
  by_cases hε1 : ε ≤ 1
  · have hpos : 0 < minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.hausdorffNoncompactness ε := by
      rw [lp_minimalHausdorffModulus p hp ⟨hε.1.le, hε1⟩]
      have hpow_lt : (1 - ε ^ p) ^ (1 / p) < 1 := by
        have hlt1 : 1 - ε ^ p < 1 := sub_lt_self 1 (Real.rpow_pos_of_pos hε.1 p)
        have hnn : 0 ≤ 1 - ε ^ p := sub_nonneg.mpr (Real.rpow_le_one hε.1.le hε1 hp0.le)
        simpa using Real.rpow_lt_rpow hnn hlt1 (div_pos one_pos hp0)
      linarith
    have hfactor_lt : (2 : ℝ) ^ (-1 / p) < 1 := by
      have hneg : -1 / p < 0 := by rw [neg_div]; exact neg_neg_of_pos (div_pos one_pos hp0)
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hneg
    calc minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
          Metric.kuratowskiMeasure ε
        ≤ (2 : ℝ) ^ (-1 / p) * minimalNoncompactConvexityModulus
            (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) Metric.hausdorffNoncompactness ε :=
          lp_minimalKuratowskiModulus_le_two_neg_rpow_minimalHausdorffModulus p hp ⟨hε.1.le, hε1⟩
      _ < 1 * minimalNoncompactConvexityModulus
            (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) Metric.hausdorffNoncompactness ε :=
          mul_lt_mul_of_pos_right hfactor_lt hpos
      _ = minimalNoncompactConvexityModulus
            (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) Metric.hausdorffNoncompactness ε := one_mul _
  · push Not at hε1
    have hχ_at_one : minimalNoncompactConvexityModulus
        (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) Metric.hausdorffNoncompactness 1 = 1 := by
      rw [lp_minimalHausdorffModulus p hp ⟨zero_le_one, le_rfl⟩,
        Real.one_rpow, sub_self, Real.zero_rpow (one_div_ne_zero hp0.ne'), sub_zero]
    have hχ_eq_one : minimalNoncompactConvexityModulus
        (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) Metric.hausdorffNoncompactness ε = 1 :=
      le_antisymm (minimalNoncompactConvexityModulus_le_one _ _ _)
        (hχ_at_one ▸ monotone_minimalNoncompactConvexityModulus _ _ hε1.le)
    rw [hχ_eq_one, lp_minimalKuratowskiModulus p hp ⟨hε.1.le, hε.2.le⟩]
    have hεp_lt : ε ^ p < 2 := by
      calc ε ^ p < ((2 : ℝ) ^ (1 / p)) ^ p := Real.rpow_lt_rpow hε.1.le hε.2 hp0
        _ = 2 := by rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hpos : 0 < (1 - ε ^ p / 2) ^ (1 / p) :=
      Real.rpow_pos_of_pos (by linarith) (1 / p)
    linarith

/-- On `ℓ_2(ℕ, ℝ)`, the closed unit ball `A = closedBall 0 1` satisfies `α(A) = 2` and `χ(A) = 1`,
refuting the assertion that `α(A) = 2 ^ (1 / 2) * χ(A)` holds for all bounded subsets of
`ℓ_2(ℕ, ℝ)`. -/
theorem not_forall_lp_kuratowski_eq_two_rpow_hausdorff :
    ∃ A : Set (lp (fun _ : ℕ ↦ ℝ) 2),
      IsBounded A ∧ A.Nonempty ∧
      Metric.kuratowskiMeasure A ≠
        (2 : ℝ) ^ (1 / (2 : ℝ)) * Metric.hausdorffNoncompactness A := by
  refine ⟨Metric.closedBall 0 1, Metric.isBounded_closedBall,
    Metric.nonempty_closedBall.mpr zero_le_one, ?_⟩
  have himg_ball : lpTwoEquiv '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2)) 1 =
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    simp
  have hα : Metric.kuratowskiMeasure (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) = 2 := by
    rw [← himg_ball, kuratowskiMeasure_image_linearIsometryEquiv,
      NormedSpace.lp_kuratowskiMeasure_closedBall_eq_two 2 (by norm_num)]
  have hχ : Metric.hausdorffNoncompactness
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) = 1 := by
    rw [← himg_ball, hausdorffNoncompactness_image_linearIsometryEquiv,
      Metric.hausdorffNoncompactness_closedBall_eq_one_of_not_finiteDimensional (𝕜 := ℝ)
        (NormedSpace.not_finiteDimensional_lp 2 (by norm_num))
        (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2))]
  rw [hα, hχ, mul_one, ← Real.sqrt_eq_rpow]
  intro h
  have hsq : (2 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

/-- Boundary equality at `ε = 0` on `ℓ_p(ℕ, ℝ)` (`1 < p`):
`Δ'_{ℓ_p, α}(0) = Δ'_{ℓ_p, χ}(0) = 0`. -/
theorem lp_minimalKuratowskiModulus_eq_minimalHausdorffModulus_at_zero (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure 0 =
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.hausdorffNoncompactness 0 := by
  have hp0 : p ≠ 0 := by linarith
  rw [lp_minimalKuratowskiModulus p hp ⟨le_rfl, by positivity⟩,
    lp_minimalHausdorffModulus p hp ⟨le_rfl, zero_le_one⟩]
  simp [Real.zero_rpow hp0]

/-- Boundary equality for `ε ≥ 2 ^ (1 / p)` on `ℓ_p(ℕ, ℝ)` (`1 < p`): both `Δ'_{ℓ_p, α}(ε)` and
`Δ'_{ℓ_p, χ}(ε)` equal `1`. -/
theorem lp_minimalKuratowskiModulus_eq_minimalHausdorffModulus_of_ge (p : ℝ) (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {ε : ℝ} (hε : (2 : ℝ) ^ (1 / p) ≤ ε) :
    minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure ε =
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.hausdorffNoncompactness ε := by
  have hp0 : 0 < p := by linarith
  have h2p_pos : 0 < (2 : ℝ) ^ (1 / p) := by positivity
  have h1_le_2p : 1 ≤ (2 : ℝ) ^ (1 / p) := Real.one_le_rpow one_le_two (by positivity)
  have hα_at : minimalNoncompactConvexityModulus
      (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure ((2 : ℝ) ^ (1 / p)) = 1 := by
    rw [lp_minimalKuratowskiModulus p hp ⟨h2p_pos.le, le_rfl⟩,
      ← Real.rpow_mul zero_le_two, one_div_mul_cancel hp0.ne', Real.rpow_one,
      div_self two_ne_zero, sub_self, Real.zero_rpow (one_div_ne_zero hp0.ne'), sub_zero]
  have hχ_at : minimalNoncompactConvexityModulus
      (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.hausdorffNoncompactness 1 = 1 := by
    rw [lp_minimalHausdorffModulus p hp ⟨zero_le_one, le_rfl⟩,
      Real.one_rpow, sub_self, Real.zero_rpow (one_div_ne_zero hp0.ne'), sub_zero]
  have hα1 : minimalNoncompactConvexityModulus
      (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) Metric.kuratowskiMeasure ε = 1 :=
    le_antisymm (minimalNoncompactConvexityModulus_le_one _ _ _)
      (hα_at ▸ monotone_minimalNoncompactConvexityModulus _ _ hε)
  have hχ1 : minimalNoncompactConvexityModulus
      (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) Metric.hausdorffNoncompactness ε = 1 :=
    le_antisymm (minimalNoncompactConvexityModulus_le_one _ _ _)
      (hχ_at ▸ monotone_minimalNoncompactConvexityModulus _ _ (h1_le_2p.trans hε))
  rw [hα1, hχ1]

/-- Boundary equality at `p = 1`: on `ℓ_1(ℕ, ℝ)`, both `Δ'_{ℓ_1, α}(ε)` and `Δ'_{ℓ_1, χ}(ε)` vanish
for all `ε ∈ [0, 1)`. -/
theorem lp_one_minimalKuratowskiModulus_eq_minimalHausdorffModulus {ε : ℝ}
    (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 1) Metric.kuratowskiMeasure ε =
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 1)
        Metric.hausdorffNoncompactness ε := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.separableSpace (E := fun _ : ℕ ↦ ℝ) ENNReal.one_ne_top
  have hχ0 : minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 1)
      Metric.hausdorffNoncompactness ε = 0 := by
    rw [← hausdorffModulus_eq_minimalModulus_of_separableSpace _ hε.1,
      NormedSpace.lp_one_noncompactConvexityModulus_hausdorff hε]
  have hα0 : minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 1)
      Metric.kuratowskiMeasure ε = 0 :=
    le_antisymm
      ((minimalKuratowskiModulus_le_minimalHausdorffModulus _ ε).trans_eq hχ0)
      (minimalNoncompactConvexityModulus_nonneg _ _ ε)
  rw [hα0, hχ0]

end SeparationsSubhomogeneityAndCounterexamples

section NonMinimalizabilityAndSanityWitness

/-- On `ℓ_p(ℕ, ℝ)` for every `1 < p < ∞`, the Kuratowski measure `α` is neither minimalizable nor
strictly minimalizable. -/
theorem not_isMinimalizable_kuratowski_lp (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ¬ Metric.IsMinimalizable
        (Metric.kuratowskiMeasure :
          Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) → ℝ) ∧
      ¬ Metric.IsStrictlyMinimalizable
        (Metric.kuratowskiMeasure :
          Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) → ℝ) := by
  have hp0 : 0 < p := by linarith
  have h1_le_2p : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / p) := Real.one_le_rpow one_le_two (by positivity)
  have hlt : NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
      Metric.kuratowskiMeasure 1 <
      NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
        Metric.istratescuNoncompactness 1 := by
    rw [modulus_eq_minimalModulus_of_isMinimalizable _
        Metric.isMinimalizable_istratescuNoncompactness zero_le_one,
      lp_minimalIstratescuModulus p hp ⟨zero_le_one, h1_le_2p⟩,
      ← lp_minimalKuratowskiModulus p hp ⟨zero_le_one, h1_le_2p⟩]
    exact lp_kuratowskiModulus_lt_minimalModulus_of_one_lt p hp ⟨zero_lt_one, h1_le_2p⟩
  exact not_isMinimalizable_kuratowski_of_modulus_ne _ zero_le_one hlt.ne

/-- Specialization of `not_isMinimalizable_kuratowski_lp` to `2 ≤ p < ∞`. -/
theorem not_isMinimalizable_kuratowski_lp_of_two_le (p : ℝ) (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ¬ Metric.IsMinimalizable
        (Metric.kuratowskiMeasure :
          Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) → ℝ) ∧
      ¬ Metric.IsStrictlyMinimalizable
        (Metric.kuratowskiMeasure :
          Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) → ℝ) :=
  not_isMinimalizable_kuratowski_lp p (by linarith)

/-- Assumption-free joint non-vacuity witness on infinite-dimensional `ℓ_2(ℕ, ℝ)` and Day's Banach
space `DayD1`, simultaneously instantiating strict minimal-vs-classical separation, strict
`α`-vs-`χ` minimal-modulus separation, non-minimalizability of `α`, and the characteristic chain. -/
theorem intended_domain_sanity_witness :
    let L2 := lp (fun _ : ℕ ↦ ℝ) 2
    (NormedSpace.noncompactConvexityModulus L2 Metric.kuratowskiMeasure 1 <
      minimalNoncompactConvexityModulus L2 Metric.kuratowskiMeasure 1) ∧
    (minimalNoncompactConvexityModulus L2 Metric.kuratowskiMeasure 1 <
      minimalNoncompactConvexityModulus L2 Metric.hausdorffNoncompactness 1) ∧
    ¬ Metric.IsMinimalizable (Metric.kuratowskiMeasure : Set L2 → ℝ) ∧
    ¬ Metric.IsMinimalizable (Metric.kuratowskiMeasure : Set DayD1 → ℝ) ∧
    (minimalNoncompactConvexityCharacteristic DayD1 Metric.hausdorffNoncompactness ≤
      clarksonCharacteristic DayD1) := by
  have h1_lt : (1 : ℝ) < (2 : ℝ) ^ (1 / (2 : ℝ)) := by
    simpa using Real.one_lt_rpow one_lt_two (by norm_num : (0 : ℝ) < 1 / 2)
  have hα_mod : NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2))
      Metric.kuratowskiMeasure 1 =
      NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 2) Metric.kuratowskiMeasure 1 :=
    noncompactConvexityModulus_congr_linearIsometryEquiv lpTwoEquiv
      (kuratowskiMeasure_image_linearIsometryEquiv lpTwoEquiv) 1
  have hα_min : minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2))
      Metric.kuratowskiMeasure 1 =
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 2) Metric.kuratowskiMeasure 1 :=
    minimalModulus_congr_linearIsometryEquiv lpTwoEquiv
      (kuratowskiMeasure_image_linearIsometryEquiv lpTwoEquiv) 1
  have hχ_min : minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2))
      Metric.hausdorffNoncompactness 1 =
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 2) Metric.hausdorffNoncompactness 1 :=
    minimalModulus_congr_linearIsometryEquiv lpTwoEquiv
      (hausdorffNoncompactness_image_linearIsometryEquiv lpTwoEquiv) 1
  have hsep1 : NormedSpace.noncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 2)
      Metric.kuratowskiMeasure 1 <
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 2) Metric.kuratowskiMeasure 1 := by
    rw [← hα_mod, ← hα_min]
    exact lp_kuratowskiModulus_lt_minimalModulus 2 le_rfl ⟨zero_lt_one, h1_lt.le⟩
  have hsep2 : minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 2)
      Metric.kuratowskiMeasure 1 <
      minimalNoncompactConvexityModulus (lp (fun _ : ℕ ↦ ℝ) 2)
        Metric.hausdorffNoncompactness 1 := by
    rw [← hα_min, ← hχ_min]
    exact lp_minimalKuratowskiModulus_lt_minimalHausdorffModulus 2 one_lt_two ⟨zero_lt_one, h1_lt⟩
  have hnot_l2 : ¬ Metric.IsMinimalizable
      (Metric.kuratowskiMeasure : Set (lp (fun _ : ℕ ↦ ℝ) 2) → ℝ) := fun hmin ↦
    (not_isMinimalizable_kuratowski_lp_of_two_le 2 le_rfl).1
      (isMinimalizable_kuratowski_congr_linearIsometryEquiv lpTwoEquiv hmin)
  have hchain := minimalCharacteristic_comparison_chain DayD1
  exact ⟨hsep1, hsep2, hnot_l2, not_isMinimalizable_kuratowski_dayD1.1,
    hchain.1.trans (hchain.2.1.trans hchain.2.2)⟩

end NonMinimalizabilityAndSanityWitness

end Papers.arxiv_2111_12407

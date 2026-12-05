module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Seshadri, Stephen Becker, "On the
   computation of a non-parametric estimator by convex optimization", arXiv:2112.03390,
   https://arxiv.org/abs/2112.03390v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted from Akshay Seshadri and Stephen Becker, "On the computation of a non-parametric estimator
by convex optimization", arXiv:2112.03390 (v1, 2021-12-06), https://arxiv.org/abs/2112.03390v1.
Copyright © 2021 Akshay Seshadri and Stephen Becker; licensed under Creative Commons Attribution
4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legal code at
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties per Section 5
(Disclaimer of Warranties and Limitation of Liability). This Lean 4 file is an AI-generated
formalization adapted and modified from the source preprint; no endorsement by the original authors
is implied.
-/

public import Papers.arxiv_2112_03390.SaddlePoint

/-!
# Hellinger-Affinity Reduction and $\epsilon$-Risk Bound for the Canonical Estimator

This module formalizes the reduced Hellinger-affinity formula for the saddle-point value
$2\Phi_*(r)$ (Proposition 1 of `arXiv:2112.03390v1`), the closed-form estimator
$\widehat{g}_* = \phi_* + \frac{1}{2}(g^T x^* + g^T y^*)$ constructed from an approximate
saddle-point triple $(\alpha_*, x^*, y^*)$, the comparison with the Juditsky–Nemirovski shift
constant, the exponential Chernoff/Markov tail-probability bound, and the $\epsilon$-risk upper
bound $\mathcal{R}(\widehat{g}_*; \epsilon) \le \Phi_*(\ln(2/\epsilon)) + \delta$
(Proposition 2 of `arXiv:2112.03390v1`).

## Main declarations

* `Papers.arxiv_2112_03390.exists_isMaxOn_hellingerObj`,
  `Papers.arxiv_2112_03390.bddBelow_hellingerAlphaSet`,
  `Papers.arxiv_2112_03390.two_mul_phiStar_eq_sInf_hellingerAffinity`:
  existence of a maximizing state pair $(x, y) \in \mathcal{X} \times \mathcal{X}$, lower
  boundedness for $r \ge 0$, and the Hellinger-affinity reduction of $2\Phi_*(r)$ (Proposition 1).
* `Papers.arxiv_2112_03390.canonicalEstimator`,
  `Papers.arxiv_2112_03390.IsGoodPair.canonicalEstimator_mem`,
  `Papers.arxiv_2112_03390.jnEstimatorConstant`,
  `Papers.arxiv_2112_03390.jnEstimator`,
  `Papers.arxiv_2112_03390.jnEstimatorConstant_canonicalPhi_eq`:
  the closed-form estimator $\widehat{g}_* = \phi_* + \frac{1}{2}(g^T x^* + g^T y^*)$, membership
  in $\mathcal{F}$, and agreement of its shift constant with the Juditsky–Nemirovski constant at a
  saddle point.
* `Papers.arxiv_2112_03390.phiAlphaObj_le_two_mul_phiStar_add_delta_left`,
  `Papers.arxiv_2112_03390.phiAlphaObj_le_two_mul_phiStar_add_delta_right`,
  `Papers.arxiv_2112_03390.half_inner_add_eq_sub_right`,
  `Papers.arxiv_2112_03390.half_inner_add_eq_sub_left`,
  `Papers.arxiv_2112_03390.worstCaseTailProb_canonicalEstimator_le`,
  `Papers.arxiv_2112_03390.epsRisk_canonicalEstimator_le`,
  `Papers.arxiv_2112_03390.affineEpsRisk_le_phiStar_add_delta`:
  saddle-point marginal bounds, asymmetric constant identities, exponential tail bound via
  Markov's inequality and the union bound, and the $\epsilon$-risk upper bound
  $\mathcal{R}(\widehat{g}_*; \epsilon) \le \Phi_*(\ln(2/\epsilon)) + \delta$ (Proposition 2).
* `Papers.arxiv_2112_03390.bernoulli_canonicalEstimator_risk_bound`:
  joint intended-domain instantiation of the $\epsilon$-risk bound on a Bernoulli model.

## Source correspondence

* `arXiv:2112.03390v1`, Section 1:
  * Eqs. `\label{eqn:JN_estimator}` and `\label{eqn:JN_estimator_constant}`:
    `Papers.arxiv_2112_03390.jnEstimatorConstant`,
    `Papers.arxiv_2112_03390.jnEstimator`.
* `arXiv:2112.03390v1`, Section 2:
  * Eq. `\label{eqn:canonical_estimator}`:
    `Papers.arxiv_2112_03390.canonicalEstimator`,
    `Papers.arxiv_2112_03390.IsGoodPair.canonicalEstimator_mem`.
  * Proposition 1:
    `Papers.arxiv_2112_03390.exists_isMaxOn_hellingerObj`,
    `Papers.arxiv_2112_03390.bddBelow_hellingerAlphaSet`,
    `Papers.arxiv_2112_03390.two_mul_phiStar_eq_sInf_hellingerAffinity`.
  * Proposition 2:
    `Papers.arxiv_2112_03390.phiAlphaObj_le_two_mul_phiStar_add_delta_left`,
    `Papers.arxiv_2112_03390.phiAlphaObj_le_two_mul_phiStar_add_delta_right`,
    `Papers.arxiv_2112_03390.half_inner_add_eq_sub_right`,
    `Papers.arxiv_2112_03390.half_inner_add_eq_sub_left`,
    `Papers.arxiv_2112_03390.worstCaseTailProb_canonicalEstimator_le`,
    `Papers.arxiv_2112_03390.epsRisk_canonicalEstimator_le`,
    `Papers.arxiv_2112_03390.affineEpsRisk_le_phiStar_add_delta`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2112_03390

/-! ### Hellinger-affinity reduction of the saddle-point value (Proposition 1) -/

section HellingerReduction

variable {Ω E M : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ]
  {𝒳 : Set E} {g : E} {A : E →ᵃ[ℝ] M}

/-- Existence of a pair `(x, y) ∈ 𝒳 ×ˢ 𝒳` attaining the maximum of
`⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ + 2 * α * Real.log (hellingerAffinity P p (A x) (A y))`. -/
theorem exists_isMaxOn_hellingerObj (hGP : IsGoodPair P ℳ p ℱ) (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_comp : IsCompact 𝒳) (hA : Set.MapsTo A 𝒳 ℳ) (α : ℝ) :
    ∃ x ∈ 𝒳, ∃ y ∈ 𝒳,
      IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
        2 * α * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (x, y) :=
  let ⟨⟨x, y⟩, hxy, hmax⟩ := (h𝒳_comp.prod h𝒳_comp).exists_isMaxOn (h𝒳_ne.prod h𝒳_ne)
    (continuousOn_hellingerObj (g := g) hGP hA α)
  ⟨x, hxy.1, y, hxy.2, hmax⟩

/-- For `r ≥ 0`, the reduced objective over `α ∈ Set.Ioi 0` in Proposition 1 is bounded below
by `0`. -/
theorem bddBelow_hellingerAlphaSet (hGP : IsGoodPair P ℳ p ℱ) (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_comp : IsCompact 𝒳) (hA : Set.MapsTo A 𝒳 ℳ) {r : ℝ} (hr : 0 ≤ r) :
    BddBelow ((fun α : ℝ ↦ 2 * α * r +
      sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
        2 * α * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳))) ''
        Set.Ioi 0) := by
  refine ⟨0, ?_⟩; rintro _ ⟨α, hα, rfl⟩
  have h𝒳_ne' := h𝒳_ne; obtain ⟨x₀, hx₀⟩ := h𝒳_ne'
  obtain ⟨x, hx, y, hy, hmax⟩ := exists_isMaxOn_hellingerObj (g := g) hGP h𝒳_ne h𝒳_comp hA α
  have hdiag : (0 : ℝ) ≤ ⟪g, x₀⟫_ℝ - ⟪g, x₀⟫_ℝ + 2 * α * Real.log (hellingerAffinity P p (A x₀)
      (A x₀)) := by
    rw [hellingerAffinity_self_of_isProbabilityDensity (hGP.isProbabilityDensity _ (hA hx₀)),
      Real.log_one]; ring_nf; rfl
  have hsup : 0 ≤ sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * α * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) :=
    hdiag.trans (le_csSup (hmax.isLUB (show (x, y) ∈ 𝒳 ×ˢ 𝒳 from ⟨hx, hy⟩)).bddAbove
      ⟨(x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩)
  linarith [mul_nonneg (mul_nonneg zero_le_two hα.le) hr]

/-- **Proposition 1**: expression for `2 * phiStar P 𝒳 g A p ℱ r` as the infimum over `α > 0`
of `2 * α * r` plus the maximum of `⟪g, x⟫_ℝ - ⟪g, y⟫_ℝ + 2 * α * ln(AffH(A(x), A(y)))` over
`x, y ∈ 𝒳`. -/
theorem two_mul_phiStar_eq_sInf_hellingerAffinity (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳)
    (hA : Set.MapsTo A 𝒳 ℳ) (r : ℝ) :
    2 * phiStar P 𝒳 g A p ℱ r =
      sInf ((fun α : ℝ ↦ 2 * α * r +
        sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
          2 * α * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳))) ''
          Set.Ioi 0) := by
  let S₁ := (fun φα : ℱ × ℝ ↦ phiBarObj P 𝒳 g A p r φα.1.1 φα.2) '' (Set.univ ×ˢ Set.Ioi 0)
  let G : ℝ → ℝ := fun α ↦ 2 * α * r + sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
    2 * α * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳))
  let S₂ : Set ℝ := G '' Set.Ioi 0
  rw [show 2 * phiStar P 𝒳 g A p ℱ r = sInf S₁ by rw [phiStar_def]; ring]; change sInf S₁ = sInf S₂
  have hslice : ∀ α ∈ Set.Ioi (0 : ℝ), G α ∈ S₁ ∧ ∀ φ : ℱ, G α ≤ phiBarObj P 𝒳 g A p r φ.1 α :=
    fun α hα ↦ by
      obtain ⟨xStar, hxStar, yStar, hyStar, φStar, _, hval, hmax_H, hbar_ge⟩ :=
        exists_saddle_fixed_alpha (g := g) hGP h𝒳_ne h𝒳_comp h𝒳_conv hA r hα
      have hsup_eq : sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
          2 * α * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) =
          ⟪g, xStar⟫_ℝ - ⟪g, yStar⟫_ℝ +
            2 * α * Real.log (hellingerAffinity P p (A xStar) (A yStar)) :=
        (hmax_H.isLUB (show (xStar, yStar) ∈ 𝒳 ×ˢ 𝒳 from ⟨hxStar, hyStar⟩)).csSup_eq
          ((h𝒳_ne.prod h𝒳_ne).image _)
      have hG_eq : G α = phiBarObj P 𝒳 g A p r φStar.1 α := by dsimp [G]; rw [hsup_eq, hval]; ring
      exact ⟨⟨(φStar, α), ⟨trivial, hα⟩, hG_eq.symm⟩,
        fun φ ↦ by have hge := hbar_ge φ; dsimp [G]; rw [hsup_eq]; linarith⟩
  have hS₂_sub : S₂ ⊆ S₁ := by rintro _ ⟨α, hα, rfl⟩; exact (hslice α hα).1
  by_cases hbdd : BddBelow S₂
  · have hbdd₁ : BddBelow S₁ := let ⟨b, hb⟩ := hbdd
      ⟨b, fun _ ⟨⟨φ, α⟩, ⟨_, hα⟩, h⟩ ↦ h ▸ (hb ⟨α, hα, rfl⟩).trans ((hslice α hα).2 φ)⟩
    refine le_antisymm (csInf_le_csInf hbdd₁ ⟨G 1, 1, zero_lt_one, rfl⟩ hS₂_sub)
      (le_csInf ⟨phiBarObj P 𝒳 g A p r (0 : ℱ).1 1, (0, 1), ⟨trivial, zero_lt_one⟩, rfl⟩
        fun _ ⟨⟨φ, α⟩, ⟨_, hα⟩, h⟩ ↦ h ▸ (csInf_le hbdd ⟨α, hα, rfl⟩).trans ((hslice α hα).2 φ))
  · rw [Real.sInf_of_not_bddBelow (fun hb₁ ↦ hbdd (hb₁.mono hS₂_sub)),
      Real.sInf_of_not_bddBelow hbdd]

end HellingerReduction

/-! ### Canonical estimator and Juditsky–Nemirovski shift constant -/

section CanonicalEstimatorDefs

variable {Ω E M : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup M] [Module ℝ M]

omit [MeasurableSpace Ω] in
/-- The closed-form canonical affine estimator
$\widehat{g}_*(\omega) =
  \phi_*(\omega) + \frac{1}{2}(\langle g, x^* \rangle + \langle g, y^* \rangle)$
determined by a scale $\alpha_*$ and state pair $(x^*, y^*)$. -/
noncomputable def canonicalEstimator (g : E) (p : M → Ω → ℝ) (A : E →ᵃ[ℝ] M) (αStar : ℝ)
    (xStar yStar : E) (ω : Ω) : ℝ :=
  canonicalPhi p A αStar xStar yStar ω + (1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + ⟪g, yStar⟫_ℝ)

omit [MeasurableSpace Ω] in
/-- Definitional unfolding of `canonicalEstimator`. -/
theorem canonicalEstimator_def (g : E) (p : M → Ω → ℝ) (A : E →ᵃ[ℝ] M) (αStar : ℝ)
    (xStar yStar : E) (ω : Ω) :
    canonicalEstimator g p A αStar xStar yStar ω =
      canonicalPhi p A αStar xStar yStar ω + (1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + ⟪g, yStar⟫_ℝ) := by
  rfl

/-- The Juditsky–Nemirovski additive shift constant
$$c = \frac{1}{2}\sup_{x \in \mathcal{X}}\left[\langle g, x\rangle +
  \alpha_* F_{-\phi_*/\alpha_*}(A(x))\right]
  - \frac{1}{2}\sup_{y \in \mathcal{X}}\left[-\langle g, y\rangle +
  \alpha_* F_{\phi_*/\alpha_*}(A(y))\right]$$
associated with an approximate dual component $\phi_*$ and scale $\alpha_*$. -/
noncomputable def jnEstimatorConstant (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (φStar : Ω → ℝ) (αStar : ℝ) : ℝ :=
  (1 / 2 : ℝ) * sSup ((fun x : E ↦
      ⟪g, x⟫_ℝ + αStar * logMgf P p (fun ω ↦ -φStar ω / αStar) (A x)) '' 𝒳) -
    (1 / 2 : ℝ) * sSup ((fun y : E ↦
      -⟪g, y⟫_ℝ + αStar * logMgf P p (fun ω ↦ φStar ω / αStar) (A y)) '' 𝒳)

/-- Definitional unfolding of `jnEstimatorConstant`. -/
theorem jnEstimatorConstant_def (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (φStar : Ω → ℝ) (αStar : ℝ) :
    jnEstimatorConstant P 𝒳 g A p φStar αStar =
      (1 / 2 : ℝ) * sSup ((fun x : E ↦
          ⟪g, x⟫_ℝ + αStar * logMgf P p (fun ω ↦ -φStar ω / αStar) (A x)) '' 𝒳) -
        (1 / 2 : ℝ) * sSup ((fun y : E ↦
          -⟪g, y⟫_ℝ + αStar * logMgf P p (fun ω ↦ φStar ω / αStar) (A y)) '' 𝒳) := by
  rfl

/-- The Juditsky–Nemirovski estimator $\widehat{g}_* = \phi_* + c$. -/
noncomputable def jnEstimator (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (φStar : Ω → ℝ) (αStar : ℝ) (ω : Ω) : ℝ :=
  φStar ω + jnEstimatorConstant P 𝒳 g A p φStar αStar

/-- Definitional unfolding of `jnEstimator`. -/
theorem jnEstimator_def (P : Measure Ω) (𝒳 : Set E) (g : E) (A : E →ᵃ[ℝ] M)
    (p : M → Ω → ℝ) (φStar : Ω → ℝ) (αStar : ℝ) (ω : Ω) :
    jnEstimator P 𝒳 g A p φStar αStar ω =
      φStar ω + jnEstimatorConstant P 𝒳 g A p φStar αStar := by
  rfl

end CanonicalEstimatorDefs

section CanonicalEstimatorGoodPair

variable {Ω E M : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ]

/-- For a good pair, `canonicalEstimator g p A αStar xStar yStar` belongs to the affine estimator
subspace `ℱ` whenever `A xStar ∈ ℳ` and `A yStar ∈ ℳ`. -/
theorem IsGoodPair.canonicalEstimator_mem (hGP : IsGoodPair P ℳ p ℱ)
    (g : E) {A : E →ᵃ[ℝ] M} {xStar yStar : E} (hxStar : A xStar ∈ ℳ) (hyStar : A yStar ∈ ℳ)
    (αStar : ℝ) :
    canonicalEstimator g p A αStar xStar yStar ∈ ℱ := by
  have heq : canonicalEstimator g p A αStar xStar yStar =
      canonicalPhi p A αStar xStar yStar +
        Function.const Ω ((1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + ⟪g, yStar⟫_ℝ)) :=
    funext fun ω ↦ canonicalEstimator_def g p A αStar xStar yStar ω
  exact heq ▸ ℱ.add_mem (hGP.canonicalPhi_mem hxStar hyStar αStar) (hGP.const_mem _)

end CanonicalEstimatorGoodPair

/-! ### Saddle-point inequalities and shift-constant identities (Proposition 2) -/

section SaddlePointMarginals

variable {Ω E M : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ]
  {𝒳 : Set E} {g : E} {A : E →ᵃ[ℝ] M}

omit [FiniteDimensional ℝ E] in
private lemma phiAlphaObj_self_le_two_mul_phiStar_add_delta (hGP : IsGoodPair P ℳ p ℱ)
    (hA : Set.MapsTo A 𝒳 ℳ)
    {ε δ αStar : ℝ} (hαStar : 0 < αStar) {xStar yStar : E}
    (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳)
    (hα_approx : 2 * αStar * Real.log (2 / ε) +
      sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
        2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) ≤
      2 * phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ)
    (hmax : IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (xStar, yStar)) :
    phiAlphaObj P g A p (Real.log (2 / ε)) αStar xStar yStar
      (canonicalPhi p A αStar xStar yStar) ≤
      2 * phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ := by
  have hsup_eq : sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) =
      ⟪g, xStar⟫_ℝ - ⟪g, yStar⟫_ℝ +
        2 * αStar * Real.log (hellingerAffinity P p (A xStar) (A yStar)) :=
    (hmax.isLUB (show (xStar, yStar) ∈ 𝒳 ×ˢ 𝒳 from ⟨hxStar, hyStar⟩)).csSup_eq
      (Set.Nonempty.image _ ⟨(xStar, yStar), ⟨hxStar, hyStar⟩⟩)
  have hself := phiAlphaObj_canonicalPhi_self (P := P) (g := g) (r := Real.log (2 / ε))
    hαStar.ne' (hGP.density_pos _ (hA hxStar)) (hGP.density_pos _ (hA hyStar))
  linarith

/-- Left saddle-point marginal bound: for any `x ∈ 𝒳`,
$\Phi_{\ln(2/\epsilon)}^{\alpha_*}(x, y^*; \phi_*) \le 2\Phi_*(\ln(2/\epsilon)) + \delta$. -/
theorem phiAlphaObj_le_two_mul_phiStar_add_delta_left (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {ε δ αStar : ℝ} (hαStar : 0 < αStar) {xStar yStar : E}
    (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳)
    (hα_approx : 2 * αStar * Real.log (2 / ε) +
      sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
        2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) ≤
      2 * phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ)
    (hmax : IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (xStar, yStar))
    {x : E} (hx : x ∈ 𝒳) :
    phiAlphaObj P g A p (Real.log (2 / ε)) αStar x yStar
      (canonicalPhi p A αStar xStar yStar) ≤
      2 * phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ := by
  have hsp := isSaddlePointOn_canonicalPhi_of_isMaxOn (g := g) hGP h𝒳_comp h𝒳_conv hA
    (Real.log (2 / ε)) hαStar hxStar hyStar hmax
  have hle₁ : phiAlphaObj P g A p (Real.log (2 / ε)) αStar x yStar
      (canonicalPhi p A αStar xStar yStar) ≤
      phiAlphaObj P g A p (Real.log (2 / ε)) αStar xStar yStar
        (canonicalPhi p A αStar xStar yStar) :=
    hsp ⟨canonicalPhi p A αStar xStar yStar,
      hGP.canonicalPhi_mem (hA hxStar) (hA hyStar) αStar⟩ trivial (x, yStar) ⟨hx, hyStar⟩
  exact hle₁.trans (phiAlphaObj_self_le_two_mul_phiStar_add_delta (g := g) hGP hA
    hαStar hxStar hyStar hα_approx hmax)

/-- Right saddle-point marginal bound: for any `y ∈ 𝒳`,
$\Phi_{\ln(2/\epsilon)}^{\alpha_*}(x^*, y; \phi_*) \le 2\Phi_*(\ln(2/\epsilon)) + \delta$. -/
theorem phiAlphaObj_le_two_mul_phiStar_add_delta_right (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {ε δ αStar : ℝ} (hαStar : 0 < αStar) {xStar yStar : E}
    (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳)
    (hα_approx : 2 * αStar * Real.log (2 / ε) +
      sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
        2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) ≤
      2 * phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ)
    (hmax : IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (xStar, yStar))
    {y : E} (hy : y ∈ 𝒳) :
    phiAlphaObj P g A p (Real.log (2 / ε)) αStar xStar y
      (canonicalPhi p A αStar xStar yStar) ≤
      2 * phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ := by
  have hsp := isSaddlePointOn_canonicalPhi_of_isMaxOn (g := g) hGP h𝒳_comp h𝒳_conv hA
    (Real.log (2 / ε)) hαStar hxStar hyStar hmax
  have hle₁ : phiAlphaObj P g A p (Real.log (2 / ε)) αStar xStar y
      (canonicalPhi p A αStar xStar yStar) ≤
      phiAlphaObj P g A p (Real.log (2 / ε)) αStar xStar yStar
        (canonicalPhi p A αStar xStar yStar) :=
    hsp ⟨canonicalPhi p A αStar xStar yStar,
      hGP.canonicalPhi_mem (hA hxStar) (hA hyStar) αStar⟩ trivial (xStar, y) ⟨hxStar, hy⟩
  exact hle₁.trans (phiAlphaObj_self_le_two_mul_phiStar_add_delta (g := g) hGP hA
    hαStar hxStar hyStar hα_approx hmax)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ M] [SigmaFinite P] [FiniteDimensional ℝ ℱ] in
/-- Asymmetric identity for the shift constant `c = (1/2) * (⟪g, xStar⟫_ℝ + ⟪g, yStar⟫_ℝ)` in
terms of `yStar`. -/
theorem half_inner_add_eq_sub_right (P : Measure Ω) (g : E) {r αStar : ℝ} (hαStar : αStar ≠ 0)
    {xStar yStar : E} (hxStar : ∀ ω, 0 < p (A xStar) ω) (hyStar : ∀ ω, 0 < p (A yStar) ω) :
    (1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + ⟪g, yStar⟫_ℝ) =
      (1 / 2 : ℝ) * phiAlphaObj P g A p r αStar xStar yStar
        (canonicalPhi p A αStar xStar yStar) -
        (-⟪g, yStar⟫_ℝ + αStar * logMgf P p
          (fun ω ↦ canonicalPhi p A αStar xStar yStar ω / αStar) (A yStar) + αStar * r) := by
  rw [phiAlphaObj_def, logMgf_neg_canonicalPhi_div hαStar hxStar hyStar,
    logMgf_canonicalPhi_div hαStar hxStar hyStar]
  ring

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ M] [SigmaFinite P] [FiniteDimensional ℝ ℱ] in
/-- Asymmetric identity for the shift constant `c = (1/2) * (⟪g, xStar⟫_ℝ + ⟪g, yStar⟫_ℝ)` in
terms of `xStar`. -/
theorem half_inner_add_eq_sub_left (P : Measure Ω) (g : E) {r αStar : ℝ} (hαStar : αStar ≠ 0)
    {xStar yStar : E} (hxStar : ∀ ω, 0 < p (A xStar) ω) (hyStar : ∀ ω, 0 < p (A yStar) ω) :
    (1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + ⟪g, yStar⟫_ℝ) =
      (⟪g, xStar⟫_ℝ + αStar * logMgf P p
        (fun ω ↦ -canonicalPhi p A αStar xStar yStar ω / αStar) (A xStar) + αStar * r) -
        (1 / 2 : ℝ) * phiAlphaObj P g A p r αStar xStar yStar
          (canonicalPhi p A αStar xStar yStar) := by
  rw [phiAlphaObj_def, logMgf_neg_canonicalPhi_div hαStar hxStar hyStar,
    logMgf_canonicalPhi_div hαStar hxStar hyStar]
  ring

/-- At a maximizing pair `(xStar, yStar)` with canonical dual
`φStar = canonicalPhi p A αStar xStar yStar`, the Juditsky–Nemirovski shift constant
`jnEstimatorConstant` agrees with `(1 / 2) * (⟪g, xStar⟫_ℝ + ⟪g, yStar⟫_ℝ)`. -/
theorem jnEstimatorConstant_canonicalPhi_eq (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {αStar : ℝ} (hαStar : 0 < αStar) {xStar yStar : E}
    (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳)
    (hmax : IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (xStar, yStar)) :
    jnEstimatorConstant P 𝒳 g A p (canonicalPhi p A αStar xStar yStar) αStar =
      (1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + ⟪g, yStar⟫_ℝ) := by
  set φStar := canonicalPhi p A αStar xStar yStar
  have hsp := isSaddlePointOn_canonicalPhi_of_isMaxOn (g := g) hGP h𝒳_comp h𝒳_conv hA
    0 hαStar hxStar hyStar hmax
  let f₁ : E → ℝ := fun x ↦ ⟪g, x⟫_ℝ + αStar * logMgf P p (fun ω ↦ -φStar ω / αStar) (A x)
  let f₂ : E → ℝ := fun y ↦ -⟪g, y⟫_ℝ + αStar * logMgf P p (fun ω ↦ φStar ω / αStar) (A y)
  have hf₁_max : IsMaxOn f₁ 𝒳 xStar := by
    intro x hx
    have hle := hsp ⟨φStar, hGP.canonicalPhi_mem (hA hxStar) (hA hyStar) αStar⟩
      trivial (x, yStar) ⟨hx, hyStar⟩
    dsimp only at hle
    rw [phiAlphaObj_def, phiAlphaObj_def] at hle
    change ⟪g, x⟫_ℝ + αStar * logMgf P p (fun ω ↦ -canonicalPhi p A αStar xStar yStar ω / αStar)
      (A x) ≤ ⟪g, xStar⟫_ℝ + αStar * logMgf P p
        (fun ω ↦ -canonicalPhi p A αStar xStar yStar ω / αStar) (A xStar)
    set Lx := logMgf P p (fun ω ↦ -canonicalPhi p A αStar xStar yStar ω / αStar) (A x)
    set Lxs := logMgf P p (fun ω ↦ -canonicalPhi p A αStar xStar yStar ω / αStar) (A xStar)
    set Lys := logMgf P p (fun ω ↦ canonicalPhi p A αStar xStar yStar ω / αStar) (A yStar)
    linarith
  have hf₂_max : IsMaxOn f₂ 𝒳 yStar := by
    intro y hy
    have hle := hsp ⟨φStar, hGP.canonicalPhi_mem (hA hxStar) (hA hyStar) αStar⟩
      trivial (xStar, y) ⟨hxStar, hy⟩
    dsimp only at hle
    rw [phiAlphaObj_def, phiAlphaObj_def] at hle
    change -⟪g, y⟫_ℝ + αStar * logMgf P p (fun ω ↦ canonicalPhi p A αStar xStar yStar ω / αStar)
      (A y) ≤ -⟪g, yStar⟫_ℝ + αStar * logMgf P p
        (fun ω ↦ canonicalPhi p A αStar xStar yStar ω / αStar) (A yStar)
    set Lxs := logMgf P p (fun ω ↦ -canonicalPhi p A αStar xStar yStar ω / αStar) (A xStar)
    set Ly := logMgf P p (fun ω ↦ canonicalPhi p A αStar xStar yStar ω / αStar) (A y)
    set Lys := logMgf P p (fun ω ↦ canonicalPhi p A αStar xStar yStar ω / αStar) (A yStar)
    linarith
  have hs₁ : sSup (f₁ '' 𝒳) = f₁ xStar :=
    (hf₁_max.isLUB hxStar).csSup_eq ⟨f₁ xStar, xStar, hxStar, rfl⟩
  have hs₂ : sSup (f₂ '' 𝒳) = f₂ yStar :=
    (hf₂_max.isLUB hyStar).csSup_eq ⟨f₂ yStar, yStar, hyStar, rfl⟩
  rw [jnEstimatorConstant_def]
  change (1 / 2 : ℝ) * sSup (f₁ '' 𝒳) - (1 / 2 : ℝ) * sSup (f₂ '' 𝒳) = _
  rw [hs₁, hs₂]
  dsimp only [f₁, f₂, φStar]
  rw [logMgf_neg_canonicalPhi_div hαStar.ne' (hGP.density_pos _ (hA hxStar))
      (hGP.density_pos _ (hA hyStar)),
    logMgf_canonicalPhi_div hαStar.ne' (hGP.density_pos _ (hA hxStar))
      (hGP.density_pos _ (hA hyStar))]
  ring

end SaddlePointMarginals

/-! ### Exponential tail bounds and $\epsilon$-risk upper bound (Proposition 2) -/

section CanonicalRiskBound

variable {Ω E M : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {P : Measure Ω} [SigmaFinite P] {ℳ : Set M} {p : M → Ω → ℝ}
  {ℱ : Submodule ℝ (Ω → ℝ)} [FiniteDimensional ℝ ℱ]
  {𝒳 : Set E} {g : E} {A : E →ᵃ[ℝ] M}

private lemma logMgf_upper_tail_le (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {ε δ αStar : ℝ} (hαStar : 0 < αStar) {xStar yStar : E}
    (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳)
    (hα_approx : 2 * αStar * Real.log (2 / ε) +
      sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
        2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) ≤
      2 * phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ)
    (hmax : IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (xStar, yStar))
    {x : E} (hx : x ∈ 𝒳) :
    let R := phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ
    let gHat := canonicalEstimator g p A αStar xStar yStar
    logMgf P p (fun ω ↦ (⟪g, x⟫_ℝ - gHat ω - R) / αStar) (A x) ≤
      Real.log (ε / 2) - δ / (2 * αStar) := by
  intro R gHat
  set φStar := canonicalPhi p A αStar xStar yStar
  set c := (1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + ⟪g, yStar⟫_ℝ)
  have hφ_mem : φStar ∈ ℱ := hGP.canonicalPhi_mem (hA hxStar) (hA hyStar) αStar
  have hscaled_mem : (fun ω ↦ -φStar ω / αStar) ∈ ℱ := by
    have heq : (fun ω ↦ -φStar ω / αStar) = (-αStar⁻¹ : ℝ) • φStar := by
      ext ω; simp [div_eq_mul_inv, mul_comm]
    exact heq ▸ ℱ.smul_mem (-αStar⁻¹) hφ_mem
  have hshift : (fun ω ↦ (⟪g, x⟫_ℝ - gHat ω - R) / αStar) =
      fun ω ↦ (-φStar ω / αStar) + (⟪g, x⟫_ℝ - c - R) / αStar := by
    ext ω; dsimp [gHat, canonicalEstimator, φStar, c]; ring
  rw [hshift, logMgf_add_const _ (hGP.integral_exp_mul_pos hscaled_mem (hA hx))]
  have hsp := isSaddlePointOn_canonicalPhi_of_isMaxOn (g := g) hGP h𝒳_comp h𝒳_conv hA
    (Real.log (2 / ε)) hαStar hxStar hyStar hmax
  have hsp_left : phiAlphaObj P g A p (Real.log (2 / ε)) αStar x yStar φStar ≤
      phiAlphaObj P g A p (Real.log (2 / ε)) αStar xStar yStar φStar :=
    hsp ⟨φStar, hφ_mem⟩ trivial (x, yStar) ⟨hx, hyStar⟩
  have hself_le := phiAlphaObj_self_le_two_mul_phiStar_add_delta (g := g) hGP hA
    hαStar hxStar hyStar hα_approx hmax
  have hc := half_inner_add_eq_sub_right P g (r := Real.log (2 / ε))
    hαStar.ne' (hGP.density_pos _ (hA hxStar)) (hGP.density_pos _ (hA hyStar))
  have hcomb : ⟪g, x⟫_ℝ + αStar * logMgf P p (fun ω ↦ -φStar ω / αStar) (A x) - c ≤
      R - δ / 2 - αStar * Real.log (2 / ε) := by
    have hid : ⟪g, x⟫_ℝ + αStar * logMgf P p (fun ω ↦ -φStar ω / αStar) (A x) - c =
        phiAlphaObj P g A p (Real.log (2 / ε)) αStar x yStar φStar -
          (1 / 2 : ℝ) * phiAlphaObj P g A p (Real.log (2 / ε)) αStar xStar yStar φStar -
          αStar * Real.log (2 / ε) := by
      dsimp only [c, φStar]; rw [hc]; simp only [phiAlphaObj_def]; ring
    rw [hid]
    dsimp only [R]
    linarith
  have hdiv : (⟪g, x⟫_ℝ + αStar * logMgf P p (fun ω ↦ -φStar ω / αStar) (A x) - c) / αStar ≤
      (R - δ / 2 - αStar * Real.log (2 / ε)) / αStar :=
    div_le_div_of_nonneg_right hcomb hαStar.le
  have hlog_inv : Real.log (2 / ε) = -Real.log (ε / 2) := by
    rw [← Real.log_inv, inv_div]
  have hlhs : (⟪g, x⟫_ℝ + αStar * logMgf P p (fun ω ↦ -φStar ω / αStar) (A x) - c) / αStar =
      logMgf P p (fun ω ↦ -φStar ω / αStar) (A x) + (⟪g, x⟫_ℝ - c) / αStar := by
    field_simp [hαStar.ne']; ring
  have hrhs : (R - δ / 2 - αStar * Real.log (2 / ε)) / αStar =
      R / αStar + Real.log (ε / 2) - δ / (2 * αStar) := by
    rw [hlog_inv]; field_simp [hαStar.ne']; ring
  rw [hlhs, hrhs] at hdiv
  have hsub : (⟪g, x⟫_ℝ - c - R) / αStar = (⟪g, x⟫_ℝ - c) / αStar - R / αStar := sub_div _ _ _
  linarith

private lemma logMgf_lower_tail_le (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hA : Set.MapsTo A 𝒳 ℳ)
    {ε δ αStar : ℝ} (hαStar : 0 < αStar) {xStar yStar : E}
    (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳)
    (hα_approx : 2 * αStar * Real.log (2 / ε) +
      sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
        2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) ≤
      2 * phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ)
    (hmax : IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (xStar, yStar))
    {y : E} (hy : y ∈ 𝒳) :
    let R := phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ
    let gHat := canonicalEstimator g p A αStar xStar yStar
    logMgf P p (fun ω ↦ (-⟪g, y⟫_ℝ + gHat ω - R) / αStar) (A y) ≤
      Real.log (ε / 2) - δ / (2 * αStar) := by
  intro R gHat
  set φStar := canonicalPhi p A αStar xStar yStar
  set c := (1 / 2 : ℝ) * (⟪g, xStar⟫_ℝ + ⟪g, yStar⟫_ℝ)
  have hφ_mem : φStar ∈ ℱ := hGP.canonicalPhi_mem (hA hxStar) (hA hyStar) αStar
  have hscaled_mem : (fun ω ↦ φStar ω / αStar) ∈ ℱ := by
    have heq : (fun ω ↦ φStar ω / αStar) = (αStar⁻¹ : ℝ) • φStar := by
      ext ω; simp [div_eq_mul_inv, mul_comm]
    exact heq ▸ ℱ.smul_mem αStar⁻¹ hφ_mem
  have hshift : (fun ω ↦ (-⟪g, y⟫_ℝ + gHat ω - R) / αStar) =
      fun ω ↦ (φStar ω / αStar) + (-⟪g, y⟫_ℝ + c - R) / αStar := by
    ext ω; dsimp [gHat, canonicalEstimator, φStar, c]; ring
  rw [hshift, logMgf_add_const _ (hGP.integral_exp_mul_pos hscaled_mem (hA hy))]
  have hsp := isSaddlePointOn_canonicalPhi_of_isMaxOn (g := g) hGP h𝒳_comp h𝒳_conv hA
    (Real.log (2 / ε)) hαStar hxStar hyStar hmax
  have hsp_right : phiAlphaObj P g A p (Real.log (2 / ε)) αStar xStar y φStar ≤
      phiAlphaObj P g A p (Real.log (2 / ε)) αStar xStar yStar φStar :=
    hsp ⟨φStar, hφ_mem⟩ trivial (xStar, y) ⟨hxStar, hy⟩
  have hself_le := phiAlphaObj_self_le_two_mul_phiStar_add_delta (g := g) hGP hA
    hαStar hxStar hyStar hα_approx hmax
  have hc := half_inner_add_eq_sub_left P g (r := Real.log (2 / ε))
    hαStar.ne' (hGP.density_pos _ (hA hxStar)) (hGP.density_pos _ (hA hyStar))
  have hcomb : -⟪g, y⟫_ℝ + αStar * logMgf P p (fun ω ↦ φStar ω / αStar) (A y) + c ≤
      R - δ / 2 - αStar * Real.log (2 / ε) := by
    have hid : -⟪g, y⟫_ℝ + αStar * logMgf P p (fun ω ↦ φStar ω / αStar) (A y) + c =
        phiAlphaObj P g A p (Real.log (2 / ε)) αStar xStar y φStar -
          (1 / 2 : ℝ) * phiAlphaObj P g A p (Real.log (2 / ε)) αStar xStar yStar φStar -
          αStar * Real.log (2 / ε) := by
      dsimp only [c, φStar]; rw [hc]; simp only [phiAlphaObj_def]; ring
    rw [hid]
    dsimp only [R]
    linarith
  have hdiv : (-⟪g, y⟫_ℝ + αStar * logMgf P p (fun ω ↦ φStar ω / αStar) (A y) + c) / αStar ≤
      (R - δ / 2 - αStar * Real.log (2 / ε)) / αStar :=
    div_le_div_of_nonneg_right hcomb hαStar.le
  have hlog_inv : Real.log (2 / ε) = -Real.log (ε / 2) := by
    rw [← Real.log_inv, inv_div]
  have hlhs : (-⟪g, y⟫_ℝ + αStar * logMgf P p (fun ω ↦ φStar ω / αStar) (A y) + c) / αStar =
      logMgf P p (fun ω ↦ φStar ω / αStar) (A y) + (-⟪g, y⟫_ℝ + c) / αStar := by
    field_simp [hαStar.ne']; ring
  have hrhs : (R - δ / 2 - αStar * Real.log (2 / ε)) / αStar =
      R / αStar + Real.log (ε / 2) - δ / (2 * αStar) := by
    rw [hlog_inv]; field_simp [hαStar.ne']; ring
  rw [hlhs, hrhs] at hdiv
  have hsub : (-⟪g, y⟫_ℝ + c - R) / αStar = (-⟪g, y⟫_ℝ + c) / αStar - R / αStar := sub_div _ _ _
  linarith

private lemma tail_prob_le_of_logMgf_le (hGP : IsGoodPair P ℳ p ℱ) {μ : M} (hμ : μ ∈ ℳ)
    {ψ : Ω → ℝ} (hψ : ψ ∈ ℱ) {ε δ αStar : ℝ} (hε : 0 < ε)
    (hlog : logMgf P p ψ μ ≤ Real.log (ε / 2) - δ / (2 * αStar))
    {S : Set Ω} (hS_sub : S ⊆ {ω | 0 ≤ ψ ω}) :
    (densityMeasure P (p μ)).real S ≤ (ε / 2) * Real.exp (-δ / (2 * αStar)) := by
  have hint : Integrable (fun ω ↦ Real.exp (ψ ω)) (densityMeasure P (p μ)) :=
    (hGP.isProbabilityDensity μ hμ).integrable_densityMeasure_iff.2
      (hGP.integrable_exp_mul ψ hψ μ hμ)
  have hint_eq : ∫ ω, Real.exp (ψ ω) ∂(densityMeasure P (p μ)) =
      ∫ ω, Real.exp (ψ ω) * p μ ω ∂P :=
    (hGP.isProbabilityDensity μ hμ).integral_densityMeasure_eq _
  have hpos : 0 < ∫ ω, Real.exp (ψ ω) ∂(densityMeasure P (p μ)) :=
    hint_eq ▸ hGP.integral_exp_mul_pos hψ hμ
  have hexp_le : ∫ ω, Real.exp (ψ ω) ∂(densityMeasure P (p μ)) ≤
      (ε / 2) * Real.exp (-δ / (2 * αStar)) := by
    have h1 := Real.exp_le_exp.2 hlog
    rw [logMgf_def, Real.exp_log (hint_eq ▸ hpos), sub_eq_add_neg, Real.exp_add,
      Real.exp_log (half_pos hε)] at h1
    rw [hint_eq]
    rwa [← neg_div] at h1
  have hprob : IsProbabilityMeasure (densityMeasure P (p μ)) :=
    (hGP.isProbabilityDensity μ hμ).isProbabilityMeasure
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
    fun ω ↦ (Real.exp_pos (ψ ω)).le) hint (1 : ℝ)
  rw [one_mul] at hmarkov
  have hsub' : S ⊆ {ω | (1 : ℝ) ≤ Real.exp (ψ ω)} := fun ω hω ↦
    Real.one_le_exp (hS_sub hω)
  exact (measureReal_mono hsub').trans (hmarkov.trans hexp_le)

/-- Exponential tail probability bound for the canonical estimator $\widehat{g}_*$ at radius
$R = \Phi_*(\ln(2/\epsilon)) + \delta$:
$\sup_{x \in \mathcal{X}} \mathbb{P}_{\omega \sim p_{A(x)}}
  (|\widehat{g}_*(\omega) - \langle g, x \rangle| > R)
  \le \epsilon e^{-\delta/(2\alpha_*)} < \epsilon$. -/
theorem worstCaseTailProb_canonicalEstimator_le (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳)
    (hA : Set.MapsTo A 𝒳 ℳ)
    {ε αStar : ℝ} (δ : ℝ) (hε : 0 < ε) (hαStar : 0 < αStar)
    {xStar yStar : E} (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳)
    (hα_approx : 2 * αStar * Real.log (2 / ε) +
      sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
        2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) ≤
      2 * phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ)
    (hmax : IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (xStar, yStar)) :
    worstCaseTailProb P 𝒳 g A p (canonicalEstimator g p A αStar xStar yStar)
      (phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ) ≤
      ε * Real.exp (-δ / (2 * αStar)) := by
  set R := phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ
  set gHat := canonicalEstimator g p A αStar xStar yStar
  have hgHat_mem : gHat ∈ ℱ :=
    hGP.canonicalEstimator_mem g (hA hxStar) (hA hyStar) αStar
  refine worstCaseTailProb_le_of_forall_le h𝒳_ne fun x hx ↦ ?_
  have hprob : IsProbabilityMeasure (densityMeasure P (p (A x))) :=
    (hGP.isProbabilityDensity (A x) (hA hx)).isProbabilityMeasure
  let ψ₁ : Ω → ℝ := fun ω ↦ (⟪g, x⟫_ℝ - gHat ω - R) / αStar
  let ψ₂ : Ω → ℝ := fun ω ↦ (-⟪g, x⟫_ℝ + gHat ω - R) / αStar
  have hψ₁_mem : ψ₁ ∈ ℱ := by
    have heq : ψ₁ = (-αStar⁻¹ : ℝ) • gHat + ((⟪g, x⟫_ℝ - R) / αStar) • (1 : Ω → ℝ) := by
      ext ω; simp [ψ₁, div_eq_mul_inv]; ring
    exact heq ▸ ℱ.add_mem (ℱ.smul_mem _ hgHat_mem) (ℱ.smul_mem _ (hGP.const_mem 1))
  have hψ₂_mem : ψ₂ ∈ ℱ := by
    have heq : ψ₂ = (αStar⁻¹ : ℝ) • gHat + ((-⟪g, x⟫_ℝ - R) / αStar) • (1 : Ω → ℝ) := by
      ext ω; simp [ψ₂, div_eq_mul_inv]; ring
    exact heq ▸ ℱ.add_mem (ℱ.smul_mem _ hgHat_mem) (ℱ.smul_mem _ (hGP.const_mem 1))
  have htail₁ := tail_prob_le_of_logMgf_le hGP (hA hx) hψ₁_mem hε
    (logMgf_upper_tail_le (g := g) hGP h𝒳_comp h𝒳_conv hA hαStar hxStar hyStar hα_approx hmax hx)
    (S := {ω | R ≤ ⟪g, x⟫_ℝ - gHat ω})
    (fun ω (hω : R ≤ ⟪g, x⟫_ℝ - gHat ω) ↦ div_nonneg (sub_nonneg.2 hω) hαStar.le)
  have htail₂ := tail_prob_le_of_logMgf_le hGP (hA hx) hψ₂_mem hε
    (logMgf_lower_tail_le (g := g) hGP h𝒳_comp h𝒳_conv hA hαStar hxStar hyStar hα_approx hmax hx)
    (S := {ω | R ≤ -⟪g, x⟫_ℝ + gHat ω})
    (fun ω (hω : R ≤ -⟪g, x⟫_ℝ + gHat ω) ↦ div_nonneg (sub_nonneg.2 hω) hαStar.le)
  have hunion : {ω | R < |gHat ω - ⟪g, x⟫_ℝ|} ⊆
      {ω | R ≤ ⟪g, x⟫_ℝ - gHat ω} ∪ {ω | R ≤ -⟪g, x⟫_ℝ + gHat ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    rcases le_total 0 (gHat ω - ⟪g, x⟫_ℝ) with hge | hle
    · right; rw [abs_of_nonneg hge] at hω; linarith
    · left; rw [abs_of_nonpos hle] at hω; linarith
  have hbound : (densityMeasure P (p (A x))).real {ω | R < |gHat ω - ⟪g, x⟫_ℝ|} ≤
      (densityMeasure P (p (A x))).real {ω | R ≤ ⟪g, x⟫_ℝ - gHat ω} +
        (densityMeasure P (p (A x))).real {ω | R ≤ -⟪g, x⟫_ℝ + gHat ω} :=
    (measureReal_mono hunion).trans (measureReal_union_le _ _)
  linarith

/-- **Proposition 2**: for any confidence level $1 - \epsilon \in (0, 1)$, precision $\delta > 0$,
and approximate saddle-point triple $(\alpha_*, x^*, y^*)$ satisfying the Hellinger-affinity
optimality condition, the $\epsilon$-risk of the canonical estimator
$\widehat{g}_* = \phi_* + \frac{1}{2}(g^T x^* + g^T y^*)$ satisfies
$\mathcal{R}(\widehat{g}_*; \epsilon) \le \Phi_*(\ln(2/\epsilon)) + \delta$. -/
theorem epsRisk_canonicalEstimator_le (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳)
    (hA : Set.MapsTo A 𝒳 ℳ)
    {ε δ αStar : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ : 0 < δ) (hαStar : 0 < αStar)
    {xStar yStar : E} (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳)
    (hα_approx : 2 * αStar * Real.log (2 / ε) +
      sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
        2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) ≤
      2 * phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ)
    (hmax : IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (xStar, yStar)) :
    epsRisk P 𝒳 g A p (canonicalEstimator g p A αStar xStar yStar) ε ≤
      phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ := by
  have htail := worstCaseTailProb_canonicalEstimator_le (g := g) hGP h𝒳_ne h𝒳_comp h𝒳_conv
    hA δ hε₀ hαStar hxStar hyStar hα_approx hmax
  have hexp_lt : Real.exp (-δ / (2 * αStar)) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 hδ) (mul_pos zero_lt_two hαStar))
  have hmem : phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ ∈
      epsRiskSet P 𝒳 g A p (canonicalEstimator g p A αStar xStar yStar) ε := by
    rw [mem_epsRiskSet_iff]
    exact htail.trans_lt (mul_lt_of_lt_one_right hε₀ hexp_lt)
  exact epsRisk_le_of_mem_epsRiskSet hGP h𝒳_ne hA hε₁ hmem

/-- As a consequence of Proposition 2, the affine $\epsilon$-risk is bounded above by
$\Phi_*(\ln(2/\epsilon)) + \delta$ for every $\delta > 0$ admitting an approximate saddle-point
triple $(\alpha_*, x^*, y^*)$. -/
theorem affineEpsRisk_le_phiStar_add_delta (hGP : IsGoodPair P ℳ p ℱ)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_comp : IsCompact 𝒳) (h𝒳_conv : Convex ℝ 𝒳)
    (hA : Set.MapsTo A 𝒳 ℳ)
    {ε δ αStar : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ : 0 < δ) (hαStar : 0 < αStar)
    {xStar yStar : E} (hxStar : xStar ∈ 𝒳) (hyStar : yStar ∈ 𝒳)
    (hα_approx : 2 * αStar * Real.log (2 / ε) +
      sSup ((fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
        2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) ≤
      2 * phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ)
    (hmax : IsMaxOn (fun xy : E × E ↦ ⟪g, xy.1⟫_ℝ - ⟪g, xy.2⟫_ℝ +
      2 * αStar * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) (𝒳 ×ˢ 𝒳) (xStar, yStar)) :
    affineEpsRisk P 𝒳 g A p ℱ ε ≤ phiStar P 𝒳 g A p ℱ (Real.log (2 / ε)) + δ := by
  let gHat : ℱ := ⟨canonicalEstimator g p A αStar xStar yStar,
    hGP.canonicalEstimator_mem g (hA hxStar) (hA hyStar) αStar⟩
  have hbdd : BddBelow ((fun f : ℱ ↦ epsRisk P 𝒳 g A p f.1 ε) '' Set.univ) :=
    ⟨0, by rintro _ ⟨f, -, rfl⟩
           exact epsRisk_nonneg hGP h𝒳_ne h𝒳_comp hA (hGP.measurable_mem f.1 f.2) hε₀ hε₁⟩
  rw [affineEpsRisk_def]
  exact (csInf_le hbdd ⟨gHat, trivial, rfl⟩).trans
    (epsRisk_canonicalEstimator_le (g := g) hGP h𝒳_ne h𝒳_comp h𝒳_conv hA hε₀ hε₁ hδ hαStar
      hxStar hyStar hα_approx hmax)

end CanonicalRiskBound

/-! ### Intended-domain non-vacuity check on a Bernoulli model -/

section IntendedDomainCheck

/-- Joint non-vacuity witness for Proposition 2 on a non-degenerate Bernoulli model with state
space $\mathcal{X} = [1/4, 3/4] \subset (0, 1)$, confirming that all hypotheses of
`epsRisk_canonicalEstimator_le` are simultaneously satisfied. -/
theorem bernoulli_canonicalEstimator_risk_bound :
    let P : Measure Bool := Measure.count
    let p : ℝ → Bool → ℝ := fun μ b ↦ if b then μ else 1 - μ
    let 𝒳 : Set ℝ := Set.Icc (1 / 4 : ℝ) (3 / 4)
    let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ
    let ε : ℝ := 1 / 10
    ∃ (αStar : ℝ) (xStar yStar : ℝ),
      0 < αStar ∧ xStar ∈ 𝒳 ∧ yStar ∈ 𝒳 ∧
      epsRisk P 𝒳 (1 : ℝ) A p (canonicalEstimator (1 : ℝ) p A αStar xStar yStar) ε ≤
        phiStar P 𝒳 (1 : ℝ) A p (⊤ : Submodule ℝ (Bool → ℝ)) (Real.log (2 / ε)) + 12 := by
  intro P p 𝒳 A ε
  have hGP : IsGoodPair P (Set.Ioo (0 : ℝ) 1) p (⊤ : Submodule ℝ (Bool → ℝ)) :=
    isGoodPair_bernoulli_Ioo
  have h𝒳_ne : 𝒳.Nonempty := ⟨1 / 2, by norm_num [𝒳]⟩
  have h𝒳_comp : IsCompact 𝒳 := isCompact_Icc
  have h𝒳_conv : Convex ℝ 𝒳 := convex_Icc _ _
  have hA : Set.MapsTo A 𝒳 (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    simp only [𝒳, Set.mem_Icc] at hx
    simp only [A, AffineMap.id_apply, Set.mem_Ioo]
    constructor <;> linarith
  have hε₀ : (0 : ℝ) < ε := by norm_num [ε]
  have hε₁ : ε < 1 := by norm_num [ε]
  have hφ_nonneg : 0 ≤ phiStar P 𝒳 (1 : ℝ) A p (⊤ : Submodule ℝ (Bool → ℝ)) (Real.log (2 / ε)) :=
    phiStar_nonneg (g := (1 : ℝ)) hGP h𝒳_ne h𝒳_comp hA (by positivity)
  obtain ⟨xStar, hxStar, yStar, hyStar, hmax⟩ :=
    exists_isMaxOn_hellingerObj (g := (1 : ℝ)) hGP h𝒳_ne h𝒳_comp hA 1
  have hsup_le : sSup ((fun xy : ℝ × ℝ ↦ ⟪(1 : ℝ), xy.1⟫_ℝ - ⟪(1 : ℝ), xy.2⟫_ℝ +
      2 * (1 : ℝ) * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) ≤ 1 := by
    have hsup_eq : sSup ((fun xy : ℝ × ℝ ↦ ⟪(1 : ℝ), xy.1⟫_ℝ - ⟪(1 : ℝ), xy.2⟫_ℝ +
        2 * (1 : ℝ) * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) =
        ⟪(1 : ℝ), xStar⟫_ℝ - ⟪(1 : ℝ), yStar⟫_ℝ +
          2 * (1 : ℝ) * Real.log (hellingerAffinity P p (A xStar) (A yStar)) :=
      (hmax.isLUB (show (xStar, yStar) ∈ 𝒳 ×ˢ 𝒳 from ⟨hxStar, hyStar⟩)).csSup_eq
        (Set.Nonempty.image _ ⟨(xStar, yStar), ⟨hxStar, hyStar⟩⟩)
    rw [hsup_eq]
    have hx_mem : xStar ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := hxStar
    have hy_mem : yStar ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := hyStar
    have haff_pos := hGP.hellingerAffinity_pos (hA hxStar) (hA hyStar)
    have haff_le := hellingerAffinity_le_one_of_isProbabilityDensity
      (hGP.isProbabilityDensity _ (hA hxStar)) (hGP.isProbabilityDensity _ (hA hyStar))
    have hlog_le : Real.log (hellingerAffinity P p (A xStar) (A yStar)) ≤ 0 :=
      Real.log_nonpos haff_pos.le haff_le
    simp only [RCLike.inner_apply, conj_trivial, mul_one] at *
    linarith [hx_mem.1, hx_mem.2, hy_mem.1, hy_mem.2]
  have hlog_le5 : Real.log (2 / ε) ≤ 5 := by
    have h20 : (2 / ε : ℝ) = 20 := by norm_num [ε]
    rw [h20]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc Real.log 20 ≤ Real.log ((2 : ℝ) ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 5 := by linarith
  have hmul : 2 * (1 : ℝ) * Real.log (2 / ε) ≤ 10 := by linarith
  have hsum : 2 * (1 : ℝ) * Real.log (2 / ε) +
      sSup ((fun xy : ℝ × ℝ ↦ ⟪(1 : ℝ), xy.1⟫_ℝ - ⟪(1 : ℝ), xy.2⟫_ℝ +
        2 * (1 : ℝ) * Real.log (hellingerAffinity P p (A xy.1) (A xy.2))) '' (𝒳 ×ˢ 𝒳)) ≤
      10 + 1 :=
    add_le_add hmul hsup_le
  exact ⟨1, xStar, yStar, zero_lt_one, hxStar, hyStar,
    epsRisk_canonicalEstimator_le (g := (1 : ℝ)) hGP h𝒳_ne h𝒳_comp h𝒳_conv hA
      hε₀ hε₁ (by norm_num) zero_lt_one hxStar hyStar (by linarith) hmax⟩

end IntendedDomainCheck

end Papers.arxiv_2112_03390

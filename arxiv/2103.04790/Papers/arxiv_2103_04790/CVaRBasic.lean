module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Gu, Yanjun Wang, "Distributionally
   Robust Joint Chance-Constrained Programming with Wasserstein Metric", arXiv:2103.04790,
   https://arxiv.org/abs/2103.04790. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04790.Defs
public import PaperLib.Optimization.Minimax.StochasticMinimax
public import PaperLib.Optimization.WassersteinDRO.ConcaveDuality
public import PaperLib.Optimization.WassersteinDRO.WeakCompactness

/-!
# Worst-Case CVaR Inner Approximation and Disjunctive Reformulation

Formalization of the first part of Section 3 of Yining Gu and Yanjun Wang, *Distributionally
Robust Joint Chance-Constrained Programming with Wasserstein Metric* (`arXiv:2103.04790`),
covering equation (12), the conservative CVaR inner approximation `Z_C(α) ⊆ Z_C ⊆ Z_D`,
Lemmas 3 and 4 (Shapiro–Kleywegt stochastic minimax equality and weak compactness of empirical
1-Wasserstein balls), Corollary 1 (strict positivity of scaling weights `α_t`), Proposition 1
(the disjunctive reformulation `Z_C = Z_{C_1} ∪ Z_{C_2}`).

## Main declarations

- `Papers.«arxiv-2103.04790».eq12_Z_D_eq_scaledLoss`
- `Papers.«arxiv-2103.04790».Z_C_alpha_subset_Z_D`
- `Papers.«arxiv-2103.04790».Z_C_subset_Z_D`
- `Papers.«arxiv-2103.04790».lemma3_stochastic_minimax`
- `Papers.«arxiv-2103.04790».lemma3_stochastic_minimax_convex`
- `Papers.«arxiv-2103.04790».lemma4_wassersteinBall_weaklyCompact`
- `Papers.«arxiv-2103.04790».corollary1_alpha_pos`
- `Papers.«arxiv-2103.04790».proposition1_Z_C_eq_union`

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2103.04790`), Section 3:
- Equation (12) and CVaR inner approximation (lines 215–228): `eq12_Z_D_eq_scaledLoss`,
  `Z_C_alpha_subset_Z_D`, `Z_C_subset_Z_D`.
- Lemma 3 (`\label{66}`, lines 230–234): `lemma3_stochastic_minimax`,
  `lemma3_stochastic_minimax_convex`.
- Lemma 4 (`\label{188}`, lines 237–239): `lemma4_wassersteinBall_weaklyCompact`.
- Proposition 1 (`\label{5}`, eqs. (13)–(22), lines 240–322): `proposition1_Z_C_eq_union`.
- Corollary 1 (`\label{3}`, eq. (23), lines 328–358): `corollary1_alpha_pos`.

## Axiom profile

All results in this module are proved under standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04790

open MeasureTheory Set Filter Topology
open scoped ENNReal Matrix

/-! ### Private analytic and measure-theoretic helpers -/

section Helpers

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear equivalence induced by `e : E ≃ₗ[ℝ] (Fin m → ℝ)` in finite dimensions. -/
private def equivCLE (e : E ≃ₗ[ℝ] (Fin m → ℝ)) : E ≃L[ℝ] (Fin m → ℝ) :=
  let : FiniteDimensional ℝ E := e.symm.finiteDimensional
  e.toContinuousLinearEquiv

private lemma equivCLE_apply (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (v : E) :
    equivCLE e v = e v := rfl

/-- Pointwise `max` preserves `ContinuousOn`. -/
private lemma continuousOn_max {X : Type*} [TopologicalSpace X] {S : Set X} {g₁ g₂ : X → ℝ}
    (h₁ : ContinuousOn g₁ S) (h₂ : ContinuousOn g₂ S) :
    ContinuousOn (fun x ↦ max (g₁ x) (g₂ x)) S :=
  (continuous_fst.max continuous_snd).comp_continuousOn (h₁.prodMk h₂)

/-- The image `e.symm '' Ξ` is closed in `E` whenever `Ξ` is closed in `Fin m → ℝ`. -/
private lemma isClosed_preimage_equiv (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    (hΞ_closed : IsClosed Ξ) : IsClosed (e.symm '' Ξ) := by
  have heq : e.symm '' Ξ = (equivCLE e) ⁻¹' Ξ := by
    ext v
    simp only [Set.mem_image, Set.mem_preimage, equivCLE_apply]
    exact ⟨fun ⟨ξ, hξ, hv⟩ ↦ hv ▸ by simpa using hξ, fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩⟩
  rw [heq]
  exact hΞ_closed.preimage (equivCLE e).continuous

/-- The image `e.symm '' Ξ` is convex in `E` whenever `Ξ` is convex in `Fin m → ℝ`. -/
private lemma convex_preimage_equiv (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    (hΞ_conv : Convex ℝ Ξ) : Convex ℝ (e.symm '' Ξ) :=
  hΞ_conv.linear_image e.symm.toLinearMap

/-- Continuity of `v ↦ scaledLoss f α x (e v)` on `e.symm '' Ξ`. -/
private lemma continuousOn_scaledLoss_comp [NeZero T] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {Ξ : Set (Fin m → ℝ)} {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf_cont : ∀ t, ContinuousOn (f t x) Ξ) (α : Fin T → ℝ) :
    ContinuousOn (fun v : E ↦ scaledLoss f α x (e v)) (e.symm '' Ξ) := by
  have hcomp : ∀ t : Fin T, ContinuousOn (fun v : E ↦ α t * (-f t x (e v))) (e.symm '' Ξ) := by
    intro t v hv
    have hmap : MapsTo (equivCLE e) (e.symm '' Ξ) Ξ := by
      rintro w ⟨ξ, hξ, rfl⟩
      simpa [equivCLE_apply] using hξ
    exact continuousWithinAt_const.mul
      (((hf_cont t).comp (equivCLE e).continuous.continuousOn hmap) v hv).neg
  suffices h : ∀ (s : Finset (Fin T)) (hs : s.Nonempty),
      ContinuousOn (fun v : E ↦ s.sup' hs (fun t ↦ α t * (-f t x (e v)))) (e.symm '' Ξ) by
    simpa only [scaledLoss_def] using h Finset.univ Finset.univ_nonempty
  intro s hs
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun v : E ↦ (Finset.cons a s ha).sup' hs (fun t ↦ α t * (-f t x (e v)))) =
          fun v ↦ max (α a * (-f a x (e v))) (s.sup' hs' (fun t ↦ α t * (-f t x (e v)))) := by
        ext v
        rw [Finset.sup'_cons hs']
      rw [heq]
      exact continuousOn_max (hcomp a) (ih hs')
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simpa using hcomp a

/-- Continuity of `ξ ↦ scaledLoss f α x ξ` on `Ξ`. -/
private lemma continuousOn_scaledLoss [NeZero T] {Ξ : Set (Fin m → ℝ)}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf_cont : ∀ t, ContinuousOn (f t x) Ξ) (α : Fin T → ℝ) :
    ContinuousOn (fun ξ ↦ scaledLoss f α x ξ) Ξ := by
  have hcomp : ∀ t : Fin T, ContinuousOn (fun ξ ↦ α t * (-f t x ξ)) Ξ := fun t ξ hξ ↦
    continuousWithinAt_const.mul (hf_cont t ξ hξ).neg
  suffices h : ∀ (s : Finset (Fin T)) (hs : s.Nonempty),
      ContinuousOn (fun ξ ↦ s.sup' hs (fun t ↦ α t * (-f t x ξ))) Ξ by
    simpa only [scaledLoss_def] using h Finset.univ Finset.univ_nonempty
  intro s hs
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun ξ ↦ (Finset.cons a s ha).sup' hs (fun t ↦ α t * (-f t x ξ))) =
          fun ξ ↦ max (α a * (-f a x ξ)) (s.sup' hs' (fun t ↦ α t * (-f t x ξ))) := by
        ext ξ
        rw [Finset.sup'_cons hs']
      rw [heq]
      exact continuousOn_max (hcomp a) (ih hs')
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simpa using hcomp a

/-- Linear upper growth bound on `scaledLoss f α x (e v)` over `e.symm '' Ξ` under `(A1)`–`(A2)`. -/
private lemma linearGrowth_scaledLoss [NeZero T] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {Ξ : Set (Fin m → ℝ)} (hΞ_ne : Ξ.Nonempty) (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Ξ (f t x)) (hf_cont : ∀ t, ContinuousOn (f t x) Ξ)
    {α : Fin T → ℝ} (hα : ∀ t, 0 ≤ α t) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ ξ ∈ Ξ, scaledLoss f α x ξ ≤ C₁ + C₂ * ‖e.symm ξ‖ := by
  have hS_ne : (e.symm '' Ξ).Nonempty := hΞ_ne.image _
  have hS_closed : IsClosed (e.symm '' Ξ) := isClosed_preimage_equiv e hΞ_closed
  have hS_conv : Convex ℝ (e.symm '' Ξ) := convex_preimage_equiv e hΞ_conv
  have hbound_t : ∀ t : Fin T, ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ v ∈ e.symm '' Ξ, -f t x (e v) ≤ C₁ + C₂ * ‖v‖ := by
    intro t
    have hconc : ConcaveOn ℝ (e.symm '' Ξ) (fun v : E ↦ -f t x (e v)) := by
      refine ⟨hS_conv, ?_⟩
      rintro v₁ ⟨ξ₁, hξ₁, rfl⟩ v₂ ⟨ξ₂, hξ₂, rfl⟩ a b ha hb hab
      have hconv := (hf_conv t).2 hξ₁ hξ₂ ha hb hab
      simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul] at hconv ⊢
      linarith
    have hmap : MapsTo (equivCLE e) (e.symm '' Ξ) Ξ := by
      rintro v ⟨ξ, hξ, rfl⟩; simpa [equivCLE_apply] using hξ
    have hcont : ContinuousOn (fun v : E ↦ -f t x (e v)) (e.symm '' Ξ) :=
      ((hf_cont t).comp (equivCLE e).continuous.continuousOn hmap).neg
    exact Optimization.exists_linearGrowth_of_concaveOn_continuousOn
      hS_ne hS_closed hS_conv hconc hcont
  choose C₁ C₂ hC₁ hC₂ hle using hbound_t
  refine ⟨∑ t : Fin T, α t * C₁ t, ∑ t : Fin T, α t * C₂ t,
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hα t) (hC₁ t),
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hα t) (hC₂ t), ?_⟩
  intro ξ hξ
  rw [scaledLoss_le_iff]
  intro t
  have ht := hle t (e.symm ξ) ⟨ξ, hξ, rfl⟩
  rw [e.apply_symm_apply] at ht
  have hmul : α t * (-f t x ξ) ≤ α t * C₁ t + α t * C₂ t * ‖e.symm ξ‖ := by
    have := mul_le_mul_of_nonneg_left ht (hα t)
    linarith
  have hsum1 : α t * C₁ t ≤ ∑ s : Fin T, α s * C₁ s :=
    Finset.single_le_sum (fun s _ ↦ mul_nonneg (hα s) (hC₁ s)) (Finset.mem_univ t)
  have hsum2 : α t * C₂ t ≤ ∑ s : Fin T, α s * C₂ s :=
    Finset.single_le_sum (fun s _ ↦ mul_nonneg (hα s) (hC₂ s)) (Finset.mem_univ t)
  nlinarith [norm_nonneg (e.symm ξ)]

/-- An indicator of a function that is continuous on a closed set is Borel measurable. -/
private lemma measurable_indicator_of_continuousOn_isClosed {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : IsClosed S) {g : X → ℝ}
    (hg : ContinuousOn g S) : Measurable (S.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : (S.indicator g) ⁻¹' U =
      (if (0 : ℝ) ∈ U then Sᶜ else ∅) ∪ (S ∩ g ⁻¹' U) := by
    ext x
    by_cases hx : x ∈ S
    · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_union, Set.mem_inter_iff,
        hx, true_and]
      split_ifs <;> simp [hx]
    · simp only [Set.mem_preimage, Set.indicator_of_notMem hx, Set.mem_union, Set.mem_inter_iff,
        hx, false_and, or_false]
      split_ifs with h0
      · simp [hx, h0]
      · simp [h0]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact hS.measurableSet.compl
    · exact MeasurableSet.empty
  · have hcont_sub : Continuous (S.domRestrict g) := continuousOn_iff_continuous_domRestrict.mp hg
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hcont_sub.isOpen_preimage U hU)
    have hV : S ∩ g ⁻¹' U = S ∩ V := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hxS, hxU⟩
        have hmem : (⟨x, hxS⟩ : S) ∈ S.domRestrict g ⁻¹' U := hxU
        rw [← hV_eq] at hmem
        exact ⟨hxS, hmem⟩
      · rintro ⟨hxS, hxV⟩
        have hmem : (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' V := hxV
        rw [hV_eq] at hmem
        exact ⟨hxS, hmem⟩
    rw [hV]
    exact hS.measurableSet.inter hV_open.measurableSet

/-- Every measure in the empirical 1-Wasserstein ambiguity ball has integrable norm `‖v‖`. -/
private lemma integrable_norm_of_mem_wassersteinBall [NeZero N] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ}
    {P : Measure E} (hP : P ∈ wassersteinBall e Ξ ζ δ) :
    Integrable (fun v : E ↦ ‖v‖) P := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : SecondCountableTopology E := inferInstance
  have : IsProbabilityMeasure P := (mem_wassersteinBall_iff.mp hP).1
  have hw_le := (mem_wassersteinBall_iff.mp hP).2.2
  have hw_lt : TauCeti.wassersteinEDist 1 P
      (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) < ⊤ :=
    lt_of_le_of_lt hw_le ENNReal.ofReal_lt_top
  have hcost_lt : TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (1 : ℝ≥0∞).toReal) P
      (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) < ⊤ := by
    rw [← TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist one_ne_zero
      ENNReal.one_ne_top]
    simpa using hw_lt
  rw [TauCeti.transportCost_def] at hcost_lt
  obtain ⟨γ, hγ, hγ_lt⟩ : ∃ γ, TauCeti.IsCoupling γ P
      (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) ∧
      ∫⁻ z, edist z.1 z.2 ∂γ < ⊤ := by
    by_contra hnone
    push Not at hnone
    have htop : (⊤ : ℝ≥0∞) ≤ ⨅ (γ : Measure (E × E))
        (_ : TauCeti.IsCoupling γ P
          (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E)),
        ∫⁻ z, edist z.1 z.2 ^ (1 : ℝ≥0∞).toReal ∂γ := by
      refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
      have hge := hnone γ hγ
      simpa using hge
    exact (not_lt_of_ge htop) hcost_lt
  have hnorm_le : ∫⁻ v, ENNReal.ofReal ‖v‖ ∂P < ⊤ := by
    have hfst : ∫⁻ v, ENNReal.ofReal ‖v‖ ∂P = ∫⁻ z, ENNReal.ofReal ‖z.1‖ ∂γ := by
      rw [← hγ.fst_eq, Measure.fst, lintegral_map measurable_norm.ennreal_ofReal measurable_fst]
    have hsnd : ∫⁻ z, ENNReal.ofReal ‖z.2‖ ∂γ =
        ∫⁻ v, ENNReal.ofReal ‖v‖ ∂
          (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) := by
      rw [← hγ.snd_eq, Measure.snd, lintegral_map measurable_norm.ennreal_ofReal measurable_snd]
    have htri : ∀ z : E × E, ENNReal.ofReal ‖z.1‖ ≤ edist z.1 z.2 + ENNReal.ofReal ‖z.2‖ := by
      intro z
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [norm_sub_norm_le z.1 z.2, norm_sub_rev z.1 z.2])
    have hle : ∫⁻ z, ENNReal.ofReal ‖z.1‖ ∂γ ≤
        (∫⁻ z, edist z.1 z.2 ∂γ) + ∫⁻ z, ENNReal.ofReal ‖z.2‖ ∂γ := by
      calc ∫⁻ z, ENNReal.ofReal ‖z.1‖ ∂γ
          ≤ ∫⁻ z, (edist z.1 z.2 + ENNReal.ofReal ‖z.2‖) ∂γ := lintegral_mono htri
        _ = (∫⁻ z, edist z.1 z.2 ∂γ) + ∫⁻ z, ENNReal.ofReal ‖z.2‖ ∂γ :=
          lintegral_add_left measurable_edist _
    have hemp_lt : ∫⁻ v, ENNReal.ofReal ‖v‖ ∂
        (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) < ⊤ := by
      rw [TauCeti.Probability.lintegral_empiricalFiniteMeasure measurable_norm.ennreal_ofReal]
      refine ENNReal.mul_lt_top ?_ ?_
      · exact ENNReal.inv_lt_top.mpr (by
          rw [Fintype.card_fin]
          exact Nat.cast_pos.mpr (NeZero.pos N))
      · exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.ofReal_lt_top
    rw [hfst]
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hγ_lt, hsnd ▸ hemp_lt⟩)
  refine ⟨continuous_norm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  convert hnorm_le using 1
  refine lintegral_congr fun v ↦ ?_
  rw [Real.eNorm_eq_ofReal (norm_nonneg v)]

/-- Integrability of `(scaledLoss f α x (e v) - β)_+` under every `P ∈ wassersteinBall`. -/
private lemma integrable_posPart_scaledLoss [NeZero T] [NeZero N]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {Ξ : Set (Fin m → ℝ)} (hΞ_ne : Ξ.Nonempty) (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    {ζ : Fin N → (Fin m → ℝ)} {δ : ℝ}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Ξ (f t x)) (hf_cont : ∀ t, ContinuousOn (f t x) Ξ)
    {α : Fin T → ℝ} (hα : ∀ t, 0 ≤ α t)
    {P : Measure E} (hP : P ∈ wassersteinBall e Ξ ζ δ) (β : ℝ) :
    Integrable (fun v : E ↦ max (scaledLoss f α x (e v) - β) 0) P := by
  have : IsProbabilityMeasure P := (mem_wassersteinBall_iff.mp hP).1
  have hP_supp : ∀ᵐ v ∂P, v ∈ e.symm '' Ξ :=
    ae_iff.mpr (mem_wassersteinBall_iff.mp hP).2.1
  have hS_closed : IsClosed (e.symm '' Ξ) := isClosed_preimage_equiv e hΞ_closed
  have hcont : ContinuousOn (fun v : E ↦ max (scaledLoss f α x (e v) - β) 0) (e.symm '' Ξ) :=
    continuousOn_max ((continuousOn_scaledLoss_comp e hf_cont α).sub continuousOn_const)
      continuousOn_const
  have hind_meas : Measurable ((e.symm '' Ξ).indicator
      (fun v : E ↦ max (scaledLoss f α x (e v) - β) 0)) :=
    measurable_indicator_of_continuousOn_isClosed hS_closed hcont
  have hae_eq : (fun v : E ↦ max (scaledLoss f α x (e v) - β) 0) =ᵐ[P]
      (e.symm '' Ξ).indicator (fun v : E ↦ max (scaledLoss f α x (e v) - β) 0) := by
    filter_upwards [hP_supp] with v hv
    rw [Set.indicator_of_mem hv]
  obtain ⟨C₁, C₂, hC₁, hC₂, hlin⟩ :=
    linearGrowth_scaledLoss e hΞ_ne hΞ_closed hΞ_conv hf_conv hf_cont hα
  have hdom : Integrable (fun v : E ↦ (C₁ + |β|) + C₂ * ‖v‖) P :=
    (integrable_const _).add ((integrable_norm_of_mem_wassersteinBall e hP).const_mul C₂)
  refine hdom.mono' (hind_meas.aestronglyMeasurable.congr hae_eq.symm) ?_
  filter_upwards [hP_supp] with v hv
  obtain ⟨ξ, hξ, rfl⟩ := hv
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have hle := hlin ξ hξ
  rw [e.apply_symm_apply]
  refine max_le ?_ (by positivity)
  have hneg : -β ≤ |β| := neg_le_abs β
  linarith

/-- For any probability measure `P` and `ε ∈ (0, 1)`, if `(L - β)_+` is integrable for every `β`
and `L` is `P`-a.e. measurable, then `Set.range (cvarObj P ε L)` is bounded below. -/
private lemma bddBelow_range_cvarObj {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {L : Ω → ℝ} (hL_meas : AEMeasurable L P)
    (hL_int : ∀ β : ℝ, Integrable (fun ω ↦ max (L ω - β) 0) P) :
    BddBelow (Set.range (cvarObj P ε L)) := by
  let L' : Ω → ℝ := hL_meas.mk L
  have hL'_meas : Measurable L' := hL_meas.measurable_mk
  have hL_ae : L =ᵐ[P] L' := hL_meas.ae_eq_mk
  have hL'_int : ∀ β : ℝ, Integrable (fun ω ↦ max (L' ω - β) 0) P := fun β ↦
    (hL_int β).congr (by filter_upwards [hL_ae] with ω hω; rw [hω])
  have hcvar_eq : ∀ β : ℝ, cvarObj P ε L β = cvarObj P ε L' β := fun β ↦ by
    simp only [cvarObj_apply]
    congr 2
    exact integral_congr_ae (by filter_upwards [hL_ae] with ω hω; rw [hω])
  have hunion : (⋃ k : ℕ, {ω : Ω | -(k : ℝ) ≤ L' ω}) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt (-L' ω)
    exact ⟨k, by linarith⟩
  have hmono : Monotone (fun k : ℕ ↦ {ω : Ω | -(k : ℝ) ≤ L' ω}) := fun i j hij ω hω ↦ by
    have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  have htend : Tendsto (fun k : ℕ ↦ P {ω : Ω | -(k : ℝ) ≤ L' ω}) atTop (nhds 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := P) hmono
    rwa [hunion, measure_univ] at h
  have hlt : ENNReal.ofReal ((1 + ε) / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨k, hk⟩ := (htend.eventually (eventually_gt_nhds hlt)).exists
  have hPreal : (1 + ε) / 2 ≤ P.real {ω : Ω | -(k : ℝ) ≤ L' ω} := by
    rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)]
    exact hk.le
  refine ⟨min (-(k : ℝ)) (-(k : ℝ) * ((1 + ε) / (2 * ε))), ?_⟩
  rintro _ ⟨β, rfl⟩
  rw [hcvar_eq β, cvarObj_apply]
  by_cases hβ : -(k : ℝ) ≤ β
  · have hint_nn : 0 ≤ ∫ ω, max (L' ω - β) 0 ∂P :=
      integral_nonneg fun ω ↦ le_max_right _ _
    have hpos : 0 ≤ ε⁻¹ * ∫ ω, max (L' ω - β) 0 ∂P := mul_nonneg (inv_nonneg.mpr hε0.le) hint_nn
    exact (min_le_left _ _).trans (by linarith)
  · push Not at hβ
    let A : Set Ω := {ω : Ω | -(k : ℝ) ≤ L' ω}
    have hA_meas : MeasurableSet A := measurableSet_Ici.preimage hL'_meas
    have hpw : ∀ ω : Ω, (-(k : ℝ) - β) * A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ max (L' ω - β) 0 := by
      intro ω
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, mul_one]
        exact (by linarith [Set.mem_ofPred_eq.mp hω] : -(k : ℝ) - β ≤ L' ω - β).trans
          (le_max_left _ _)
      · rw [Set.indicator_of_notMem hω, mul_zero]
        exact le_max_right _ _
    have hind_int : Integrable (fun ω ↦ (-(k : ℝ) - β) * A.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hA_meas).const_mul (-(k : ℝ) - β)
    have hint_ge : (-(k : ℝ) - β) * P.real A ≤ ∫ ω, max (L' ω - β) 0 ∂P := by
      have h1 := integral_mono hind_int (hL'_int β) hpw
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) hA_meas, smul_eq_mul, mul_one] at h1
      exact h1
    have hstep : (-(k : ℝ) - β) * ((1 + ε) / 2) ≤ ∫ ω, max (L' ω - β) 0 ∂P :=
      (mul_le_mul_of_nonneg_left hPreal (by linarith)).trans hint_ge
    have hmul : ε⁻¹ * ((-(k : ℝ) - β) * ((1 + ε) / 2)) ≤ ε⁻¹ * ∫ ω, max (L' ω - β) 0 ∂P :=
      mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hε0.le)
    have hge_low : -(k : ℝ) * ((1 + ε) / (2 * ε)) ≤
        β + ε⁻¹ * ((-(k : ℝ) - β) * ((1 + ε) / 2)) := by
      have h1 : β + ε⁻¹ * ((-(k : ℝ) - β) * ((1 + ε) / 2)) -
          -(k : ℝ) * ((1 + ε) / (2 * ε)) = (-β) * ((1 - ε) / (2 * ε)) := by
        field_simp [hε0.ne']; ring
      have hβ_neg : 0 ≤ -β := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hfac : 0 ≤ (1 - ε) / (2 * ε) := div_nonneg (by linarith) (by linarith)
      nlinarith
    exact (min_le_right _ _).trans (hge_low.trans (by linarith))

/-- Core CVaR-to-chance-constraint implication: for any probability measure `P`, `0 < ε`,
and `P`-a.e. measurable `L` with integrable `(L - β)_+`, `cvarValue P ε L ≤ 0` implies
`1 - ε ≤ P.real {ω | L ω ≤ 0}`. -/
private lemma chance_le_of_cvarValue_nonpos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ε : ℝ} (hε0 : 0 < ε)
    {L : Ω → ℝ} (hL_meas : AEMeasurable L P)
    (hL_int : ∀ β : ℝ, Integrable (fun ω ↦ max (L ω - β) 0) P)
    (hcvar : cvarValue P ε L ≤ 0) :
    1 - ε ≤ P.real {ω : Ω | L ω ≤ 0} := by
  let L' : Ω → ℝ := hL_meas.mk L
  have hL'_meas : Measurable L' := hL_meas.measurable_mk
  have hL_ae : L =ᵐ[P] L' := hL_meas.ae_eq_mk
  have hL'_int : ∀ β : ℝ, Integrable (fun ω ↦ max (L' ω - β) 0) P := fun β ↦
    (hL_int β).congr (by filter_upwards [hL_ae] with ω hω; rw [hω])
  have hcvar_eq : cvarValue P ε L = cvarValue P ε L' := by
    simp only [cvarValue_def]
    congr 1
    ext y
    simp only [Set.mem_range, cvarObj_apply]
    refine exists_congr fun β ↦ ?_
    have hi : ∫ ω, max (L ω - β) 0 ∂P = ∫ ω, max (L' ω - β) 0 ∂P :=
      integral_congr_ae (by filter_upwards [hL_ae] with ω hω; rw [hω])
    rw [hi]
  have hreal_eq : P.real {ω : Ω | L ω ≤ 0} = P.real {ω : Ω | L' ω ≤ 0} := by
    rw [Measure.real, Measure.real]
    congr 1
    refine measure_congr ?_
    filter_upwards [hL_ae] with ω hω
    rw [hω]
  rw [hreal_eq]
  rw [hcvar_eq] at hcvar
  have hstep : ∀ c : ℝ, 0 < c → P.real {ω : Ω | c ≤ L' ω} ≤ ε := by
    intro c hc
    have hex : ∃ β : ℝ, cvarObj P ε L' β < c / 2 := by
      by_contra hnone
      push Not at hnone
      have hle : c / 2 ≤ cvarValue P ε L' := by
        rw [cvarValue_def]
        exact le_csInf (Set.range_nonempty _) fun y ⟨β, hβ⟩ ↦ hβ ▸ hnone β
      linarith
    obtain ⟨β, hβ_lt⟩ := hex
    rw [cvarObj_apply] at hβ_lt
    have hint_nn : 0 ≤ ∫ ω, max (L' ω - β) 0 ∂P := integral_nonneg fun ω ↦ le_max_right _ _
    have hβ_lt_η : β < c / 2 := by
      have : 0 ≤ ε⁻¹ * ∫ ω, max (L' ω - β) 0 ∂P := mul_nonneg (inv_nonneg.mpr hε0.le) hint_nn
      linarith
    have hcβ_pos : 0 < c - β := by linarith
    let A : Set Ω := {ω : Ω | c ≤ L' ω}
    have hA_meas : MeasurableSet A := measurableSet_Ici.preimage hL'_meas
    have hpw : ∀ ω : Ω, (c - β) * A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ max (L' ω - β) 0 := by
      intro ω
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, mul_one]
        exact (by linarith [Set.mem_ofPred_eq.mp hω] : c - β ≤ L' ω - β).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hω, mul_zero]
        exact le_max_right _ _
    have hind_int : Integrable (fun ω ↦ (c - β) * A.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hA_meas).const_mul (c - β)
    have hmarkov : (c - β) * P.real A ≤ ∫ ω, max (L' ω - β) 0 ∂P := by
      have h1 := integral_mono hind_int (hL'_int β) hpw
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) hA_meas, smul_eq_mul, mul_one] at h1
      exact h1
    have hint_lt : ∫ ω, max (L' ω - β) 0 ∂P < ε * (c / 2 - β) := by
      have h1 : ε⁻¹ * ∫ ω, max (L' ω - β) 0 ∂P < c / 2 - β := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hε0
      rwa [← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul] at h2
    have hmul_lt : (c - β) * P.real A < ε * (c - β) := by
      have hlt2 : ε * (c / 2 - β) < ε * (c - β) :=
        mul_lt_mul_of_pos_left (by linarith) hε0
      linarith
    exact le_of_lt ((mul_lt_mul_iff_right₀ hcβ_pos).mp (by linarith))
  have hunion : {ω : Ω | 0 < L' ω} = ⋃ k : ℕ, {ω : Ω | 1 / ((k : ℝ) + 1) ≤ L' ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hpos
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact ⟨k, hk.le⟩
    · rintro ⟨k, hk⟩
      exact lt_of_lt_of_le (by positivity) hk
  have hmono : Monotone (fun k : ℕ ↦ {ω : Ω | 1 / ((k : ℝ) + 1) ≤ L' ω}) := fun i j hij ω hω ↦ by
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hij'
    exact hdiv.trans (Set.mem_ofPred_eq.mp hω)
  have htend : Tendsto (fun k : ℕ ↦ P {ω : Ω | 1 / ((k : ℝ) + 1) ≤ L' ω}) atTop
      (nhds (P {ω : Ω | 0 < L' ω})) := by
    rw [hunion]
    exact tendsto_measure_iUnion_atTop hmono
  have hle_enn : P {ω : Ω | 0 < L' ω} ≤ ENNReal.ofReal ε := by
    refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    have hk := hstep (1 / ((k : ℝ) + 1)) (by positivity)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hk
  have hpos_le : P.real {ω : Ω | 0 < L' ω} ≤ ε :=
    ENNReal.toReal_le_of_le_ofReal hε0.le hle_enn
  have hle_meas : MeasurableSet {ω : Ω | L' ω ≤ 0} := measurableSet_Iic.preimage hL'_meas
  have hcompl : ({ω : Ω | L' ω ≤ 0} : Set Ω)ᶜ = {ω : Ω | 0 < L' ω} := by
    ext ω; simp [Set.mem_compl_iff, not_le]
  have hprob_compl : P.real {ω : Ω | 0 < L' ω} = 1 - P.real {ω : Ω | L' ω ≤ 0} := by
    rw [← hcompl, probReal_compl_eq_one_sub hle_meas]
  linarith

/-- Uniform lower threshold `β_min ≤ 0` such that `1 ≤ cvarObj P ε (L ∘ e) β` for every
`P ∈ wassersteinBall e Ξ ζ δ` and every `β < β_min`. -/
private lemma exists_uniform_beta_min [NeZero T] [NeZero N] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    (hΞ_ne : Ξ.Nonempty) (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i, ζ i ∈ Ξ)
    {δ : ℝ}
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Ξ (f t x)) (hf_cont : ∀ t, ContinuousOn (f t x) Ξ)
    {α : Fin T → ℝ} (hα : ∀ t, 0 ≤ α t)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ β_min : ℝ, β_min ≤ 0 ∧
      ∀ P ∈ wassersteinBall e Ξ ζ δ, ∀ β < β_min,
        1 ≤ cvarObj P ε (fun v ↦ scaledLoss f α x (e v)) β := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : SecondCountableTopology E := inferInstance
  have : ProperSpace E := inferInstance
  let R₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ ‖e.symm (ζ i)‖)
  let R : ℝ := max 1 (max (2 * δ / (1 - ε)) R₀)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_ge_R₀ : R₀ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR_ge_ratio : 2 * δ / (1 - ε) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hζ_ball : ∀ i : Fin N, e.symm (ζ i) ∈ Metric.closedBall (0 : E) R := fun i ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Finset.le_sup' (fun j : Fin N ↦ ‖e.symm (ζ j)‖) (Finset.mem_univ i)).trans hR_ge_R₀
  have hemp_compl : (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E)
      (Metric.closedBall (0 : E) R)ᶜ = 0 := by
    have hsub : (Metric.closedBall (0 : E) R)ᶜ ⊆
        (⋃ i : Fin N, {e.symm (ζ i)})ᶜ := by
      intro v hv
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_singleton_iff] at hv ⊢
      rintro ⟨i, rfl⟩
      exact hv (hζ_ball i)
    refine measure_mono_null hsub ?_
    have hN_pos : 0 < N := NeZero.pos N
    exact (ChanceConstrained.empiricalMeasure_mem_empiricalWassersteinBall 1
      (⋃ i : Fin N, {e.symm (ζ i)}) (e.symm ∘ ζ) δ hN_pos
      (fun i ↦ Set.mem_iUnion.mpr ⟨i, Set.mem_singleton _⟩)).2.1
  let K : Set E := Metric.closedBall (0 : E) (2 * R) ∩ (e.symm '' Ξ)
  have hK_closed : IsClosed K :=
    Metric.isClosed_closedBall.inter (isClosed_preimage_equiv e hΞ_closed)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) (2 * R)).inter_right (isClosed_preimage_equiv e hΞ_closed)
  have hK_ne : K.Nonempty := by
    let i0 : Fin N := ⟨0, NeZero.pos N⟩
    refine ⟨e.symm (ζ i0), ?_, ⟨ζ i0, hζ i0, rfl⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hζ_ball i0
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    linarith
  have hcont_K : ContinuousOn (fun v : E ↦ scaledLoss f α x (e v)) K :=
    (continuousOn_scaledLoss_comp e hf_cont α).mono Set.inter_subset_right
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hK_comp.exists_isMinOn hK_ne hcont_K
  let m₀ : ℝ := scaledLoss f α x (e v₀)
  have hm₀_le : ∀ v ∈ K, m₀ ≤ scaledLoss f α x (e v) := fun v hv ↦ hv₀_min hv
  let β_min : ℝ := min (min 0 m₀)
    (-(((1 + ε) * |m₀| + 2 * ε) / (1 - ε)))
  refine ⟨β_min, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  intro P hP β hβ
  have : IsProbabilityMeasure P := (mem_wassersteinBall_iff.mp hP).1
  have hP_amb : P ∈ ChanceConstrained.wassersteinAmbiguityBall 1 (e.symm '' Ξ)
      (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) δ := by
    rwa [wassersteinBall_def, ChanceConstrained.empiricalWassersteinBall_def] at hP
  have htail := Optimization.wassersteinAmbiguityBall_compl_closedBall_le
    one_ne_zero ENNReal.one_ne_top hP_amb (0 : E) hR_pos
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, hemp_compl, add_zero] at htail
  have hratio_le : ENNReal.ofReal δ / ENNReal.ofReal R ≤ ENNReal.ofReal ((1 - ε) / 2) := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hR_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by
      have h1 := mul_le_mul_of_nonneg_left hR_ge_ratio (by linarith : 0 ≤ 1 - ε)
      have h2 : (1 - ε) * (2 * δ / (1 - ε)) = 2 * δ := by field_simp [show 1 - ε ≠ 0 by linarith]
      linarith)
  have hKc_le : P Kᶜ ≤ ENNReal.ofReal ((1 - ε) / 2) := by
    have hcompl_eq : Kᶜ = (Metric.closedBall (0 : E) (2 * R))ᶜ ∪ (e.symm '' Ξ)ᶜ :=
      Set.compl_inter _ _
    rw [hcompl_eq]
    calc P ((Metric.closedBall (0 : E) (2 * R))ᶜ ∪ (e.symm '' Ξ)ᶜ)
        ≤ P (Metric.closedBall (0 : E) (2 * R))ᶜ + P (e.symm '' Ξ)ᶜ := measure_union_le _ _
      _ = P (Metric.closedBall (0 : E) (2 * R))ᶜ := by
          rw [(mem_wassersteinBall_iff.mp hP).2.1, add_zero]
      _ ≤ ENNReal.ofReal ((1 - ε) / 2) := htail.trans hratio_le
  have hK_real : (1 + ε) / 2 ≤ P.real K := by
    have h1 : P.real Kᶜ ≤ (1 - ε) / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by linarith) hKc_le
    rw [probReal_compl_eq_one_sub hK_closed.measurableSet] at h1
    linarith
  have hβ_le_m₀ : β ≤ m₀ :=
    le_of_lt (lt_of_lt_of_le hβ ((min_le_left _ _).trans (min_le_right _ _)))
  have hpw : ∀ v : E, (m₀ - β) * K.indicator (fun _ ↦ (1 : ℝ)) v ≤
      max (scaledLoss f α x (e v) - β) 0 := by
    intro v
    by_cases hv : v ∈ K
    · rw [Set.indicator_of_mem hv, mul_one]
      exact (by linarith [hm₀_le v hv] : m₀ - β ≤ scaledLoss f α x (e v) - β).trans
        (le_max_left _ _)
    · rw [Set.indicator_of_notMem hv, mul_zero]
      exact le_max_right _ _
  have hind_int : Integrable (fun v : E ↦ (m₀ - β) * K.indicator (fun _ ↦ (1 : ℝ)) v) P :=
    ((integrable_const (1 : ℝ)).indicator hK_closed.measurableSet).const_mul (m₀ - β)
  have hint_ge : (m₀ - β) * P.real K ≤ ∫ v, max (scaledLoss f α x (e v) - β) 0 ∂P := by
    have h1 := integral_mono hind_int
      (integrable_posPart_scaledLoss e hΞ_ne hΞ_closed hΞ_conv hf_conv hf_cont hα hP β) hpw
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) hK_closed.measurableSet,
      smul_eq_mul, mul_one] at h1
    exact h1
  have hstep : (m₀ - β) * ((1 + ε) / 2) ≤ ∫ v, max (scaledLoss f α x (e v) - β) 0 ∂P :=
    (mul_le_mul_of_nonneg_left hK_real (by linarith)).trans hint_ge
  rw [cvarObj_apply]
  have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hε0.le)
  have hβ_bound : β ≤ -(((1 + ε) * |m₀| + 2 * ε) / (1 - ε)) :=
    le_of_lt (lt_of_lt_of_le hβ (min_le_right _ _))
  have h1 : (1 - ε) * (-β) ≥ (1 + ε) * |m₀| + 2 * ε := by
    have hpos : 0 < 1 - ε := by linarith
    have := mul_le_mul_of_nonneg_left (neg_le_neg hβ_bound) hpos.le
    rw [neg_neg, mul_div_cancel₀ _ hpos.ne'] at this
    exact this
  have hm₀_abs : -(1 + ε) * |m₀| ≤ (1 + ε) * m₀ := by
    have := neg_abs_le m₀
    nlinarith
  have hfinal : 1 ≤ β + ε⁻¹ * ((m₀ - β) * ((1 + ε) / 2)) := by
    have hdiff : β + ε⁻¹ * ((m₀ - β) * ((1 + ε) / 2)) - 1 =
        ((1 + ε) * m₀ + (1 - ε) * (-β) - 2 * ε) / (2 * ε) := by
      field_simp [hε0.ne']; ring
    have hnum : 0 ≤ (1 + ε) * m₀ + (1 - ε) * (-β) - 2 * ε := by linarith
    have hdiv : 0 ≤ ((1 + ε) * m₀ + (1 - ε) * (-β) - 2 * ε) / (2 * ε) :=
      div_nonneg hnum (by linarith)
    linarith
  linarith

/-- Convexity of `β ↦ cvarObj P ε L β`. -/
private lemma cvarObj_convexOn {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {ε : ℝ} (hε0 : 0 < ε)
    {L : Ω → ℝ} (hL_int : ∀ β : ℝ, Integrable (fun ω ↦ max (L ω - β) 0) P) :
    ConvexOn ℝ Set.univ (cvarObj P ε L) := by
  refine ⟨convex_univ, ?_⟩
  intro β₁ _ β₂ _ a b ha hb hab
  simp only [cvarObj_apply, smul_eq_mul]
  have hpw : ∀ ω : Ω, max (L ω - (a * β₁ + b * β₂)) 0 ≤
      a * max (L ω - β₁) 0 + b * max (L ω - β₂) 0 := by
    intro ω
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    have h1 : L ω - (a * β₁ + b * β₂) = a * (L ω - β₁) + b * (L ω - β₂) := by
      calc L ω - (a * β₁ + b * β₂)
          = (a + b) * L ω - (a * β₁ + b * β₂) := by rw [hab, one_mul]
        _ = a * (L ω - β₁) + b * (L ω - β₂) := by ring
    rw [h1]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hint_le : ∫ ω, max (L ω - (a * β₁ + b * β₂)) 0 ∂P ≤
      a * ∫ ω, max (L ω - β₁) 0 ∂P + b * ∫ ω, max (L ω - β₂) 0 ∂P := by
    have h1 := integral_mono (hL_int (a * β₁ + b * β₂))
      (((hL_int β₁).const_mul a).add ((hL_int β₂).const_mul b)) hpw
    simp only [Pi.add_apply] at h1
    rw [integral_add ((hL_int β₁).const_mul a) ((hL_int β₂).const_mul b),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hε0.le)
  linarith

/-- Lipschitz bound `|cvarObj P ε L β₁ - cvarObj P ε L β₂| ≤ (1 + ε⁻¹) * |β₁ - β₂|`. -/
private lemma abs_cvarObj_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ε : ℝ} (hε0 : 0 < ε)
    {L : Ω → ℝ} (hL_int : ∀ β : ℝ, Integrable (fun ω ↦ max (L ω - β) 0) P)
    (β₁ β₂ : ℝ) :
    |cvarObj P ε L β₁ - cvarObj P ε L β₂| ≤ (1 + ε⁻¹) * |β₁ - β₂| := by
  have hpw : ∀ ω : Ω, |max (L ω - β₁) 0 - max (L ω - β₂) 0| ≤ |β₁ - β₂| := by
    intro ω
    rw [abs_le]
    constructor
    · have : max (L ω - β₂) 0 ≤ max (L ω - β₁) 0 + |β₁ - β₂| := by
        refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
        linarith [le_abs_self (β₁ - β₂), le_max_left (L ω - β₁) 0]
      linarith
    · have : max (L ω - β₁) 0 ≤ max (L ω - β₂) 0 + |β₁ - β₂| := by
        refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
        linarith [neg_le_abs (β₁ - β₂), le_max_left (L ω - β₂) 0]
      linarith
  have hint : |∫ ω, max (L ω - β₁) 0 ∂P - ∫ ω, max (L ω - β₂) 0 ∂P| ≤ |β₁ - β₂| := by
    rw [← integral_sub (hL_int β₁) (hL_int β₂)]
    calc |∫ ω, (max (L ω - β₁) 0 - max (L ω - β₂) 0) ∂P|
        ≤ ∫ ω, |max (L ω - β₁) 0 - max (L ω - β₂) 0| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, |β₁ - β₂| ∂P :=
          integral_mono ((hL_int β₁).sub (hL_int β₂)).abs (integrable_const _) hpw
      _ = |β₁ - β₂| := by simp
  rw [cvarObj_apply, cvarObj_apply]
  have heq : (β₁ + ε⁻¹ * ∫ ω, max (L ω - β₁) 0 ∂P) - (β₂ + ε⁻¹ * ∫ ω, max (L ω - β₂) 0 ∂P) =
      (β₁ - β₂) + ε⁻¹ * (∫ ω, max (L ω - β₁) 0 ∂P - ∫ ω, max (L ω - β₂) 0 ∂P) := by ring
  rw [heq]
  have hmul : ε⁻¹ * |∫ ω, max (L ω - β₁) 0 ∂P - ∫ ω, max (L ω - β₂) 0 ∂P| ≤ ε⁻¹ * |β₁ - β₂| :=
    mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hε0.le)
  calc |(β₁ - β₂) + ε⁻¹ * (∫ ω, max (L ω - β₁) 0 ∂P - ∫ ω, max (L ω - β₂) 0 ∂P)|
      ≤ |β₁ - β₂| + |ε⁻¹ * (∫ ω, max (L ω - β₁) 0 ∂P - ∫ ω, max (L ω - β₂) 0 ∂P)| :=
        abs_add_le _ _
    _ = |β₁ - β₂| + ε⁻¹ * |∫ ω, max (L ω - β₁) 0 ∂P - ∫ ω, max (L ω - β₂) 0 ∂P| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hε0)]
    _ ≤ |β₁ - β₂| + ε⁻¹ * |β₁ - β₂| := by linarith
    _ = (1 + ε⁻¹) * |β₁ - β₂| := by ring

private lemma cvarObj_continuous {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ε : ℝ} (hε0 : 0 < ε)
    {L : Ω → ℝ} (hL_int : ∀ β : ℝ, Integrable (fun ω ↦ max (L ω - β) 0) P) :
    Continuous (cvarObj P ε L) := by
  refine continuous_iff_continuousAt.mpr fun β₀ ↦ Metric.continuousAt_iff.mpr fun η hη ↦ ?_
  refine ⟨η / (1 + ε⁻¹), div_pos hη (by positivity), fun β hβ ↦ ?_⟩
  rw [Real.dist_eq] at hβ ⊢
  calc |cvarObj P ε L β - cvarObj P ε L β₀|
      ≤ (1 + ε⁻¹) * |β - β₀| := abs_cvarObj_sub_le P hε0 hL_int β β₀
    _ < (1 + ε⁻¹) * (η / (1 + ε⁻¹)) := mul_lt_mul_of_pos_left hβ (by positivity)
    _ = η := mul_div_cancel₀ η (by positivity)

/-- Characterization of `cvarValue P ε L ≤ 0` via existence of `β ∈ [β_min, 0]` when
`cvarObj P ε L β ≥ 1` for all `β < β_min`. -/
private lemma cvarValue_nonpos_iff_exists_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ε : ℝ} (hε0 : 0 < ε)
    {L : Ω → ℝ} (hL_int : ∀ β : ℝ, Integrable (fun ω ↦ max (L ω - β) 0) P)
    {β_min : ℝ} (hβ_min : β_min ≤ 0)
    (hlow : ∀ β < β_min, 1 ≤ cvarObj P ε L β) :
    cvarValue P ε L ≤ 0 ↔ ∃ β ∈ Set.Icc β_min 0, cvarObj P ε L β ≤ 0 := by
  have hcont : Continuous (cvarObj P ε L) := cvarObj_continuous P hε0 hL_int
  obtain ⟨β₀, hβ₀_mem, hβ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hβ_min) hcont.continuousOn
  have hbdd : BddBelow (Set.range (cvarObj P ε L)) := by
    refine ⟨min 0 (cvarObj P ε L β₀), ?_⟩
    rintro _ ⟨β, rfl⟩
    by_cases h1 : β < β_min
    · exact (min_le_left _ _).trans (zero_le_one.trans (hlow β h1))
    · by_cases h2 : β ≤ 0
      · exact (min_le_right _ _).trans (hβ₀_min ⟨not_lt.mp h1, h2⟩)
      · push Not at h2
        have hge0 : 0 ≤ cvarObj P ε L β := by
          rw [cvarObj_apply]
          have hint_nn : 0 ≤ ∫ ω, max (L ω - β) 0 ∂P := integral_nonneg fun ω ↦ le_max_right _ _
          have hpos : 0 ≤ ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P :=
            mul_nonneg (inv_nonneg.mpr hε0.le) hint_nn
          linarith
        exact (min_le_left _ _).trans hge0
  constructor
  · intro hcvar
    refine ⟨β₀, hβ₀_mem, ?_⟩
    by_contra hpos
    push Not at hpos
    set c₀ := cvarObj P ε L β₀
    set δ₀ := c₀ / (2 * (1 + ε⁻¹))
    have hδ₀_pos : 0 < δ₀ := div_pos hpos (by positivity)
    set m := min 1 (min c₀ δ₀)
    have hm_pos : 0 < m := lt_min zero_lt_one (lt_min hpos hδ₀_pos)
    have hlb : m ≤ cvarValue P ε L := by
      rw [cvarValue_def]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨β, rfl⟩
      by_cases h1 : β < β_min
      · exact (min_le_left _ _).trans (hlow β h1)
      · by_cases h2 : β ≤ 0
        · exact (min_le_right _ _).trans ((min_le_left _ _).trans (hβ₀_min ⟨not_lt.mp h1, h2⟩))
        · push Not at h2
          by_cases h3 : β < δ₀
          · have hlip := abs_cvarObj_sub_le P hε0 hL_int β 0
            rw [sub_zero, abs_of_pos h2] at hlip
            have h0_ge : c₀ ≤ cvarObj P ε L 0 := hβ₀_min ⟨hβ_min, le_rfl⟩
            have hlip' : cvarObj P ε L 0 - cvarObj P ε L β ≤ (1 + ε⁻¹) * β := by
              have := neg_le_of_abs_le hlip; linarith
            have hhalf : (1 + ε⁻¹) * β < c₀ / 2 := by
              calc (1 + ε⁻¹) * β < (1 + ε⁻¹) * δ₀ :=
                    mul_lt_mul_of_pos_left h3 (by positivity)
                _ = c₀ / 2 := by
                    dsimp only [δ₀]; field_simp [show (1 + ε⁻¹) ≠ 0 by positivity]
            have hδ_le_half : δ₀ ≤ c₀ / 2 := by
              dsimp only [δ₀]
              have h2' : (2 : ℝ) ≤ 2 * (1 + ε⁻¹) := by linarith [inv_pos.mpr hε0]
              exact div_le_div_of_nonneg_left hpos.le (by positivity) h2'
            exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
          · push Not at h3
            have hgeβ : δ₀ ≤ cvarObj P ε L β := by
              rw [cvarObj_apply]
              have hint_nn : 0 ≤ ∫ ω, max (L ω - β) 0 ∂P :=
                integral_nonneg fun ω ↦ le_max_right _ _
              have hnonneg : 0 ≤ ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P :=
                mul_nonneg (inv_nonneg.mpr hε0.le) hint_nn
              linarith
            exact (min_le_right _ _).trans ((min_le_right _ _).trans hgeβ)
    linarith
  · rintro ⟨β, _, hβ⟩
    rw [cvarValue_def]
    exact (csInf_le hbdd ⟨β, rfl⟩).trans hβ

end Helpers

/-! ### Equation (12) and CVaR inner approximation -/

section InnerApproximation

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Equation (12)**: for any strictly positive scaling vector `α : Fin T → ℝ`, the
distributionally robust joint chance-constrained feasible set `Z_D` admits the equivalent
single-constraint form using `scaledLoss f α x`. -/
theorem eq12_Z_D_eq_scaledLoss [NeZero T] [MeasurableSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    (f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ε : ℝ)
    {α : Fin T → ℝ} (hα : ∀ t : Fin T, 0 < α t) :
    Z_D e Ξ ζ δ f ε =
      {x | ∀ P ∈ wassersteinBall e Ξ ζ δ,
        1 - ε ≤ P.real {v : E | scaledLoss f α x (e v) ≤ 0}} := by
  ext x
  simp only [mem_Z_D_iff, Set.mem_ofPred_eq]
  refine forall₂_congr fun P _ ↦ ?_
  have hset : {v : E | ∀ t : Fin T, 0 ≤ f t x (e v)} =
      {v : E | scaledLoss f α x (e v) ≤ 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, scaledLoss_le_iff]
    refine forall_congr' fun t ↦ ?_
    constructor
    · intro hf
      exact mul_nonpos_of_nonneg_of_nonpos (hα t).le (neg_nonpos.mpr hf)
    · intro hle
      have hneg : -f t x (e v) ≤ 0 := nonpos_of_mul_nonpos_right hle (hα t)
      linarith
  rw [hset]

/-- **Conservative CVaR inner approximation for fixed scaling `α > 0`**: under Assumptions (A1)–(A3)
and `0 < ε`, `Z_C(α) ⊆ Z_D`. -/
theorem Z_C_alpha_subset_Z_D [NeZero T] [NeZero N] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    (hΞ_ne : Ξ.Nonempty) (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hf_conv : ∀ t x, ConvexOn ℝ Ξ (f t x))
    (hf_cont : ∀ t x, ContinuousOn (f t x) Ξ)
    {ε : ℝ} (hε0 : 0 < ε)
    {α : Fin T → ℝ} (hα : ∀ t : Fin T, 0 < α t) :
    Z_C_alpha e Ξ ζ δ f ε α ⊆ Z_D e Ξ ζ δ f ε := by
  rw [eq12_Z_D_eq_scaledLoss e Ξ ζ δ f ε hα]
  intro x hx
  simp only [mem_Z_C_alpha_iff] at hx
  simp only [Set.mem_ofPred_eq]
  intro P hP
  have : IsProbabilityMeasure P := (mem_wassersteinBall_iff.mp hP).1
  have hS_closed : IsClosed (e.symm '' Ξ) := isClosed_preimage_equiv e hΞ_closed
  have hP_supp : ∀ᵐ v ∂P, v ∈ e.symm '' Ξ :=
    ae_iff.mpr (mem_wassersteinBall_iff.mp hP).2.1
  have hind_meas : Measurable ((e.symm '' Ξ).indicator (fun v : E ↦ scaledLoss f α x (e v))) :=
    measurable_indicator_of_continuousOn_isClosed hS_closed
      (continuousOn_scaledLoss_comp e (fun t ↦ hf_cont t x) α)
  have hL_meas : AEMeasurable (fun v : E ↦ scaledLoss f α x (e v)) P :=
    hind_meas.aemeasurable.congr (by
      filter_upwards [hP_supp] with v hv
      exact Set.indicator_of_mem hv _)
  have hL_int : ∀ β : ℝ, Integrable (fun v : E ↦ max (scaledLoss f α x (e v) - β) 0) P :=
    integrable_posPart_scaledLoss e hΞ_ne hΞ_closed hΞ_conv (fun t ↦ hf_conv t x)
      (fun t ↦ hf_cont t x) (fun t ↦ (hα t).le) hP
  exact chance_le_of_cvarValue_nonpos P hε0 hL_meas hL_int (hx P hP)

/-- **Conservative CVaR inner approximation `Z_C ⊆ Z_D`**: taking the union over all strictly
positive scaling vectors `α ∈ ℝ_{++}^T` preserves inclusion in `Z_D`. -/
theorem Z_C_subset_Z_D [NeZero T] [NeZero N] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    (hΞ_ne : Ξ.Nonempty) (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ)
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hf_conv : ∀ t x, ConvexOn ℝ Ξ (f t x))
    (hf_cont : ∀ t x, ContinuousOn (f t x) Ξ)
    {ε : ℝ} (hε0 : 0 < ε) :
    Z_C e Ξ ζ δ f ε ⊆ Z_D e Ξ ζ δ f ε := by
  intro x hx
  obtain ⟨α, hα, hxα⟩ := mem_Z_C_iff.mp hx
  exact Z_C_alpha_subset_Z_D e hΞ_ne hΞ_closed hΞ_conv ζ δ hf_conv hf_cont hε0 hα hxα

end InnerApproximation

/-! ### Lemmas 3 and 4: Stochastic minimax equality and weak compactness -/

section Lemmas3And4

/-- **Lemma 3 (repaired general form with measure convex hull)**: Shapiro–Kleywegt stochastic
minimax equality for a weakly compact (not necessarily convex) set `A` of Borel probability
measures, with the right-hand side taken over `Optimization.measureConvexHull` of `A`
(see `Errata.lean` for a counterexample when `A` is nonconvex without convexification). -/
theorem lemma3_stochastic_minimax {X Ξ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    {A : Set (ProbabilityMeasure Ξ)} {T V : Set X} {φ : X → Ξ → ℝ} {tBar : X}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hT_conv : Convex ℝ T) (hTV : T ⊆ V)
    (htBar_T : tBar ∈ T) (htBar_int : tBar ∈ interior V)
    (hφ_int : ∀ t ∈ V, ∀ P ∈ A, Integrable (φ t) (P : Measure Ξ))
    (hφ_conv : ∀ ξ : Ξ, ConvexOn ℝ V (fun t ↦ φ t ξ))
    (hbdd_below : ∀ P ∈ A, BddBelow ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' T))
    (hmin : IsMinOn
      (fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) T tBar)
    (hU : ∃ U ∈ 𝓝 tBar,
      ∀ t ∈ U, UpperSemicontinuous (φ t) ∧ ∃ M : ℝ, ∀ ξ : Ξ, |φ t ξ| ≤ M)
    (hφ_cont : Continuous (φ tBar)) :
    sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦
        ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) '' T) =
      sSup ((fun P : Measure Ξ ↦ sInf ((fun t ↦ ∫ ξ, φ t ξ ∂P) '' T)) ''
        Optimization.measureConvexHull
          ((fun P : ProbabilityMeasure Ξ ↦ (P : Measure Ξ)) '' A)) :=
  Optimization.shapiro_kleywegt_minimax_eq hA_ne hA_comp hT_conv hTV htBar_T htBar_int
    hφ_int hφ_conv hbdd_below hmin hU hφ_cont

/-- **Lemma 3 (repaired convex form)**: when the weakly compact ambiguity set `A` is closed under
finite convex combinations (in particular for Wasserstein ambiguity balls), the minimax equality
holds directly over `A` without measure convexification. -/
theorem lemma3_stochastic_minimax_convex {X Ξ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    {A : Set (ProbabilityMeasure Ξ)} {T V : Set X} {φ : X → Ξ → ℝ} {tBar : X}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hA_conv : ∀ (k : ℕ) (P : Fin k → ProbabilityMeasure Ξ) (w : Fin k → ℝ),
      (∀ j, P j ∈ A) → (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      ∃ Q ∈ A, (Q : Measure Ξ) = ∑ j, ENNReal.ofReal (w j) • (P j : Measure Ξ))
    (hT_conv : Convex ℝ T) (hTV : T ⊆ V)
    (htBar_T : tBar ∈ T) (htBar_int : tBar ∈ interior V)
    (hφ_int : ∀ t ∈ V, ∀ P ∈ A, Integrable (φ t) (P : Measure Ξ))
    (hφ_conv : ∀ ξ : Ξ, ConvexOn ℝ V (fun t ↦ φ t ξ))
    (hbdd_below : ∀ P ∈ A, BddBelow ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' T))
    (hmin : IsMinOn
      (fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) T tBar)
    (hU : ∃ U ∈ 𝓝 tBar,
      ∀ t ∈ U, UpperSemicontinuous (φ t) ∧ ∃ M : ℝ, ∀ ξ : Ξ, |φ t ξ| ≤ M)
    (hφ_cont : Continuous (φ tBar)) :
    sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦
        ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) '' T) =
      sSup ((fun P : ProbabilityMeasure Ξ ↦
        sInf ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' T)) '' A) :=
  Optimization.shapiro_kleywegt_minimax_eq_of_convex hA_ne hA_comp hA_conv hT_conv hTV htBar_T
    htBar_int hφ_int hφ_conv hbdd_below hmin hU hφ_cont

/-- **Lemma 4 (weak compactness of empirical 1-Wasserstein ambiguity ball)**: for any closed
support `Ξ ⊆ ℝ^m`, nonempty empirical sample `ζ : Fin N → (Fin m → ℝ)`, and radius `δ : ℝ`,
the probability-measure set `{P : ProbabilityMeasure E | (P : Measure E) ∈ wassersteinBall ...}`
is weakly compact. -/
theorem lemma4_wassersteinBall_weaklyCompact {m N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} (hΞ_closed : IsClosed Ξ)
    (ζ : Fin N → (Fin m → ℝ)) (δ : ℝ) :
    IsCompact {P : ProbabilityMeasure E | (P : Measure E) ∈ wassersteinBall e Ξ ζ δ} := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : ProperSpace E := inferInstance
  have hS_closed : IsClosed (e.symm '' Ξ) := isClosed_preimage_equiv e hΞ_closed
  have heq : {P : ProbabilityMeasure E | (P : Measure E) ∈ wassersteinBall e Ξ ζ δ} =
      Optimization.empiricalWassersteinBallProb 1 (e.symm '' Ξ) (e.symm ∘ ζ) δ := by
    ext P
    simp only [Set.mem_ofPred_eq, Optimization.empiricalWassersteinBallProb_def,
      wassersteinBall_def]
  rw [heq]
  exact Optimization.isCompact_empiricalWassersteinBallProb one_ne_zero hS_closed (e.symm ∘ ζ) δ

end Lemmas3And4

/-! ### Corollary 1: Strict positivity of scaling weights in `Z_{C_2}` -/

section Corollary1

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Corollary 1**: every feasible solution `(lam, s, z, α)` of system (14) for `Z_{C_2}`
satisfies `0 < α t` for every `t : Fin T` (under `N ≥ 1`, `ζ i ∈ Ξ`, `0 ≤ δ`, and `ε < 1`). -/
theorem corollary1_alpha_pos [NeZero N] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {Ξ : Set (Fin m → ℝ)} {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i : Fin N, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 ≤ δ) {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {ε : ℝ} (hε1 : ε < 1) {x : Fin n → ℝ}
    {lam : ℝ} {s : Fin N → ℝ} {z : Fin N → Fin T → Fin m → ℝ} {α : Fin T → ℝ}
    (hfeas : IsZC2Feasible e Ξ ζ δ f ε x lam s z α) :
    ∀ t : Fin T, 0 < α t := by
  obtain ⟨hobj, hGf, _, hlam, hα_nn, _⟩ := isZC2Feasible_iff.mp hfeas
  intro t
  by_contra hnot
  have hα0 : α t = 0 := le_antisymm (not_lt.mp hnot) (hα_nn t)
  have hs_ge : ∀ i : Fin N, 1 ≤ s i := by
    intro i
    have h1 := G_f_add_coe_le_zero_iff.mp (hGf i t) (ζ i) (hζ i)
    rw [hα0, zero_mul, sub_zero] at h1
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have havg : 1 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, s i := by
    have hsum : (N : ℝ) ≤ ∑ i : Fin N, s i := by
      calc (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin N, s i := Finset.sum_le_sum fun i _ ↦ hs_ge i
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
    rwa [inv_mul_cancel₀ hN_pos.ne'] at hmul
  have hld : 0 ≤ lam * δ := mul_nonneg hlam hδ
  linarith

end Corollary1

/-! ### Proposition 1: Disjunctive reformulation `Z_C = Z_{C_1} ∪ Z_{C_2}` -/

section Proposition1

variable {n m T N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper connecting the concave duality dual system for `K = T + 1` branches with `Z_{C_2}`. -/
private lemma esfahani_kuhn_scaledLoss_le_iff [NeZero T] [NeZero N]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗ[ℝ] (Fin m → ℝ))
    {Ξ : Set (Fin m → ℝ)} (hΞ_ne : Ξ.Nonempty) (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 < δ)
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Ξ (f t x)) (hf_cont : ∀ t, ContinuousOn (f t x) Ξ)
    {α : Fin T → ℝ} (hα : ∀ t, 0 ≤ α t) (ε : ℝ) :
    (∀ P ∈ wassersteinBall e Ξ ζ δ,
      ∫ v, max (scaledLoss f α x (e v) + 1) 0 ∂P ≤ ε) ↔
      ∃ (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin T → Fin m → ℝ),
        IsZC2Feasible e Ξ ζ δ f ε x lam s z α := by
  classical
  let l : (Fin m → ℝ) → ℝ := Ξ.indicator (fun ξ ↦ max (scaledLoss f α x ξ + 1) 0)
  have hl_meas : Measurable l :=
    measurable_indicator_of_continuousOn_isClosed hΞ_closed
      (continuousOn_max ((continuousOn_scaledLoss hf_cont α).add continuousOn_const)
        continuousOn_const)
  obtain ⟨C₁, C₂, hC₁, hC₂, hlin⟩ :=
    linearGrowth_scaledLoss e hΞ_ne hΞ_closed hΞ_conv hf_conv hf_cont hα
  have hgrowth : ∃ C₁' C₂' : ℝ, ∀ ξ ∈ Ξ, |l ξ| ≤ C₁' + C₂' * ‖e.symm ξ‖ := by
    refine ⟨C₁ + 1, C₂, fun ξ hξ ↦ ?_⟩
    dsimp only [l]
    rw [Set.indicator_of_mem hξ, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    linarith [hlin ξ hξ]
  let lk : Fin (T + 1) → (Fin m → ℝ) → EReal :=
    Fin.lastCases
      (fun ξ ↦ if ξ ∈ Ξ then (0 : EReal) else ⊥)
      (fun t ξ ↦ if ξ ∈ Ξ then (((α t * (-f t x ξ) + 1 : ℝ) : EReal)) else ⊥)
  have hlk_conv : ∀ k : Fin (T + 1),
      Convex ℝ {p : (Fin m → ℝ) × ℝ | -lk k p.1 ≤ (p.2 : EReal)} := by
    intro k
    refine Fin.lastCases ?_ ?_ k
    · rintro ⟨ξ₁, r₁⟩ h₁ ⟨ξ₂, r₂⟩ h₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, lk, Fin.lastCases_last, Prod.fst_add, Prod.smul_fst,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h₁ h₂ ⊢
      have hξ₁ : ξ₁ ∈ Ξ := by by_contra hn; simp [hn] at h₁
      have hξ₂ : ξ₂ ∈ Ξ := by by_contra hn; simp [hn] at h₂
      have hξ : a • ξ₁ + b • ξ₂ ∈ Ξ := hΞ_conv hξ₁ hξ₂ ha hb hab
      simp only [ite_eq_left_iff.mpr (fun hn ↦ absurd hξ₁ hn), neg_zero,
        EReal.coe_nonneg] at h₁
      simp only [ite_eq_left_iff.mpr (fun hn ↦ absurd hξ₂ hn), neg_zero,
        EReal.coe_nonneg] at h₂
      simp only [ite_eq_left_iff.mpr (fun hn ↦ absurd hξ hn), neg_zero, EReal.coe_nonneg]
      nlinarith
    · intro t
      rintro ⟨ξ₁, r₁⟩ h₁ ⟨ξ₂, r₂⟩ h₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, lk, Fin.lastCases_castSucc, Prod.fst_add, Prod.smul_fst,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h₁ h₂ ⊢
      have hξ₁ : ξ₁ ∈ Ξ := by by_contra hn; simp [hn] at h₁
      have hξ₂ : ξ₂ ∈ Ξ := by by_contra hn; simp [hn] at h₂
      have hξ : a • ξ₁ + b • ξ₂ ∈ Ξ := hΞ_conv hξ₁ hξ₂ ha hb hab
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hξ₁ hn), ← EReal.coe_neg,
        EReal.coe_le_coe_iff] at h₁
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hξ₂ hn), ← EReal.coe_neg,
        EReal.coe_le_coe_iff] at h₂
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hξ hn), ← EReal.coe_neg, EReal.coe_le_coe_iff]
      have hconv := (hf_conv t).2 hξ₁ hξ₂ ha hb hab
      simp only [smul_eq_mul] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (hα t)
      nlinarith
  have hlk_top : ∀ k : Fin (T + 1), ∀ ξ ∈ Ξ, lk k ξ ≠ ⊤ := by
    intro k ξ hξ
    refine Fin.lastCases ?_ ?_ k
    · simp [lk, hξ]
    · intro t
      simp only [lk, Fin.lastCases_castSucc, ite_eq_left_iff.mpr (fun hn ↦ absurd hξ hn)]
      exact EReal.coe_ne_top _
  have hlk_ne_bot : ∀ k : Fin (T + 1), ∃ ξ₀ ∈ Ξ, lk k ξ₀ ≠ ⊥ := by
    obtain ⟨ξ₀, hξ₀⟩ := hΞ_ne
    intro k
    refine ⟨ξ₀, hξ₀, ?_⟩
    refine Fin.lastCases ?_ ?_ k
    · simp [lk, hξ₀]
    · intro t
      simp only [lk, Fin.lastCases_castSucc, ite_eq_left_iff.mpr (fun hn ↦ absurd hξ₀ hn)]
      exact EReal.coe_ne_bot _
  have hl_eq : ∀ ξ ∈ Ξ, (l ξ : EReal) = ⨆ k : Fin (T + 1), lk k ξ := by
    intro ξ hξ
    dsimp only [l]
    rw [Set.indicator_of_mem hξ]
    apply le_antisymm
    · rcases le_total (scaledLoss f α x ξ + 1) 0 with hle | hge
      · rw [max_eq_right hle]
        have h1 := le_iSup (fun k : Fin (T + 1) ↦ lk k ξ) (Fin.last T)
        simpa only [lk, Fin.lastCases_last, ite_eq_left_iff.mpr (fun hn ↦ absurd hξ hn),
          EReal.coe_zero] using h1
      · rw [max_eq_left hge]
        obtain ⟨t₀, _, ht₀⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun t : Fin T ↦ α t * (-f t x ξ))
        have heq : scaledLoss f α x ξ + 1 = α t₀ * (-f t₀ x ξ) + 1 := by
          rw [scaledLoss_def, ht₀]
        rw [heq]
        have h1 := le_iSup (fun k : Fin (T + 1) ↦ lk k ξ) (Fin.castSucc t₀)
        simpa only [lk, Fin.lastCases_castSucc,
          ite_eq_left_iff.mpr (fun hn ↦ absurd hξ hn)] using h1
    · refine iSup_le fun k ↦ ?_
      refine Fin.lastCases ?_ ?_ k
      · simp only [lk, Fin.lastCases_last, ite_eq_left_iff.mpr (fun hn ↦ absurd hξ hn)]
        exact_mod_cast le_max_right (scaledLoss f α x ξ + 1) 0
      · intro t
        simp only [lk, Fin.lastCases_castSucc, ite_eq_left_iff.mpr (fun hn ↦ absurd hξ hn)]
        have ht_le : α t * (-f t x ξ) ≤ scaledLoss f α x ξ := by
          rw [scaledLoss_def]
          exact Finset.le_sup' (fun s : Fin T ↦ α s * (-f s x ξ)) (Finset.mem_univ t)
        exact_mod_cast (by linarith : α t * (-f t x ξ) + 1 ≤ scaledLoss f α x ξ + 1).trans
          (le_max_left _ _)
  have hint_eq : ∀ P ∈ wassersteinBall e Ξ ζ δ,
      ∫ v, max (scaledLoss f α x (e v) + 1) 0 ∂P = ∫ v, l (e v) ∂P := by
    intro P hP
    refine integral_congr_ae ?_
    have hP_supp : ∀ᵐ v ∂P, v ∈ e.symm '' Ξ :=
      ae_iff.mpr (mem_wassersteinBall_iff.mp hP).2.1
    filter_upwards [hP_supp] with v hv
    obtain ⟨ξ, hξ, rfl⟩ := hv
    simp only [l, e.apply_symm_apply, Set.indicator_of_mem hξ]
  have hdual := Optimization.esfahani_kuhn_concave_duality_le_iff e hΞ_conv hζ hδ hl_meas
    hgrowth hlk_conv hlk_top hlk_ne_bot hl_eq ε
  have hprimal_iff : (∀ P ∈ wassersteinBall e Ξ ζ δ,
      ∫ v, max (scaledLoss f α x (e v) + 1) 0 ∂P ≤ ε) ↔
      (∀ P ∈ ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) δ,
        ∫ v, l (e v) ∂P ≤ ε) := by
    rw [wassersteinBall_def]
    refine forall₂_congr fun P hP ↦ ?_
    rw [hint_eq P (by rwa [wassersteinBall_def])]
  rw [hprimal_iff, hdual]
  constructor
  · rintro ⟨lam, s, z, hlam, hobj, hnorm, hconj⟩
    refine ⟨lam, s, fun i t ↦ z i (Fin.castSucc t), ?_⟩
    rw [isZC2Feasible_iff]
    refine ⟨hobj, ?_, ?_, hlam, hα, ?_⟩
    · intro i t
      rw [G_f_add_coe_le_zero_iff]
      intro ξ hξ
      have h1 := hconj i (Fin.castSucc t) ξ hξ
      simp only [lk, Fin.lastCases_castSucc, ite_eq_left_iff.mpr (fun hn ↦ absurd hξ hn)] at h1
      rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
      linarith
    · intro i t
      rw [dualNorm_def]
      linarith [hnorm i (Fin.castSucc t)]
    · intro i
      have h1 := hconj i (Fin.last T) (ζ i) (hζ i)
      simp only [lk, Fin.lastCases_last, ite_eq_left_iff.mpr (fun hn ↦ absurd (hζ i) hn),
        add_zero] at h1
      rw [← EReal.coe_sub, sub_self, EReal.coe_le_coe_iff] at h1
      exact h1
  · rintro ⟨lam, s, z, hfeas⟩
    obtain ⟨hobj, hGf, hnorm, hlam, _, hs_nn⟩ := isZC2Feasible_iff.mp hfeas
    refine ⟨lam, s, fun i ↦ Fin.lastCases (0 : Fin m → ℝ) (fun t ↦ z i t), hlam, hobj, ?_, ?_⟩
    · intro i k
      refine Fin.lastCases ?_ ?_ k
      · simp only [Fin.lastCases_last]
        have h0 : ‖Optimization.coordDotFunctional e (0 : Fin m → ℝ)‖ = 0 := by
          rw [← dualNorm_def, dualNorm_zero]
        linarith
      · intro t
        simp only [Fin.lastCases_castSucc]
        rw [← dualNorm_def]
        linarith [hnorm i t]
    · intro i k ξ hξ
      refine Fin.lastCases ?_ ?_ k
      · simp only [Fin.lastCases_last, lk, ite_eq_left_iff.mpr (fun hn ↦ absurd hξ hn),
          zero_dotProduct, EReal.coe_zero, add_zero, sub_zero]
        exact_mod_cast hs_nn i
      · intro t
        simp only [Fin.lastCases_castSucc, lk, ite_eq_left_iff.mpr (fun hn ↦ absurd hξ hn)]
        have h1 := G_f_add_coe_le_zero_iff.mp (hGf i t) ξ hξ
        rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith

/-- **Proposition 1 (`\label{5}`)**: under Assumptions (A1)–(A3), `T ≥ 1`, `N ≥ 1`, `δ > 0`, and
`ε ∈ (0, 1)`, the worst-case CVaR feasible set `Z_C` equals the disjunction `Z_{C_1} ∪ Z_{C_2}`. -/
theorem proposition1_Z_C_eq_union [NeZero T] [NeZero N] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    (hΞ_ne : Ξ.Nonempty) (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i : Fin N, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 < δ)
    {f : Fin T → (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hf_conv : ∀ t x, ConvexOn ℝ Ξ (f t x))
    (hf_cont : ∀ t x, ContinuousOn (f t x) Ξ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Z_C e Ξ ζ δ f ε = Z_C1 Ξ f ∪ Z_C2 e Ξ ζ δ f ε := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : SecondCountableTopology E := inferInstance
  ext x
  simp only [mem_Z_C_iff, mem_Z_C_alpha_iff, Set.mem_union, mem_Z_C1_iff, mem_Z_C2_iff]
  constructor
  · -- Parts (i) and (ii): Z_C ⊆ Z_C1 ∪ Z_C2
    rintro ⟨α, hα_pos, hxα⟩
    have hα_nn : ∀ t, 0 ≤ α t := fun t ↦ (hα_pos t).le
    obtain ⟨β_min, hβ_min, hlow⟩ := exists_uniform_beta_min e hΞ_ne hΞ_closed hΞ_conv hζ
      (fun t ↦ hf_conv t x) (fun t ↦ hf_cont t x) hα_nn hε0 hε1
    have hall_ex : ∀ P ∈ wassersteinBall e Ξ ζ δ,
        ∃ β ∈ Set.Icc β_min 0, cvarObj P ε (fun v ↦ scaledLoss f α x (e v)) β ≤ 0 := by
      intro P hP
      have : IsProbabilityMeasure P := (mem_wassersteinBall_iff.mp hP).1
      have hL_int := integrable_posPart_scaledLoss e hΞ_ne hΞ_closed hΞ_conv
        (fun t ↦ hf_conv t x) (fun t ↦ hf_cont t x) hα_nn hP
      exact (cvarValue_nonpos_iff_exists_Icc P hε0 hL_int hβ_min (hlow P hP)).mp (hxα P hP)
    -- Minimax swap via Kneser–Fan on compact X = [β_min, 0] and convex Y = wassersteinBall
    have hswap : ∃ β ∈ Set.Icc β_min 0, ∀ P ∈ wassersteinBall e Ξ ζ δ,
        cvarObj P ε (fun v ↦ scaledLoss f α x (e v)) β ≤ 0 := by
      refine (Optimization.forall_exists_le_iff_exists_forall_le_kneser
        (X := Set.Icc β_min 0) (Y := wassersteinBall e Ξ ζ δ)
        (Φ := fun β P ↦ cvarObj P ε (fun v ↦ scaledLoss f α x (e v)) β) (c := 0)
        (Set.nonempty_Icc.mpr hβ_min) isCompact_Icc (convex_Icc β_min 0) ?_ ?_ ?_).mp hall_ex
      · intro P hP
        have : IsProbabilityMeasure P := (mem_wassersteinBall_iff.mp hP).1
        have hL_int := integrable_posPart_scaledLoss e hΞ_ne hΞ_closed hΞ_conv
          (fun t ↦ hf_conv t x) (fun t ↦ hf_cont t x) hα_nn hP
        exact (cvarObj_convexOn P hε0 hL_int).subset (Set.subset_univ _) (convex_Icc β_min 0)
      · intro P hP
        have : IsProbabilityMeasure P := (mem_wassersteinBall_iff.mp hP).1
        have hL_int := integrable_posPart_scaledLoss e hΞ_ne hΞ_closed hΞ_conv
          (fun t ↦ hf_conv t x) (fun t ↦ hf_cont t x) hα_nn hP
        exact (cvarObj_continuous P hε0 hL_int).continuousOn.lowerSemicontinuousOn
      · intro k P w hP hw hsum
        refine ⟨∑ j : Fin k, ENNReal.ofReal (w j) • P j, ?_, ?_⟩
        · rw [wassersteinBall_def, ChanceConstrained.empiricalWassersteinBall_def]
          refine Optimization.finset_convexComb_mem_wassersteinAmbiguityBall_one hw hsum fun j ↦ ?_
          have hj := hP j
          rwa [wassersteinBall_def, ChanceConstrained.empiricalWassersteinBall_def] at hj
        · intro β _
          have hint : ∀ j : Fin k,
              Integrable (fun v ↦ max (scaledLoss f α x (e v) - β) 0) (P j) := fun j ↦
            integrable_posPart_scaledLoss e hΞ_ne hΞ_closed hΞ_conv
              (fun t ↦ hf_conv t x) (fun t ↦ hf_cont t x) hα_nn (hP j) β
          have hlin := Optimization.integral_measureConvexHull hw hint
          simp only [cvarObj_apply, smul_eq_mul] at hlin ⊢
          rw [hlin]
          have hcalc : ∑ j : Fin k, w j * (β + ε⁻¹ * ∫ v, max (scaledLoss f α x (e v) - β) 0 ∂P j) =
              β + ε⁻¹ * ∑ j : Fin k, w j * ∫ v, max (scaledLoss f α x (e v) - β) 0 ∂P j := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
              ← mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
    obtain ⟨β, hβ_mem, hβ_le⟩ := hswap
    rcases eq_or_lt_of_le hβ_mem.2 with rfl | hβ_neg
    · -- Case 1: β = 0 implies x ∈ Z_C1
      left
      intro ξ hξ t
      obtain ⟨θ, hθ, hP_mem⟩ := Optimization.exists_diracMixture_mem_empiricalWassersteinBall
        (S := e.symm '' Ξ) (ζ := e.symm ∘ ζ)
        (fun i ↦ ⟨ζ i, hζ i, rfl⟩) ⟨ξ, hξ, rfl⟩ hδ
      have hball : ENNReal.ofReal (1 - θ) •
          (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) +
          ENNReal.ofReal θ • Measure.dirac (e.symm ξ) ∈ wassersteinBall e Ξ ζ δ := by
        rwa [wassersteinBall_def]
      have hcvar0 := hβ_le _ hball
      simp only [cvarObj_apply, sub_zero, zero_add] at hcvar0
      have hint_le0 : ∫ v, max (scaledLoss f α x (e v)) 0 ∂
          (ENNReal.ofReal (1 - θ) •
            (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) +
            ENNReal.ofReal θ • Measure.dirac (e.symm ξ)) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hcvar0 hε0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul, mul_zero] at this
      have hemp_mem : (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) ∈
          wassersteinBall e Ξ ζ δ := by
        rw [wassersteinBall_def]
        exact ChanceConstrained.empiricalMeasure_mem_empiricalWassersteinBall 1 (e.symm '' Ξ)
          (e.symm ∘ ζ) δ (NeZero.pos N) (fun i ↦ ⟨ζ i, hζ i, rfl⟩)
      have hint_emp : Integrable (fun v ↦ max (scaledLoss f α x (e v)) 0)
          (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) := by
        simpa only [sub_zero] using integrable_posPart_scaledLoss e hΞ_ne hΞ_closed hΞ_conv
          (fun s ↦ hf_conv s x) (fun s ↦ hf_cont s x) hα_nn hemp_mem 0
      have hint_dirac : Integrable (fun v ↦ max (scaledLoss f α x (e v)) 0)
          (Measure.dirac (e.symm ξ)) := integrable_dirac (by simp)
      rw [integral_add_measure (hint_emp.smul_measure ENNReal.ofReal_ne_top)
        (hint_dirac.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal (by linarith [hθ.2]), ENNReal.toReal_ofReal hθ.1.le,
        smul_eq_mul, smul_eq_mul, integral_dirac, e.apply_symm_apply] at hint_le0
      have hterm1 : 0 ≤ (1 - θ) * ∫ v, max (scaledLoss f α x (e v)) 0 ∂
          (TauCeti.Probability.empiricalFiniteMeasure (e.symm ∘ ζ) : Measure E) :=
        mul_nonneg (by linarith [hθ.2]) (integral_nonneg fun _ ↦ le_max_right _ _)
      have hmax0 : max (scaledLoss f α x ξ) 0 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith) hθ.1
      have hsl0 : scaledLoss f α x ξ ≤ 0 := (le_max_left _ _).trans hmax0
      have ht_le := (scaledLoss_le_iff.mp hsl0) t
      have hneg : -f t x ξ ≤ 0 := nonpos_of_mul_nonpos_right ht_le (hα_pos t)
      linarith
    · -- Case 2: β < 0 implies x ∈ Z_C2
      right
      let α' : Fin T → ℝ := fun t ↦ α t / (-β)
      have hneg_pos : 0 < -β := neg_pos.mpr hβ_neg
      have hα'_nn : ∀ t, 0 ≤ α' t := fun t ↦ div_nonneg (hα_pos t).le hneg_pos.le
      have hprimal : ∀ P ∈ wassersteinBall e Ξ ζ δ,
          ∫ v, max (scaledLoss f α' x (e v) + 1) 0 ∂P ≤ ε := by
        intro P hP
        have hcvar := hβ_le P hP
        rw [cvarObj_apply] at hcvar
        have hint_le : ∫ v, max (scaledLoss f α x (e v) - β) 0 ∂P ≤ ε * (-β) := by
          have h1 : ε⁻¹ * ∫ v, max (scaledLoss f α x (e v) - β) 0 ∂P ≤ -β := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
          rwa [← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul] at h2
        have hscale : ∀ v : E,
            max (scaledLoss f α' x (e v) + 1) 0 =
              (-β)⁻¹ * max (scaledLoss f α x (e v) - β) 0 := by
          intro v
          have hsl : scaledLoss f α' x (e v) = (-β)⁻¹ * scaledLoss f α x (e v) := by
            apply le_antisymm
            · rw [scaledLoss_le_iff]
              intro t
              have ht_le : α t * (-f t x (e v)) ≤ scaledLoss f α x (e v) := by
                rw [scaledLoss_def]
                exact Finset.le_sup' (fun s : Fin T ↦ α s * (-f s x (e v))) (Finset.mem_univ t)
              have hmul := mul_le_mul_of_nonneg_left ht_le (inv_nonneg.mpr hneg_pos.le)
              have hrew : α' t * (-f t x (e v)) = (-β)⁻¹ * (α t * (-f t x (e v))) := by
                dsimp only [α']; ring
              rwa [hrew]
            · obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
                (fun t : Fin T ↦ α t * (-f t x (e v)))
              have heq : scaledLoss f α x (e v) = α t₀ * (-f t₀ x (e v)) := by
                rw [scaledLoss_def, ht₀]
              rw [heq]
              have ht_le : α' t₀ * (-f t₀ x (e v)) ≤ scaledLoss f α' x (e v) := by
                rw [scaledLoss_def]
                exact Finset.le_sup' (fun s : Fin T ↦ α' s * (-f s x (e v))) (Finset.mem_univ t₀)
              have hrew : (-β)⁻¹ * (α t₀ * (-f t₀ x (e v))) = α' t₀ * (-f t₀ x (e v)) := by
                dsimp only [α']; ring
              rwa [hrew]
          rw [hsl, mul_max_of_nonneg _ _ (inv_nonneg.mpr hneg_pos.le), mul_zero]
          congr 1
          have hne : β ≠ 0 := hβ_neg.ne
          field_simp [hne]
          ring
        simp_rw [hscale]
        rw [integral_const_mul]
        have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hneg_pos.le)
        have heq : (-β)⁻¹ * (ε * (-β)) = ε := by
          have hne : β ≠ 0 := hβ_neg.ne
          field_simp [hne]
        linarith
      obtain ⟨lam, s, z, hfeas⟩ := (esfahani_kuhn_scaledLoss_le_iff e hΞ_ne hΞ_closed hΞ_conv
        hζ hδ (fun t ↦ hf_conv t x) (fun t ↦ hf_cont t x) hα'_nn ε).mp hprimal
      exact ⟨lam, s, z, α', hfeas⟩
  · -- Part (iii): Z_C1 ∪ Z_C2 ⊆ Z_C
    rintro (hx1 | ⟨lam, s, z, α, hfeas⟩)
    · -- x ∈ Z_C1: choose α = 1 and β = 0
      refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
      intro P hP
      have : IsProbabilityMeasure P := (mem_wassersteinBall_iff.mp hP).1
      have hP_supp : ∀ᵐ v ∂P, v ∈ e.symm '' Ξ :=
        ae_iff.mpr (mem_wassersteinBall_iff.mp hP).2.1
      have hS_closed : IsClosed (e.symm '' Ξ) := isClosed_preimage_equiv e hΞ_closed
      have hind_meas : Measurable ((e.symm '' Ξ).indicator
          (fun v : E ↦ scaledLoss f (fun _ ↦ 1) x (e v))) :=
        measurable_indicator_of_continuousOn_isClosed hS_closed
          (continuousOn_scaledLoss_comp e (fun t ↦ hf_cont t x) (fun _ ↦ 1))
      have hL_meas : AEMeasurable (fun v : E ↦ scaledLoss f (fun _ ↦ 1) x (e v)) P :=
        hind_meas.aemeasurable.congr (by
          filter_upwards [hP_supp] with v hv; exact Set.indicator_of_mem hv _)
      have hL_int := integrable_posPart_scaledLoss e hΞ_ne hΞ_closed hΞ_conv
        (fun t ↦ hf_conv t x) (fun t ↦ hf_cont t x) (fun _ ↦ zero_le_one) hP
      have hbdd := bddBelow_range_cvarObj P hε0 hε1 hL_meas hL_int
      have hzero : cvarObj P ε (fun v ↦ scaledLoss f (fun _ ↦ 1) x (e v)) 0 = 0 := by
        rw [cvarObj_apply, zero_add]
        have hae : (fun v : E ↦ max (scaledLoss f (fun _ ↦ 1) x (e v) - 0) 0) =ᵐ[P]
            fun _ : E ↦ (0 : ℝ) := by
          filter_upwards [hP_supp] with v hv
          obtain ⟨ξ, hξ, rfl⟩ := hv
          simp only [sub_zero, e.apply_symm_apply, max_eq_right_iff,
            scaledLoss_le_iff, one_mul, neg_nonpos]
          exact fun t ↦ hx1 ξ hξ t
        rw [integral_congr_ae hae, integral_zero, mul_zero]
      rw [cvarValue_def, ← hzero]
      exact csInf_le hbdd ⟨0, rfl⟩
    · -- x ∈ Z_C2: Corollary 1 gives α > 0; take β = -1 and apply concave duality
      have hα_pos : ∀ t : Fin T, 0 < α t :=
        corollary1_alpha_pos e hζ hδ.le hε1 hfeas
      have hα_nn : ∀ t : Fin T, 0 ≤ α t := fun t ↦ (hα_pos t).le
      have hprimal := (esfahani_kuhn_scaledLoss_le_iff e hΞ_ne hΞ_closed hΞ_conv
        hζ hδ (fun t ↦ hf_conv t x) (fun t ↦ hf_cont t x) hα_nn ε).mpr ⟨lam, s, z, hfeas⟩
      refine ⟨α, hα_pos, ?_⟩
      intro P hP
      have : IsProbabilityMeasure P := (mem_wassersteinBall_iff.mp hP).1
      have hP_supp : ∀ᵐ v ∂P, v ∈ e.symm '' Ξ :=
        ae_iff.mpr (mem_wassersteinBall_iff.mp hP).2.1
      have hS_closed : IsClosed (e.symm '' Ξ) := isClosed_preimage_equiv e hΞ_closed
      have hind_meas : Measurable ((e.symm '' Ξ).indicator
          (fun v : E ↦ scaledLoss f α x (e v))) :=
        measurable_indicator_of_continuousOn_isClosed hS_closed
          (continuousOn_scaledLoss_comp e (fun t ↦ hf_cont t x) α)
      have hL_meas : AEMeasurable (fun v : E ↦ scaledLoss f α x (e v)) P :=
        hind_meas.aemeasurable.congr (by
          filter_upwards [hP_supp] with v hv; exact Set.indicator_of_mem hv _)
      have hL_int := integrable_posPart_scaledLoss e hΞ_ne hΞ_closed hΞ_conv
        (fun t ↦ hf_conv t x) (fun t ↦ hf_cont t x) hα_nn hP
      have hbdd := bddBelow_range_cvarObj P hε0 hε1 hL_meas hL_int
      have hneg1 : cvarObj P ε (fun v ↦ scaledLoss f α x (e v)) (-1) ≤ 0 := by
        rw [cvarObj_apply]
        have heq : (fun v : E ↦ max (scaledLoss f α x (e v) - -1) 0) =
            fun v : E ↦ max (scaledLoss f α x (e v) + 1) 0 := by
          ext v; simp [sub_neg_eq_add]
        rw [heq]
        have hmul := mul_le_mul_of_nonneg_left (hprimal P hP) (inv_nonneg.mpr hε0.le)
        rw [inv_mul_cancel₀ hε0.ne'] at hmul
        linarith
      rw [cvarValue_def]
      exact (csInf_le hbdd ⟨-1, rfl⟩).trans hneg1

end Proposition1

end Papers.arxiv_2103_04790

end

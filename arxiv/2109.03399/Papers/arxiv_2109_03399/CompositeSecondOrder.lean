module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huy Chieu, Nguyen Thi Quynh Trang,
   Ha Anh Tuan, "Quadratic Growth and Strong Metric Subregularity of the Subdifferential for a
   Class of Non-prox-regular Functions", arXiv:2109.03399, https://arxiv.org/abs/2109.03399.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ParabolicSubderivative
public import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability
public import Papers.arxiv_2109_03399.CompositeFirstOrder
public import Papers.arxiv_2109_03399.CompositeSecondOrderDefs

import PaperLib.Analysis.Convex.EpiConvergence
import PaperLib.Optimization.NonsmoothOptimization.CompositeWeakMoreau
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2109_03399.ParabolicConjugate
import TauCeti.Analysis.Convex.Conjugate
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Composite Functions: Second-Order Duality, Parabolic Regularity, and Twice Epi-Differentiability

This module formalizes Proposition 3.2 of Chieu, Trang, and Tuan
(arXiv:2109.03399) together with the surjective strong parabolic regularity corollary.

For a composite function `ψ = g ∘ F` around `xBar` satisfying the basic assumptions (H1)–(H3) at
`(xBar, vBar)` with MSQC modulus `κ` and relative Lipschitz constant `ℓ`, we prove:

1. `proposition_3_2_i`: strong primal-dual equality and finiteness for the second-order parabolic
   optimization problem on every critical direction `w ∈ K_ψ(xBar, vBar)`, with dual attainment in
   the closed ball of radius `τ = κ ℓ ‖DF‖ + κ ‖vBar‖ + ℓ`.
2. `proposition_3_2_ii`: infimal parabolic regularity (`IsInfimallyParabolicallyRegularAtFor`) of
   `ψ` at `xBar` for `vBar` and the exact dual max-formula for `d²ψ(xBar, vBar)(w)` for every
   `w : H₁` (both over `Λ(xBar, vBar)` and over `Λ(xBar, vBar) ∩ closedBall 0 τ`).
3. `proposition_3_2_iii`: twice epi-differentiability of `ψ` at `xBar` for `vBar`, derived from
   infimal parabolic regularity and parabolic epi-differentiability via diagonalization.
4. `proposition_3_2_strong_parabolicRegularity_of_surjective`: when `DF` is surjective, `ψ` also
   satisfies the stronger sequential parabolic regularity `IsParabolicallyRegularAtFor`.

All proofs use standard Lean axioms only.
-/

open Filter MeasureTheory Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

public section

namespace Papers.arxiv_2109_03399

/-! ### Private EReal, Sequence, and Quadratic Expansion Helpers -/

section PrivateHelpers

private lemma ereal_limsup_mono {α : Type*} {l : Filter α} {u v : α → EReal}
    (h : u ≤ᶠ[l] v) : Filter.limsup u l ≤ Filter.limsup v l := by
  rw [limsup_eq, limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (hb.and h).mono fun _ ⟨h₁, h₂⟩ ↦ h₂.trans h₁

private lemma ereal_liminf_le_liminf_comp {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.liminf g l' ≤ Filter.liminf (fun x ↦ g (Φ x)) l := by
  rw [liminf_eq, liminf_eq]; exact sSup_le_sSup fun _ ha ↦ hΦ.eventually ha

private lemma ereal_add_neg_coe_cancel (r : ℝ) (x : EReal) :
    x + (r : EReal) + ((-r : ℝ) : EReal) = x := by
  cases x with
  | bot | top => simp
  | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma ereal_sub_add_coe_cancel (r : ℝ) (x : EReal) :
    x + ((-r : ℝ) : EReal) + (r : EReal) = x := by
  simpa [neg_neg] using ereal_add_neg_coe_cancel (-r) x

private lemma ereal_pos_mul_add_coe {c : ℝ} (hc : 0 < c) (x : EReal) (r : ℝ) :
    (c : EReal) * (x + (r : EReal)) = (c : EReal) * x + ((c * r : ℝ) : EReal) := by
  have hp : (0 : EReal) < (c : EReal) := EReal.coe_pos.2 hc
  cases x with
  | bot => rw [EReal.bot_add _, EReal.mul_bot_of_pos hp, EReal.bot_add _]
  | top => rw [EReal.top_add_coe, EReal.mul_top_of_pos hp, EReal.top_add_coe]
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring

private lemma ereal_le_of_forall_pos_add {L R : EReal} {c : ℝ}
    (hε : ∀ ε > (0 : ℝ), L ≤ R + ((c + ε : ℝ) : EReal)) : L ≤ R + (c : EReal) := by
  cases R with
  | top => simp
  | bot => have h1 := hε 1 zero_lt_one; rw [EReal.bot_add _] at h1; simpa using h1
  | coe a =>
    rw [← EReal.coe_add]
    cases L with
    | bot => exact bot_le
    | top =>
      have h1 := hε 1 zero_lt_one; rw [← EReal.coe_add] at h1
      exact ((EReal.coe_lt_top _).not_ge h1).elim
    | coe b =>
      rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hεp ↦ ?_
      have h1 := hε ε hεp; rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith

private lemma ereal_le_of_forall_pos_sub {L R : EReal} {c : ℝ}
    (hε : ∀ ε > (0 : ℝ), L + ((c - ε : ℝ) : EReal) ≤ R) : L + (c : EReal) ≤ R := by
  have h1 : L ≤ R + ((-c : ℝ) : EReal) := ereal_le_of_forall_pos_add fun ε hεp ↦ by
    have h2 := add_le_add_left (hε ε hεp) ((-(c - ε) : ℝ) : EReal)
    rw [ereal_add_neg_coe_cancel] at h2
    simpa [sub_eq_add_neg, add_comm] using h2
  have h2 := add_le_add_left h1 (c : EReal)
  rwa [ereal_sub_add_coe_cancel] at h2

private lemma ereal_liminf_add_tendsto_coe_le {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.liminf u l + (c : EReal) ≤ Filter.liminf (fun x ↦ u x + (v x : EReal)) l :=
  ereal_le_of_forall_pos_sub fun ε hε ↦ by
    have hsub : Filter.liminf u l ≤
        Filter.liminf (fun x ↦ u x + (v x : EReal)) l + ((-(c - ε) : ℝ) : EReal) := by
      rw [liminf_eq, sSup_le_iff]; intro a ha
      have h1 : a + ((c - ε : ℝ) : EReal) ≤ Filter.liminf (fun x ↦ u x + (v x : EReal)) l := by
        rw [liminf_eq]; refine le_sSup ?_
        filter_upwards [ha, hv.eventually (Ioi_mem_nhds (show c - ε < c by linarith))] with x hxa hx
        exact add_le_add hxa (EReal.coe_le_coe_iff.2 hx.le)
      have h2 := add_le_add_left h1 ((-(c - ε) : ℝ) : EReal)
      rwa [ereal_add_neg_coe_cancel] at h2
    have h3 := add_le_add_left hsub ((c - ε : ℝ) : EReal)
    rwa [ereal_sub_add_coe_cancel] at h3

private lemma ereal_limsup_add_tendsto_coe_le {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.limsup (fun x ↦ u x + (v x : EReal)) l ≤ Filter.limsup u l + (c : EReal) :=
  ereal_le_of_forall_pos_add fun ε hε ↦ by
    have hsub : Filter.limsup (fun x ↦ u x + (v x : EReal)) l + ((-(c + ε) : ℝ) : EReal) ≤
        Filter.limsup u l := by
      nth_rw 2 [limsup_eq]; rw [le_sInf_iff]; intro b hb
      have h1 : Filter.limsup (fun x ↦ u x + (v x : EReal)) l ≤ b + ((c + ε : ℝ) : EReal) := by
        rw [limsup_eq]; refine sInf_le ?_
        filter_upwards [hb, hv.eventually (Iio_mem_nhds (show c < c + ε by linarith))] with x hxb hx
        exact add_le_add hxb (EReal.coe_le_coe_iff.2 hx.le)
      have h2 := add_le_add_left h1 ((-(c + ε) : ℝ) : EReal)
      rwa [ereal_add_neg_coe_cancel] at h2
    have h3 := add_le_add_left hsub ((c + ε : ℝ) : EReal)
    rwa [ereal_sub_add_coe_cancel] at h3

private lemma tendsto_nhdsGT_zero {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht_zero : Tendsto t atTop (𝓝 0)) : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Ioi (0 : ℝ)) _ ht_zero
    (Filter.Eventually.of_forall ht_pos)

private lemma tendsto_nhdsGT_prod_nhds {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {g : ℝ × E → F} {z : E} {y : F} (hg : Continuous g) (hy : g (0, z) = y) :
    Tendsto g (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 y) :=
  (hy ▸ hg.tendsto (0, z)).mono_left
    (by rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl)

private lemma parabolic_scale_cancel {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℝ} (ht : t ≠ 0) (v : E) : ((1 / 2) * t ^ 2) • ((2 / t ^ 2) • v) = v := by
  rw [smul_smul, show ((1 / 2) * t ^ 2) * (2 / t ^ 2) = 1 by field_simp [ht], one_smul]

end PrivateHelpers

/-! ### Perturbation Duality, Calmness, and Proposition 3.2 -/

section Proposition32

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private lemma convex_epigraph_perturbation {h : H₂ → EReal}
    (hh_conv : Convex ℝ (epigraph h)) (DF : H₁ →L[ℝ] H₂) (vBar : H₁) (c : H₂) :
    Convex ℝ (epigraph (fun u : H₂ ↦
      ⨅ z : H₁, (((-(⟪z, vBar⟫_ℝ) : ℝ) : EReal) + h (DF z + c - u)))) := by
  let p : H₂ → EReal := fun u ↦ ⨅ z : H₁, (((-(⟪z, vBar⟫_ℝ) : ℝ) : EReal) + h (DF z + c - u))
  change Convex ℝ (epigraph p)
  rintro ⟨u₁, r₁⟩ hr₁ ⟨u₂, r₂⟩ hr₂ a b ha hb hab
  rw [epigraph_def] at hr₁ hr₂ ⊢
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr₁ hr₂ ⊢
  refine (ereal_le_of_forall_pos_add (L := p (a • u₁ + b • u₂))
    (R := ((a * r₁ + b * r₂ : ℝ) : EReal)) (c := 0) fun ε hε ↦ ?_).trans_eq (by simp)
  obtain ⟨z₁, hz₁⟩ :=
    iInf_lt_iff.mp (hr₁.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₁ hε)))
  obtain ⟨z₂, hz₂⟩ :=
    iInf_lt_iff.mp (hr₂.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₂ hε)))
  have hepi₁ : (DF z₁ + c - u₁, r₁ + ε + ⟪z₁, vBar⟫_ℝ) ∈ epigraph h := by
    rw [epigraph_def]; simp only [Set.mem_ofPred_eq]
    have h1 := add_le_add_left hz₁.le ((⟪z₁, vBar⟫_ℝ : ℝ) : EReal)
    rwa [add_comm ((-(⟪z₁, vBar⟫_ℝ) : ℝ) : EReal), ereal_sub_add_coe_cancel, ← EReal.coe_add] at h1
  have hepi₂ : (DF z₂ + c - u₂, r₂ + ε + ⟪z₂, vBar⟫_ℝ) ∈ epigraph h := by
    rw [epigraph_def]; simp only [Set.mem_ofPred_eq]
    have h2 := add_le_add_left hz₂.le ((⟪z₂, vBar⟫_ℝ : ℝ) : EReal)
    rwa [add_comm ((-(⟪z₂, vBar⟫_ℝ) : ℝ) : EReal), ereal_sub_add_coe_cancel, ← EReal.coe_add] at h2
  have hmid := hh_conv hepi₁ hepi₂ ha hb hab
  rw [epigraph_def] at hmid
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmid
  have harg : a • (DF z₁ + c - u₁) + b • (DF z₂ + c - u₂) =
      DF (a • z₁ + b • z₂) + c - (a • u₁ + b • u₂) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub, smul_add, smul_add]
    have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
    calc a • DF z₁ + a • c - a • u₁ + (b • DF z₂ + b • c - b • u₂)
        = (a • DF z₁ + b • DF z₂) + (a • c + b • c) - (a • u₁ + b • u₂) := by abel
      _ = a • DF z₁ + b • DF z₂ + c - (a • u₁ + b • u₂) := by rw [hc]
  have hrhs : a * (r₁ + ε + ⟪z₁, vBar⟫_ℝ) + b * (r₂ + ε + ⟪z₂, vBar⟫_ℝ) =
      a * r₁ + b * r₂ + ε + ⟪a • z₁ + b • z₂, vBar⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hε' : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
    linarith
  rw [harg, hrhs] at hmid
  refine (iInf_le _ (a • z₁ + b • z₂)).trans ?_
  have hadd := add_le_add_right hmid (((-(⟪a • z₁ + b • z₂, vBar⟫_ℝ) : ℝ) : EReal))
  rw [← EReal.coe_add, show -⟪a • z₁ + b • z₂, vBar⟫_ℝ +
    (a * r₁ + b * r₂ + ε + ⟪a • z₁ + b • z₂, vBar⟫_ℝ) = a * r₁ + b * r₂ + (0 + ε) by ring] at hadd
  simpa [EReal.coe_add] using hadd

variable [FiniteDimensional ℝ H₁] [MeasureSpace H₁] [FiniteDimensional ℝ H₂]
  {ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar vBar : H₁}
  {DF : H₁ →L[ℝ] H₂} {H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂} {ℓ κ : ℝ}

private lemma isCompositeRep_val_eq (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) :
    ψ xBar = g (F xBar) := by
  rcases isCompositeRep_iff.mp hrep with ⟨_, _, ⟨O, hO, hOF⟩, _⟩
  exact hOF xBar (mem_of_mem_nhds hO)

private lemma isCompositeRep_isClosedConvexProper (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) :
    NonsmoothOptimization.IsClosedConvexProper g := by
  rcases isCompositeRep_iff.mp hrep with ⟨_, _, _, _, hg_bot, hg_ne, hg_lsc, hg_conv, _⟩
  rw [NonsmoothOptimization.isClosedConvexProper_iff]
  exact ⟨TauCeti.isProper_iff.mpr ⟨hg_bot, hg_ne⟩, hg_lsc, by simpa [epigraph_def] using hg_conv⟩

private lemma mem_proximalSubdiff_g_of_mem_lagrangeMultipliers
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) {y : H₂}
    (hy : y ∈ lagrangeMultipliers g F xBar DF vBar) :
    y ∈ proximalSubdiff g (F xBar) := by
  have hsub := NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper
    (isCompositeRep_isClosedConvexProper hrep) (F xBar)
  exact convex_subdiff_subset_proximalSubdiff g (F xBar)
    (hsub ▸ (mem_lagrangeMultipliers_iff.mp hy).1)

private lemma secondSubderiv_g_nonneg_of_mem_lagrangeMultipliers
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) {y : H₂}
    (hy : y ∈ lagrangeMultipliers g F xBar DF vBar) (u : H₂) :
    (0 : EReal) ≤ secondSubderiv g (F xBar) y u := by
  have hsub := NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper
    (isCompositeRep_isClosedConvexProper hrep) (F xBar)
  have hmem : y ∈ TauCeti.subdifferential (innerₗ H₂) g (F xBar) :=
    hsub ▸ (mem_lagrangeMultipliers_iff.mp hy).1
  rw [TauCeti.mem_subdifferential_iff] at hmem
  have hq := quadratic_lower_le_secondSubderiv (f := g) (xBar := F xBar) (v := y) (c := 0) (γ := 1)
    one_pos (fun z _ ↦ by
      have hz := hmem.2.2 z; rw [innerₗ_apply_apply, real_inner_comm] at hz
      simpa [EReal.coe_add, EReal.coe_toReal hmem.2.1 hmem.1] using hz) u
  simpa using hq

variable [BorelSpace H₁]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H₁)]

private lemma quadraticExpansion_parabolic
    (hF : IsExtendedTwiceDiffAtVec F xBar DF H₂F) (w z : H₁) :
    Tendsto (fun p : ℝ × H₁ ↦
        (2 / p.1 ^ 2) • (F (xBar + p.1 • w + ((1 / 2) * p.1 ^ 2) • p.2) - F xBar - p.1 • DF w))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 (DF z + H₂F w w)) := by
  let h : ℝ × H₁ → H₁ := fun p ↦ p.1 • w + ((1 / 2) * p.1 ^ 2) • p.2
  have harg : Tendsto (fun p : ℝ × H₁ ↦ xBar + h p) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 xBar) :=
    tendsto_nhdsGT_prod_nhds (by dsimp only [h]; fun_prop) (by simp [h])
  have hrem_tend : Tendsto (fun p : ℝ × H₁ ↦
      (2 / p.1 ^ 2) • (F (xBar + h p) - F xBar - DF (h p) - (1 / 2 : ℝ) • H₂F (h p) (h p)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let C : ℝ := ‖w‖ + ‖z‖ + 2
    have hC_pos : 0 < C := by positivity
    have hc : 0 < ε / (4 * C ^ 2) := div_pos hε (by positivity)
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Metric.ball_mem_nhds z one_pos),
      harg.eventually (Asymptotics.isLittleO_iff.mp hF.quadraticExpansion hc)] with p
      ⟨⟨ht0, ht1⟩, hz1⟩ hle
    have hz_norm : ‖p.2‖ ≤ ‖z‖ + 1 := by
      have : ‖p.2 - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz1
      linarith [norm_sub_norm_le p.2 z]
    have hh_norm : ‖h p‖ ≤ p.1 * C := by
      have htri := norm_add_le (p.1 • w) (((1 / 2) * p.1 ^ 2) • p.2)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0.le,
        Real.norm_of_nonneg (by positivity)] at htri
      have hsq_le : (1 / 2 : ℝ) * p.1 ^ 2 ≤ p.1 := by nlinarith
      dsimp only [h, C]; nlinarith [mul_le_mul hsq_le hz_norm (norm_nonneg p.2) ht0.le]
    rw [add_sub_cancel_left, Real.norm_of_nonneg (sq_nonneg _)] at hle
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / p.1 ^ 2)]
    have hsq : ‖h p‖ ^ 2 ≤ (p.1 * C) ^ 2 := by nlinarith [norm_nonneg (h p)]
    have hbd := (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 / p.1 ^ 2)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hc.le) (by positivity))
    have heq : (2 / p.1 ^ 2) * (ε / (4 * C ^ 2) * (p.1 * C) ^ 2) = ε / 2 := by
      field_simp [ht0.ne', hC_pos.ne']; ring
    linarith
  have hmain : Tendsto (fun p : ℝ × H₁ ↦
      DF p.2 + H₂F w w + ((1 / 2) * p.1) • (H₂F w p.2 + H₂F p.2 w) +
        ((1 / 4) * p.1 ^ 2) • H₂F p.2 p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 (DF z + H₂F w w)) := by
    have h1 : Continuous (fun p : ℝ × H₁ ↦ H₂F p.2 w) :=
      ((ContinuousLinearMap.apply ℝ H₂ w).comp H₂F).continuous.comp continuous_snd
    have h2 : Continuous (fun p : ℝ × H₁ ↦ H₂F p.2 p.2) :=
      (isBoundedBilinearMap_apply.continuous.comp ((H₂F.continuous).prodMk continuous_id)).comp
        continuous_snd
    exact tendsto_nhdsGT_prod_nhds (by fun_prop) (by simp)
  have hsum : Tendsto (fun p : ℝ × H₁ ↦
      (2 / p.1 ^ 2) • (F (xBar + h p) - F xBar - DF (h p) - (1 / 2 : ℝ) • H₂F (h p) (h p)) +
      (DF p.2 + H₂F w w + ((1 / 2) * p.1) • (H₂F w p.2 + H₂F p.2 w) +
        ((1 / 4) * p.1 ^ 2) • H₂F p.2 p.2))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 (DF z + H₂F w w)) := by simpa using hrem_tend.add hmain
  refine hsum.congr' ?_
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p ⟨ht, _⟩
  have ht0 : p.1 ≠ 0 := (show (0 : ℝ) < p.1 from ht).ne'
  rw [show xBar + p.1 • w + ((1 / 2) * p.1 ^ 2) • p.2 = xBar + h p by dsimp only [h]; abel]
  have hDFh : (2 / p.1 ^ 2) • (DF (h p) - p.1 • DF w) = DF p.2 := by
    dsimp only [h]
    rw [map_add, map_smul, map_smul, add_sub_cancel_left, smul_smul,
      show (2 / p.1 ^ 2) * ((1 / 2) * p.1 ^ 2) = 1 by field_simp [ht0], one_smul]
  have hH₂h : (2 / p.1 ^ 2) • ((1 / 2 : ℝ) • H₂F (h p) (h p)) =
      H₂F w w + ((1 / 2) * p.1) • (H₂F w p.2 + H₂F p.2 w) +
        ((1 / 4) * p.1 ^ 2) • H₂F p.2 p.2 := by
    dsimp only [h]
    rw [smul_smul, show (2 / p.1 ^ 2) * (1 / 2) = (p.1 ^ 2)⁻¹ by field_simp [ht0]]
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]
    rw [show (p.1 ^ 2)⁻¹ * (p.1 * p.1) = 1 by field_simp [ht0],
      show (p.1 ^ 2)⁻¹ * (p.1 * ((1 / 2) * p.1 ^ 2)) = (1 / 2) * p.1 by field_simp [ht0],
      show (p.1 ^ 2)⁻¹ * (((1 / 2) * p.1 ^ 2) * p.1) = (1 / 2) * p.1 by field_simp [ht0],
      show (p.1 ^ 2)⁻¹ * (((1 / 2) * p.1 ^ 2) * ((1 / 2) * p.1 ^ 2)) = (1 / 4) * p.1 ^ 2 by
        field_simp [ht0]; ring, one_smul]; abel
  have hrearr : (2 / p.1 ^ 2) • (F (xBar + h p) - F xBar - p.1 • DF w) =
      (2 / p.1 ^ 2) • (F (xBar + h p) - F xBar - DF (h p) - (1 / 2 : ℝ) • H₂F (h p) (h p)) +
      (2 / p.1 ^ 2) • (DF (h p) - p.1 • DF w) +
      (2 / p.1 ^ 2) • ((1 / 2 : ℝ) • H₂F (h p) (h p)) := by
    rw [← smul_add, ← smul_add]; congr 1; abel
  rw [hrearr, hDFh, hH₂h]; abel

private lemma quadraticExpansion_secondOrder
    (hF : IsExtendedTwiceDiffAtVec F xBar DF H₂F) (w : H₁) :
    Tendsto (fun p : ℝ × H₁ ↦
        (2 / p.1 ^ 2) • (F (xBar + p.1 • p.2) - F xBar - p.1 • DF p.2))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 (H₂F w w)) := by
  have harg : Tendsto (fun p : ℝ × H₁ ↦ xBar + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 xBar) :=
    tendsto_nhdsGT_prod_nhds (by fun_prop) (by simp)
  have hrem_tend : Tendsto (fun p : ℝ × H₁ ↦
      (2 / p.1 ^ 2) • (F (xBar + p.1 • p.2) - F xBar - DF (p.1 • p.2) -
        (1 / 2 : ℝ) • H₂F (p.1 • p.2) (p.1 • p.2)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let C : ℝ := ‖w‖ + 1
    have hC_pos : 0 < C := by positivity
    have hc : 0 < ε / (4 * C ^ 2) := div_pos hε (by positivity)
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (Metric.ball_mem_nhds w one_pos),
      harg.eventually (Asymptotics.isLittleO_iff.mp hF.quadraticExpansion hc)] with p ⟨ht0, hw1⟩ hle
    have htp : (0 : ℝ) < p.1 := ht0
    have h2pos : (0 : ℝ) ≤ 2 / p.1 ^ 2 := by positivity
    have hw_norm : ‖p.2‖ ≤ C := by
      have : ‖p.2 - w‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw1
      dsimp only [C]; linarith [norm_sub_norm_le p.2 w]
    rw [add_sub_cancel_left, Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg htp.le] at hle
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg h2pos]
    have hsq : (p.1 * ‖p.2‖) ^ 2 ≤ (p.1 * C) ^ 2 := by gcongr
    have hbd := (mul_le_mul_of_nonneg_left hle h2pos).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hc.le) h2pos)
    have heq : (2 / p.1 ^ 2) * (ε / (4 * C ^ 2) * (p.1 * C) ^ 2) = ε / 2 := by
      field_simp [htp.ne', hC_pos.ne']; ring
    linarith
  have hmain : Tendsto (fun p : ℝ × H₁ ↦ H₂F p.2 p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 (H₂F w w)) :=
    tendsto_nhdsGT_prod_nhds
      ((isBoundedBilinearMap_apply.continuous.comp ((H₂F.continuous).prodMk continuous_id)).comp
        continuous_snd) rfl
  have hsum : Tendsto (fun p : ℝ × H₁ ↦
      (2 / p.1 ^ 2) • (F (xBar + p.1 • p.2) - F xBar - DF (p.1 • p.2) -
        (1 / 2 : ℝ) • H₂F (p.1 • p.2) (p.1 • p.2)) + H₂F p.2 p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 (H₂F w w)) := by simpa only [zero_add] using hrem_tend.add hmain
  refine hsum.congr' ?_
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p ⟨ht, _⟩
  have ht0 : p.1 ≠ 0 := (show (0 : ℝ) < p.1 from ht).ne'
  have hH₂ : (2 / p.1 ^ 2) • ((1 / 2 : ℝ) • H₂F (p.1 • p.2) (p.1 • p.2)) = H₂F p.2 p.2 := by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul]
    rw [show (2 / p.1 ^ 2) * ((1 / 2) * (p.1 * p.1)) = 1 by field_simp [ht0], one_smul]
  rw [← hH₂, ← smul_add, map_smul]; congr 1; abel

private lemma mem_criticalCone_g_iff_of_mem_lagrangeMultipliers
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) (hmsqc : SatisfiesMSQC ψ g F xBar) {y : H₂}
    (hy : y ∈ lagrangeMultipliers g F xBar DF vBar) (w : H₁) :
    DF w ∈ criticalCone g (F xBar) y ↔ w ∈ criticalCone ψ xBar vBar := by
  rw [mem_criticalCone_iff, mem_criticalCone_iff, ← proposition_3_1_subderiv hrep hmsqc w,
    ← ContinuousLinearMap.adjoint_inner_left, (mem_lagrangeMultipliers_iff.mp hy).2]

private lemma mem_posTangentCone_of_mem_criticalCone
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) (hmsqc : SatisfiesMSQC ψ g F xBar)
    {w : H₁} (hw : w ∈ criticalCone ψ xBar vBar) :
    w ∈ posTangentConeAt {x | ψ x ≠ ⊤} xBar := by
  rw [proposition_3_1_tangentCone hrep hmsqc]
  have hval := isCompositeRep_val_eq hrep
  rcases isCompositeRep_iff.mp hrep with ⟨_, hψ_top, _, _, hg_bot, _, _, _, hlip⟩
  rcases isRelativelyLipschitzAt_iff.mp hlip with ⟨hℓ, V, hV, hg_lip⟩
  have hglip : ∃ V ∈ 𝓝 (F xBar), (∀ y ∈ V, g y ≠ ⊥) ∧ ∃ ℓ' ≥ (0 : ℝ),
      ∀ y₁ ∈ {y | g y ≠ ⊤} ∩ V, ∀ y₂ ∈ {y | g y ≠ ⊤} ∩ V,
        |(g y₁).toReal - (g y₂).toReal| ≤ ℓ' * ‖y₁ - y₂‖ :=
    ⟨V, hV, fun y _ ↦ hg_bot y, ℓ, hℓ, hg_lip⟩
  rw [Set.mem_ofPred_eq, ← dom_subderiv_eq_posTangentConeAt_dom (hval ▸ hψ_top) hglip,
    Set.mem_ofPred_eq, ← proposition_3_1_subderiv hrep hmsqc w, mem_criticalCone_iff.mp hw]
  exact EReal.coe_ne_top _

private lemma perturbation_calmness
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF vBar κ)
    {w : H₁} (hw : w ∈ criticalCone ψ xBar vBar)
    (hped_g : IsParabolicallyEpiDiffAtFor g (F xBar) (DF w))
    (hh_bot : ∀ q : H₂, parabolicSubderiv g (F xBar) (DF w) q ≠ ⊥) (u : H₂) :
    primalSecondOrderVal g F xBar DF H₂F vBar w ≤
      (⨅ z : H₁, (((-(⟪z, vBar⟫_ℝ) : ℝ) : EReal) +
        parabolicSubderiv g (F xBar) (DF w) (DF z + H₂F w w - u))) +
      ((dualBoundTau DF vBar κ ℓ * ‖u‖ : ℝ) : EReal) := by
  have hbasic' := satisfiesBasicAssumptions_iff.mp hbasic
  have hmsqc : SatisfiesMSQC ψ g F xBar := satisfiesMSQC_iff.mpr ⟨κ, hbasic'.1⟩
  have hw_tan : w ∈ posTangentConeAt {x | ψ x ≠ ⊤} xBar :=
    mem_posTangentCone_of_mem_criticalCone hrep hmsqc hw
  have hval : ψ xBar = g (F xBar) := isCompositeRep_val_eq hrep
  have hsub_eq : subderiv ψ xBar w = subderiv g (F xBar) (DF w) :=
    proposition_3_1_subderiv hrep hmsqc w
  have hpara_eq : ∀ z : H₁,
      parabolicSubderiv ψ xBar w z = parabolicSubderiv g (F xBar) (DF w) (DF z + H₂F w w) :=
    fun z ↦ proposition_3_1_ii hrep hmsqc hw_tan hped_g z
  rcases isCompositeRep_iff.mp hrep with ⟨_, hψ_top, ⟨O, hO, hOF⟩, hF, hg_bot, _, _, _, hlip⟩
  rcases isRelativelyLipschitzAt_iff.mp hlip with ⟨hℓ, V, hV, hg_lip⟩
  rcases satisfiesMSQCWith_iff.mp hbasic'.1 with ⟨hκ, _, _, U_msqc, hU_msqc, hmsqc_le⟩
  obtain ⟨K, U_F, hU_F, hF_lip⟩ := hF.exists_lipschitzOnWith
  have hF_cont : ContinuousAt F xBar := hF_lip.continuousOn.continuousAt hU_F
  set τ : ℝ := dualBoundTau DF vBar κ ℓ
  suffices hstep : ∀ z : H₁, primalSecondOrderVal g F xBar DF H₂F vBar w ≤
      ((-(⟪z, vBar⟫_ℝ) : ℝ) : EReal) +
        parabolicSubderiv g (F xBar) (DF w) (DF z + H₂F w w - u) + ((τ * ‖u‖ : ℝ) : EReal) by
    have hle : primalSecondOrderVal g F xBar DF H₂F vBar w + ((-(τ * ‖u‖) : ℝ) : EReal) ≤
        ⨅ z : H₁, (((-(⟪z, vBar⟫_ℝ) : ℝ) : EReal) +
          parabolicSubderiv g (F xBar) (DF w) (DF z + H₂F w w - u)) := by
      refine le_iInf fun z ↦ ?_
      have h1 := add_le_add_left (hstep z) ((-(τ * ‖u‖) : ℝ) : EReal)
      rwa [ereal_add_neg_coe_cancel] at h1
    have h2 := add_le_add_left hle ((τ * ‖u‖ : ℝ) : EReal)
    rwa [ereal_sub_add_coe_cancel] at h2
  intro z
  set q : H₂ := DF z + H₂F w w - u
  by_cases hq_top : parabolicSubderiv g (F xBar) (DF w) q = ⊤
  · rw [hq_top, EReal.coe_add_top, EReal.top_add_coe]; exact le_top
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
  have ht_zero : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht_nhds : Tendsto t atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsGT_zero ht_pos ht_zero
  obtain ⟨qSeq, hqSeq_tend, hqSeq_val⟩ :=
    (isParabolicallyEpiDiffAtFor_iff.mp hped_g).2.2.2.2.2 q t ht_pos ht_zero
  let ySeq : ℕ → H₂ := fun k ↦ F xBar + t k • DF w + ((1 / 2) * (t k) ^ 2) • qSeq k
  let xSeq : ℕ → H₁ := fun k ↦ xBar + t k • w + ((1 / 2) * (t k) ^ 2) • z
  have hqy : ∀ k, (2 / (t k) ^ 2) • (ySeq k - F xBar - t k • DF w) = qSeq k := fun k ↦ by
    dsimp only [ySeq]
    rw [show F xBar + t k • DF w + ((1 / 2) * (t k) ^ 2) • qSeq k - F xBar - t k • DF w =
      ((1 / 2) * (t k) ^ 2) • qSeq k by abel, smul_smul,
      show (2 / (t k) ^ 2) * ((1 / 2) * (t k) ^ 2) = 1 by field_simp [(ht_pos k).ne'], one_smul]
  have hy_dom_ev : ∀ᶠ k in atTop, g (ySeq k) ≠ ⊤ := by
    filter_upwards [hqSeq_val.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr hq_top))] with k hk
    intro hgy
    have htop : parabolicDiffQuotient g (F xBar) (DF w) (t k) (qSeq k) = ⊤ := by
      rw [parabolicDiffQuotient_apply]
      change ((2 / (t k) ^ 2 : ℝ) : EReal) * (g (ySeq k) + _) = ⊤
      rw [hgy, EReal.top_add_coe,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by have := ht_pos k; positivity))]
    exact hk.ne htop
  have hFx_y_tend : Tendsto (fun k ↦ (2 / (t k) ^ 2) • (F (xSeq k) - ySeq k)) atTop (𝓝 u) := by
    have hsub_t := ((quadraticExpansion_parabolic hF w z).comp
      (ht_nhds.prodMk tendsto_const_nhds)).sub hqSeq_tend
    rw [show DF z + H₂F w w - q = u by dsimp only [q]; abel] at hsub_t
    refine hsub_t.congr fun k ↦ ?_
    dsimp only [Function.comp_def]; conv_lhs => rw [← hqy k]
    rw [← smul_sub]; dsimp only [xSeq]; congr 1; abel
  choose xTilde hxTilde_dom hxTilde_dist using fun k ↦
    (Metric.infDist_lt_iff ⟨xBar, hψ_top⟩).1 (lt_add_of_pos_right
      (Metric.infDist (xSeq k) {x' : H₁ | ψ x' ≠ ⊤}) (pow_pos (ht_pos k) 3))
  let zSeq : ℕ → H₁ := fun k ↦ z + (2 / (t k) ^ 2) • (xTilde k - xSeq k)
  have hxTilde_eq : ∀ k, xBar + t k • w + ((1 / 2) * (t k) ^ 2) • zSeq k = xTilde k := fun k ↦ by
    dsimp only [zSeq, xSeq]
    rw [smul_add, parabolic_scale_cancel (ht_pos k).ne']; abel
  have hxSeq_tend : Tendsto xSeq atTop (𝓝 xBar) := by
    simpa [xSeq] using (tendsto_const_nhds.add (ht_zero.smul_const w)).add
      (((ht_zero.pow 2).const_mul (1 / 2 : ℝ)).smul_const z)
  have hnorm_rhs_tend : Tendsto (fun k ↦ κ * ((2 / (t k) ^ 2) * ‖F (xSeq k) - ySeq k‖) + 2 * t k)
      atTop (𝓝 (κ * ‖u‖)) := by
    have hnorm : Tendsto (fun k ↦ (2 / (t k) ^ 2) * ‖F (xSeq k) - ySeq k‖) atTop (𝓝 ‖u‖) :=
      hFx_y_tend.norm.congr fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by have := ht_pos k; positivity)]
    simpa using (hnorm.const_mul κ).add (ht_zero.const_mul (2 : ℝ))
  have hzSeq_bound_ev : ∀ᶠ k in atTop,
      ‖zSeq k - z‖ ≤ κ * ((2 / (t k) ^ 2) * ‖F (xSeq k) - ySeq k‖) + 2 * t k := by
    filter_upwards [hxSeq_tend.eventually hU_msqc, hy_dom_ev] with k hkU hgy
    have ht0 : 0 < t k := ht_pos k
    have hd_g : Metric.infDist (F (xSeq k)) {y' | g y' ≠ ⊤} ≤ ‖F (xSeq k) - ySeq k‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (s := {y' | g y' ≠ ⊤}) hgy
    have hinf := (hmsqc_le _ hkU).trans (mul_le_mul_of_nonneg_left hd_g hκ)
    have hxd : ‖xTilde k - xSeq k‖ ≤ κ * ‖F (xSeq k) - ySeq k‖ + (t k) ^ 3 := by
      have hlt := hxTilde_dist k; rw [dist_eq_norm, norm_sub_rev] at hlt; linarith
    dsimp only [zSeq]
    rw [add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (t k) ^ 2)]
    exact (mul_le_mul_of_nonneg_left hxd (by positivity)).trans_eq (by field_simp [ht0.ne'])
  have hball_ev : ∀ᶠ k in atTop, ‖zSeq k - z‖ ≤ κ * ‖u‖ + 1 := by
    filter_upwards [hzSeq_bound_ev, hnorm_rhs_tend.eventually (Iio_mem_nhds (lt_add_one _))] with
      k hk1 hk2
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hball_ev
  obtain ⟨zTilde, _, φ, hφ_mono, hzTilde_tend⟩ :=
    (isCompact_closedBall z (κ * ‖u‖ + 1)).tendsto_subseq fun k ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  let σ : ℕ → ℕ := fun k ↦ φ k + N₀
  have hzTilde_tend' : Tendsto (fun k ↦ zSeq (σ k)) atTop (𝓝 zTilde) := hzTilde_tend
  have hσ_top : Tendsto σ atTop atTop := (tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop
  have hzTilde_norm : ‖zTilde - z‖ ≤ κ * ‖u‖ :=
    le_of_tendsto_of_tendsto (hzTilde_tend'.sub tendsto_const_nhds).norm
      (hnorm_rhs_tend.comp hσ_top) (hσ_top.eventually hzSeq_bound_ev)
  have hFxTilde_y_tend : Tendsto (fun k ↦ (2 / (t (σ k)) ^ 2) • (F (xTilde (σ k)) - ySeq (σ k)))
      atTop (𝓝 (DF (zTilde - z) + u)) := by
    have hsub_t := ((quadraticExpansion_parabolic hF w zTilde).comp
      ((ht_nhds.comp hσ_top).prodMk hzTilde_tend')).sub (hqSeq_tend.comp hσ_top)
    rw [show DF zTilde + H₂F w w - q = DF (zTilde - z) + u by
      dsimp only [q]; rw [map_sub]; abel] at hsub_t
    refine hsub_t.congr fun k ↦ ?_
    dsimp only [Function.comp_def]; rw [hxTilde_eq (σ k)]
    conv_lhs => rw [← hqy (σ k)]
    rw [← smul_sub]; congr 1; abel
  have hlip_err_tend : Tendsto (fun k ↦
      ℓ * ((2 / (t (σ k)) ^ 2) * ‖F (xTilde (σ k)) - ySeq (σ k)‖))
      atTop (𝓝 (ℓ * ‖DF (zTilde - z) + u‖)) := by
    have hnorm := hFxTilde_y_tend.norm.congr fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by have := ht_pos (σ k); positivity)]
    exact hnorm.const_mul ℓ
  have hxTilde_tend : Tendsto (fun k ↦ xTilde (σ k)) atTop (𝓝 xBar) := by
    have h : Tendsto (fun k ↦ xBar + t (σ k) • w + ((1 / 2) * (t (σ k)) ^ 2) • zSeq (σ k))
        atTop (𝓝 xBar) := by
      simpa using (tendsto_const_nhds.add ((ht_zero.comp hσ_top).smul_const w)).add
        ((((ht_zero.comp hσ_top).pow 2).const_mul (1 / 2 : ℝ)).smul hzTilde_tend')
    exact h.congr fun k ↦ hxTilde_eq (σ k)
  have hySeq_tend : Tendsto (fun k ↦ ySeq (σ k)) atTop (𝓝 (F xBar)) := by
    simpa [ySeq] using (tendsto_const_nhds.add ((ht_zero.comp hσ_top).smul_const (DF w))).add
      ((((ht_zero.comp hσ_top).pow 2).const_mul (1 / 2 : ℝ)).smul (hqSeq_tend.comp hσ_top))
  have hψ_le_sup : parabolicSubderiv ψ xBar w zTilde ≤
      parabolicSubderiv g (F xBar) (DF w) q + ((ℓ * ‖DF (zTilde - z) + u‖ : ℝ) : EReal) := by
    have hlim_le := (parabolicSubderiv_le_liminf_seq (f := ψ) (xBar := xBar) (w := w)
      (z := zTilde) (fun k ↦ ht_pos (σ k)) (ht_zero.comp hσ_top) hzTilde_tend').trans
      (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
    refine hlim_le.trans ?_
    have hq_sub : Tendsto (fun k ↦ parabolicDiffQuotient g (F xBar) (DF w) (t (σ k)) (qSeq (σ k)))
        atTop (𝓝 (parabolicSubderiv g (F xBar) (DF w) q)) := hqSeq_val.comp hσ_top
    have hsup_rhs : Filter.limsup (fun k ↦
        parabolicDiffQuotient g (F xBar) (DF w) (t (σ k)) (qSeq (σ k)) +
        ((ℓ * ((2 / (t (σ k)) ^ 2) * ‖F (xTilde (σ k)) - ySeq (σ k)‖) : ℝ) : EReal)) atTop ≤
        parabolicSubderiv g (F xBar) (DF w) q + ((ℓ * ‖DF (zTilde - z) + u‖ : ℝ) : EReal) := by
      refine (ereal_limsup_add_tendsto_coe_le hlip_err_tend).trans_eq ?_
      rw [hq_sub.limsup_eq]
    refine (ereal_limsup_mono ?_).trans hsup_rhs
    filter_upwards [hxTilde_tend.eventually hO, (hF_cont.tendsto.comp hxTilde_tend).eventually hV,
      hySeq_tend.eventually hV, hσ_top.eventually hy_dom_ev] with k hxO hFxV hyV hgy
    have hFx_dom : g (F (xTilde (σ k))) ≠ ⊤ := by rw [← hOF _ hxO]; exact hxTilde_dom (σ k)
    have hlip_g := (abs_le.mp (hg_lip (F (xTilde (σ k))) ⟨hFx_dom, hFxV⟩
      (ySeq (σ k)) ⟨hgy, hyV⟩)).2
    rw [parabolicDiffQuotient_apply, parabolicDiffQuotient_apply, hxTilde_eq (σ k), hOF _ hxO,
      hval, hsub_eq]
    change ((2 / (t (σ k)) ^ 2 : ℝ) : EReal) * (g (F (xTilde (σ k))) + _) ≤
      ((2 / (t (σ k)) ^ 2 : ℝ) : EReal) * (g (ySeq (σ k)) + _) + _
    rw [← EReal.coe_toReal hFx_dom (hg_bot _), ← EReal.coe_toReal hgy (hg_bot _),
      ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hpos : (0 : ℝ) ≤ 2 / (t (σ k)) ^ 2 := by have := ht_pos (σ k); positivity
    nlinarith [mul_le_mul_of_nonneg_left hlip_g hpos]
  have hnorm_comb : ℓ * ‖DF (zTilde - z) + u‖ + (-⟪zTilde - z, vBar⟫_ℝ) ≤ τ * ‖u‖ := by
    have h1 : ‖DF (zTilde - z) + u‖ ≤ ‖DF‖ * ‖zTilde - z‖ + ‖u‖ :=
      (norm_add_le _ _).trans (add_le_add_left (DF.le_opNorm _) _)
    have h2 : -⟪zTilde - z, vBar⟫_ℝ ≤ ‖zTilde - z‖ * ‖vBar‖ := by
      rw [← inner_neg_left, ← norm_neg (zTilde - z)]; exact real_inner_le_norm _ _
    have h3 : ℓ * ‖DF (zTilde - z) + u‖ ≤ ℓ * (‖DF‖ * (κ * ‖u‖) + ‖u‖) :=
      mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left hzTilde_norm (norm_nonneg DF)) _)) hℓ
    have h4 : -⟪zTilde - z, vBar⟫_ℝ ≤ κ * ‖vBar‖ * ‖u‖ :=
      h2.trans (by nlinarith [mul_le_mul_of_nonneg_right hzTilde_norm (norm_nonneg vBar)])
    dsimp only [τ]; rw [dualBoundTau_def]; linarith
  rw [primalSecondOrderVal_def]
  refine (iInf_le _ zTilde).trans ?_
  rw [primalSecondOrderObj_def, ← hpara_eq zTilde]
  have hadd := add_le_add_right hψ_le_sup (((-(⟪zTilde, vBar⟫_ℝ) : ℝ) : EReal))
  refine hadd.trans ?_
  have hinner_split : -⟪zTilde, vBar⟫_ℝ = -⟪z, vBar⟫_ℝ + (-⟪zTilde - z, vBar⟫_ℝ) := by
    rw [inner_sub_left]; ring
  cases hq_val : parabolicSubderiv g (F xBar) (DF w) q with
  | bot => exact absurd hq_val (hh_bot q)
  | top => exact absurd hq_val hq_top
  | coe r =>
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

private lemma exists_hahnBanach_multiplier {p : H₂ → EReal} {α₀ τ : ℝ}
    (hp0 : p 0 = (α₀ : EReal)) (hp_bot : ∀ u, p u ≠ ⊥)
    (hp_conv : Convex ℝ (epigraph p)) (hτ : 0 ≤ τ)
    (hcalm : ∀ u : H₂, (α₀ : EReal) ≤ p u + ((τ * ‖u‖ : ℝ) : EReal)) :
    ∃ yBar : H₂, ‖yBar‖ ≤ τ ∧ ∀ u : H₂, (α₀ : EReal) ≤ ((⟪yBar, u⟫_ℝ : ℝ) : EReal) + p u := by
  let s : Set (H₂ × ℝ) := {q | q.2 < α₀ - τ * ‖q.1‖}
  have hs_open : IsOpen s :=
    isOpen_lt continuous_snd (continuous_const.sub (continuous_const.mul continuous_fst.norm))
  have hs_conv : Convex ℝ s := by
    rintro ⟨u₁, r₁⟩ h₁ ⟨u₂, r₂⟩ h₂ a b ha hb hab
    simp only [s, Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have hnorm : ‖a • u₁ + b • u₂‖ ≤ a * ‖u₁‖ + b * ‖u₂‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hstrict : a * r₁ + b * r₂ < a * (α₀ - τ * ‖u₁‖) + b * (α₀ - τ * ‖u₂‖) := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simp [h₂]
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ ha')
          (mul_le_mul_of_nonneg_left h₂.le hb)
    have hcomb : a * (α₀ - τ * ‖u₁‖) + b * (α₀ - τ * ‖u₂‖) =
        α₀ - τ * (a * ‖u₁‖ + b * ‖u₂‖) := by
      have : a * α₀ + b * α₀ = α₀ := by rw [← add_mul, hab, one_mul]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hnorm hτ]
  have hdisj : Disjoint s (epigraph p) := by
    rw [Set.disjoint_left]
    rintro ⟨u, r⟩ hs_mem hepi_mem
    simp only [s, Set.mem_ofPred_eq] at hs_mem
    rw [epigraph_def] at hepi_mem; simp only [Set.mem_ofPred_eq] at hepi_mem
    have h1 := (hcalm u).trans (add_le_add_left hepi_mem ((τ * ‖u‖ : ℝ) : EReal))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  obtain ⟨f, c, hf_lt, hf_ge⟩ := geometric_hahn_banach_open hs_conv hs_open hp_conv hdisj
  let a : H₂ := (InnerProductSpace.toDual ℝ H₂).symm (f.comp (ContinuousLinearMap.inl ℝ H₂ ℝ))
  let β : ℝ := f (0, 1)
  have hf_eq : ∀ u r, f (u, r) = ⟪a, u⟫_ℝ + β * r := fun u r ↦ by
    have hdecomp : (u, r) = (u, 0) + r • ((0 : H₂), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm]; congr 1
    have ha_eval : (InnerProductSpace.toDual ℝ H₂) a u = f (u, 0) := by
      dsimp only [a]; rw [(InnerProductSpace.toDual ℝ H₂).apply_symm_apply]; rfl
    rw [← ha_eval, InnerProductSpace.toDual_apply_apply]
  have hc_le : c ≤ β * α₀ := by
    have h := hf_ge (0, α₀) (by rw [epigraph_def]; simp [hp0]); rw [hf_eq] at h; simpa using h
  have hβ_pos : 0 < β := by
    have h := hf_lt (0, α₀ - 1) (by simp [s]); rw [hf_eq] at h; simp at h; linarith
  have hc_eq : c = β * α₀ := by
    refine le_antisymm hc_le (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have h := hf_lt (0, α₀ - ε / β) (by simp [s, div_pos hε hβ_pos])
    rw [hf_eq, inner_zero_right, zero_add,
      show β * (α₀ - ε / β) = β * α₀ - ε by field_simp [hβ_pos.ne']] at h
    linarith
  let yBar : H₂ := β⁻¹ • a
  have hyBar_inner : ∀ u, ⟪yBar, u⟫_ℝ = β⁻¹ * ⟪a, u⟫_ℝ := fun u ↦ by
    dsimp only [yBar]; rw [real_inner_smul_left]
  refine ⟨yBar, ?_, fun u ↦ ?_⟩
  · have hlin : ∀ u : H₂, ⟪yBar, u⟫_ℝ ≤ τ * ‖u‖ := fun u ↦
      le_of_forall_pos_le_add fun ε hε ↦ by
        have h := hf_lt (u, α₀ - τ * ‖u‖ - ε) (by simp [s]; linarith)
        rw [hf_eq, hc_eq] at h
        have hmul := mul_lt_mul_of_pos_left h (inv_pos.mpr hβ_pos)
        rw [hyBar_inner]
        have h1 : β⁻¹ * (⟪a, u⟫_ℝ + β * (α₀ - τ * ‖u‖ - ε)) =
            β⁻¹ * ⟪a, u⟫_ℝ + (α₀ - τ * ‖u‖ - ε) := by field_simp [hβ_pos.ne']
        have h2 : β⁻¹ * (β * α₀) = α₀ := by field_simp [hβ_pos.ne']
        linarith
    by_cases hy0 : yBar = 0
    · simpa [hy0] using hτ
    have hsq := hlin yBar; rw [real_inner_self_eq_norm_sq] at hsq
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) (norm_pos_iff.mpr hy0)
  · by_cases hpu : p u = ⊤
    · rw [hpu, EReal.coe_add_top]; exact le_top
    have h := hf_ge (u, (p u).toReal) (by rw [epigraph_def]; simp [EReal.coe_toReal hpu (hp_bot u)])
    rw [hf_eq, hc_eq] at h
    have hmul := mul_le_mul_of_nonneg_left h (inv_pos.mpr hβ_pos).le
    rw [← EReal.coe_toReal hpu (hp_bot u), ← EReal.coe_add, EReal.coe_le_coe_iff, hyBar_inner]
    have h1 : β⁻¹ * (β * α₀) = α₀ := by field_simp [hβ_pos.ne']
    have h2 : β⁻¹ * (⟪a, u⟫_ℝ + β * (p u).toReal) = β⁻¹ * ⟪a, u⟫_ℝ + (p u).toReal := by
      field_simp [hβ_pos.ne']
    linarith

private lemma dualSecondOrderObj_le_primalSecondOrderVal
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) (hmsqc : SatisfiesMSQC ψ g F xBar)
    {w : H₁} (hw : w ∈ criticalCone ψ xBar vBar)
    {y : H₂} (hy : y ∈ lagrangeMultipliers g F xBar DF vBar) :
    dualSecondOrderObj g F xBar DF H₂F w y ≤ primalSecondOrderVal g F xBar DF H₂F vBar w := by
  have hDFw : DF w ∈ criticalCone g (F xBar) y :=
    (mem_criticalCone_g_iff_of_mem_lagrangeMultipliers hrep hmsqc hy w).mpr hw
  have hval := isCompositeRep_val_eq hrep
  have hrep' := isCompositeRep_iff.mp hrep
  rw [dualSecondOrderObj_def, primalSecondOrderVal_def]
  refine le_iInf fun z ↦ ?_
  rw [primalSecondOrderObj_def]
  have hadd := add_le_add_right
    (secondSubderiv_le_parabolicSubderiv_sub_inner (hval ▸ hrep'.1) (hval ▸ hrep'.2.1)
      hDFw (DF z + H₂F w w))
    ((⟪y, H₂F w w⟫_ℝ : ℝ) : EReal)
  refine hadd.trans_eq ?_
  have hinner : ⟪DF z + H₂F w w, y⟫_ℝ = ⟪z, vBar⟫_ℝ + ⟪y, H₂F w w⟫_ℝ := by
    rw [inner_add_left, real_inner_comm y (DF z), ← ContinuousLinearMap.adjoint_inner_left,
      (mem_lagrangeMultipliers_iff.mp hy).2, real_inner_comm z vBar, real_inner_comm y (H₂F w w)]
  rw [add_comm (parabolicSubderiv g (F xBar) (DF w) (DF z + H₂F w w)), ← add_assoc,
    ← EReal.coe_add, hinner]
  congr 2; ring

/-- **Proposition 3.2 (i)**: for every critical direction
`w ∈ K_ψ(xBar, vBar)`, the primal and dual second-order optimization problems have equal finite
optimal values, and the dual optimum is attained at a Lagrange multiplier in
`closedBall 0 (dualBoundTau DF vBar κ ℓ)`. -/
theorem proposition_3_2_i
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF vBar κ)
    {w : H₁} (hw : w ∈ VariationalAnalysis.criticalCone ψ xBar vBar) :
    primalSecondOrderVal g F xBar DF H₂F vBar w =
      dualSecondOrderVal g F xBar DF H₂F vBar w ∧
    primalSecondOrderVal g F xBar DF H₂F vBar w ≠ ⊥ ∧
    primalSecondOrderVal g F xBar DF H₂F vBar w ≠ ⊤ ∧
    (dualOptimalSet g F xBar DF H₂F vBar w ∩
      Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ)).Nonempty ∧
    dualSecondOrderVal g F xBar DF H₂F vBar w =
      ⨆ y ∈ lagrangeMultipliers g F xBar DF vBar ∩
        Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ),
        dualSecondOrderObj g F xBar DF H₂F w y := by
  have hbasic' := satisfiesBasicAssumptions_iff.mp hbasic
  have hrep' := isCompositeRep_iff.mp hrep
  have hmsqc : SatisfiesMSQC ψ g F xBar := satisfiesMSQC_iff.mpr ⟨κ, hbasic'.1⟩
  have hval : ψ xBar = g (F xBar) := isCompositeRep_val_eq hrep
  have hsubdiff := proposition_3_1_subdiff hrep hmsqc
  obtain ⟨y₀, hy₀_sub, hy₀_adj⟩ : ∃ y₀ ∈ innerLimitingSubdiff g (F xBar), DF.adjoint y₀ = vBar := by
    have hmem : vBar ∈ (DF.adjoint) '' innerLimitingSubdiff g (F xBar) := hsubdiff.2 ▸ hvBar
    exact hmem
  have hy₀ : y₀ ∈ lagrangeMultipliers g F xBar DF vBar :=
    mem_lagrangeMultipliers_iff.mpr ⟨hy₀_sub, hy₀_adj⟩
  have hDFw₀ : DF w ∈ criticalCone g (F xBar) y₀ :=
    (mem_criticalCone_g_iff_of_mem_lagrangeMultipliers hrep hmsqc hy₀ w).mpr hw
  have hped_g : IsParabolicallyEpiDiffAtFor g (F xBar) (DF w) := hbasic'.2.1 y₀ hy₀ (DF w) hDFw₀
  have hw_tan : w ∈ posTangentConeAt {x | ψ x ≠ ⊤} xBar :=
    mem_posTangentCone_of_mem_criticalCone hrep hmsqc hw
  have hped_ψ : IsParabolicallyEpiDiffAtFor ψ xBar w :=
    proposition_3_1_iv hrep hmsqc hw_tan hped_g
  have hconj_g := lemma_3_2_parabolicConjugate ⟨hrep'.2.2.2.2.1, hrep'.2.2.2.2.2.1⟩
    hrep'.2.2.2.2.2.2.1 hrep'.2.2.2.2.2.2.2.1 (hval ▸ hrep'.1) (hval ▸ hrep'.2.1)
    hy₀_sub hDFw₀ hped_g
  let h : H₂ → EReal := parabolicSubderiv g (F xBar) (DF w)
  let p : H₂ → EReal := fun u ↦ ⨅ z : H₁, (((-(⟪z, vBar⟫_ℝ) : ℝ) : EReal) + h (DF z + H₂F w w - u))
  have hp0_eq : p 0 = primalSecondOrderVal g F xBar DF H₂F vBar w := by
    simp [p, h, primalSecondOrderVal_def, primalSecondOrderObj_def]
  have hp_bot : ∀ u : H₂, p u ≠ ⊥ := fun u ↦ by
    have hlower : ((⟪y₀, H₂F w w - u⟫_ℝ : ℝ) : EReal) ≤ p u := by
      refine le_iInf fun z ↦ ?_
      have h0le := (secondSubderiv_g_nonneg_of_mem_lagrangeMultipliers hrep hy₀ (DF w)).trans
        (secondSubderiv_le_parabolicSubderiv_sub_inner (hval ▸ hrep'.1) (hval ▸ hrep'.2.1)
          hDFw₀ (DF z + H₂F w w - u))
      have hadd := add_le_add_right h0le ((⟪y₀, H₂F w w - u⟫_ℝ : ℝ) : EReal)
      rw [add_zero] at hadd
      refine hadd.trans_eq ?_
      have hinner : ⟪DF z + H₂F w w - u, y₀⟫_ℝ = ⟪z, vBar⟫_ℝ + ⟪y₀, H₂F w w - u⟫_ℝ := by
        rw [sub_eq_add_neg, add_assoc, inner_add_left, real_inner_comm y₀ (DF z),
          ← ContinuousLinearMap.adjoint_inner_left, hy₀_adj, real_inner_comm z vBar,
          real_inner_comm y₀ _, ← sub_eq_add_neg]
      dsimp only [h]
      rw [add_comm (parabolicSubderiv g (F xBar) (DF w) _), ← add_assoc, ← EReal.coe_add, hinner]
      congr 2; ring
    exact fun hb ↦ (EReal.bot_lt_coe _).not_ge (hb ▸ hlower)
  have hp0_top : p 0 ≠ ⊤ := by
    obtain ⟨z₀, hz₀⟩ := (isParabolicallyEpiDiffAtFor_iff.mp hped_ψ).2.2.2.2.1
    rw [proposition_3_1_ii hrep hmsqc hw_tan hped_g z₀] at hz₀
    have hle : p 0 ≤ ((-(⟪z₀, vBar⟫_ℝ) : ℝ) : EReal) + h (DF z₀ + H₂F w w) := by
      simpa [p, h] using iInf_le (fun z : H₁ ↦ (((-(⟪z, vBar⟫_ℝ) : ℝ) : EReal) +
        h (DF z + H₂F w w - 0))) z₀
    intro htop; rw [htop, top_le_iff] at hle; exact hz₀ (EReal.coe_add_eq_top_iff.mp hle)
  set α₀ : ℝ := (p 0).toReal
  have hα₀ : p 0 = (α₀ : EReal) := (EReal.coe_toReal hp0_top (hp_bot 0)).symm
  have hτ_nonneg : 0 ≤ dualBoundTau DF vBar κ ℓ := by
    rw [dualBoundTau_def]
    have hκ := (satisfiesMSQCWith_iff.mp hbasic'.1).1
    have hℓ := (isRelativelyLipschitzAt_iff.mp hrep'.2.2.2.2.2.2.2.2).1
    positivity
  obtain ⟨yBar, hyBar_norm, hyBar_ineq⟩ := exists_hahnBanach_multiplier hα₀ hp_bot
    (convex_epigraph_perturbation hconj_g.2.2.1 DF vBar (H₂F w w)) hτ_nonneg (fun u ↦ by
      rw [← hα₀, hp0_eq]; exact perturbation_calmness hrep hbasic hw hped_g hconj_g.2.2.2.1 u)
  have hpoint : ∀ (z : H₁) (q : H₂),
      (α₀ : EReal) ≤ ((⟪yBar, DF z + H₂F w w - q⟫_ℝ - ⟪z, vBar⟫_ℝ : ℝ) : EReal) + h q :=
    fun z q ↦ by
      have h1 := (hyBar_ineq (DF z + H₂F w w - q)).trans (add_le_add_right
        (iInf_le (fun z' : H₁ ↦ (((-(⟪z', vBar⟫_ℝ) : ℝ) : EReal) +
          h (DF z' + H₂F w w - (DF z + H₂F w w - q)))) z) _)
      rw [show DF z + H₂F w w - (DF z + H₂F w w - q) = q by abel, ← add_assoc,
        ← EReal.coe_add, ← sub_eq_add_neg] at h1
      exact h1
  have hyBar_adj : DF.adjoint yBar = vBar := by
    obtain ⟨q₀, hq₀_top⟩ := hconj_g.2.2.2.2.1
    have hq₀_top' : h q₀ ≠ ⊤ := hq₀_top
    have hq₀_bot : h q₀ ≠ ⊥ := hconj_g.2.2.2.1 q₀
    set d : H₁ := vBar - DF.adjoint yBar
    suffices hd : d = 0 from (sub_eq_zero.mp hd).symm
    by_contra hd_ne
    have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    let c₀ : ℝ := ⟪yBar, H₂F w w - q₀⟫_ℝ + (h q₀).toReal - α₀
    let t₀ : ℝ := (|c₀| + 1) / ‖d‖ ^ 2
    have hpt := hpoint (t₀ • d) q₀
    rw [← EReal.coe_toReal hq₀_top' hq₀_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hpt
    have hlin : ⟪yBar, DF (t₀ • d) + H₂F w w - q₀⟫_ℝ - ⟪t₀ • d, vBar⟫_ℝ =
        ⟪yBar, H₂F w w - q₀⟫_ℝ - t₀ * ‖d‖ ^ 2 := by
      rw [show DF (t₀ • d) + H₂F w w - q₀ = DF (t₀ • d) + (H₂F w w - q₀) by abel,
        inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm (t₀ • d) (DF.adjoint yBar), inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      have h1 : ⟪d, DF.adjoint yBar⟫_ℝ - ⟪d, vBar⟫_ℝ = -‖d‖ ^ 2 := by
        rw [← inner_sub_right, ← real_inner_self_eq_norm_sq, show DF.adjoint yBar - vBar = -d by
          dsimp only [d]; abel, inner_neg_right]
      calc t₀ * ⟪d, DF.adjoint yBar⟫_ℝ + ⟪yBar, H₂F w w - q₀⟫_ℝ - t₀ * ⟪d, vBar⟫_ℝ
          = ⟪yBar, H₂F w w - q₀⟫_ℝ + t₀ * (⟪d, DF.adjoint yBar⟫_ℝ - ⟪d, vBar⟫_ℝ) := by ring
        _ = ⟪yBar, H₂F w w - q₀⟫_ℝ - t₀ * ‖d‖ ^ 2 := by rw [h1]; ring
    have ht₀_eq : t₀ * ‖d‖ ^ 2 = |c₀| + 1 := by dsimp only [t₀]; field_simp [hd_pos.ne']
    linarith [le_abs_self c₀]
  have hconj_le : TauCeti.fenchelConjugate (innerₗ H₂) h yBar ≤
      ((⟪yBar, H₂F w w⟫_ℝ - α₀ : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ H₂) fun q ↦ ?_
    cases hq : h q with
    | bot => exact absurd hq (hconj_g.2.2.2.1 q)
    | top => simp
    | coe s =>
      have hpt := hpoint 0 q
      simp only [map_zero, zero_add, inner_zero_left, sub_zero, hq, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hpt
      rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [inner_sub_right] at hpt; linarith
  have hyBar_act : yBar ∈ activeSubgradSet g (F xBar) (DF w) := by
    by_contra hnot
    have htop := hconj_g.2.2.2.2.2.1 yBar hnot; rw [htop] at hconj_le
    exact (EReal.coe_lt_top _).not_ge hconj_le
  have hyBar_mem : yBar ∈ lagrangeMultipliers g F xBar DF vBar :=
    mem_lagrangeMultipliers_iff.mpr ⟨(mem_activeSubgradSet_iff.mp hyBar_act).1, hyBar_adj⟩
  have hconj_eq := hconj_g.2.2.2.2.2.2 yBar hyBar_act (hbasic'.2.2 yBar hyBar_mem)
  rw [hconj_eq] at hconj_le
  have hprimal_le_dual_yBar : primalSecondOrderVal g F xBar DF H₂F vBar w ≤
      dualSecondOrderObj g F xBar DF H₂F w yBar := by
    rw [← hp0_eq, hα₀, dualSecondOrderObj_def]
    cases hs : secondSubderiv g (F xBar) yBar (DF w) with
    | bot =>
      exact absurd hs (secondSubderiv_ne_bot_of_mem_proximalSubdiff
        (mem_proximalSubdiff_g_of_mem_lagrangeMultipliers hrep hyBar_mem) (DF w))
    | top => rw [EReal.coe_add_top]; exact le_top
    | coe s =>
      rw [hs, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hconj_le
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  have hdual_le_primal : dualSecondOrderVal g F xBar DF H₂F vBar w ≤
      primalSecondOrderVal g F xBar DF H₂F vBar w := by
    rw [dualSecondOrderVal_def]
    exact iSup₂_le fun y hy ↦ dualSecondOrderObj_le_primalSecondOrderVal hrep hmsqc hw hy
  have hdual_ball_le : (⨆ y ∈ lagrangeMultipliers g F xBar DF vBar ∩
      Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ), dualSecondOrderObj g F xBar DF H₂F w y) ≤
      dualSecondOrderVal g F xBar DF H₂F vBar w := by
    rw [dualSecondOrderVal_def]
    exact iSup₂_le fun y hy ↦
      le_iSup₂ (f := fun y _ ↦ dualSecondOrderObj g F xBar DF H₂F w y) y hy.1
  have hyBar_ball : yBar ∈ Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hyBar_norm
  have hprimal_le_ball : primalSecondOrderVal g F xBar DF H₂F vBar w ≤
      ⨆ y ∈ lagrangeMultipliers g F xBar DF vBar ∩
        Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ), dualSecondOrderObj g F xBar DF H₂F w y :=
    hprimal_le_dual_yBar.trans (le_iSup₂ (f := fun y _ ↦ dualSecondOrderObj g F xBar DF H₂F w y)
      yBar ⟨hyBar_mem, hyBar_ball⟩)
  have heq_pd : primalSecondOrderVal g F xBar DF H₂F vBar w =
      dualSecondOrderVal g F xBar DF H₂F vBar w :=
    le_antisymm (hprimal_le_ball.trans hdual_ball_le) hdual_le_primal
  have heq_yBar : dualSecondOrderObj g F xBar DF H₂F w yBar =
      dualSecondOrderVal g F xBar DF H₂F vBar w :=
    le_antisymm (by
        rw [dualSecondOrderVal_def]
        exact le_iSup₂ (f := fun y _ ↦ dualSecondOrderObj g F xBar DF H₂F w y) yBar hyBar_mem)
      (heq_pd ▸ hprimal_le_dual_yBar)
  exact ⟨heq_pd, hp0_eq ▸ hp_bot 0, hp0_eq ▸ hp0_top,
    ⟨yBar, mem_dualOptimalSet_iff.mpr ⟨hyBar_mem, heq_yBar⟩, hyBar_ball⟩,
    le_antisymm (heq_pd ▸ hprimal_le_ball) hdual_ball_le⟩

private lemma dualSecondOrderObj_le_secondSubderiv
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) {y : H₂}
    (hy : y ∈ lagrangeMultipliers g F xBar DF vBar) (w : H₁) :
    dualSecondOrderObj g F xBar DF H₂F w y ≤ secondSubderiv ψ xBar vBar w := by
  have hval : ψ xBar = g (F xBar) := isCompositeRep_val_eq hrep
  rcases isCompositeRep_iff.mp hrep with ⟨_, _, ⟨O, hO, hOF⟩, hF, _⟩
  have hquad := quadraticExpansion_secondOrder hF w
  have hu_tend : Tendsto (fun p : ℝ × H₁ ↦ p.1⁻¹ • (F (xBar + p.1 • p.2) - F xBar))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 (DF w)) := by
    have h1 : Tendsto (fun p : ℝ × H₁ ↦ DF p.2 + (p.1 / 2) •
        ((2 / p.1 ^ 2) • (F (xBar + p.1 • p.2) - F xBar - p.1 • DF p.2)))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 (DF w)) := by
      have hDF := tendsto_nhdsGT_prod_nhds (DF.continuous.comp continuous_snd) (z := w) rfl
      have hhalf : Tendsto (fun p : ℝ × H₁ ↦ p.1 / 2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 (0 : ℝ)) :=
        tendsto_nhdsGT_prod_nhds (continuous_fst.div_const 2) (z := w) (zero_div (2 : ℝ))
      simpa using hDF.add (hhalf.smul hquad)
    refine h1.congr' ?_
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem] with p ⟨ht, _⟩
    have ht0 : p.1 ≠ 0 := (show (0 : ℝ) < p.1 from ht).ne'
    rw [smul_smul, show (p.1 / 2) * (2 / p.1 ^ 2) = p.1⁻¹ by field_simp [ht0],
      smul_sub, smul_smul, inv_mul_cancel₀ ht0, one_smul]; abel
  have hinner_tend : Tendsto (fun p : ℝ × H₁ ↦
      ⟪y, (2 / p.1 ^ 2) • (F (xBar + p.1 • p.2) - F xBar - p.1 • DF p.2)⟫_ℝ)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 ⟪y, H₂F w w⟫_ℝ) :=
    ((continuous_const.inner continuous_id).tendsto (H₂F w w)).comp hquad
  let Φ : ℝ × H₁ → ℝ × H₂ := fun p ↦ (p.1, p.1⁻¹ • (F (xBar + p.1 • p.2) - F xBar))
  have hcomp := ereal_liminf_le_liminf_comp (tendsto_fst.prodMk hu_tend :
      Tendsto Φ (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (DF w)))
    (fun q : ℝ × H₂ ↦ secondDiffQuotient g (F xBar) y q.1 q.2)
  have hψ_bot : ψ xBar ≠ ⊥ := (isCompositeRep_iff.mp hrep).1
  have hψ_top : ψ xBar ≠ ⊤ := (isCompositeRep_iff.mp hrep).2.1
  have hg_bot : g (F xBar) ≠ ⊥ := hval ▸ hψ_bot
  have hg_top : g (F xBar) ≠ ⊤ := hval ▸ hψ_top
  rw [← secondSubderiv_eq_liminf_secondDiffQuotient hg_bot hg_top] at hcomp
  have hadd := (add_le_add_left hcomp ((⟪y, H₂F w w⟫_ℝ : ℝ) : EReal)).trans
    (ereal_liminf_add_tendsto_coe_le hinner_tend)
  rw [dualSecondOrderObj_def, add_comm]
  refine hadd.trans_eq ?_
  rw [secondSubderiv_eq_liminf_secondDiffQuotient hψ_bot hψ_top]
  refine Filter.liminf_congr ?_
  have harg : Tendsto (fun p : ℝ × H₁ ↦ xBar + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 xBar) :=
    tendsto_nhdsGT_prod_nhds (by fun_prop) (by simp)
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem,
    harg.eventually hO] with p ⟨ht, _⟩ hpO
  have ht0 : (0 : ℝ) < p.1 := ht
  have hFeq : F xBar + p.1 • (Φ p).2 = F (xBar + p.1 • p.2) := by
    dsimp only [Φ]; rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
  have hlin : -(ψ xBar).toReal - p.1 * ⟪vBar, p.2⟫_ℝ =
      (-(g (F xBar)).toReal - p.1 * ⟪y, (Φ p).2⟫_ℝ) +
        (p.1 ^ 2 / 2) *
          ⟪y, (2 / p.1 ^ 2) • (F (xBar + p.1 • p.2) - F xBar - p.1 • DF p.2)⟫_ℝ := by
    rw [hval, ← (mem_lagrangeMultipliers_iff.mp hy).2, ContinuousLinearMap.adjoint_inner_left,
      inner_smul_right, inner_smul_right, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_smul_right]
    field_simp [ht0.ne']; ring
  have hΦ1 : (Φ p).1 = p.1 := rfl
  rw [secondDiffQuotient_apply, secondDiffQuotient_apply, hOF _ hpO, hFeq, hlin, EReal.coe_add,
    ← add_assoc, hΦ1]
  conv_rhs => rw [ereal_pos_mul_add_coe (by positivity : (0 : ℝ) < 2 / p.1 ^ 2)]
  congr 2; field_simp [ht0.ne']

/-- **Proposition 3.2 (ii)**: `ψ` is infimally parabolically regular at
`xBar` for `vBar`, and for every `w : H₁` the second subderivative `d²ψ(x̄, v̄)(w)` equals the
dual maximum both over `Λ(x̄, v̄)` and over `Λ(x̄, v̄) ∩ closedBall 0 τ`, attained on the critical
cone. -/
theorem proposition_3_2_ii
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF vBar κ) :
    IsInfimallyParabolicallyRegularAtFor ψ xBar vBar ∧
    (∀ w : H₁,
      VariationalAnalysis.secondSubderiv ψ xBar vBar w =
        dualSecondOrderVal g F xBar DF H₂F vBar w) ∧
    (∀ w : H₁,
      VariationalAnalysis.secondSubderiv ψ xBar vBar w =
        ⨆ y ∈ lagrangeMultipliers g F xBar DF vBar ∩
          Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ),
          dualSecondOrderObj g F xBar DF H₂F w y) ∧
    (∀ w ∈ VariationalAnalysis.criticalCone ψ xBar vBar,
      ∃ y ∈ lagrangeMultipliers g F xBar DF vBar ∩
        Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ),
        VariationalAnalysis.secondSubderiv ψ xBar vBar w =
          dualSecondOrderObj g F xBar DF H₂F w y) := by
  have hbasic' := satisfiesBasicAssumptions_iff.mp hbasic
  have hrep' := isCompositeRep_iff.mp hrep
  have hmsqc : SatisfiesMSQC ψ g F xBar := satisfiesMSQC_iff.mpr ⟨κ, hbasic'.1⟩
  have hsubdiff := proposition_3_1_subdiff hrep hmsqc
  have hvBar_prox : vBar ∈ proximalSubdiff ψ xBar := hsubdiff.1.symm ▸ hvBar
  have hzero_crit : (0 : H₁) ∈ criticalCone ψ xBar vBar :=
    zero_mem_criticalCone_of_mem_proximalSubdiff hvBar_prox
  obtain ⟨y₀, hy₀_opt, hy₀_ball⟩ := (proposition_3_2_i hrep hvBar hbasic hzero_crit).2.2.2.1
  have hy₀_mem : y₀ ∈ lagrangeMultipliers g F xBar DF vBar :=
    (mem_dualOptimalSet_iff.mp hy₀_opt).1
  have hcrit_all : ∀ w ∈ criticalCone ψ xBar vBar,
      secondSubderiv ψ xBar vBar w =
        ⨅ z : H₁, (parabolicSubderiv ψ xBar w z + (-(⟪z, vBar⟫_ℝ) : ℝ)) ∧
      secondSubderiv ψ xBar vBar w = dualSecondOrderVal g F xBar DF H₂F vBar w ∧
      secondSubderiv ψ xBar vBar w =
        ⨆ y ∈ lagrangeMultipliers g F xBar DF vBar ∩
          Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ),
          dualSecondOrderObj g F xBar DF H₂F w y ∧
      ∃ y ∈ lagrangeMultipliers g F xBar DF vBar ∩
        Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ),
        secondSubderiv ψ xBar vBar w = dualSecondOrderObj g F xBar DF H₂F w y := by
    intro w hw
    have hi := proposition_3_2_i hrep hvBar hbasic hw
    have hw_tan : w ∈ posTangentConeAt {x | ψ x ≠ ⊤} xBar :=
      mem_posTangentCone_of_mem_criticalCone hrep hmsqc hw
    have hDFw₀ : DF w ∈ criticalCone g (F xBar) y₀ :=
      (mem_criticalCone_g_iff_of_mem_lagrangeMultipliers hrep hmsqc hy₀_mem w).mpr hw
    have hped_g : IsParabolicallyEpiDiffAtFor g (F xBar) (DF w) :=
      hbasic'.2.1 y₀ hy₀_mem (DF w) hDFw₀
    have hprimal_eq : primalSecondOrderVal g F xBar DF H₂F vBar w =
        ⨅ z : H₁, (parabolicSubderiv ψ xBar w z + (-(⟪z, vBar⟫_ℝ) : ℝ)) := by
      rw [primalSecondOrderVal_def]
      refine iInf_congr fun z ↦ ?_
      rw [primalSecondOrderObj_def, ← proposition_3_1_ii hrep hmsqc hw_tan hped_g z, add_comm]
    have hle_primal : secondSubderiv ψ xBar vBar w ≤
        primalSecondOrderVal g F xBar DF H₂F vBar w := by
      rw [hprimal_eq]
      exact le_iInf fun z ↦
        secondSubderiv_le_parabolicSubderiv_sub_inner hrep'.1 hrep'.2.1 hw z
    have hdual_le : dualSecondOrderVal g F xBar DF H₂F vBar w ≤
        secondSubderiv ψ xBar vBar w := by
      rw [dualSecondOrderVal_def]
      exact iSup₂_le fun y hy ↦ dualSecondOrderObj_le_secondSubderiv hrep hy w
    have hsec_eq : secondSubderiv ψ xBar vBar w = dualSecondOrderVal g F xBar DF H₂F vBar w :=
      le_antisymm (hle_primal.trans hi.1.le) hdual_le
    obtain ⟨yBar, hyBar_opt, hyBar_ball⟩ := hi.2.2.2.1
    have hyBar_opt' := mem_dualOptimalSet_iff.mp hyBar_opt
    exact ⟨hsec_eq.trans (hi.1.symm.trans hprimal_eq), hsec_eq, hsec_eq.trans hi.2.2.2.2,
      ⟨yBar, ⟨hyBar_opt'.1, hyBar_ball⟩, hsec_eq.trans hyBar_opt'.2.symm⟩⟩
  have hnot_top : ∀ w ∉ criticalCone ψ xBar vBar,
      dualSecondOrderObj g F xBar DF H₂F w y₀ = ⊤ := fun w hw ↦ by
    have hnot : DF w ∉ criticalCone g (F xBar) y₀ := fun h ↦
      hw ((mem_criticalCone_g_iff_of_mem_lagrangeMultipliers hrep hmsqc hy₀_mem w).mp h)
    rw [dualSecondOrderObj_def, secondSubderiv_eq_top_of_notMem_criticalCone
      (mem_proximalSubdiff_g_of_mem_lagrangeMultipliers hrep hy₀_mem) hnot, EReal.coe_add_top]
  refine ⟨isInfimallyParabolicallyRegularAtFor_iff.mpr
      ⟨hrep'.1, hrep'.2.1, fun w hw ↦ (hcrit_all w hw).1⟩,
    fun w ↦ ?_, fun w ↦ ?_, fun w hw ↦ (hcrit_all w hw).2.2.2⟩
  · by_cases hw : w ∈ criticalCone ψ xBar vBar
    · exact (hcrit_all w hw).2.1
    · rw [secondSubderiv_eq_top_of_notMem_criticalCone hvBar_prox hw, dualSecondOrderVal_def]
      exact (top_le_iff.mp (le_iSup₂_of_le y₀ hy₀_mem (hnot_top w hw).ge)).symm
  · by_cases hw : w ∈ criticalCone ψ xBar vBar
    · exact (hcrit_all w hw).2.2.1
    · rw [secondSubderiv_eq_top_of_notMem_criticalCone hvBar_prox hw]
      exact (top_le_iff.mp (le_iSup₂_of_le y₀ ⟨hy₀_mem, hy₀_ball⟩ (hnot_top w hw).ge)).symm

/-- **Proposition 3.2 (iii)**: under the basic assumptions (H1)–(H3), `ψ` is
twice epi-differentiable at `xBar` for `vBar`. -/
theorem proposition_3_2_iii
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF vBar κ) :
    VariationalAnalysis.IsTwiceEpiDiffAtFor ψ xBar vBar := by
  have hbasic' := satisfiesBasicAssumptions_iff.mp hbasic
  have hmsqc : SatisfiesMSQC ψ g F xBar := satisfiesMSQC_iff.mpr ⟨κ, hbasic'.1⟩
  have hsubdiff := proposition_3_1_subdiff hrep hmsqc
  have hvBar_prox : vBar ∈ proximalSubdiff ψ xBar := hsubdiff.1.symm ▸ hvBar
  obtain ⟨y₀, hy₀_sub, hy₀_adj⟩ : ∃ y₀ ∈ innerLimitingSubdiff g (F xBar), DF.adjoint y₀ = vBar := by
    have hmem : vBar ∈ (DF.adjoint) '' innerLimitingSubdiff g (F xBar) := hsubdiff.2 ▸ hvBar
    exact hmem
  have hy₀ : y₀ ∈ lagrangeMultipliers g F xBar DF vBar :=
    mem_lagrangeMultipliers_iff.mpr ⟨hy₀_sub, hy₀_adj⟩
  refine isTwiceEpiDiffAtFor_of_isInfimallyParabolicallyRegularAtFor hvBar_prox
    (proposition_3_2_ii hrep hvBar hbasic).1 fun w hw ↦ ?_
  have hw_tan : w ∈ posTangentConeAt {x | ψ x ≠ ⊤} xBar :=
    mem_posTangentCone_of_mem_criticalCone hrep hmsqc hw
  have hDFw : DF w ∈ criticalCone g (F xBar) y₀ :=
    (mem_criticalCone_g_iff_of_mem_lagrangeMultipliers hrep hmsqc hy₀ w).mpr hw
  exact proposition_3_1_iv hrep hmsqc hw_tan (hbasic'.2.1 y₀ hy₀ (DF w) hDFw)

/-- **Proposition 3.2**: combined statement bundling parts (i), (ii), and
(iii) for composite functions under the basic assumptions (H1)–(H3). -/
theorem proposition_3_2
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF vBar κ) :
    (∀ w ∈ VariationalAnalysis.criticalCone ψ xBar vBar,
      primalSecondOrderVal g F xBar DF H₂F vBar w =
        dualSecondOrderVal g F xBar DF H₂F vBar w ∧
      primalSecondOrderVal g F xBar DF H₂F vBar w ≠ ⊥ ∧
      primalSecondOrderVal g F xBar DF H₂F vBar w ≠ ⊤ ∧
      (dualOptimalSet g F xBar DF H₂F vBar w ∩
        Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ)).Nonempty ∧
      dualSecondOrderVal g F xBar DF H₂F vBar w =
        ⨆ y ∈ lagrangeMultipliers g F xBar DF vBar ∩
          Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ),
          dualSecondOrderObj g F xBar DF H₂F w y) ∧
    IsInfimallyParabolicallyRegularAtFor ψ xBar vBar ∧
    (∀ w : H₁,
      VariationalAnalysis.secondSubderiv ψ xBar vBar w =
        dualSecondOrderVal g F xBar DF H₂F vBar w) ∧
    (∀ w : H₁,
      VariationalAnalysis.secondSubderiv ψ xBar vBar w =
        ⨆ y ∈ lagrangeMultipliers g F xBar DF vBar ∩
          Metric.closedBall 0 (dualBoundTau DF vBar κ ℓ),
          dualSecondOrderObj g F xBar DF H₂F w y) ∧
    VariationalAnalysis.IsTwiceEpiDiffAtFor ψ xBar vBar :=
  let hii := proposition_3_2_ii hrep hvBar hbasic
  ⟨fun _ hw ↦ proposition_3_2_i hrep hvBar hbasic hw,
    hii.1, hii.2.1, hii.2.2.1, proposition_3_2_iii hrep hvBar hbasic⟩

/-- When `DF` is additionally surjective, the primal infimum is attained and `ψ` satisfies the
stronger sequential parabolic regularity `IsParabolicallyRegularAtFor` at `xBar` for `vBar`. -/
theorem proposition_3_2_strong_parabolicRegularity_of_surjective
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff ψ xBar)
    (hbasic : SatisfiesBasicAssumptions ψ g F xBar DF vBar κ)
    (hsurj : Function.Surjective DF) :
    VariationalAnalysis.IsParabolicallyRegularAtFor ψ xBar vBar := by
  have hbasic' := satisfiesBasicAssumptions_iff.mp hbasic
  have hmsqc : SatisfiesMSQC ψ g F xBar := satisfiesMSQC_iff.mpr ⟨κ, hbasic'.1⟩
  have hvBar_prox : vBar ∈ proximalSubdiff ψ xBar :=
    (proposition_3_1_subdiff hrep hmsqc).1.symm ▸ hvBar
  rw [isParabolicallyRegularAtFor_iff_exists_parabolicSubderiv hvBar_prox]
  intro w hw hw_top
  obtain ⟨yBar, ⟨hyBar_mem, _⟩, hsec_eq⟩ :=
    (proposition_3_2_ii hrep hvBar hbasic).2.2.2 w hw
  have hg_top : secondSubderiv g (F xBar) yBar (DF w) ≠ ⊤ := by
    intro htop
    rw [dualSecondOrderObj_def, htop, EReal.coe_add_top] at hsec_eq
    exact hw_top hsec_eq
  obtain ⟨qBar, hqBar_top, hqBar_eq⟩ :=
    exists_parabolicSubderiv_eq_secondSubderiv_of_isParabolicallyRegularAtFor
      (mem_proximalSubdiff_g_of_mem_lagrangeMultipliers hrep hyBar_mem)
      (hbasic'.2.2 yBar hyBar_mem) hg_top
  obtain ⟨zBar, hzBar_eq⟩ := hsurj (qBar - H₂F w w)
  have hDFz : DF zBar + H₂F w w = qBar := by rw [hzBar_eq, sub_add_cancel]
  have hw_tan : w ∈ posTangentConeAt {x | ψ x ≠ ⊤} xBar :=
    mem_posTangentCone_of_mem_criticalCone hrep hmsqc hw
  have hDFw : DF w ∈ criticalCone g (F xBar) yBar :=
    (mem_criticalCone_g_iff_of_mem_lagrangeMultipliers hrep hmsqc hyBar_mem w).mpr hw
  have hpara_eq : parabolicSubderiv ψ xBar w zBar = parabolicSubderiv g (F xBar) (DF w) qBar := by
    rw [proposition_3_1_ii hrep hmsqc hw_tan (hbasic'.2.1 yBar hyBar_mem (DF w) hDFw) zBar, hDFz]
  refine ⟨zBar, hpara_eq ▸ hqBar_top, ?_⟩
  rw [hsec_eq, dualSecondOrderObj_def, hqBar_eq, hpara_eq]
  have hinner : ⟪qBar, yBar⟫_ℝ = ⟪zBar, vBar⟫_ℝ + ⟪yBar, H₂F w w⟫_ℝ := by
    rw [← hDFz, inner_add_left, real_inner_comm yBar (DF zBar),
      ← ContinuousLinearMap.adjoint_inner_left, (mem_lagrangeMultipliers_iff.mp hyBar_mem).2,
      real_inner_comm zBar vBar, real_inner_comm yBar (H₂F w w)]
  rw [add_comm (parabolicSubderiv g (F xBar) (DF w) qBar), ← add_assoc,
    ← EReal.coe_add, hinner, add_comm]
  congr 2; ring

end Proposition32

end Papers.arxiv_2109_03399

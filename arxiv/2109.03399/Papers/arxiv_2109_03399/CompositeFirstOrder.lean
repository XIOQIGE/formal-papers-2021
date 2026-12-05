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

public import PaperLib.Optimization.VariationalAnalysis.ExtendedTwiceDiff
public import PaperLib.Optimization.VariationalAnalysis.ParabolicSubderivative
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderTangent
public import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

import PaperLib.Optimization.Convex.FenchelRockafellar
import PaperLib.Optimization.NonsmoothOptimization.CompositeWeakMoreau
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Composite Functions: First- and Second-Order Chain Rules

This module formalizes the composite representation, the metric subregularity qualification
condition (MSQC), and Proposition 3.1 of Chieu, Trang, and Tuan
(arXiv:2109.03399): for a composite function `ψ = g ∘ F` around `xBar`, where `F : H₁ → H₂` is
twice differentiable at `xBar` in the extended sense and `g : H₂ → EReal` is proper, lower
semicontinuous, convex, and relatively Lipschitz on its effective domain around `F xBar`, under
MSQC at `xBar` we prove:

1. `proposition_3_1_subderiv`: first-order subderivative chain rule
   `dψ(x̄)(w) = dg(F(x̄))(∇F(x̄) w)`.
2. `proposition_3_1_subdiff`: equality of proximal and limiting subdifferentials and chain rule
   `∂_p ψ(x̄) = ∂ψ(x̄) = ∇F(x̄)* ∂g(F(x̄))`.
3. `proposition_3_1_tangentCone`: tangent cone chain rule
   `T_{dom ψ}(x̄) = {w | ∇F(x̄) w ∈ T_{dom g}(F(x̄))}`.
4. `proposition_3_1_i`–`proposition_3_1_iv`: second-order tangent set chain rule, parabolic
   derivability of `dom ψ`, parabolic subderivative chain rule, effective domain equality, and
   parabolic epi-differentiability of `ψ`.

All proofs use standard Lean axioms only.
-/

open Filter MeasureTheory Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

public section

namespace Papers.arxiv_2109_03399

/-! ### Private EReal and Sequence Helpers -/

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

private lemma ereal_limsup_add_const {α : Type*} {l : Filter α} (g : α → EReal) (r : ℝ) :
    Filter.limsup (fun x ↦ g x + (r : EReal)) l = Filter.limsup g l + (r : EReal) := by
  let e : EReal ≃o EReal :=
    { toFun := (· + (r : EReal)), invFun := (· + ((-r : ℝ) : EReal))
      left_inv := ereal_add_neg_coe_cancel r
      right_inv := fun x ↦ by simpa [neg_neg] using ereal_add_neg_coe_cancel (-r) x
      map_rel_iff' := fun {x y} ↦ ⟨fun h ↦ by
        have h' := add_le_add_left (show x + (r : EReal) ≤ y + (r : EReal) from h)
          ((-r : ℝ) : EReal)
        rwa [ereal_add_neg_coe_cancel r, ereal_add_neg_coe_cancel r] at h',
        fun h ↦ add_le_add_left h (r : EReal)⟩ }
  change Filter.limsup (fun x ↦ e (g x)) l = e (Filter.limsup g l)
  refine le_antisymm ?_ ?_
  · rw [← e.symm_apply_le]; nth_rw 2 [limsup_eq]; rw [le_sInf_iff]; intro b hb
    rw [e.symm_apply_le, limsup_eq]; exact sInf_le (hb.mono fun _ hx ↦ e.monotone hx)
  · nth_rw 2 [limsup_eq]; rw [le_sInf_iff]; intro c hc; rw [← e.apply_symm_apply c]
    exact e.monotone (by rw [limsup_eq]; exact sInf_le (hc.mono fun _ hx ↦ e.le_symm_apply.2 hx))

private lemma ereal_limsup_add_tendsto_coe_le {α : Type*} {l : Filter α} {u : α → EReal}
    {v : α → ℝ} {c : ℝ} (hv : Tendsto v l (𝓝 c)) :
    Filter.limsup (fun x ↦ u x + (v x : EReal)) l ≤ Filter.limsup u l + (c : EReal) := by
  have hstep : ∀ ε > (0 : ℝ),
      Filter.limsup (fun x ↦ u x + (v x : EReal)) l ≤ Filter.limsup u l + ((c + ε : ℝ) : EReal) :=
    fun ε hε ↦ by
      rw [← ereal_limsup_add_const, limsup_eq, limsup_eq]
      refine sInf_le_sInf fun b hb ↦ ?_
      filter_upwards [hb, hv.eventually (Iio_mem_nhds (by linarith : c < c + ε))] with x hxb hx
      exact (add_le_add_right (EReal.coe_le_coe_iff.2 hx.le) (u x)).trans hxb
  cases hR : Filter.limsup u l with
  | top => simp
  | bot => have h1 := hstep 1 zero_lt_one; rw [hR, EReal.bot_add _] at h1; simpa using h1
  | coe a =>
    rw [← EReal.coe_add]
    cases hL : Filter.limsup (fun x ↦ u x + (v x : EReal)) l with
    | bot => exact bot_le
    | top =>
      have h1 := hstep 1 zero_lt_one; rw [hL, hR, ← EReal.coe_add] at h1
      exact ((EReal.coe_lt_top _).not_ge h1).elim
    | coe b =>
      rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := hstep ε hε; rw [hL, hR, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma tendsto_nhdsGT_zero {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht_zero : Tendsto t atTop (𝓝 0)) : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Ioi (0 : ℝ)) _ ht_zero
    (Filter.Eventually.of_forall ht_pos)

private lemma tendsto_nhdsGT_prod_nhds {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {g : ℝ × E → F} {z : E} {y : F} (hg : Continuous g) (hy : g (0, z) = y) :
    Tendsto g (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 y) :=
  (hy ▸ hg.tendsto (0, z)).mono_left
    (by rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl)

private lemma exists_antitone_tendsto_gt {L : EReal} (hL : L ≠ ⊤) :
    ∃ a : ℕ → EReal, Antitone a ∧ (∀ m, L < a m) ∧ Tendsto a atTop (𝓝 L) := by
  cases L with
  | top => exact absurd rfl hL
  | bot =>
    refine ⟨fun m ↦ ((-(m : ℝ) : ℝ) : EReal),
      fun _ _ hmn ↦ EReal.coe_le_coe_iff.2 (neg_le_neg (Nat.cast_le.2 hmn)),
      fun _ ↦ EReal.bot_lt_coe _, tendsto_order.2 ⟨fun _ h ↦ (not_lt_bot h).elim, fun b hb ↦ ?_⟩⟩
    obtain ⟨r, _, hrb⟩ := EReal.exists_between_coe_real hb
    filter_upwards [eventually_gt_atTop (Nat.ceil (-r))] with m hm
    exact (EReal.coe_lt_coe_iff.2
      (by linarith [(Nat.le_ceil (-r)).trans_lt (Nat.cast_lt.2 hm)])).trans hrb
  | coe c =>
    refine ⟨fun m ↦ ((c + 1 / ((m : ℝ) + 1) : ℝ) : EReal),
      fun _ _ hmn ↦ EReal.coe_le_coe_iff.2 (add_le_add_right
        (one_div_le_one_div_of_le (by positivity) (by gcongr)) c),
      fun m ↦ EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right c (inv_nat_pos m)),
      (continuous_coe_real_ereal.tendsto c).comp
        (by simpa using (tendsto_const_nhds (x := c)).add tendsto_inv_nat)⟩

private lemma exists_seq_of_liminf_lt {E : Type*} [SeminormedAddCommGroup E]
    {g : ℝ × E → EReal} {z : E} {b : ℕ → EReal}
    (hlt : ∀ k, Filter.liminf g (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) < b k) :
    ∃ (t : ℕ → ℝ) (u : ℕ → E), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 z) ∧ (∀ k, g (t k, u k) < b k) := by
  choose p hp using fun k : ℕ ↦
    ((frequently_lt_of_liminf_lt (by isBoundedDefault) (hlt k)).and_eventually
      (prod_mem_prod (Ioo_mem_nhdsGT (inv_nat_pos k))
        (Metric.ball_mem_nhds z (inv_nat_pos k)))).exists
  exact ⟨fun k ↦ (p k).1, fun k ↦ (p k).2, fun k ↦ (hp k).2.1.1,
    squeeze_zero (fun k ↦ (hp k).2.1.1.le) (fun k ↦ (hp k).2.1.2.le) tendsto_inv_nat,
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (Metric.mem_ball.1 (hp k).2.2).le) tendsto_inv_nat),
    fun k ↦ (hp k).1⟩

/-! ### 1. Composite Setup and Qualification Conditions -/

section CompositeDefinitions

/-- A function `g : H₂ → EReal` is *relatively Lipschitz at `yBar` with constant `ℓ ≥ 0`* if
`|(g y₁).toReal - (g y₂).toReal| ≤ ℓ * ‖y₁ - y₂‖` on `{y | g y ≠ ⊤} ∩ V` for some neighborhood
`V ∈ 𝓝 yBar`. -/
def IsRelativelyLipschitzAt {H₂ : Type*} [NormedAddCommGroup H₂]
    (g : H₂ → EReal) (yBar : H₂) (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∃ V ∈ 𝓝 yBar,
    ∀ y₁ ∈ {y | g y ≠ ⊤} ∩ V, ∀ y₂ ∈ {y | g y ≠ ⊤} ∩ V,
      |(g y₁).toReal - (g y₂).toReal| ≤ ℓ * ‖y₁ - y₂‖

/-- Definitional unfolding of `IsRelativelyLipschitzAt`. -/
theorem isRelativelyLipschitzAt_def {H₂ : Type*} [NormedAddCommGroup H₂]
    (g : H₂ → EReal) (yBar : H₂) (ℓ : ℝ) :
    IsRelativelyLipschitzAt g yBar ℓ = (0 ≤ ℓ ∧ ∃ V ∈ 𝓝 yBar,
      ∀ y₁ ∈ {y | g y ≠ ⊤} ∩ V, ∀ y₂ ∈ {y | g y ≠ ⊤} ∩ V,
        |(g y₁).toReal - (g y₂).toReal| ≤ ℓ * ‖y₁ - y₂‖) := by rfl

/-- Logical characterization of `IsRelativelyLipschitzAt`. -/
@[simp]
theorem isRelativelyLipschitzAt_iff {H₂ : Type*} [NormedAddCommGroup H₂]
    {g : H₂ → EReal} {yBar : H₂} {ℓ : ℝ} :
    IsRelativelyLipschitzAt g yBar ℓ ↔ 0 ≤ ℓ ∧ ∃ V ∈ 𝓝 yBar,
      ∀ y₁ ∈ {y | g y ≠ ⊤} ∩ V, ∀ y₂ ∈ {y | g y ≠ ⊤} ∩ V,
        |(g y₁).toReal - (g y₂).toReal| ≤ ℓ * ‖y₁ - y₂‖ := by rfl

/-- The composition `ψ = g ∘ F` satisfies the *metric subregularity qualification condition
(MSQC) at `xBar` with constant `κ ≥ 0`* if `ψ xBar` is finite and
`dist(x, dom ψ) ≤ κ * dist(F x, dom g)` on a neighborhood of `xBar`. -/
def SatisfiesMSQCWith {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    (ψ : H₁ → EReal) (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ψ xBar ≠ ⊥ ∧ ψ xBar ≠ ⊤ ∧ ∃ U ∈ 𝓝 xBar,
    ∀ x ∈ U, Metric.infDist x {z | ψ z ≠ ⊤} ≤ κ * Metric.infDist (F x) {y | g y ≠ ⊤}

/-- Definitional unfolding of `SatisfiesMSQCWith`. -/
theorem satisfiesMSQCWith_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    (ψ : H₁ → EReal) (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) (κ : ℝ) :
    SatisfiesMSQCWith ψ g F xBar κ = (0 ≤ κ ∧ ψ xBar ≠ ⊥ ∧ ψ xBar ≠ ⊤ ∧ ∃ U ∈ 𝓝 xBar,
      ∀ x ∈ U, Metric.infDist x {z | ψ z ≠ ⊤} ≤ κ * Metric.infDist (F x) {y | g y ≠ ⊤}) := by rfl

/-- Logical characterization of `SatisfiesMSQCWith`. -/
@[simp]
theorem satisfiesMSQCWith_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    {ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar : H₁} {κ : ℝ} :
    SatisfiesMSQCWith ψ g F xBar κ ↔ 0 ≤ κ ∧ ψ xBar ≠ ⊥ ∧ ψ xBar ≠ ⊤ ∧ ∃ U ∈ 𝓝 xBar,
      ∀ x ∈ U, Metric.infDist x {z | ψ z ≠ ⊤} ≤ κ * Metric.infDist (F x) {y | g y ≠ ⊤} := by rfl

/-- The composition `ψ = g ∘ F` satisfies the *metric subregularity qualification condition
(MSQC) at `xBar`* if it satisfies `SatisfiesMSQCWith ψ g F xBar κ` for some `κ ≥ 0`. -/
def SatisfiesMSQC {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    (ψ : H₁ → EReal) (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) : Prop :=
  ∃ κ : ℝ, SatisfiesMSQCWith ψ g F xBar κ

/-- Definitional unfolding of `SatisfiesMSQC`. -/
theorem satisfiesMSQC_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    (ψ : H₁ → EReal) (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁) :
    SatisfiesMSQC ψ g F xBar = (∃ κ : ℝ, SatisfiesMSQCWith ψ g F xBar κ) := by rfl

/-- Logical characterization of `SatisfiesMSQC`. -/
@[simp]
theorem satisfiesMSQC_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    {ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar : H₁} :
    SatisfiesMSQC ψ g F xBar ↔ ∃ κ : ℝ, SatisfiesMSQCWith ψ g F xBar κ := by rfl

/-- Local composite representation of `ψ : H₁ → EReal` around `xBar`: `ψ` is finite at `xBar`,
equals `g ∘ F` on a neighborhood of `xBar`, `F` is twice differentiable at `xBar` in the extended
sense with derivative `DF` and second derivative `H₂F`, and `g` is proper, lower semicontinuous,
convex, and relatively Lipschitz at `F xBar` with constant `ℓ`. -/
def IsCompositeRep {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [MeasureSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ψ : H₁ → EReal) (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁)
    (DF : H₁ →L[ℝ] H₂) (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (ℓ : ℝ) : Prop :=
  ψ xBar ≠ ⊥ ∧ ψ xBar ≠ ⊤ ∧ (∃ O ∈ 𝓝 xBar, ∀ x ∈ O, ψ x = g (F x)) ∧
  IsExtendedTwiceDiffAtVec F xBar DF H₂F ∧ (∀ y, g y ≠ ⊥) ∧ (∃ y, g y ≠ ⊤) ∧
  LowerSemicontinuous g ∧ Convex ℝ (epigraph g) ∧ IsRelativelyLipschitzAt g (F xBar) ℓ

/-- Definitional unfolding of `IsCompositeRep`. -/
theorem isCompositeRep_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [MeasureSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (ψ : H₁ → EReal) (g : H₂ → EReal) (F : H₁ → H₂) (xBar : H₁)
    (DF : H₁ →L[ℝ] H₂) (H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂) (ℓ : ℝ) :
    IsCompositeRep ψ g F xBar DF H₂F ℓ = (ψ xBar ≠ ⊥ ∧ ψ xBar ≠ ⊤ ∧
      (∃ O ∈ 𝓝 xBar, ∀ x ∈ O, ψ x = g (F x)) ∧ IsExtendedTwiceDiffAtVec F xBar DF H₂F ∧
      (∀ y, g y ≠ ⊥) ∧ (∃ y, g y ≠ ⊤) ∧ LowerSemicontinuous g ∧
      Convex ℝ (epigraph g) ∧ IsRelativelyLipschitzAt g (F xBar) ℓ) := by rfl

/-- Logical characterization of `IsCompositeRep`. -/
@[simp]
theorem isCompositeRep_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [MeasureSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar : H₁}
    {DF : H₁ →L[ℝ] H₂} {H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂} {ℓ : ℝ} :
    IsCompositeRep ψ g F xBar DF H₂F ℓ ↔ ψ xBar ≠ ⊥ ∧ ψ xBar ≠ ⊤ ∧
      (∃ O ∈ 𝓝 xBar, ∀ x ∈ O, ψ x = g (F x)) ∧ IsExtendedTwiceDiffAtVec F xBar DF H₂F ∧
      (∀ y, g y ≠ ⊥) ∧ (∃ y, g y ≠ ⊤) ∧ LowerSemicontinuous g ∧
      Convex ℝ (epigraph g) ∧ IsRelativelyLipschitzAt g (F xBar) ℓ := by rfl

end CompositeDefinitions

/-! ### 2. Local Regularity Properties of Composite Functions -/

section CompositeRegularity

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [MeasureSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
  {ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar : H₁}
  {DF : H₁ →L[ℝ] H₂} {H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂} {ℓ : ℝ}

private lemma isCompositeRep_isClosedConvexProper (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) :
    NonsmoothOptimization.IsClosedConvexProper g := by
  rcases hrep with ⟨_, _, _, _, hg_bot, hg_ne, hg_lsc, hg_conv, _⟩
  rw [NonsmoothOptimization.isClosedConvexProper_iff]
  exact ⟨TauCeti.isProper_iff.mpr ⟨hg_bot, hg_ne⟩, hg_lsc, by simpa [epigraph_def] using hg_conv⟩

private lemma isCompositeRep_val_eq (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) :
    ψ xBar = g (F xBar) := by
  rcases hrep with ⟨_, _, ⟨O, hO, hOF⟩, _⟩; exact hOF xBar (mem_of_mem_nhds hO)

private lemma isCompositeRep_g_lipschitzOn_dom (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) :
    ∃ V ∈ 𝓝 (F xBar), (∀ y ∈ V, g y ≠ ⊥) ∧ ∃ ℓ' ≥ (0 : ℝ),
      ∀ y₁ ∈ {y | g y ≠ ⊤} ∩ V, ∀ y₂ ∈ {y | g y ≠ ⊤} ∩ V,
        |(g y₁).toReal - (g y₂).toReal| ≤ ℓ' * ‖y₁ - y₂‖ := by
  rcases hrep with ⟨_, _, _, _, hg_bot, _, _, _, hℓ, V, hV, hg_lip⟩
  exact ⟨V, hV, fun y _ ↦ hg_bot y, ℓ, hℓ, hg_lip⟩

private lemma isCompositeRep_exists_lipschitzOn_dom (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) :
    ∃ W ∈ 𝓝 xBar, (∀ x ∈ W, ψ x ≠ ⊥) ∧ ∃ L ≥ (0 : ℝ),
      ∀ x₁ ∈ {x | ψ x ≠ ⊤} ∩ W, ∀ x₂ ∈ {x | ψ x ≠ ⊤} ∩ W,
        |(ψ x₁).toReal - (ψ x₂).toReal| ≤ L * ‖x₁ - x₂‖ := by
  rcases hrep with ⟨_, _, ⟨O, hO, hOF⟩, hF, hg_bot, _, _, _, hℓ_nonneg, ⟨V, hV, hg_lip⟩⟩
  obtain ⟨K, U_F, hU_F, hF_lip⟩ := hF.exists_lipschitzOnWith
  have hF_cont : ContinuousAt F xBar := hF_lip.continuousOn.continuousAt hU_F
  refine ⟨O ∩ U_F ∩ F ⁻¹' V,
    Filter.inter_mem (Filter.inter_mem hO hU_F) (hF_cont.preimage_mem_nhds hV),
    fun x hx ↦ by rw [hOF x hx.1.1]; exact hg_bot (F x), ℓ * (K : ℝ),
    mul_nonneg hℓ_nonneg K.coe_nonneg, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hy₁ : g (F x₁) ≠ ⊤ := by rw [← hOF x₁ hx₁.2.1.1]; exact hx₁.1
  have hy₂ : g (F x₂) ≠ ⊤ := by rw [← hOF x₂ hx₂.2.1.1]; exact hx₂.1
  rw [hOF x₁ hx₁.2.1.1, hOF x₂ hx₂.2.1.1]
  have h1 := hg_lip (F x₁) ⟨hy₁, hx₁.2.2⟩ (F x₂) ⟨hy₂, hx₂.2.2⟩
  have h2 := lipschitzOnWith_iff_dist_le_mul.mp hF_lip x₁ hx₁.2.1.2 x₂ hx₂.2.1.2
  rw [dist_eq_norm, dist_eq_norm] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 hℓ_nonneg]

/-- A function admitting a composite representation around `xBar` is locally lower semicontinuous
at `xBar`. -/
theorem IsCompositeRep.isLocallyLowerSemicontinuousAt
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) :
    IsLocallyLowerSemicontinuousAt ψ xBar := by
  rcases hrep with ⟨hbot, htop, ⟨O, hO, hOF⟩, hF, _, _, hg_lsc, _, _⟩
  obtain ⟨K, U_F, hU_F, hF_lip⟩ := hF.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem hO hU_F)
  rw [isLocallyLowerSemicontinuousAt_iff]
  refine ⟨hbot, htop, ε, hε, fun α _ ↦ ?_⟩
  have hEq : {v : H₁ | ‖v - xBar‖ ≤ ε ∧ ψ v ≤ (α : EReal)} =
      Metric.closedBall xBar ε ∩ F ⁻¹' {y : H₂ | g y ≤ (α : EReal)} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm,
      Set.mem_preimage]
    refine ⟨fun ⟨hv, hle⟩ ↦ ⟨hv, by rwa [← hOF v (hball (by simpa [Metric.mem_closedBall,
      dist_eq_norm] using hv)).1]⟩, fun ⟨hv, hle⟩ ↦ ⟨hv, by rwa [hOF v (hball (by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv)).1]⟩⟩
  rw [hEq]
  have hcl_g : IsClosed {y : H₂ | g y ≤ (α : EReal)} := by
    rw [← isOpen_compl_iff]; convert hg_lsc.isOpen_preimage (α : EReal) using 1
    ext y; simp [not_le]
  exact (hF_lip.continuousOn.mono fun x hx ↦ (hball hx).2).preimage_isClosed_of_isClosed
    Metric.isClosed_closedBall hcl_g

/-- A function admitting a composite representation around `xBar` is subdifferentially continuous at
`xBar` for every subgradient `vBar`. -/
theorem IsCompositeRep.isSubdifferentiallyContinuousAtFor
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) (vBar : H₁) :
    IsSubdifferentiallyContinuousAtFor ψ xBar vBar := by
  obtain ⟨W, hW, _, L, hL, hlip⟩ := isCompositeRep_exists_lipschitzOn_dom hrep
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hW
  refine isSubdifferentiallyContinuousAtFor_of_lipschitzOn_dom (K := Real.toNNReal L)
    hrep.1 hrep.2.1 hδ ?_
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x₁ hx₁ x₂ hx₂
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]
  exact hlip x₁ ⟨hx₁.1.2, hball hx₁.2⟩ x₂ ⟨hx₂.1.2, hball hx₂.2⟩

end CompositeRegularity

/-! ### 3. Proposition 3.1: First-Order Chain Rules -/

section Proposition31FirstOrder

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [MeasureSpace H₁] [BorelSpace H₁]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H₁)]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
  {ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar : H₁}
  {DF : H₁ →L[ℝ] H₂} {H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂} {ℓ : ℝ}

private lemma tendsto_firstOrder_diffQuotient
    (hF : IsExtendedTwiceDiffAtVec F xBar DF H₂F) (w : H₁) :
    Tendsto (fun p : ℝ × H₁ ↦ p.1⁻¹ • (F (xBar + p.1 • p.2) - F xBar))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 (DF w)) := by
  have hfd : HasFDerivAt F DF xBar := hF.hasStrictFDerivAt.hasFDerivAt
  have hrem : Tendsto (fun p : ℝ × H₁ ↦ p.1⁻¹ • (F (xBar + p.1 • p.2) - F xBar) - DF p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hc : 0 < ε / (‖w‖ + 2) := div_pos hε (by positivity)
    have harg : Tendsto (fun p : ℝ × H₁ ↦ xBar + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 xBar) :=
      tendsto_nhdsGT_prod_nhds (by fun_prop) (by simp)
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (Metric.ball_mem_nhds w one_pos),
      harg.eventually (Asymptotics.isLittleO_iff.mp hfd.isLittleO hc)] with p ⟨ht, hw'⟩ hle
    have ht0 : (0 : ℝ) < p.1 := ht
    have hw'_norm : ‖p.2‖ ≤ ‖w‖ + 1 := by
      have : ‖p.2 - w‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw'
      linarith [norm_sub_norm_le p.2 w]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at hle
    rw [dist_zero_right, show p.1⁻¹ • (F (xBar + p.1 • p.2) - F xBar) - DF p.2 =
      p.1⁻¹ • (F (xBar + p.1 • p.2) - F xBar - DF (p.1 • p.2)) by
        symm; rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul],
      norm_smul, Real.norm_of_nonneg (inv_pos.2 ht0).le]
    calc p.1⁻¹ * ‖F (xBar + p.1 • p.2) - F xBar - DF (p.1 • p.2)‖
        ≤ p.1⁻¹ * (ε / (‖w‖ + 2) * (p.1 * ‖p.2‖)) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.2 ht0).le
      _ = ε / (‖w‖ + 2) * ‖p.2‖ := by field_simp [ht0.ne']
      _ ≤ ε / (‖w‖ + 2) * (‖w‖ + 1) := mul_le_mul_of_nonneg_left hw'_norm hc.le
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < ‖w‖ + 2)]; nlinarith
  simpa using hrem.add ((DF.continuous.tendsto w).comp tendsto_snd)

/-- **Proposition 3.1 (first-order subderivative chain rule)**:
under a composite representation and MSQC at `xBar`,
`dψ(x̄)(w) = dg(F(x̄))(∇F(x̄) w)` for all `w : H₁`. -/
theorem proposition_3_1_subderiv
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hmsqc : SatisfiesMSQC ψ g F xBar) (w : H₁) :
    subderiv ψ xBar w = subderiv g (F xBar) (DF w) := by
  have hval : ψ xBar = g (F xBar) := isCompositeRep_val_eq hrep
  rcases hrep with ⟨_, hψ_top, ⟨O, hO, hOF⟩, hF, hg_bot, _, _, _, hℓ, ⟨V, hV, hg_lip⟩⟩
  rcases hmsqc with ⟨κ, hκ, _, _, U_msqc, hU_msqc, hmsqc_le⟩
  obtain ⟨K, U_F, hU_F, hF_lip⟩ := hF.exists_lipschitzOnWith
  have hF_cont : ContinuousAt F xBar := hF_lip.continuousOn.continuousAt hU_F
  refine le_antisymm ?_ ?_
  · by_cases htop : subderiv g (F xBar) (DF w) = ⊤
    · rw [htop]; exact le_top
    obtain ⟨a, _, ha_gt, ha_tend⟩ := exists_antitone_tendsto_gt htop
    obtain ⟨t, u, ht_pos, ht_zero, hu_tend, hq_lt⟩ := exists_seq_of_liminf_lt
      (g := fun p : ℝ × H₂ ↦
        ((p.1⁻¹ : ℝ) : EReal) * (g (F xBar + p.1 • p.2) + (-(g (F xBar)).toReal : ℝ)))
      (z := DF w) (b := a) fun k ↦ by rw [← subderiv_def]; exact ha_gt k
    let y : ℕ → H₂ := fun k ↦ F xBar + t k • u k
    have hy_dom : ∀ k, g (y k) ≠ ⊤ := fun k hgy ↦ by
      have hk := hq_lt k
      rw [show F xBar + t k • u k = y k from rfl, hgy, EReal.top_add_coe,
        EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 (ht_pos k)))] at hk
      exact not_top_lt hk
    have hFy_o : Tendsto (fun k ↦ (t k)⁻¹ * ‖F (xBar + t k • w) - y k‖) atTop (𝓝 0) := by
      have hF_seq := (tendsto_firstOrder_diffQuotient hF w).comp
        ((tendsto_nhdsGT_zero ht_pos ht_zero).prodMk tendsto_const_nhds)
      refine (tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hF_seq.sub hu_tend)).congr
        fun k ↦ ?_
      rw [show (t k)⁻¹ • (F (xBar + t k • w) - F xBar) - u k =
        (t k)⁻¹ • (F (xBar + t k • w) - y k) by
          symm; dsimp only [y]
          rw [sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul],
        norm_smul, Real.norm_of_nonneg (inv_pos.2 (ht_pos k)).le]
    choose x hx_dom hx_dist using fun k ↦
      (Metric.infDist_lt_iff ⟨xBar, hψ_top⟩).1 (lt_add_of_pos_right
        (Metric.infDist (xBar + t k • w) {z : H₁ | ψ z ≠ ⊤}) (sq_pos_of_pos (ht_pos k)))
    let wSeq : ℕ → H₁ := fun k ↦ (t k)⁻¹ • (x k - xBar)
    have hx_eq : ∀ k, xBar + t k • wSeq k = x k := fun k ↦ by
      dsimp only [wSeq]; rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul]; abel
    have hx_base_tend : Tendsto (fun k ↦ xBar + t k • w) atTop (𝓝 xBar) := by
      simpa using tendsto_const_nhds.add (ht_zero.smul_const w)
    have hw_tend : Tendsto wSeq atTop (𝓝 w) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun k ↦ κ * ((t k)⁻¹ * ‖F (xBar + t k • w) - y k‖) + t k)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using (hFy_o.const_mul κ).add ht_zero)
      filter_upwards [hx_base_tend.eventually hU_msqc] with k hkU
      have ht0 : 0 < t k := ht_pos k
      have hd_g : Metric.infDist (F (xBar + t k • w)) {y' | g y' ≠ ⊤} ≤
          ‖F (xBar + t k • w) - y k‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (s := {y' | g y' ≠ ⊤}) (hy_dom k)
      have h1 := (hmsqc_le _ hkU).trans (mul_le_mul_of_nonneg_left hd_g hκ)
      have h2 : ‖x k - (xBar + t k • w)‖ ≤ κ * ‖F (xBar + t k • w) - y k‖ + (t k) ^ 2 := by
        have hlt := hx_dist k; rw [dist_eq_norm, norm_sub_rev] at hlt; linarith
      rw [show wSeq k - w = (t k)⁻¹ • (x k - (xBar + t k • w)) by
        symm; dsimp only [wSeq]
        rw [sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul],
        norm_smul, Real.norm_of_nonneg (inv_pos.2 ht0).le]
      have hm := mul_le_mul_of_nonneg_left h2 (inv_pos.2 ht0).le
      exact hm.trans_eq (by field_simp [ht0.ne'])
    have hx_tend : Tendsto x atTop (𝓝 xBar) := by
      have h : Tendsto (fun k ↦ xBar + t k • wSeq k) atTop (𝓝 xBar) := by
        simpa using tendsto_const_nhds.add (ht_zero.smul hw_tend)
      exact h.congr hx_eq
    have hy_tend : Tendsto y atTop (𝓝 (F xBar)) := by
      simpa [y] using tendsto_const_nhds.add (ht_zero.smul hu_tend)
    have hFxy_o : Tendsto (fun k ↦ ℓ * ((t k)⁻¹ * ‖F (x k) - y k‖)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ (t k)⁻¹ * ‖F (x k) - y k‖) atTop (𝓝 0) := by
        refine squeeze_zero'
          (g := fun k ↦ (K : ℝ) * ‖wSeq k - w‖ + (t k)⁻¹ * ‖F (xBar + t k • w) - y k‖)
          (Filter.Eventually.of_forall fun k ↦ mul_nonneg (inv_pos.2 (ht_pos k)).le (norm_nonneg _))
          ?_ (by simpa using
            ((tendsto_iff_norm_sub_tendsto_zero.mp hw_tend).const_mul (K : ℝ)).add hFy_o)
        filter_upwards [hx_tend.eventually hU_F, hx_base_tend.eventually hU_F] with k hxU hbaseU
        have ht0 : 0 < t k := ht_pos k
        have hlip_k := lipschitzOnWith_iff_dist_le_mul.mp hF_lip (x k) hxU (xBar + t k • w) hbaseU
        rw [dist_eq_norm, dist_eq_norm] at hlip_k
        have hxw : ‖x k - (xBar + t k • w)‖ = t k * ‖wSeq k - w‖ := by
          rw [show x k - (xBar + t k • w) = t k • (wSeq k - w) by
            rw [← hx_eq k, smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht0.le]
        have hm := mul_le_mul_of_nonneg_left
          (show ‖F (x k) - y k‖ ≤ (K : ℝ) * (t k * ‖wSeq k - w‖) + ‖F (xBar + t k • w) - y k‖ by
            linarith [norm_sub_le_norm_sub_add_norm_sub (F (x k)) (F (xBar + t k • w)) (y k),
              hxw ▸ hlip_k]) (inv_pos.2 ht0).le
        exact hm.trans_eq (by field_simp [ht0.ne'])
      simpa using h0.const_mul ℓ
    have hψ_le : Filter.limsup (fun k ↦ (((t k)⁻¹ : ℝ) : EReal) * (ψ (xBar + t k • wSeq k) +
        (-(ψ xBar).toReal : ℝ))) atTop ≤ subderiv g (F xBar) (DF w) := by
      rw [← ha_tend.limsup_eq, ← add_zero (Filter.limsup a atTop), ← EReal.coe_zero]
      refine (ereal_limsup_mono ?_).trans (ereal_limsup_add_tendsto_coe_le hFxy_o)
      filter_upwards [hx_tend.eventually hO, (hF_cont.tendsto.comp hx_tend).eventually hV,
        hy_tend.eventually hV] with k hxO hFxV hyV
      have hFx_dom : g (F (x k)) ≠ ⊤ := by rw [← hOF (x k) hxO]; exact hx_dom k
      have hlip_g := (abs_le.mp (hg_lip (F (x k)) ⟨hFx_dom, hFxV⟩ (y k) ⟨hy_dom k, hyV⟩)).2
      refine le_trans ?_ (add_le_add_left (hq_lt k).le _)
      rw [hx_eq k, hOF (x k) hxO, hval, ← EReal.coe_toReal hFx_dom (hg_bot _),
        ← EReal.coe_toReal (hy_dom k) (hg_bot _), ← EReal.coe_add, ← EReal.coe_mul,
        ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [mul_le_mul_of_nonneg_left hlip_g (inv_pos.2 (ht_pos k)).le]
    exact (subderiv_def ψ xBar w ▸ ereal_liminf_le_liminf_comp
      ((tendsto_nhdsGT_zero ht_pos ht_zero).prodMk hw_tend) _).trans
      ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hψ_le)
  · let Φ : ℝ × H₁ → ℝ × H₂ := fun p ↦ (p.1, p.1⁻¹ • (F (xBar + p.1 • p.2) - F xBar))
    rw [subderiv_def, subderiv_def]
    refine (ereal_liminf_le_liminf_comp
      (tendsto_fst.prodMk (tendsto_firstOrder_diffQuotient hF w) : Tendsto Φ _ _) _).trans_eq
      (Filter.liminf_congr ?_)
    have harg : Tendsto (fun p : ℝ × H₁ ↦ xBar + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 w) (𝓝 xBar) :=
      tendsto_nhdsGT_prod_nhds (by fun_prop) (by simp)
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem,
      harg.eventually hO] with p ⟨ht, _⟩ hpO
    have hF_eq : F xBar + p.1 • (p.1⁻¹ • (F (xBar + p.1 • p.2) - F xBar)) = F (xBar + p.1 • p.2) :=
      by rw [smul_smul, mul_inv_cancel₀ (show (0 : ℝ) < p.1 from ht).ne', one_smul]; abel
    simp only [hF_eq, hOF _ hpO, hval]

/-- **Proposition 3.1 (tangent cone chain rule)**:
`T_{dom ψ}(x̄) = {w | ∇F(x̄) w ∈ T_{dom g}(F(x̄))}`. -/
theorem proposition_3_1_tangentCone
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hmsqc : SatisfiesMSQC ψ g F xBar) :
    posTangentConeAt {x | ψ x ≠ ⊤} xBar =
      {w : H₁ | DF w ∈ posTangentConeAt {y | g y ≠ ⊤} (F xBar)} := by
  have hval : ψ xBar = g (F xBar) := isCompositeRep_val_eq hrep
  rw [← dom_subderiv_eq_posTangentConeAt_dom hrep.2.1 (isCompositeRep_exists_lipschitzOn_dom hrep),
    ← dom_subderiv_eq_posTangentConeAt_dom (hval ▸ hrep.2.1)
      (isCompositeRep_g_lipschitzOn_dom hrep)]
  ext w; simp [proposition_3_1_subderiv hrep hmsqc w]

/-! ### 4. Proposition 3.1: Subdifferential Chain Rule -/

private lemma isGlobalMin_of_isLocalMin_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → EReal} {p₀ : E} (hbot : ∀ p, Φ p ≠ ⊥) (htop : Φ p₀ ≠ ⊤)
    (hconv : Convex ℝ {q : E × ℝ | Φ q.1 ≤ (q.2 : EReal)})
    (hloc : ∀ᶠ p in 𝓝 p₀, Φ p₀ ≤ Φ p) :
    ∀ p : E, Φ p₀ ≤ Φ p := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hloc
  intro p
  by_cases hp_top : Φ p = ⊤
  · rw [hp_top]; exact le_top
  by_cases hp_eq : p = p₀
  · rw [hp_eq]
  have hnorm_pos : 0 < ‖p - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_eq)
  let t : ℝ := min (1 / 2 : ℝ) (r / (2 * ‖p - p₀‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have hcomb_mem : (1 - t) • p₀ + t • p ∈ Metric.ball p₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, show (1 - t) • p₀ + t • p - p₀ = t • (p - p₀) by
      rw [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : t * ‖p - p₀‖ ≤ r / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le).trans_eq
        (by field_simp [hnorm_pos.ne'])
    linarith
  have hmid := hconv (show (p₀, (Φ p₀).toReal) ∈ _ by simp [EReal.coe_toReal htop (hbot p₀)])
    (show (p, (Φ p).toReal) ∈ _ by simp [EReal.coe_toReal hp_top (hbot p)])
    (show 0 ≤ 1 - t by linarith [min_le_left (1 / 2 : ℝ) (r / (2 * ‖p - p₀‖))]) ht_pos.le (by ring)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmid
  have hle : ((Φ p₀).toReal : EReal) ≤
      (((1 - t) * (Φ p₀).toReal + t * (Φ p).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal htop (hbot p₀)).symm ▸ (hball hcomb_mem).trans hmid
  rw [EReal.coe_le_coe_iff] at hle
  rw [← EReal.coe_toReal htop (hbot p₀), ← EReal.coe_toReal hp_top (hbot p), EReal.coe_le_coe_iff]
  nlinarith

omit [FiniteDimensional ℝ H₁] [MeasureSpace H₁] [BorelSpace H₁]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H₁)]
  [FiniteDimensional ℝ H₂] in
private lemma convexOn_linPenalty (DF : H₁ →L[ℝ] H₂) (x₀ v₀ : H₁) (y₀ : H₂)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun p : H₁ × H₂ ↦
      M * ‖y₀ + DF (p.1 - x₀) - p.2‖ - ⟪v₀, p.1 - x₀⟫_ℝ + c * ‖p.1 - x₀‖) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hx0 : (a • p₁.1 + b • p₂.1) - x₀ = a • (p₁.1 - x₀) + b • (p₂.1 - x₀) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  have hlin : y₀ + DF ((a • p₁.1 + b • p₂.1) - x₀) - (a • p₁.2 + b • p₂.2) =
      a • (y₀ + DF (p₁.1 - x₀) - p₁.2) + b • (y₀ + DF (p₂.1 - x₀) - p₂.2) := by
    rw [hx0, map_add, map_smul, map_smul, smul_sub, smul_add, smul_sub, smul_add,
      show a • y₀ + a • DF (p₁.1 - x₀) - a • p₁.2 + (b • y₀ + b • DF (p₂.1 - x₀) - b • p₂.2) =
        (a + b) • y₀ + (a • DF (p₁.1 - x₀) + b • DF (p₂.1 - x₀)) - (a • p₁.2 + b • p₂.2) by
        rw [add_smul]; abel, hab, one_smul]
  have h1 := norm_add_le (a • (y₀ + DF (p₁.1 - x₀) - p₁.2)) (b • (y₀ + DF (p₂.1 - x₀) - p₂.2))
  have h2 := norm_add_le (a • (p₁.1 - x₀)) (b • (p₂.1 - x₀))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h1 h2
  change M * ‖y₀ + DF ((a • p₁.1 + b • p₂.1) - x₀) - (a • p₁.2 + b • p₂.2)‖ -
      ⟪v₀, (a • p₁.1 + b • p₂.1) - x₀⟫_ℝ + c * ‖(a • p₁.1 + b • p₂.1) - x₀‖ ≤ _
  rw [hlin, hx0, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left h1 hM, mul_le_mul_of_nonneg_left h2 hc]

omit [MeasureSpace H₁] [BorelSpace H₁]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H₁)] in
private lemma extract_subgrad_from_linPenalty_min
    {g : H₂ → EReal} (DF : H₁ →L[ℝ] H₂) (x₀ v₀ : H₁) (y₀ : H₂) {M c : ℝ}
    (hg_bot : ∀ y, g y ≠ ⊥) (hg_top : g y₀ ≠ ⊤)
    (hg_conv : Convex ℝ (epigraph g)) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hloc : ∀ᶠ p : H₁ × H₂ in 𝓝 (x₀, y₀),
      g y₀ ≤ g p.2 + ((M * ‖y₀ + DF (p.1 - x₀) - p.2‖ - ⟪v₀, p.1 - x₀⟫_ℝ +
        c * ‖p.1 - x₀‖ : ℝ) : EReal)) :
    ∃ z₀ ∈ TauCeti.subdifferential (innerₗ H₂) g y₀,
      ‖z₀‖ ≤ M ∧ ‖v₀ - DF.adjoint z₀‖ ≤ c := by
  let φ₁ : H₁ × H₂ → EReal := fun p ↦ g p.2
  let h₂ : H₁ × H₂ → ℝ := fun p ↦
    M * ‖y₀ + DF (p.1 - x₀) - p.2‖ - ⟪v₀, p.1 - x₀⟫_ℝ + c * ‖p.1 - x₀‖
  let φ₂ : H₁ × H₂ → EReal := fun p ↦ (h₂ p : EReal)
  let Ψ : H₁ × H₂ → EReal := fun p ↦ φ₁ p + φ₂ p
  have hh₂_p₀ : h₂ (x₀, y₀) = 0 := by simp [h₂]
  have hΨ_p₀ : Ψ (x₀, y₀) = g y₀ := by simp [Ψ, φ₁, φ₂, hh₂_p₀]
  have hh₂_conv : ConvexOn ℝ Set.univ h₂ := convexOn_linPenalty DF x₀ v₀ y₀ hM hc
  have hconv₁ : Convex ℝ {q : (H₁ × H₂) × ℝ | φ₁ q.1 ≤ (q.2 : EReal)} :=
    fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦
      (epigraph_def g ▸ hg_conv) (show (q₁.1.2, q₁.2) ∈ _ from hq₁)
        (show (q₂.1.2, q₂.2) ∈ _ from hq₂) ha hb hab
  have hconv₂ : Convex ℝ {q : (H₁ × H₂) × ℝ | φ₂ q.1 ≤ (q.2 : EReal)} := by
    rintro ⟨p₁, r₁⟩ hq₁ ⟨p₂, r₂⟩ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, φ₂, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul] at hq₁ hq₂ ⊢
    have h4 := hh₂_conv.2 (Set.mem_univ p₁) (Set.mem_univ p₂) ha hb hab
    simp only [smul_eq_mul] at h4
    nlinarith [mul_le_mul_of_nonneg_left hq₁ ha, mul_le_mul_of_nonneg_left hq₂ hb]
  have hconvΨ : Convex ℝ {q : (H₁ × H₂) × ℝ | Ψ q.1 ≤ (q.2 : EReal)} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Ψ, φ₁, φ₂] at hq₁ hq₂ ⊢
    have hshift : ∀ q : (H₁ × H₂) × ℝ,
        g q.1.2 + (h₂ q.1 : EReal) ≤ (q.2 : EReal) → (q.1.2, q.2 - h₂ q.1) ∈ epigraph g := by
      intro q hq; rw [epigraph_def]
      have h := add_le_add_left hq ((-h₂ q.1 : ℝ) : EReal)
      rw [ereal_add_neg_coe_cancel, ← EReal.coe_add] at h; simpa [sub_eq_add_neg] using h
    have h3 := hg_conv (hshift q₁ hq₁) (hshift q₂ hq₂) ha hb hab
    rw [epigraph_def] at h3
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h3
    have h4 := hh₂_conv.2 (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at h4
    refine (add_le_add h3 (EReal.coe_le_coe_iff.mpr h4)).trans_eq ?_
    rw [← EReal.coe_add]; congr 1; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  have hΨ_bot : ∀ p, Ψ p ≠ ⊥ := fun p ↦ EReal.add_ne_bot_iff.mpr ⟨hg_bot p.2, EReal.coe_ne_bot _⟩
  have hglobal : ∀ p : H₁ × H₂, Ψ (x₀, y₀) ≤ Ψ p :=
    isGlobalMin_of_isLocalMin_convex hΨ_bot (hΨ_p₀ ▸ hg_top) hconvΨ
      (by simpa [hΨ_p₀, Ψ, φ₁, φ₂, h₂] using hloc)
  have hzero_mem : (0 : StrongDual ℝ (H₁ × H₂)) ∈
      TauCeti.subdifferential TauCeti.strongDualPairing Ψ (x₀, y₀) := by
    rw [TauCeti.mem_subdifferential_iff]
    exact ⟨hΨ_bot _, hΨ_p₀ ▸ hg_top,
      fun p ↦ by simpa [TauCeti.strongDualPairing_apply] using hglobal p⟩
  have hqual : TauCeti.HasFenchelQualification φ₁ φ₂ (ContinuousLinearMap.id ℝ (H₁ × H₂)) := by
    rw [TauCeti.hasFenchelQualification_iff]
    refine ⟨fun p ↦ hg_bot p.2, fun _ ↦ EReal.coe_ne_bot _, (x₀, y₀),
      Metric.ball (x₀, y₀) 1, M * (‖DF‖ + 1) + ‖v₀‖ + c,
      Metric.ball_mem_nhds _ one_pos, hg_top, fun p hp ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hp1 : ‖p.1 - x₀‖ ≤ 1 := (norm_fst_le (p - (x₀, y₀))).trans hp.le
    have hp2 : ‖p.2 - y₀‖ ≤ 1 := (norm_snd_le (p - (x₀, y₀))).trans hp.le
    have hnorm_lin : ‖y₀ + DF (p.1 - x₀) - p.2‖ ≤ ‖DF‖ + 1 := by
      rw [show y₀ + DF (p.1 - x₀) - p.2 = DF (p.1 - x₀) - (p.2 - y₀) by abel]
      nlinarith [norm_sub_le (DF (p.1 - x₀)) (p.2 - y₀), DF.le_opNorm (p.1 - x₀), norm_nonneg DF]
    have hneg_inner : -⟪v₀, p.1 - x₀⟫_ℝ ≤ ‖v₀‖ := by
      have h1 : ⟪v₀, -(p.1 - x₀)⟫_ℝ ≤ ‖v₀‖ * ‖-(p.1 - x₀)‖ := real_inner_le_norm _ _
      rw [inner_neg_right, norm_neg] at h1; nlinarith [norm_nonneg v₀]
    exact EReal.coe_le_coe_iff.mpr
      (by dsimp only [h₂]; nlinarith [mul_le_mul_of_nonneg_left hnorm_lin hM,
        mul_le_mul_of_nonneg_left hp1 hc])
  rw [hqual.subdifferential_add_eq hconv₁ hconv₂ (x₀, y₀)] at hzero_mem
  obtain ⟨w₁Star, hw₁, w₂Star, hw₂, hadd⟩ := Set.mem_add.mp hzero_mem
  rw [TauCeti.mem_subdifferential_iff] at hw₁
  rw [eq_neg_of_add_eq_zero_right hadd, TauCeti.mem_subdifferential_iff] at hw₂
  have hw₁_fst : ∀ h₁ : H₁, w₁Star (h₁, 0) = 0 := by
    have hle : ∀ h₁ : H₁, w₁Star (h₁, 0) ≤ 0 := fun h₁ ↦ by
      have hsub := hw₁.2.2 (x₀ + h₁, y₀)
      simp only [φ₁, TauCeti.strongDualPairing_apply, Prod.mk_sub_mk, add_sub_cancel_left,
        sub_self] at hsub
      rw [← EReal.coe_toReal hg_top (hg_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
      linarith
    intro h₁
    have h2 := hle (-h₁)
    rw [show (-h₁, (0 : H₂)) = -(h₁, (0 : H₂)) from by ext <;> simp, map_neg] at h2
    linarith [hle h₁]
  let zStar : StrongDual ℝ H₂ := w₁Star.comp (ContinuousLinearMap.inr ℝ H₁ H₂)
  let z₀ : H₂ := (InnerProductSpace.toDual ℝ H₂).symm zStar
  have hw₁_apply : ∀ (h₁ : H₁) (h₂' : H₂), w₁Star (h₁, h₂') = ⟪z₀, h₂'⟫_ℝ := fun h₁ h₂' ↦ by
    rw [show (h₁, h₂') = (h₁, 0) + (0, h₂') from by ext <;> simp, map_add, hw₁_fst h₁, zero_add]
    exact congrArg (fun f : StrongDual ℝ H₂ ↦ f h₂')
      ((InnerProductSpace.toDual ℝ H₂).apply_symm_apply zStar).symm
  have hw₂_ineq : ∀ (h₁ : H₁) (h₂' : H₂),
      -⟪z₀, h₂'⟫_ℝ ≤ M * ‖DF h₁ - h₂'‖ - ⟪v₀, h₁⟫_ℝ + c * ‖h₁‖ := fun h₁ h₂' ↦ by
    have hsub := hw₂.2.2 (x₀ + h₁, y₀ + h₂')
    rw [TauCeti.strongDualPairing_apply] at hsub
    change (h₂ (x₀, y₀) : EReal) + (((-w₁Star) ((x₀ + h₁, y₀ + h₂') - (x₀, y₀)) : ℝ) : EReal) ≤
      (h₂ (x₀ + h₁, y₀ + h₂') : EReal) at hsub
    rw [hh₂_p₀, EReal.coe_zero, zero_add, EReal.coe_le_coe_iff, Prod.mk_sub_mk,
      add_sub_cancel_left, add_sub_cancel_left, neg_apply, hw₁_apply] at hsub
    dsimp only [h₂] at hsub
    rwa [add_sub_cancel_left, show y₀ + DF h₁ - (y₀ + h₂') = DF h₁ - h₂' by abel] at hsub
  refine ⟨z₀, ?_, ?_, ?_⟩
  · rw [TauCeti.mem_subdifferential_iff]; refine ⟨hg_bot _, hg_top, fun y ↦ ?_⟩
    have hsub := hw₁.2.2 (x₀, y)
    simp only [φ₁, TauCeti.strongDualPairing_apply, Prod.mk_sub_mk, sub_self, hw₁_apply] at hsub
    rwa [innerₗ_apply_apply, real_inner_comm]
  · by_cases hz0 : z₀ = 0
    · simpa [hz0] using hM
    have h1 := hw₂_ineq 0 (-z₀)
    simp only [map_zero, zero_sub, inner_neg_right, neg_neg, inner_zero_right, sub_zero,
      norm_zero, mul_zero, add_zero, real_inner_self_eq_norm_sq] at h1
    exact le_of_mul_le_mul_right (by simpa [sq] using h1) (norm_pos_iff.mpr hz0)
  · let d : H₁ := v₀ - DF.adjoint z₀
    change ‖d‖ ≤ c
    by_cases hd0 : d = 0
    · rw [hd0, norm_zero]; exact hc
    have h1 := hw₂_ineq d (DF d)
    simp only [sub_self, norm_zero, mul_zero, zero_sub] at h1
    rw [← ContinuousLinearMap.adjoint_inner_left] at h1
    have h2 : ‖d‖ ^ 2 ≤ c * ‖d‖ := by
      rw [← real_inner_self_eq_norm_sq]
      have hsplit : ⟪v₀ - DF.adjoint z₀, d⟫_ℝ = ⟪v₀, d⟫_ℝ - ⟪DF.adjoint z₀, d⟫_ℝ :=
        inner_sub_left _ _ _
      dsimp only [d] at hsplit ⊢; linarith
    exact le_of_mul_le_mul_right (by simpa [sq] using h2) (norm_pos_iff.mpr hd0)

omit [MeasureSpace H₁] [BorelSpace H₁]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H₁)] in
private lemma exists_approx_subgrad_at_frechet
    {ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar : H₁}
    {DF : H₁ →L[ℝ] H₂} {ℓ κ : ℝ} {K : ℝ≥0} {O U_msqc U_F : Set H₁} {V : Set H₂}
    (hψ_top : ψ xBar ≠ ⊤) (hOF : ∀ x ∈ O, ψ x = g (F x))
    (hg_bot : ∀ y, g y ≠ ⊥) (hg_conv : Convex ℝ (epigraph g)) (hℓ : 0 ≤ ℓ)
    (hg_lip : ∀ y₁ ∈ {y | g y ≠ ⊤} ∩ V, ∀ y₂ ∈ {y | g y ≠ ⊤} ∩ V,
      |(g y₁).toReal - (g y₂).toReal| ≤ ℓ * ‖y₁ - y₂‖)
    (hκ : 0 ≤ κ)
    (hmsqc : ∀ x ∈ U_msqc, Metric.infDist x {z | ψ z ≠ ⊤} ≤ κ * Metric.infDist (F x) {y | g y ≠ ⊤})
    (hF_lip : LipschitzOnWith K F U_F) {x₀ v₀ v : H₁} {ε η r : ℝ}
    (hv₀ : v₀ ∈ innerFrechetSubdiff ψ x₀) (hv₀_norm : ‖v₀‖ ≤ ‖v‖ + 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hη_nonneg : 0 ≤ η) (hr_pos : 0 < r)
    (hball_O : Metric.ball x₀ (2 * r) ⊆ O) (hball_UF : Metric.ball x₀ (2 * r) ⊆ U_F)
    (hball_U : Metric.ball x₀ r ⊆ U_msqc)
    (hball_FV : ∀ x ∈ Metric.ball x₀ (2 * r), F x ∈ V) (hball_V : Metric.ball (F x₀) r ⊆ V)
    (hstrict_x₀ : ∀ x ∈ Metric.ball x₀ r, ‖F x - F x₀ - DF (x - x₀)‖ ≤ η * ‖x - x₀‖) :
    let M : ℝ := ℓ * ((K : ℝ) * (κ + 1) + 1) + (κ + 1) * (‖v‖ + 2)
    ∃ y₀ ∈ TauCeti.subdifferential (innerₗ H₂) g (F x₀),
      ‖y₀‖ ≤ M ∧ ‖v₀ - DF.adjoint y₀‖ ≤ ε + M * η := by
  intro M
  have hM_nonneg : 0 ≤ M := by positivity
  rcases mem_innerFrechetSubdiff_iff_exists_pos.mp hv₀ with ⟨_, hψx₀_top, hfr⟩
  obtain ⟨δ_fr, hδ_fr_pos, hfr_bound⟩ := hfr ε hε_pos
  have hx₀_UF : x₀ ∈ U_F := hball_UF (Metric.mem_ball_self (by linarith))
  have hψx₀_eq : ψ x₀ = g (F x₀) := hOF x₀ (hball_O (Metric.mem_ball_self (by linarith)))
  have hgx₀_top : g (F x₀) ≠ ⊤ := hψx₀_eq ▸ hψx₀_top
  let r₀ : ℝ := min r (δ_fr / 2)
  have hr₀_pos : 0 < r₀ := lt_min hr_pos (by linarith)
  let r' : ℝ := r₀ / (((K : ℝ) + 1) * (κ + 2))
  have hr'_pos : 0 < r' := div_pos hr₀_pos (by positivity)
  have hr'_le_r₀ : r' ≤ r₀ := div_le_self hr₀_pos.le (by nlinarith [K.coe_nonneg])
  have hr'_le_r : r' ≤ r := hr'_le_r₀.trans (min_le_left _ _)
  refine extract_subgrad_from_linPenalty_min DF x₀ v₀ (F x₀) hg_bot hgx₀_top hg_conv
    hM_nonneg (by positivity) ?_
  rw [nhds_prod_eq]
  refine Filter.mem_of_superset
    (prod_mem_prod (Metric.ball_mem_nhds x₀ hr'_pos) (Metric.ball_mem_nhds (F x₀) hr'_pos)) ?_
  rintro ⟨x, y⟩ ⟨hx_b, hy_b⟩
  change g (F x₀) ≤ g y + _
  by_cases hgy : g y = ⊤
  · rw [hgy, EReal.top_add_coe]; exact le_top
  have hx_norm : ‖x - x₀‖ < r' := by simpa [Metric.mem_ball, dist_eq_norm] using hx_b
  have hy_norm : ‖y - F x₀‖ < r' := by simpa [Metric.mem_ball, dist_eq_norm] using hy_b
  have hx_r : x ∈ Metric.ball x₀ r := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hx_2r : x ∈ Metric.ball x₀ (2 * r) := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hFx_y : ‖F x - y‖ < ((K : ℝ) + 1) * r' := by
    have hlip_x := lipschitzOnWith_iff_dist_le_mul.mp hF_lip x (hball_UF hx_2r) x₀ hx₀_UF
    rw [dist_eq_norm, dist_eq_norm] at hlip_x
    have htri := norm_sub_le_norm_sub_add_norm_sub (F x) (F x₀) y
    rw [norm_sub_rev (F x₀) y] at htri; nlinarith [K.coe_nonneg]
  have hex_xHat : ∃ xHat : H₁, ψ xHat ≠ ⊤ ∧ ‖xHat - x‖ ≤ (κ + 1) * ‖F x - y‖ := by
    by_cases hFxy0 : F x = y
    · exact ⟨x, by rw [hOF x (hball_O hx_2r), hFxy0]; exact hgy, by simp [hFxy0]⟩
    · have hpos : 0 < ‖F x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hFxy0)
      have hd_g : Metric.infDist (F x) {y' | g y' ≠ ⊤} ≤ ‖F x - y‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (s := {y' | g y' ≠ ⊤}) hgy
      have hinf : Metric.infDist x {z | ψ z ≠ ⊤} < (κ + 1) * ‖F x - y‖ :=
        ((hmsqc x (hball_U hx_r)).trans (mul_le_mul_of_nonneg_left hd_g hκ)).trans_lt (by nlinarith)
      obtain ⟨xHat, hxHat_dom, hxHat_d⟩ := (Metric.infDist_lt_iff ⟨xBar, hψ_top⟩).mp hinf
      rw [dist_eq_norm, norm_sub_rev] at hxHat_d; exact ⟨xHat, hxHat_dom, hxHat_d.le⟩
  obtain ⟨xHat, hxHat_dom, hxHat_le⟩ := hex_xHat
  have hxHat_x0_lt : ‖xHat - x₀‖ < 2 * r₀ := by
    have h1 : (κ + 1) * ‖F x - y‖ < r₀ := by
      have hm := (mul_le_mul_of_nonneg_left hFx_y.le (by linarith : 0 ≤ κ + 1)).trans_eq
        (show (κ + 1) * (((K : ℝ) + 1) * r') = r₀ * ((κ + 1) / (κ + 2)) by
          dsimp only [r']; field_simp [show ((K : ℝ) + 1) ≠ 0 by positivity,
            show κ + 2 ≠ 0 by positivity])
      exact hm.trans_lt (mul_lt_of_lt_one_right hr₀_pos ((div_lt_one (by positivity)).mpr
        (by linarith)))
    linarith [norm_sub_le_norm_sub_add_norm_sub xHat x x₀]
  have hxHat_2r : xHat ∈ Metric.ball x₀ (2 * r) := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [min_le_left r (δ_fr / 2)]
  have hψHat_eq : ψ xHat = g (F xHat) := hOF xHat (hball_O hxHat_2r)
  have hgHat_top : g (F xHat) ≠ ⊤ := hψHat_eq ▸ hxHat_dom
  have hFr_real : (g (F x₀)).toReal + ⟪v₀, xHat - x₀⟫_ℝ - ε * ‖xHat - x₀‖ ≤
      (g (F xHat)).toReal := by
    have h1 := hfr_bound xHat (by linarith [min_le_right r (δ_fr / 2)])
    rw [hψx₀_eq, hψHat_eq] at h1
    rwa [← EReal.coe_toReal hgHat_top (hg_bot _), EReal.coe_le_coe_iff] at h1
  have hlip_g_xy : (g (F xHat)).toReal - (g y).toReal ≤
      ℓ * ((K : ℝ) * (κ + 1) + 1) * ‖F x - y‖ := by
    have hy_V : y ∈ V := hball_V (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
    have h1 := (abs_le.mp (hg_lip (F xHat) ⟨hgHat_top, hball_FV xHat hxHat_2r⟩ y ⟨hgy, hy_V⟩)).2
    have h2 := lipschitzOnWith_iff_dist_le_mul.mp hF_lip xHat (hball_UF hxHat_2r) x (hball_UF hx_2r)
    rw [dist_eq_norm, dist_eq_norm] at h2
    have h3 : ‖F xHat - y‖ ≤ ((K : ℝ) * (κ + 1) + 1) * ‖F x - y‖ := by
      nlinarith [norm_sub_le_norm_sub_add_norm_sub (F xHat) (F x) y, K.coe_nonneg]
    nlinarith [mul_le_mul_of_nonneg_left h3 hℓ]
  have hinner_diff : ⟪v₀, x - xHat⟫_ℝ ≤ (‖v‖ + 1) * (κ + 1) * ‖F x - y‖ := by
    have h1 : ⟪v₀, x - xHat⟫_ℝ ≤ ‖v₀‖ * ‖xHat - x‖ := by
      rw [norm_sub_rev]; exact real_inner_le_norm _ _
    linarith [h1.trans (mul_le_mul hv₀_norm hxHat_le (norm_nonneg _) (by positivity))]
  have hnorm_hat : ε * ‖xHat - x₀‖ ≤ ε * ‖x - x₀‖ + (κ + 1) * ‖F x - y‖ := by
    nlinarith [norm_sub_le_norm_sub_add_norm_sub xHat x x₀, norm_nonneg (xHat - x),
      norm_nonneg (F x - y)]
  have hF_lin : ‖F x - y‖ ≤ ‖F x₀ + DF (x - x₀) - y‖ + η * ‖x - x₀‖ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (F x) (F x₀ + DF (x - x₀)) y
    rw [show F x - (F x₀ + DF (x - x₀)) = F x - F x₀ - DF (x - x₀) by abel] at htri
    linarith [hstrict_x₀ x hx_r]
  have hinner_split : ⟪v₀, xHat - x₀⟫_ℝ = ⟪v₀, x - x₀⟫_ℝ - ⟪v₀, x - xHat⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [← EReal.coe_toReal hgx₀_top (hg_bot _), ← EReal.coe_toReal hgy (hg_bot _),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  dsimp only [M] at hM_nonneg ⊢; nlinarith [norm_nonneg (F x - y), norm_nonneg (x - x₀)]

/-- **Proposition 3.1 (subdifferential chain rule)**:
under a composite representation and MSQC at `xBar`,
`∂_p ψ(x̄) = ∂ψ(x̄) = ∇F(x̄)* ∂g(F(x̄))`. -/
theorem proposition_3_1_subdiff
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hmsqc : SatisfiesMSQC ψ g F xBar) :
    proximalSubdiff ψ xBar = innerLimitingSubdiff ψ xBar ∧
    innerLimitingSubdiff ψ xBar = (DF.adjoint) '' innerLimitingSubdiff g (F xBar) := by
  have hg_ccp := isCompositeRep_isClosedConvexProper hrep
  have hval : ψ xBar = g (F xBar) := isCompositeRep_val_eq hrep
  have hsub_g_eq : innerLimitingSubdiff g (F xBar) =
      TauCeti.subdifferential (innerₗ H₂) g (F xBar) :=
    NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper
      hg_ccp (F xBar)
  have h1 : (DF.adjoint) '' innerLimitingSubdiff g (F xBar) ⊆ proximalSubdiff ψ xBar := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hsub_g_eq, TauCeti.mem_subdifferential_iff] at hy
    rcases hrep with ⟨hψ_bot, hψ_top, ⟨O, hO, hOF⟩, hF, _, _, _, _, _⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (Filter.inter_mem hO (Asymptotics.isLittleO_iff.mp hF.quadraticExpansion one_pos))
    rw [mem_proximalSubdiff_iff]
    refine ⟨hψ_bot, hψ_top, ‖y‖ * (‖H₂F‖ + 2), by positivity, δ, hδ, fun x hx ↦ ?_⟩
    have hxrem : ‖F x - F xBar - DF (x - xBar) - (1 / 2 : ℝ) • H₂F (x - xBar) (x - xBar)‖ ≤
        ‖x - xBar‖ ^ 2 := by
      simpa only [Set.mem_ofPred_eq, one_mul, Real.norm_of_nonneg (sq_nonneg _)] using (hball hx).2
    have hgy := hy.2.2 (F x)
    rw [innerₗ_apply_apply, real_inner_comm] at hgy
    rw [hOF x (hball hx).1]
    have hH₂ : ‖(1 / 2 : ℝ) • H₂F (x - xBar) (x - xBar)‖ ≤ (1 / 2) * ‖H₂F‖ * ‖x - xBar‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [(H₂F (x - xBar)).le_opNorm (x - xBar), H₂F.le_opNorm (x - xBar),
        norm_nonneg (x - xBar)]
    have hrem_inner : ⟪y, F x - F xBar - DF (x - xBar)⟫_ℝ ≥
        -(‖y‖ * (‖H₂F‖ + 2) / 2) * ‖x - xBar‖ ^ 2 := by
      set R := F x - F xBar - DF (x - xBar) - (1 / 2 : ℝ) • H₂F (x - xBar) (x - xBar)
      have hnorm_le : ‖F x - F xBar - DF (x - xBar)‖ ≤ ((1 / 2) * ‖H₂F‖ + 1) * ‖x - xBar‖ ^ 2 := by
        rw [show F x - F xBar - DF (x - xBar) = (1 / 2 : ℝ) • H₂F (x - xBar) (x - xBar) + R by
          dsimp only [R]; abel]
        linarith [norm_add_le ((1 / 2 : ℝ) • H₂F (x - xBar) (x - xBar)) R]
      have hcs : -⟪y, F x - F xBar - DF (x - xBar)⟫_ℝ ≤ ‖y‖ * ‖F x - F xBar - DF (x - xBar)‖ := by
        rw [← inner_neg_right, ← norm_neg (F x - F xBar - DF (x - xBar))]
        exact real_inner_le_norm _ _
      nlinarith [mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg y)]
    rw [inner_sub_right] at hrem_inner
    have hreal : (ψ xBar).toReal + ⟪DF.adjoint y, x - xBar⟫_ℝ -
        (‖y‖ * (‖H₂F‖ + 2) / 2) * ‖x - xBar‖ ^ 2 ≤ (g (F xBar)).toReal + ⟪y, F x - F xBar⟫_ℝ := by
      rw [hval, ContinuousLinearMap.adjoint_inner_left]; linarith
    refine (EReal.coe_le_coe_iff.mpr hreal).trans ?_
    rw [EReal.coe_add, EReal.coe_toReal hy.2.1 hy.1]; exact hgy
  have h2 := proximalSubdiff_subset_innerLimitingSubdiff ψ xBar
  have h3 : innerLimitingSubdiff ψ xBar ⊆ (DF.adjoint) '' innerLimitingSubdiff g (F xBar) := by
    intro v hv
    rcases mem_innerLimitingSubdiff_iff_exists_seq.mp hv with
      ⟨_, _, xSeq, dSeq, hd_fr, hx_tend, hψ_tend, hd_tend⟩
    rcases hrep with ⟨_, hψ_top, ⟨O, hO, hOF⟩, hF, hg_bot, _, _, hg_conv, hℓ, ⟨V, hV, hg_lip⟩⟩
    rcases hmsqc with ⟨κ, hκ, _, _, U_msqc, hU_msqc, hmsqc_le⟩
    obtain ⟨K, U_F, hU_F, hF_lip⟩ := hF.exists_lipschitzOnWith
    have hF_cont : ContinuousAt F xBar := hF_lip.continuousOn.continuousAt hU_F
    obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hO hU_F) hU_msqc)
        (hF_cont.preimage_mem_nhds hV))
    obtain ⟨ρ₂, hρ₂, hρ₂_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
    let M : ℝ := ℓ * ((K : ℝ) * (κ + 1) + 1) + (κ + 1) * (‖v‖ + 2)
    have hex_n : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧
        ∃ y₀ ∈ TauCeti.subdifferential (innerₗ H₂) g (F (xSeq k)),
          ‖y₀‖ ≤ M ∧ ‖dSeq k - DF.adjoint y₀‖ ≤ (1 + M) / ((n : ℝ) + 1) := fun n ↦ by
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε_pos : 0 < ε := inv_nat_pos n
      have hε_le : ε ≤ 1 := by dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
      have hst_mem := Asymptotics.isLittleO_iff.mp
        (hasStrictFDerivAt_iff_isLittleO.mp hF.hasStrictFDerivAt) hε_pos
      rw [nhds_prod_eq] at hst_mem
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp hst_mem
      obtain ⟨ρ_st, hρ_st, hρ_st_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem hP hQ)
      let ρ : ℝ := min (min (ρ₁ / 3) (ρ_st / 2)) ρ₂
      have hρ_pos : 0 < ρ := lt_min (lt_min (by positivity) (by positivity)) hρ₂
      have hev : ∀ᶠ k in atTop, n ≤ k ∧ xSeq k ∈ Metric.ball xBar ρ ∧
          F (xSeq k) ∈ Metric.ball (F xBar) (ρ₂ / 2) ∧ ‖dSeq k - v‖ < 1 :=
        ((eventually_ge_atTop n).and (hx_tend.eventually (Metric.ball_mem_nhds xBar hρ_pos))).and
          (((hF_cont.tendsto.comp hx_tend).eventually
            (Metric.ball_mem_nhds (F xBar) (by positivity))).and
            ((tendsto_iff_norm_sub_tendsto_zero.mp hd_tend).eventually (Iio_mem_nhds one_pos)))
          |>.mono fun k ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩
      obtain ⟨k, hnk, hxk, hFxk, hdk⟩ := hev.exists
      let r : ℝ := min ρ (ρ₂ / 2)
      have hr_pos : 0 < r := lt_min hρ_pos (by positivity)
      have h2r_sub : Metric.ball (xSeq k) (2 * r) ⊆ Metric.ball xBar ρ₁ := fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz hxk ⊢
        have hρ_le : ρ ≤ ρ₁ / 3 := (min_le_left _ _).trans (min_le_left _ _)
        linarith [norm_sub_le_norm_sub_add_norm_sub z (xSeq k) xBar, min_le_left ρ (ρ₂ / 2)]
      have hr_st_sub : Metric.ball (xSeq k) r ⊆ Metric.ball xBar ρ_st := fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz hxk ⊢
        have hρ_le : ρ ≤ ρ_st / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [norm_sub_le_norm_sub_add_norm_sub z (xSeq k) xBar, min_le_left ρ (ρ₂ / 2)]
      have hball_V' : Metric.ball (F (xSeq k)) r ⊆ V := fun y hy ↦ by
        refine hρ₂_sub ?_; rw [Metric.mem_ball, dist_eq_norm] at hy hFxk ⊢
        linarith [norm_sub_le_norm_sub_add_norm_sub y (F (xSeq k)) (F xBar),
          min_le_right ρ (ρ₂ / 2)]
      obtain ⟨y₀, hy₀_mem, hy₀_norm, hadj⟩ := exists_approx_subgrad_at_frechet (v := v)
        hψ_top hOF hg_bot hg_conv hℓ hg_lip hκ hmsqc_le hF_lip (hd_fr k)
        (by linarith [norm_sub_norm_le (dSeq k) v]) hε_pos hε_le hε_pos.le hr_pos
        (fun z hz ↦ (hρ₁_sub (h2r_sub hz)).1.1.1) (fun z hz ↦ (hρ₁_sub (h2r_sub hz)).1.1.2)
        (fun z hz ↦ (hρ₁_sub (h2r_sub (Metric.ball_subset_ball (by linarith) hz))).1.2)
        (fun z hz ↦ (hρ₁_sub (h2r_sub hz)).2) hball_V'
        (fun x hx ↦ hPQ (hρ_st_sub (hr_st_sub hx)).1
          (hρ_st_sub (hr_st_sub (Metric.mem_ball_self hr_pos))).2)
      exact ⟨k, hnk, y₀, hy₀_mem, hy₀_norm, hadj.trans_eq (by dsimp only [ε]; ring)⟩
    choose k hk_ge y hy_mem hy_norm hadj using hex_n
    obtain ⟨yBar, _, φ, hφ_mono, hy_tend⟩ :=
      (isCompact_closedBall (0 : H₂) M).tendsto_subseq fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hy_norm n
    have hcomp_tend : Tendsto (k ∘ φ) atTop atTop :=
      (tendsto_atTop_mono hk_ge tendsto_id).comp hφ_mono.tendsto_atTop
    have hx_sub := hx_tend.comp hcomp_tend
    have hDFy_eq : DF.adjoint yBar = v := by
      have h1 := (hd_tend.comp hcomp_tend).sub ((DF.adjoint.continuous.tendsto yBar).comp hy_tend)
      have h2 : Tendsto (fun n ↦ dSeq (k (φ n)) - DF.adjoint (y (φ n))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hadj (φ n)) ?_
        have hinv : Tendsto (fun n : ℕ ↦ (1 + M) * (1 / ((φ n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using (tendsto_inv_nat.comp hφ_mono.tendsto_atTop).const_mul (1 + M)
        exact hinv.congr fun n ↦ by ring
      exact (sub_eq_zero.mp (tendsto_nhds_unique h1 h2)).symm
    have hyBar_mem : yBar ∈ innerLimitingSubdiff g (F xBar) := by
      rw [hsub_g_eq, TauCeti.mem_subdifferential_iff]
      refine ⟨hg_bot _, hval ▸ hψ_top, fun z ↦ ?_⟩
      by_cases hgz : g z = ⊤
      · rw [hgz]; exact le_top
      rw [← EReal.coe_toReal (hval ▸ hψ_top) (hg_bot _), ← EReal.coe_toReal hgz (hg_bot _),
        ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply]
      have hg_val : Tendsto (fun n ↦ (g (F (xSeq (k (φ n))))).toReal) atTop
          (𝓝 (g (F xBar)).toReal) := by
        rw [← hval]; refine (hψ_tend.comp hcomp_tend).congr' ?_
        filter_upwards [hx_sub.eventually hO] with n hn
        dsimp only [Function.comp_def] at hn ⊢; rw [hOF _ hn]
      refine le_of_tendsto
        (hg_val.add ((tendsto_const_nhds.sub (hF_cont.tendsto.comp hx_sub)).inner hy_tend))
        (Filter.Eventually.of_forall fun n ↦ ?_)
      have hsub := hy_mem (φ n); rw [TauCeti.mem_subdifferential_iff] at hsub
      have hz_ineq := hsub.2.2 z
      rwa [← EReal.coe_toReal hsub.2.1 (hg_bot _), ← EReal.coe_toReal hgz (hg_bot _),
        ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply] at hz_ineq
    exact ⟨yBar, hyBar_mem, hDFy_eq⟩
  exact ⟨Subset.antisymm h2 (h3.trans h1), Subset.antisymm h3 (h1.trans h2)⟩

end Proposition31FirstOrder

/-! ### 5. Proposition 3.1: Second-Order Chain Rules (i)–(iv) -/

section Proposition31SecondOrder

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [MeasureSpace H₁] [BorelSpace H₁]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure H₁)]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
  {ψ : H₁ → EReal} {g : H₂ → EReal} {F : H₁ → H₂} {xBar : H₁}
  {DF : H₁ →L[ℝ] H₂} {H₂F : H₁ →L[ℝ] H₁ →L[ℝ] H₂} {ℓ : ℝ}

private lemma parabolic_scale_cancel {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℝ} (ht : t ≠ 0) (v : E) : ((1 / 2) * t ^ 2) • ((2 / t ^ 2) • v) = v := by
  rw [smul_smul, show ((1 / 2) * t ^ 2) * (2 / t ^ 2) = 1 by field_simp [ht], one_smul]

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
      harg.eventually (Asymptotics.isLittleO_iff.mp hF.quadraticExpansion hc)] with p ⟨⟨ht0, ht1⟩,
        hz1⟩ hle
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
    have hcont : Continuous (fun p : ℝ × H₁ ↦
        DF p.2 + H₂F w w + ((1 / 2) * p.1) • (H₂F w p.2 + H₂F p.2 w) +
          ((1 / 4) * p.1 ^ 2) • H₂F p.2 p.2) := by
      have h1 : Continuous (fun p : ℝ × H₁ ↦ H₂F p.2 w) :=
        ((ContinuousLinearMap.apply ℝ H₂ w).comp H₂F).continuous.comp continuous_snd
      have h2 : Continuous (fun p : ℝ × H₁ ↦ H₂F p.2 p.2) :=
        (isBoundedBilinearMap_apply.continuous.comp ((H₂F.continuous).prodMk continuous_id)).comp
          continuous_snd
      fun_prop
    exact tendsto_nhdsGT_prod_nhds hcont (by simp)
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

private lemma exists_parabolic_recovery
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) (hmsqc : SatisfiesMSQC ψ g F xBar)
    {w : H₁} (hped : IsParabolicallyEpiDiffAtFor g (F xBar) (DF w))
    (z : H₁) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_zero : Tendsto t atTop (𝓝 0)) :
    ∃ zSeq : ℕ → H₁, Tendsto zSeq atTop (𝓝 z) ∧
      Filter.limsup (fun k ↦ parabolicDiffQuotient ψ xBar w (t k) (zSeq k)) atTop ≤
        parabolicSubderiv g (F xBar) (DF w) (DF z + H₂F w w) := by
  by_cases htop : parabolicSubderiv g (F xBar) (DF w) (DF z + H₂F w w) = ⊤
  · exact ⟨fun _ ↦ z, tendsto_const_nhds, by rw [htop]; exact le_top⟩
  have hval : ψ xBar = g (F xBar) := isCompositeRep_val_eq hrep
  have hsub_eq := proposition_3_1_subderiv hrep hmsqc w
  rcases hrep with ⟨_, hψ_top, ⟨O, hO, hOF⟩, hF, hg_bot, _, _, _, hℓ, ⟨V, hV, hg_lip⟩⟩
  rcases hmsqc with ⟨κ, hκ, _, _, U_msqc, hU_msqc, hmsqc_le⟩
  obtain ⟨K, U_F, hU_F, hF_lip⟩ := hF.exists_lipschitzOnWith
  have hF_cont : ContinuousAt F xBar := hF_lip.continuousOn.continuousAt hU_F
  obtain ⟨uSeq, hu_tend, hu_q⟩ :=
    (isParabolicallyEpiDiffAtFor_iff.mp hped).2.2.2.2.2 (DF z + H₂F w w) t ht_pos ht_zero
  let p : ℕ → H₁ := fun k ↦ xBar + t k • w + ((1 / 2) * (t k) ^ 2) • z
  let y : ℕ → H₂ := fun k ↦ F xBar + t k • DF w + ((1 / 2) * (t k) ^ 2) • uSeq k
  have hp_tend : Tendsto p atTop (𝓝 xBar) := by
    simpa [p] using (tendsto_const_nhds.add (ht_zero.smul_const w)).add
      (((ht_zero.pow 2).const_mul (1 / 2 : ℝ)).smul_const z)
  have hy_tend : Tendsto y atTop (𝓝 (F xBar)) := by
    simpa [y] using (tendsto_const_nhds.add (ht_zero.smul_const (DF w))).add
      (((ht_zero.pow 2).const_mul (1 / 2 : ℝ)).smul hu_tend)
  have hy_dom_ev : ∀ᶠ k in atTop, g (y k) ≠ ⊤ := by
    filter_upwards [hu_q.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr htop))] with k hk hgy
    have ht0 : 0 < t k := ht_pos k
    simp only [parabolicDiffQuotient_apply] at hk
    rw [show F xBar + t k • DF w + ((1 / 2) * (t k) ^ 2) • uSeq k = y k from rfl, hgy,
      EReal.top_add_coe, EReal.mul_top_of_pos (EReal.coe_pos.2 (by positivity))] at hk
    exact lt_irrefl _ hk
  have hFpy_o : Tendsto (fun k ↦ ‖F (p k) - y k‖ / (t k) ^ 2) atTop (𝓝 0) := by
    have hq_F : Tendsto (fun k ↦ (2 / (t k) ^ 2) • (F (p k) - F xBar - t k • DF w))
        atTop (𝓝 (DF z + H₂F w w)) :=
      (quadraticExpansion_parabolic hF w z).comp
        ((tendsto_nhdsGT_zero ht_pos ht_zero).prodMk tendsto_const_nhds)
    have h0 : Tendsto (fun k ↦ (2 / (t k) ^ 2) • (F (p k) - F xBar - t k • DF w) - uSeq k)
        atTop (𝓝 0) := by simpa only [sub_self] using hq_F.sub hu_tend
    refine (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp h0).const_mul (1 / 2 : ℝ) :
        Tendsto (fun k ↦ (1 / 2 : ℝ) *
          ‖(2 / (t k) ^ 2) • (F (p k) - F xBar - t k • DF w) - uSeq k‖) atTop (𝓝 0)).congr
      fun k ↦ ?_
    have ht0 : 0 < t k := ht_pos k
    rw [show (2 / (t k) ^ 2) • (F (p k) - F xBar - t k • DF w) - uSeq k =
      (2 / (t k) ^ 2) • (F (p k) - y k) by
        symm; dsimp only [y]
        rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub, smul_sub, smul_smul,
          show (2 / (t k) ^ 2) * ((1 / 2) * (t k) ^ 2) = 1 by field_simp [ht0.ne'], one_smul],
      norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (t k) ^ 2)]
    field_simp [ht0.ne']
  choose x hx_dom hx_dist using fun k ↦
    (Metric.infDist_lt_iff ⟨xBar, hψ_top⟩).1 (lt_add_of_pos_right
      (Metric.infDist (p k) {x' : H₁ | ψ x' ≠ ⊤}) (pow_pos (ht_pos k) 3))
  let zSeq : ℕ → H₁ := fun k ↦ z + (2 / (t k) ^ 2) • (x k - p k)
  have hx_eq : ∀ k, xBar + t k • w + ((1 / 2) * (t k) ^ 2) • zSeq k = x k := fun k ↦ by
    dsimp only [zSeq, p]; rw [smul_add, parabolic_scale_cancel (ht_pos k).ne']; abel
  have hz_tend : Tendsto zSeq atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun k ↦ 2 * (κ * (‖F (p k) - y k‖ / (t k) ^ 2) + t k))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using ((hFpy_o.const_mul κ).add ht_zero).const_mul (2 : ℝ))
    filter_upwards [hp_tend.eventually hU_msqc, hy_dom_ev] with k hpU hyk
    have ht0 : 0 < t k := ht_pos k
    have hd_g : Metric.infDist (F (p k)) {y' | g y' ≠ ⊤} ≤ ‖F (p k) - y k‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (s := {y' | g y' ≠ ⊤}) hyk
    have hinf := (hmsqc_le _ hpU).trans (mul_le_mul_of_nonneg_left hd_g hκ)
    have hxp : ‖x k - p k‖ ≤ κ * ‖F (p k) - y k‖ + (t k) ^ 3 := by
      have hlt := hx_dist k; rw [dist_eq_norm, norm_sub_rev] at hlt; linarith
    rw [show zSeq k - z = (2 / (t k) ^ 2) • (x k - p k) by dsimp only [zSeq]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (t k) ^ 2)]
    exact (mul_le_mul_of_nonneg_left hxp (by positivity)).trans_eq (by field_simp [ht0.ne'])
  have hx_tend : Tendsto x atTop (𝓝 xBar) := by
    have h : Tendsto (fun k ↦ xBar + t k • w + ((1 / 2) * (t k) ^ 2) • zSeq k) atTop (𝓝 xBar) := by
      simpa using (tendsto_const_nhds.add (ht_zero.smul_const w)).add
        (((ht_zero.pow 2).const_mul (1 / 2 : ℝ)).smul hz_tend)
    exact h.congr hx_eq
  have hFxy_o : Tendsto (fun k ↦ 2 * ℓ * (‖F (x k) - y k‖ / (t k) ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ ‖F (x k) - y k‖ / (t k) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero'
        (g := fun k ↦ (K : ℝ) * ((1 / 2) * ‖zSeq k - z‖) + ‖F (p k) - y k‖ / (t k) ^ 2)
        (Filter.Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (sq_nonneg _)) ?_
        (by simpa using (((tendsto_iff_norm_sub_tendsto_zero.mp hz_tend).const_mul
          (1 / 2 : ℝ)).const_mul (K : ℝ)).add hFpy_o)
      filter_upwards [hx_tend.eventually hU_F, hp_tend.eventually hU_F] with k hxU hpU
      have ht0 : 0 < t k := ht_pos k
      have hlip_k := lipschitzOnWith_iff_dist_le_mul.mp hF_lip (x k) hxU (p k) hpU
      rw [dist_eq_norm, dist_eq_norm] at hlip_k
      have hxp : ‖x k - p k‖ = ((1 / 2) * (t k) ^ 2) * ‖zSeq k - z‖ := by
        rw [show x k - p k = ((1 / 2) * (t k) ^ 2) • (zSeq k - z) by
          rw [← hx_eq k]; dsimp only [p]; rw [smul_sub]; abel,
          norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (div_le_div_of_nonneg_right
        (show ‖F (x k) - y k‖ ≤ (K : ℝ) * (((1 / 2) * (t k) ^ 2) * ‖zSeq k - z‖) +
            ‖F (p k) - y k‖ by
          linarith [norm_sub_le_norm_sub_add_norm_sub (F (x k)) (F (p k)) (y k), hxp ▸ hlip_k])
        (sq_nonneg _)).trans_eq (by field_simp [ht0.ne'])
    simpa using h0.const_mul (2 * ℓ)
  refine ⟨zSeq, hz_tend, ?_⟩
  rw [← hu_q.limsup_eq,
    ← add_zero (Filter.limsup (fun k ↦ parabolicDiffQuotient g (F xBar) (DF w) (t k) (uSeq k))
      atTop), ← EReal.coe_zero]
  refine (ereal_limsup_mono ?_).trans (ereal_limsup_add_tendsto_coe_le hFxy_o)
  filter_upwards [hx_tend.eventually hO, (hF_cont.tendsto.comp hx_tend).eventually hV,
    hy_tend.eventually hV, hy_dom_ev] with k hxO hFxV hyV hyk
  have ht0 : 0 < t k := ht_pos k
  have hFx_dom : g (F (x k)) ≠ ⊤ := by rw [← hOF (x k) hxO]; exact hx_dom k
  have hlip_g := (abs_le.mp (hg_lip (F (x k)) ⟨hFx_dom, hFxV⟩ (y k) ⟨hyk, hyV⟩)).2
  simp only [parabolicDiffQuotient_apply]
  rw [hx_eq k, hOF (x k) hxO, hval, hsub_eq]
  change ((2 / (t k) ^ 2 : ℝ) : EReal) * (g (F (x k)) + _) ≤
    ((2 / (t k) ^ 2 : ℝ) : EReal) * (g (y k) + _) + _
  rw [← EReal.coe_toReal hFx_dom (hg_bot _), ← EReal.coe_toReal hyk (hg_bot _),
    ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hm := mul_le_mul_of_nonneg_left hlip_g (by positivity : (0 : ℝ) ≤ 2 / (t k) ^ 2)
  have heq : (2 / (t k) ^ 2) * (ℓ * ‖F (x k) - y k‖) = 2 * ℓ * (‖F (x k) - y k‖ / (t k) ^ 2) := by
    field_simp [ht0.ne']
  linarith

private lemma mem_innerSecondOrderTangentSet_of_image_mem
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) (hmsqc : SatisfiesMSQC ψ g F xBar) {w z : H₁}
    (hz_in : DF z + H₂F w w ∈ innerSecondOrderTangentSet {y | g y ≠ ⊤} (F xBar) (DF w)) :
    z ∈ innerSecondOrderTangentSet {x | ψ x ≠ ⊤} xBar w := by
  rcases hrep with ⟨_, hψ_top, _, hF, _⟩
  rcases hmsqc with ⟨κ, hκ, _, _, U_msqc, hU_msqc, hmsqc_le⟩
  rcases mem_innerSecondOrderTangentSet_iff.mp hz_in with ⟨_, hinf_g⟩
  rw [mem_innerSecondOrderTangentSet_iff]
  refine ⟨subset_closure hψ_top, ?_⟩
  let p : ℝ → H₁ := fun t ↦ xBar + t • w + (t ^ 2 / 2) • z
  let q : ℝ → H₂ := fun t ↦ F xBar + t • DF w + (t ^ 2 / 2) • (DF z + H₂F w w)
  have hp_tend : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
    have hc : Continuous p := by dsimp only [p]; fun_prop
    simpa [p] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hF_err : Tendsto (fun t : ℝ ↦ ‖F (p t) - q t‖ / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hq := (quadraticExpansion_parabolic hF w z).comp (tendsto_id.prodMk tendsto_const_nhds)
    have h0 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) *
        ‖(2 / t ^ 2) • (F (xBar + t • w + ((1 / 2) * t ^ 2) • z) - F xBar - t • DF w) -
          (DF z + H₂F w w)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hq).const_mul (1 / 2 : ℝ)
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have heq : (2 / t ^ 2) • (F (xBar + t • w + ((1 / 2) * t ^ 2) • z) - F xBar - t • DF w) -
        (DF z + H₂F w w) = (2 / t ^ 2) • (F (p t) - q t) := by
      symm; dsimp only [p, q]
      rw [show (1 / 2 : ℝ) * t ^ 2 = t ^ 2 / 2 by ring, sub_add_eq_sub_sub, sub_add_eq_sub_sub,
        smul_sub, smul_smul, show (2 / t ^ 2) * (t ^ 2 / 2) = 1 by field_simp [ht0.ne'], one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / t ^ 2)]
    field_simp [ht0.ne']
  refine squeeze_zero'
    (g := fun t : ℝ ↦ κ * (‖F (p t) - q t‖ / t ^ 2 + Metric.infDist (q t) {y | g y ≠ ⊤} / t ^ 2))
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg Metric.infDist_nonneg (sq_nonneg _)) ?_
    (by simpa [q] using (hF_err.add hinf_g).const_mul κ)
  filter_upwards [hp_tend.eventually hU_msqc] with t htU
  have h1 := Metric.infDist_le_infDist_add_dist (s := {y | g y ≠ ⊤}) (x := F (p t)) (y := q t)
  rw [dist_eq_norm] at h1
  exact ((div_le_div_of_nonneg_right (hmsqc_le _ htU) (sq_nonneg _)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans_eq (add_comm _ _)) hκ)
      (sq_nonneg _))).trans_eq (by ring)

private lemma nonempty_secondOrderTangentSet_of_derivable
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ) (hmsqc : SatisfiesMSQC ψ g F xBar) {w : H₁}
    (hderiv_g : IsParabolicallyDerivableAtFor {y | g y ≠ ⊤} (F xBar) (DF w)) :
    (secondOrderTangentSet {x | ψ x ≠ ⊤} xBar w).Nonempty := by
  rcases hrep with ⟨_, hψ_top, _, hF, _⟩
  rcases hmsqc with ⟨κ, hκ, _, _, U_msqc, hU_msqc, hmsqc_le⟩
  rcases isParabolicallyDerivableAtFor_iff.mp hderiv_g with ⟨⟨v, hv⟩, hcurve⟩
  obtain ⟨ε, η, hε, hη_mem, _, _, hη_acc⟩ := hcurve v hv
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_nhds : Tendsto t atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsGT_zero inv_nat_pos tendsto_inv_nat
  have hF_seq : Tendsto (fun k ↦ (2 / (t k) ^ 2) • (F (xBar + t k • w) - F xBar - t k • DF w))
      atTop (𝓝 (H₂F w w)) := by
    have hq := (quadraticExpansion_parabolic hF w 0).comp (ht_nhds.prodMk tendsto_const_nhds)
    simpa only [Function.comp_def, smul_zero, add_zero, map_zero, zero_add] using hq
  choose x hx_dom hx_dist using fun k ↦
    (Metric.infDist_lt_iff ⟨xBar, hψ_top⟩).1 (lt_add_of_pos_right
      (Metric.infDist (xBar + t k • w) {x' : H₁ | ψ x' ≠ ⊤}) (sq_pos_of_pos (inv_nat_pos k)))
  let zSeq : ℕ → H₁ := fun k ↦ (2 / (t k) ^ 2) • (x k - xBar - t k • w)
  have hR_ev : ∀ᶠ k in atTop, ‖zSeq k‖ ≤ κ * (‖H₂F w w - v‖ + 1) + 2 := by
    have hdiff_tend : Tendsto (fun k ↦
        ‖(2 / (t k) ^ 2) • (F (xBar + t k • w) - η (t k))‖) atTop (𝓝 ‖H₂F w w - v‖) :=
      ((hF_seq.sub (hη_acc.comp ht_nhds)).norm).congr fun k ↦ by
        dsimp only [Function.comp_def]; congr 1; rw [← smul_sub]; congr 1; abel
    have hbase_tend : Tendsto (fun k ↦ xBar + t k • w) atTop (𝓝 xBar) := by
      simpa [t] using tendsto_const_nhds.add (tendsto_inv_nat.smul_const w)
    filter_upwards [hbase_tend.eventually hU_msqc, tendsto_inv_nat.eventually (Iio_mem_nhds hε),
      hdiff_tend.eventually (Iio_mem_nhds (lt_add_one _))] with k hkU htε hdiff_lt
    have ht0 : 0 < t k := inv_nat_pos k
    have hd_g : Metric.infDist (F (xBar + t k • w)) {y | g y ≠ ⊤} ≤
        ‖F (xBar + t k • w) - η (t k)‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (hη_mem (t k) ⟨ht0.le, htε.le⟩)
    have hinf := (hmsqc_le _ hkU).trans (mul_le_mul_of_nonneg_left hd_g hκ)
    have hxd : ‖x k - xBar - t k • w‖ ≤ κ * ‖F (xBar + t k • w) - η (t k)‖ + (t k) ^ 2 := by
      have hlt := hx_dist k; rw [dist_eq_norm, norm_sub_rev, sub_add_eq_sub_sub] at hlt; linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (t k) ^ 2)] at hdiff_lt
    dsimp only [zSeq]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (t k) ^ 2)]
    have h1 := (mul_le_mul_of_nonneg_left hxd (by positivity)).trans_eq
      (show (2 / (t k) ^ 2) * (κ * ‖F (xBar + t k • w) - η (t k)‖ + (t k) ^ 2) =
        κ * ((2 / (t k) ^ 2) * ‖F (xBar + t k • w) - η (t k)‖) + 2 by field_simp [ht0.ne'])
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hR_ev
  obtain ⟨z₀, _, φ, hφ_mono, hz₀_tend⟩ :=
    (isCompact_closedBall (0 : H₁) (κ * (‖H₂F w w - v‖ + 1) + 2)).tendsto_subseq fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hN (k + N) (Nat.le_add_left N k)
  refine ⟨z₀, mem_secondOrderTangentSet_iff.mpr ⟨fun k ↦ t (φ k + N), fun k ↦ zSeq (φ k + N),
    fun k ↦ inv_nat_pos _, tendsto_inv_nat.comp ((tendsto_add_atTop_nat N).comp
      hφ_mono.tendsto_atTop), hz₀_tend, fun k ↦ ?_⟩⟩
  have heq : xBar + t (φ k + N) • w + ((1 / 2) * (t (φ k + N)) ^ 2) • zSeq (φ k + N) =
      x (φ k + N) := by dsimp only [zSeq]; rw [parabolic_scale_cancel (inv_nat_pos _).ne']; abel
  rw [heq]; exact hx_dom _

/-- **Proposition 3.1 (i)**: second-order tangent set chain rule and parabolic
derivability of `dom ψ` at `xBar` for `w`. -/
theorem proposition_3_1_i
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hmsqc : SatisfiesMSQC ψ g F xBar)
    {w : H₁} (_hw : w ∈ posTangentConeAt {x | ψ x ≠ ⊤} xBar)
    (hped : IsParabolicallyEpiDiffAtFor g (F xBar) (DF w)) :
    (∀ z : H₁, z ∈ secondOrderTangentSet {x | ψ x ≠ ⊤} xBar w ↔
      DF z + H₂F w w ∈ secondOrderTangentSet {y | g y ≠ ⊤} (F xBar) (DF w)) ∧
    IsParabolicallyDerivableAtFor {x | ψ x ≠ ⊤} xBar w := by
  have hval : ψ xBar = g (F xBar) := isCompositeRep_val_eq hrep
  have hgx_dom : F xBar ∈ {y | g y ≠ ⊤} := by change g (F xBar) ≠ ⊤; rw [← hval]; exact hrep.2.1
  have hderiv_g := isParabolicallyDerivableAtFor_dom_of_isParabolicallyEpiDiffAtFor
    (isCompositeRep_g_lipschitzOn_dom hrep) hped
  have hderiv_g_inner :=
    (isParabolicallyDerivableAtFor_iff_innerSecondOrderTangentSet hgx_dom).mp hderiv_g
  have hfwd : ∀ z : H₁, z ∈ secondOrderTangentSet {x | ψ x ≠ ⊤} xBar w →
      DF z + H₂F w w ∈ secondOrderTangentSet {y | g y ≠ ⊤} (F xBar) (DF w) := by
    rcases hrep with ⟨_, _, ⟨O, hO, hOF⟩, hF, _⟩
    intro z hz
    rcases mem_secondOrderTangentSet_iff.mp hz with ⟨t, zSeq, ht_pos, ht_zero, hz_tend, hz_mem⟩
    rw [mem_secondOrderTangentSet_iff_eventually]
    let uSeq : ℕ → H₂ := fun k ↦
      (2 / (t k) ^ 2) • (F (xBar + t k • w + ((1 / 2) * (t k) ^ 2) • zSeq k) - F xBar - t k • DF w)
    have harg : Tendsto (fun k ↦ xBar + t k • w + ((1 / 2) * (t k) ^ 2) • zSeq k)
        atTop (𝓝 xBar) := by
      simpa using (tendsto_const_nhds.add (ht_zero.smul_const w)).add
        (((ht_zero.pow 2).const_mul (1 / 2 : ℝ)).smul hz_tend)
    refine ⟨t, uSeq, ht_pos, ht_zero, (quadraticExpansion_parabolic hF w z).comp
      ((tendsto_nhdsGT_zero ht_pos ht_zero).prodMk hz_tend), ?_⟩
    filter_upwards [harg.eventually hO] with k hkO
    have hFeq : F xBar + t k • DF w + ((1 / 2) * (t k) ^ 2) • uSeq k =
        F (xBar + t k • w + ((1 / 2) * (t k) ^ 2) • zSeq k) := by
      dsimp only [uSeq]; rw [parabolic_scale_cancel (ht_pos k).ne']; abel
    change g _ ≠ ⊤; rw [hFeq, ← hOF _ hkO]; exact hz_mem k
  have hbwd_inner : ∀ z : H₁,
      DF z + H₂F w w ∈ secondOrderTangentSet {y | g y ≠ ⊤} (F xBar) (DF w) →
      z ∈ innerSecondOrderTangentSet {x | ψ x ≠ ⊤} xBar w := fun z hz ↦
    mem_innerSecondOrderTangentSet_of_image_mem hrep hmsqc (hderiv_g_inner.2 ▸ hz)
  refine ⟨fun z ↦ ⟨hfwd z, fun hz ↦
    innerSecondOrderTangentSet_subset_secondOrderTangentSet _ xBar w (hbwd_inner z hz)⟩,
    (isParabolicallyDerivableAtFor_iff_innerSecondOrderTangentSet hrep.2.1).mpr
      ⟨nonempty_secondOrderTangentSet_of_derivable hrep hmsqc hderiv_g,
        Subset.antisymm (fun z hz ↦ hbwd_inner z (hfwd z hz))
          (innerSecondOrderTangentSet_subset_secondOrderTangentSet _ xBar w)⟩⟩

/-- **Proposition 3.1 (ii)**: parabolic subderivative chain rule
`d²ψ(x̄)(w | z) = d²g(F(x̄))(∇F(x̄) w | ∇F(x̄) z + ∇²F(x̄)(w, w))` for all `z : H₁`. -/
theorem proposition_3_1_ii
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hmsqc : SatisfiesMSQC ψ g F xBar)
    {w : H₁} (_hw : w ∈ posTangentConeAt {x | ψ x ≠ ⊤} xBar)
    (hped : IsParabolicallyEpiDiffAtFor g (F xBar) (DF w)) (z : H₁) :
    parabolicSubderiv ψ xBar w z = parabolicSubderiv g (F xBar) (DF w) (DF z + H₂F w w) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨zSeq, hz_tend, hsup⟩ :=
      exists_parabolic_recovery hrep hmsqc hped z inv_nat_pos tendsto_inv_nat
    exact (parabolicSubderiv_le_liminf_seq inv_nat_pos tendsto_inv_nat hz_tend).trans
      ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hsup)
  · have hval : ψ xBar = g (F xBar) := isCompositeRep_val_eq hrep
    have hsub_eq := proposition_3_1_subderiv hrep hmsqc w
    rcases hrep with ⟨_, _, ⟨O, hO, hOF⟩, hF, _⟩
    let Φ : ℝ × H₁ → ℝ × H₂ := fun p ↦
      (p.1, (2 / p.1 ^ 2) • (F (xBar + p.1 • w + ((1 / 2) * p.1 ^ 2) • p.2) - F xBar - p.1 • DF w))
    rw [parabolicSubderiv_def, parabolicSubderiv_def]
    refine (ereal_liminf_le_liminf_comp
      (tendsto_fst.prodMk (quadraticExpansion_parabolic hF w z) : Tendsto Φ _ _) _).trans_eq
      (Filter.liminf_congr ?_)
    have harg : Tendsto (fun p : ℝ × H₁ ↦ xBar + p.1 • w + ((1 / 2) * p.1 ^ 2) • p.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 xBar) := tendsto_nhdsGT_prod_nhds (by fun_prop) (by simp)
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) univ_mem,
      harg.eventually hO] with p ⟨ht, _⟩ hpO
    have hFeq : F xBar + p.1 • DF w + ((1 / 2) * p.1 ^ 2) • (Φ p).2 =
        F (xBar + p.1 • w + ((1 / 2) * p.1 ^ 2) • p.2) := by
      dsimp only [Φ]; rw [parabolic_scale_cancel (show (0 : ℝ) < p.1 from ht).ne']; abel
    simp only [parabolicDiffQuotient_apply]
    change ((2 / p.1 ^ 2 : ℝ) : EReal) * (g (F xBar + p.1 • DF w + ((1 / 2) * p.1 ^ 2) • (Φ p).2) +
      (-(g (F xBar)).toReal - p.1 * (subderiv g (F xBar) (DF w)).toReal : ℝ)) = _
    rw [hFeq, ← hOF _ hpO, ← hval, ← hsub_eq]

/-- **Proposition 3.1 (iii)**:
`dom d²ψ(x̄)(w | ·) = T²_{dom ψ}(x̄, w)`. -/
theorem proposition_3_1_iii
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hmsqc : SatisfiesMSQC ψ g F xBar)
    {w : H₁} (hw : w ∈ posTangentConeAt {x | ψ x ≠ ⊤} xBar)
    (hped : IsParabolicallyEpiDiffAtFor g (F xBar) (DF w)) :
    {z : H₁ | parabolicSubderiv ψ xBar w z ≠ ⊤} = secondOrderTangentSet {x | ψ x ≠ ⊤} xBar w := by
  have hdom_g := dom_parabolicSubderiv_eq_secondOrderTangentSet_dom
    (isCompositeRep_g_lipschitzOn_dom hrep) hped
  have hi := (proposition_3_1_i hrep hmsqc hw hped).1
  ext z
  rw [Set.mem_ofPred_eq, proposition_3_1_ii hrep hmsqc hw hped z, hi z]
  exact Set.ext_iff.mp hdom_g (DF z + H₂F w w)

/-- **Proposition 3.1 (iv)**:
`ψ` is parabolically epi-differentiable at `xBar` for `w`. -/
theorem proposition_3_1_iv
    (hrep : IsCompositeRep ψ g F xBar DF H₂F ℓ)
    (hmsqc : SatisfiesMSQC ψ g F xBar)
    {w : H₁} (hw : w ∈ posTangentConeAt {x | ψ x ≠ ⊤} xBar)
    (hped : IsParabolicallyEpiDiffAtFor g (F xBar) (DF w)) :
    IsParabolicallyEpiDiffAtFor ψ xBar w := by
  rw [isParabolicallyEpiDiffAtFor_iff_limsup]
  have hsub_eq := proposition_3_1_subderiv hrep hmsqc w
  have hi := proposition_3_1_i hrep hmsqc hw hped
  have hiii := proposition_3_1_iii hrep hmsqc hw hped
  obtain ⟨z₀, hz₀⟩ := hi.2.nonempty_secondOrderTangentSet
  have hz₀' : parabolicSubderiv ψ xBar w z₀ ≠ ⊤ := (Set.ext_iff.mp hiii z₀).mpr hz₀
  rcases isParabolicallyEpiDiffAtFor_iff.mp hped with ⟨_, _, hsd_bot, hsd_top, _, _⟩
  refine ⟨hrep.1, hrep.2.1, hsub_eq ▸ hsd_bot, hsub_eq ▸ hsd_top, ⟨z₀, hz₀'⟩,
    fun z t ht_pos ht_zero ↦ ?_⟩
  obtain ⟨zSeq, hz_tend, hsup⟩ := exists_parabolic_recovery hrep hmsqc hped z ht_pos ht_zero
  exact ⟨zSeq, hz_tend, hsup.trans_eq (proposition_3_1_ii hrep hmsqc hw hped z).symm⟩

end Proposition31SecondOrder

end Papers.arxiv_2109_03399

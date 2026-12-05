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

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability
import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import PaperLib.Optimization.VariationalAnalysis.NormalCone
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quadratic Growth and Strong Metric Subregularity

This module formalizes the quadratic growth definitions and variational results linking strong
metric subregularity of the limiting subdifferential, the graphical derivative positivity
condition, and the exact quadratic growth modulus, all under standard Lean axioms.

## Main Definitions
- `Papers.arxiv_2109_03399.IsStrongLocalMinWith`
- `Papers.arxiv_2109_03399.SatisfiesQGC`
- `Papers.arxiv_2109_03399.quadraticGrowthModulus`
- `Papers.arxiv_2109_03399.IsStronglyMetricallySubregularWithAt`
- `Papers.arxiv_2109_03399.graphicalDerivInf`

## Main Theorems
- `Papers.arxiv_2109_03399.lemma_4_1_dmn14` (and `lemma_4_1_dmn14_of_lowerSemicontinuous`)
- `Papers.arxiv_2109_03399.chnt21_theorem_3_2`
- `Papers.arxiv_2109_03399.lemma_4_2_posHomTwo`
-/

public section

namespace Papers.arxiv_2109_03399

open Filter Set Topology VariationalAnalysis
open scoped InnerProductSpace

section GrowthDefinitions

variable {H : Type*} [NormedAddCommGroup H]

/-- `xBar` is a strong local minimizer of `f` with modulus `κ > 0`: `xBar` lies in the effective
domain of `f` and `f x ≥ f xBar + (κ / 2) * ‖x - xBar‖ ^ 2` on some closed ball around `xBar`. -/
def IsStrongLocalMinWith (f : H → EReal) (xBar : H) (κ : ℝ) : Prop :=
  f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ 0 < κ ∧ ∃ γ > (0 : ℝ),
    ∀ x ∈ Metric.closedBall xBar γ,
      (((f xBar).toReal + (κ / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x

/-- Unfolding identity for `IsStrongLocalMinWith`. -/
theorem isStrongLocalMinWith_def (f : H → EReal) (xBar : H) (κ : ℝ) :
    IsStrongLocalMinWith f xBar κ =
      (f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ 0 < κ ∧ ∃ γ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xBar γ,
          (((f xBar).toReal + (κ / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x) := by rfl

/-- Characterization of `IsStrongLocalMinWith`. -/
@[simp]
theorem isStrongLocalMinWith_iff {f : H → EReal} {xBar : H} {κ : ℝ} :
    IsStrongLocalMinWith f xBar κ ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧ 0 < κ ∧ ∃ γ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xBar γ,
          (((f xBar).toReal + (κ / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x := by rfl

/-- A strong local minimizer with positive modulus is in particular a local minimizer. -/
theorem IsStrongLocalMinWith.isLocalMin {f : H → EReal} {xBar : H} {κ : ℝ}
    (h : IsStrongLocalMinWith f xBar κ) : IsLocalMin f xBar := by
  rcases h with ⟨hbot, htop, hκ, γ, hγ, hbound⟩
  refine Filter.eventually_of_mem (Metric.closedBall_mem_nhds xBar hγ) fun x hx ↦ ?_
  have hle : ((f xBar).toReal : EReal) ≤
      (((f xBar).toReal + (κ / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) := by
    exact_mod_cast (by nlinarith [sq_nonneg ‖x - xBar‖] :
      (f xBar).toReal ≤ (f xBar).toReal + (κ / 2) * ‖x - xBar‖ ^ 2)
  calc f xBar = ((f xBar).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
    _ ≤ (((f xBar).toReal + (κ / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) := hle
    _ ≤ f x := hbound x hx

/-- Monotonicity of `IsStrongLocalMinWith` in the modulus. -/
theorem IsStrongLocalMinWith.mono {f : H → EReal} {xBar : H} {κ₁ κ₂ : ℝ}
    (h : IsStrongLocalMinWith f xBar κ₂) (hκ₁ : 0 < κ₁) (hle : κ₁ ≤ κ₂) :
    IsStrongLocalMinWith f xBar κ₁ := by
  rcases h with ⟨hbot, htop, _, γ, hγ, hbound⟩
  refine ⟨hbot, htop, hκ₁, γ, hγ, fun x hx ↦ le_trans ?_ (hbound x hx)⟩
  exact_mod_cast (by nlinarith [sq_nonneg ‖x - xBar‖] :
    (f xBar).toReal + (κ₁ / 2) * ‖x - xBar‖ ^ 2 ≤
      (f xBar).toReal + (κ₂ / 2) * ‖x - xBar‖ ^ 2)

/-- `f` satisfies the quadratic growth condition at `xBar` if `xBar` is a strong local minimizer
with some positive modulus. -/
def SatisfiesQGC (f : H → EReal) (xBar : H) : Prop :=
  ∃ κ : ℝ, IsStrongLocalMinWith f xBar κ

/-- Unfolding identity for `SatisfiesQGC`. -/
theorem satisfiesQGC_def (f : H → EReal) (xBar : H) :
    SatisfiesQGC f xBar = (∃ κ : ℝ, IsStrongLocalMinWith f xBar κ) := by rfl

/-- Characterization of `SatisfiesQGC`. -/
@[simp]
theorem satisfiesQGC_iff {f : H → EReal} {xBar : H} :
    SatisfiesQGC f xBar ↔ ∃ κ : ℝ, IsStrongLocalMinWith f xBar κ := by rfl

/-- The exact quadratic growth modulus of `f` at `xBar`, taking values in `EReal`. -/
noncomputable def quadraticGrowthModulus (f : H → EReal) (xBar : H) : EReal :=
  sSup {a : EReal | ∃ κ : ℝ, IsStrongLocalMinWith f xBar κ ∧ a = (κ : EReal)}

/-- Unfolding identity for `quadraticGrowthModulus`. -/
theorem quadraticGrowthModulus_def (f : H → EReal) (xBar : H) :
    quadraticGrowthModulus f xBar =
      sSup {a : EReal | ∃ κ : ℝ, IsStrongLocalMinWith f xBar κ ∧ a = (κ : EReal)} := by rfl

/-- Any strong local minimization modulus is a lower bound for `quadraticGrowthModulus`. -/
theorem quadraticGrowthModulus_ge_of_isStrongLocalMinWith {f : H → EReal} {xBar : H} {κ : ℝ}
    (h : IsStrongLocalMinWith f xBar κ) :
    (κ : EReal) ≤ quadraticGrowthModulus f xBar :=
  le_sSup ⟨κ, h, rfl⟩

/-- Upper bound characterization of `quadraticGrowthModulus`. -/
theorem quadraticGrowthModulus_le_iff {f : H → EReal} {xBar : H} {a : EReal} :
    quadraticGrowthModulus f xBar ≤ a ↔
      ∀ κ : ℝ, IsStrongLocalMinWith f xBar κ → (κ : EReal) ≤ a := by
  rw [quadraticGrowthModulus_def, sSup_le_iff]
  exact ⟨fun h κ hκ ↦ h (κ : EReal) ⟨κ, hκ, rfl⟩, fun h _ ⟨κ, hκ, hEq⟩ ↦ hEq ▸ h κ hκ⟩

/-- Lower bound characterization of `quadraticGrowthModulus` for any positive `a : EReal`. -/
theorem le_quadraticGrowthModulus_iff {f : H → EReal} {xBar : H} {a : EReal}
    (ha : (0 : EReal) < a) :
    a ≤ quadraticGrowthModulus f xBar ↔
      ∀ α : ℝ, 0 < α → (α : EReal) < a → IsStrongLocalMinWith f xBar α := by
  constructor
  · intro hle α hα hαa
    have hlt : (α : EReal) < quadraticGrowthModulus f xBar := lt_of_lt_of_le hαa hle
    rw [quadraticGrowthModulus_def, lt_sSup_iff] at hlt
    rcases hlt with ⟨_, ⟨κ, hκ, rfl⟩, hακ⟩
    exact hκ.mono hα (le_of_lt (EReal.coe_lt_coe_iff.mp hακ))
  · intro h
    by_contra hlt
    push Not at hlt
    have hlow_lt_a : max (0 : EReal) (quadraticGrowthModulus f xBar) < a := max_lt ha hlt
    obtain ⟨α, hα_gt, hα_lt⟩ := EReal.exists_between_coe_real hlow_lt_a
    have hα_pos : 0 < α := by
      have : (0 : EReal) < (α : EReal) := lt_of_le_of_lt (le_max_left _ _) hα_gt
      exact_mod_cast this
    have hα_gt_qg : quadraticGrowthModulus f xBar < (α : EReal) :=
      lt_of_le_of_lt (le_max_right _ _) hα_gt
    exact not_le_of_gt hα_gt_qg
      (quadraticGrowthModulus_ge_of_isStrongLocalMinWith (h α hα_pos hα_lt))

/-- Strong metric subregularity of a set-valued map `F` at `xBar` for `yBar` with explicit
modulus `κ > 0`. -/
def IsStronglyMetricallySubregularWithAt {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (F : X → Set Y) (xBar : X) (yBar : Y) (κ : ℝ) : Prop :=
  yBar ∈ F xBar ∧ 0 < κ ∧ ∃ ε > (0 : ℝ),
    ∀ x y, y ∈ F x → ‖x - xBar‖ < ε → ‖y - yBar‖ < ε → ‖x - xBar‖ ≤ κ * ‖y - yBar‖

/-- Unfolding identity for `IsStronglyMetricallySubregularWithAt`. -/
theorem isStronglyMetricallySubregularWithAt_def {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (F : X → Set Y) (xBar : X) (yBar : Y) (κ : ℝ) :
    IsStronglyMetricallySubregularWithAt F xBar yBar κ =
      (yBar ∈ F xBar ∧ 0 < κ ∧ ∃ ε > (0 : ℝ),
        ∀ x y, y ∈ F x → ‖x - xBar‖ < ε → ‖y - yBar‖ < ε → ‖x - xBar‖ ≤ κ * ‖y - yBar‖) := by rfl

/-- Characterization of `IsStronglyMetricallySubregularWithAt`. -/
@[simp]
theorem isStronglyMetricallySubregularWithAt_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {F : X → Set Y} {xBar : X} {yBar : Y} {κ : ℝ} :
    IsStronglyMetricallySubregularWithAt F xBar yBar κ ↔
      yBar ∈ F xBar ∧ 0 < κ ∧ ∃ ε > (0 : ℝ),
        ∀ x y, y ∈ F x → ‖x - xBar‖ < ε → ‖y - yBar‖ < ε → ‖x - xBar‖ ≤ κ * ‖y - yBar‖ := by rfl

/-- Strong metric subregularity with an explicit modulus implies strong metric subregularity. -/
theorem IsStronglyMetricallySubregularWithAt.isStronglyMetricallySubregularAt {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {F : X → Set Y} {xBar : X} {yBar : Y} {κ : ℝ}
    (h : IsStronglyMetricallySubregularWithAt F xBar yBar κ) :
    VariationalAnalysis.IsStronglyMetricallySubregularAt F xBar yBar := by
  rw [VariationalAnalysis.isStronglyMetricallySubregularAt_iff]
  exact ⟨h.1, κ, h.2.1, h.2.2⟩

/-- Equivalence between `IsStronglyMetricallySubregularAt` and existence of an explicit
modulus. -/
theorem isStronglyMetricallySubregularAt_iff_exists_with {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {F : X → Set Y} {xBar : X} {yBar : Y} :
    VariationalAnalysis.IsStronglyMetricallySubregularAt F xBar yBar ↔
      ∃ κ : ℝ, IsStronglyMetricallySubregularWithAt F xBar yBar κ := by
  rw [VariationalAnalysis.isStronglyMetricallySubregularAt_iff]
  exact ⟨fun ⟨hy, κ, hκ, hε⟩ ↦ ⟨κ, hy, hκ, hε⟩, fun ⟨κ, hy, hκ, hε⟩ ↦ ⟨hy, κ, hκ, hε⟩⟩

end GrowthDefinitions

section GraphicalDerivDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The infimum of `⟪z, w⟫_ℝ / ‖w‖ ^ 2` over pairs `(w, z)` in the graph of the graphical
derivative of the limiting subdifferential at `(xBar, 0)`, with the convention `0 / 0 = ⊤`. -/
noncomputable def graphicalDerivInf (f : H → EReal) (xBar : H) : EReal :=
  sInf {a : EReal | ∃ w : H, ∃ z ∈ VariationalAnalysis.graphicalDeriv
    (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 w,
    (w = 0 ∧ a = ⊤) ∨ (w ≠ 0 ∧ a = ((⟪z, w⟫_ℝ / ‖w‖ ^ 2 : ℝ) : EReal))}

/-- Unfolding identity for `graphicalDerivInf`. -/
theorem graphicalDerivInf_def (f : H → EReal) (xBar : H) :
    graphicalDerivInf f xBar =
      sInf {a : EReal | ∃ w : H, ∃ z ∈ VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 w,
        (w = 0 ∧ a = ⊤) ∨ (w ≠ 0 ∧ a = ((⟪z, w⟫_ℝ / ‖w‖ ^ 2 : ℝ) : EReal))} := by rfl

/-- Lower bound characterization of `graphicalDerivInf`. -/
theorem le_graphicalDerivInf_iff {f : H → EReal} {xBar : H} {a : EReal} :
    a ≤ graphicalDerivInf f xBar ↔
      ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 w,
        a ≤ ((⟪z, w⟫_ℝ / ‖w‖ ^ 2 : ℝ) : EReal) := by
  rw [graphicalDerivInf_def, le_sInf_iff]
  constructor
  · intro h w hw z hz
    exact h ((⟪z, w⟫_ℝ / ‖w‖ ^ 2 : ℝ) : EReal) ⟨w, z, hz, Or.inr ⟨hw, rfl⟩⟩
  · rintro h _ ⟨w, z, hz, ⟨_, rfl⟩ | ⟨hw, rfl⟩⟩
    · exact le_top
    · exact h w hw z hz

/-- Every nonzero direction in the graphical derivative gives an upper bound on
`graphicalDerivInf`. -/
theorem graphicalDerivInf_le_of_mem {f : H → EReal} {xBar w z : H} (hw : w ≠ 0)
    (hz : z ∈ VariationalAnalysis.graphicalDeriv
      (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 w) :
    graphicalDerivInf f xBar ≤ ((⟪z, w⟫_ℝ / ‖w‖ ^ 2 : ℝ) : EReal) := by
  rw [graphicalDerivInf_def]
  exact sInf_le ⟨w, z, hz, Or.inr ⟨hw, rfl⟩⟩

end GraphicalDerivDef

section PrivateHelpers

private theorem ereal_add_coe_ne_bot {x : EReal} {r : ℝ} (hx : x ≠ ⊥) :
    x + (r : EReal) ≠ ⊥ := by
  cases x with
  | bot => exact absurd rfl hx
  | top => simp
  | coe a => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _

private theorem ereal_add_coe_ne_top {x : EReal} {r : ℝ} (hx : x ≠ ⊤) :
    x + (r : EReal) ≠ ⊤ := by
  intro h
  exact hx (EReal.add_coe_eq_top_iff.mp h)

private theorem isLocallyLowerSemicontinuousAt_of_closed_sublevels
    {H : Type*} [NormedAddCommGroup H]
    {f : H → EReal} {xBar u : H} {ε : ℝ}
    (hε : 0 < ε) (hu_bot : f u ≠ ⊥) (hu_top : f u ≠ ⊤)
    (hclosed : ∀ β : ℝ, β ≤ (f xBar).toReal + ε →
      IsClosed {v : H | ‖v - xBar‖ ≤ ε ∧ f v ≤ (β : EReal)})
    (hu_dist : ‖u - xBar‖ ≤ ε / 2)
    (hu_val : (f u).toReal ≤ (f xBar).toReal + ε / 2) :
    VariationalAnalysis.IsLocallyLowerSemicontinuousAt f u := by
  rw [VariationalAnalysis.isLocallyLowerSemicontinuousAt_iff]
  refine ⟨hu_bot, hu_top, ε / 2, half_pos hε, fun β hβ ↦ ?_⟩
  have heq : {v : H | ‖v - u‖ ≤ ε / 2 ∧ f v ≤ (β : EReal)} =
      Metric.closedBall u (ε / 2) ∩ {v : H | ‖v - xBar‖ ≤ ε ∧ f v ≤ (β : EReal)} := by
    ext v
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hv, hfv⟩ ↦ ⟨hv, ?_, hfv⟩, fun ⟨hv, _, hfv⟩ ↦ ⟨hv, hfv⟩⟩
    calc ‖v - xBar‖ = ‖(v - u) + (u - xBar)‖ := by abel_nf
      _ ≤ ‖v - u‖ + ‖u - xBar‖ := norm_add_le _ _
      _ ≤ ε := by linarith
  rw [heq]
  exact Metric.isClosed_closedBall.inter (hclosed β (by linarith))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem zero_mem_innerFrechetSubdiff_of_isLocalMin {g : H → EReal} {u : H}
    (hbot : g u ≠ ⊥) (htop : g u ≠ ⊤) (hmin : IsLocalMin g u) :
    (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff g u := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  rcases Metric.eventually_nhds_iff.mp hmin with ⟨δ, hδ, hle⟩
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hgy : g u ≤ g y := hle (by simpa [dist_eq_norm] using hy)
  have h1 : (((g u).toReal + ⟪(0 : H), y - u⟫_ℝ - ε * ‖y - u‖ : ℝ) : EReal) ≤
      ((g u).toReal : EReal) := by
    simp only [inner_zero_left, add_zero]
    exact_mod_cast (by nlinarith [norm_nonneg (y - u)] :
      (g u).toReal - ε * ‖y - u‖ ≤ (g u).toReal)
  calc (((g u).toReal + ⟪(0 : H), y - u⟫_ℝ - ε * ‖y - u‖ : ℝ) : EReal)
      ≤ ((g u).toReal : EReal) := h1
    _ = g u := EReal.coe_toReal htop hbot
    _ ≤ g y := hgy

private theorem norm_le_of_mem_innerFrechetSubdiff_lipschitz {g : H → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) {x v : H}
    (hv : v ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (g z : EReal)) x) :
    ‖v‖ ≤ L := by
  by_cases hv0 : v = 0
  · simpa [hv0] using hL
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hv
  rcases hv with ⟨_, _, hv⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases hv ε hε with ⟨δ, hδ, hbound⟩
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := δ / (2 * ‖v‖)
  have ht : 0 < t := by positivity
  have hnorm_tv : ‖(x + t • v) - x‖ = t * ‖v‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  have hlt : ‖(x + t • v) - x‖ < δ := by
    rw [hnorm_tv]
    have : t * ‖v‖ = δ / 2 := by dsimp [t]; field_simp [hnv.ne']
    linarith
  have h1 := hbound (x + t • v) hlt
  simp only [EReal.toReal_coe, EReal.coe_le_coe_iff, add_sub_cancel_left] at h1
  have h2 : g (x + t • v) - g x ≤ L * (t * ‖v‖) := by
    have := le_trans (le_abs_self (g (x + t • v) - g x)) (hlip (x + t • v) x)
    rwa [hnorm_tv] at this
  have h3 : ⟪v, t • v⟫_ℝ = t * ‖v‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  rw [norm_smul, Real.norm_of_nonneg ht.le, h3] at h1
  exact le_of_mul_le_mul_left (by nlinarith : t * ‖v‖ * ‖v‖ ≤ t * ‖v‖ * (L + ε)) (mul_pos ht hnv)

private theorem norm_le_of_mem_innerLimitingSubdiff_lipschitz [CompleteSpace H]
    {g : H → ℝ} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) {x v : H}
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g z : EReal)) x) :
    ‖v‖ ≤ L := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hv
  rcases hv with ⟨_, _, _, d, hd, _, _, hd_lim⟩
  exact le_of_tendsto hd_lim.norm (Eventually.of_forall fun n ↦
    norm_le_of_mem_innerFrechetSubdiff_lipschitz hL hlip (hd n))

omit [InnerProductSpace ℝ H] in
private theorem exists_isMinOn_add_continuous_of_localLsc
    {f : H → EReal} {xBar u : H} {M ε : ℝ} {K : Set H} {p : H → ℝ}
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hε : 0 < ε)
    (hclosed : ∀ β : ℝ, β ≤ M + ε → IsClosed {v : H | ‖v - xBar‖ ≤ ε ∧ f v ≤ (β : EReal)})
    (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Metric.closedBall xBar ε)
    (hp_cont : Continuous p)
    (hp_nonneg : ∀ x ∈ K, 0 ≤ p x)
    (hu_mem : u ∈ K) (hu_top : f u ≠ ⊤)
    (hu_le : (f u).toReal + p u ≤ M + ε / 2) :
    ∃ u' ∈ K, ∀ x ∈ K, f u' + (p u' : EReal) ≤ f x + (p x : EReal) := by
  let g : H → EReal := fun x ↦ f x + (p x : EReal)
  let m : EReal := sInf (g '' K)
  have hgu_eq : g u = (((f u).toReal + p u : ℝ) : EReal) := by
    change f u + (p u : EReal) = _
    rw [EReal.coe_add, EReal.coe_toReal hu_top (hf_bot u)]
  have hm_le_gu : m ≤ g u := sInf_le ⟨u, hu_mem, rfl⟩
  have hsublevel_limit : ∀ {y : ℕ → H} {u' : H} {β : ℝ},
      (∀ n, y n ∈ K) → Tendsto y atTop (𝓝 u') → u' ∈ K →
      β ≤ M + ε / 2 → (∀ᶠ n in atTop, g (y n) ≤ (β : EReal)) →
      g u' ≤ (β : EReal) := by
    intro y u' β hy_mem hy_lim hu'_mem hβ hgy_le
    have hstep : ∀ μ : ℝ, 0 < μ → μ ≤ ε / 2 → g u' ≤ ((β + μ : ℝ) : EReal) := by
      intro μ hμ hμ_le
      have hp_ev : ∀ᶠ n in atTop, p u' - μ ≤ p (y n) := by
        have hlim_p : Tendsto (fun n ↦ p (y n)) atTop (𝓝 (p u')) :=
          hp_cont.continuousAt.tendsto.comp hy_lim
        exact (hlim_p.eventually (Ioi_mem_nhds (by linarith))).mono fun _ h ↦ le_of_lt h
      have hf_ev : ∀ᶠ n in atTop,
          y n ∈ {v : H | ‖v - xBar‖ ≤ ε ∧ f v ≤ ((β - p u' + μ : ℝ) : EReal)} := by
        filter_upwards [hgy_le, hp_ev] with n hgn hpn
        refine ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hK_sub (hy_mem n), ?_⟩
        have hf_ne_top : f (y n) ≠ ⊤ := by
          intro htop
          simp [g, htop] at hgn
        have hf_real : (f (y n)).toReal + p (y n) ≤ β := by
          have : (((f (y n)).toReal + p (y n) : ℝ) : EReal) ≤ (β : EReal) := by
            simpa [g, EReal.coe_add, EReal.coe_toReal hf_ne_top (hf_bot (y n))] using hgn
          exact_mod_cast this
        rw [← EReal.coe_toReal hf_ne_top (hf_bot (y n))]
        exact_mod_cast (by linarith : (f (y n)).toReal ≤ β - p u' + μ)
      have hu'_in := (hclosed (β - p u' + μ) (by linarith [hp_nonneg u' hu'_mem])).mem_of_tendsto
        hy_lim hf_ev
      calc g u' = f u' + (p u' : EReal) := rfl
        _ ≤ ((β - p u' + μ : ℝ) : EReal) + (p u' : EReal) := add_le_add hu'_in.2 le_rfl
        _ = ((β + μ : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
    by_contra hgt
    push Not at hgt
    cases hgu' : g u' with
    | bot => exact ereal_add_coe_ne_bot (hf_bot u') hgu'
    | top =>
      have h1 := hstep (ε / 2) (half_pos hε) le_rfl
      rw [hgu'] at h1
      exact not_lt_of_ge h1 (EReal.coe_lt_top _)
    | coe r =>
      rw [hgu'] at hgt
      have hβr : β < r := by exact_mod_cast hgt
      let μ := min (ε / 2) ((r - β) / 2)
      have h1 := hstep μ (lt_min (half_pos hε) (by linarith)) (min_le_left _ _)
      rw [hgu'] at h1
      have h2 : r ≤ β + μ := by exact_mod_cast h1
      linarith [min_le_right (ε / 2) ((r - β) / 2)]
  have hm_ne_bot : m ≠ ⊥ := by
    intro hm_bot
    have hy_ex : ∀ n : ℕ, ∃ y ∈ K, g y ≤ ((-(n : ℝ) : ℝ) : EReal) := fun n ↦ by
      have hlt : sInf (g '' K) < ((-(n : ℝ) : ℝ) : EReal) := by
        change m < _
        rw [hm_bot]
        exact EReal.bot_lt_coe _
      rcases sInf_lt_iff.mp hlt with ⟨_, ⟨y, hyK, rfl⟩, hlt⟩
      exact ⟨y, hyK, hlt.le⟩
    choose y hyK hgy using hy_ex
    rcases hK_comp.tendsto_subseq hyK with ⟨u', hu'K, φ, hφ, hlim⟩
    have hgu'_le : ∀ k : ℕ, g u' ≤ ((min (M + ε / 2) (-(k : ℝ)) : ℝ) : EReal) := fun k ↦ by
      refine hsublevel_limit (fun n ↦ hyK (φ n)) hlim hu'K (min_le_left _ _) ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (-(min (M + ε / 2) (-(k : ℝ))))
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hφn : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast le_trans hn (hφ.id_le n)
      exact le_trans (hgy (φ n))
        (by exact_mod_cast (by linarith : -(φ n : ℝ) ≤ min (M + ε / 2) (-(k : ℝ))))
    cases hgu' : g u' with
    | bot => exact ereal_add_coe_ne_bot (hf_bot u') hgu'
    | top =>
      have h1 := hgu'_le 0
      rw [hgu'] at h1
      exact not_lt_of_ge h1 (EReal.coe_lt_top _)
    | coe r =>
      obtain ⟨k, hk⟩ := exists_nat_gt (-r)
      have h1 := hgu'_le k
      rw [hgu'] at h1
      have h2 : r ≤ min (M + ε / 2) (-(k : ℝ)) := by exact_mod_cast h1
      linarith [min_le_right (M + ε / 2) (-(k : ℝ))]
  have hm_ne_top : m ≠ ⊤ := by
    intro htop
    rw [htop, hgu_eq] at hm_le_gu
    exact not_lt_of_ge hm_le_gu (EReal.coe_lt_top _)
  have hm_coe : (m.toReal : EReal) = m := EReal.coe_toReal hm_ne_top hm_ne_bot
  have hm_le_val : m.toReal ≤ (f u).toReal + p u := by
    rw [← hm_coe, hgu_eq] at hm_le_gu
    exact_mod_cast hm_le_gu
  by_cases hmeq : m.toReal = M + ε / 2
  · refine ⟨u, hu_mem, fun x hx ↦ ?_⟩
    have hgu_eq_m : g u = m := by rw [hgu_eq, ← hm_coe]; congr 1; linarith
    change g u ≤ g x
    rw [hgu_eq_m]
    exact sInf_le ⟨x, hx, rfl⟩
  · have hm_lt : m.toReal < M + ε / 2 := lt_of_le_of_ne (le_trans hm_le_val hu_le) hmeq
    have hy_ex : ∀ n : ℕ, ∃ y ∈ K, g y ≤ ((m.toReal + 1 / (n + 1 : ℝ) : ℝ) : EReal) := fun n ↦ by
      have hlt : sInf (g '' K) < ((m.toReal + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
        change m < _
        rw [← hm_coe]
        exact_mod_cast (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity] :
          m.toReal < m.toReal + 1 / (n + 1 : ℝ))
      rcases sInf_lt_iff.mp hlt with ⟨_, ⟨y, hyK, rfl⟩, hlt⟩
      exact ⟨y, hyK, hlt.le⟩
    choose y hyK hgy using hy_ex
    rcases hK_comp.tendsto_subseq hyK with ⟨u', hu'K, φ, hφ, hlim⟩
    have hgu'_le_m : g u' ≤ m := by
      rw [← hm_coe]
      have hstep : ∀ δ' : ℝ, 0 < δ' → m.toReal + δ' ≤ M + ε / 2 →
          g u' ≤ ((m.toReal + δ' : ℝ) : EReal) := by
        intro δ' hδ' hδ'_le
        refine hsublevel_limit (fun n ↦ hyK (φ n)) hlim hu'K hδ'_le ?_
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ'
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have h1 : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (le_trans hn (hφ.id_le n)) 1)
        have h2 : 1 / ((φ n : ℝ) + 1) ≤ δ' := le_trans h1 hN.le
        exact le_trans (hgy (φ n))
          (by exact_mod_cast (by linarith : m.toReal + 1 / ((φ n : ℝ) + 1) ≤ m.toReal + δ'))
      by_contra hgt
      push Not at hgt
      cases hgu' : g u' with
      | bot => exact ereal_add_coe_ne_bot (hf_bot u') hgu'
      | top =>
        have h1 := hstep ((M + ε / 2 - m.toReal) / 2) (by linarith) (by linarith)
        rw [hgu'] at h1
        exact not_lt_of_ge h1 (EReal.coe_lt_top _)
      | coe r =>
        rw [hgu'] at hgt
        have hmr : m.toReal < r := by exact_mod_cast hgt
        let δ' := min ((M + ε / 2 - m.toReal) / 2) ((r - m.toReal) / 2)
        have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith)
        have hδ'_le : m.toReal + δ' ≤ M + ε / 2 := by
          linarith [min_le_left ((M + ε / 2 - m.toReal) / 2) ((r - m.toReal) / 2)]
        have h1 := hstep δ' hδ'_pos hδ'_le
        rw [hgu'] at h1
        have h2 : r ≤ m.toReal + δ' := by exact_mod_cast h1
        linarith [min_le_right ((M + ε / 2 - m.toReal) / 2) ((r - m.toReal) / 2)]
    exact ⟨u', hu'K, fun x hx ↦ le_trans hgu'_le_m (sInf_le ⟨x, hx, rfl⟩)⟩

end PrivateHelpers

section Lemma41

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private theorem dmn14_one_step
    {f : H → EReal} {xBar u : H} {κ c δ₀ R ε_sub ε_lsc : ℝ}
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hκ : 0 < κ) (hc : 0 < c) (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 4)
    (hδ₀_ineq : (c / 2) * (2 + δ₀) ≤ κ⁻¹ * (1 - 2 * δ₀))
    (hR_sub : (1 + δ₀) * R < ε_sub)
    (hR_lsc : (1 + δ₀) * R ≤ ε_lsc / 2)
    (hR_γ : κ⁻¹ * (1 - 2 * δ₀) * R < ε_sub)
    (hε_lsc : 0 < ε_lsc)
    (hclosed : ∀ β : ℝ, β ≤ (f xBar).toReal + ε_lsc →
      IsClosed {v : H | ‖v - xBar‖ ≤ ε_lsc ∧ f v ≤ (β : EReal)})
    (hsub : ∀ x y, y ∈ VariationalAnalysis.innerLimitingSubdiff f x →
      ‖x - xBar‖ < ε_sub → ‖y‖ < ε_sub → ‖x - xBar‖ ≤ κ * ‖y‖)
    (hu_R : ‖u - xBar‖ ≤ R) (hu_ne : u ≠ xBar)
    (hu_top : f u ≠ ⊤) (hu_val : (f u).toReal ≤ (f xBar).toReal + ε_lsc / 2) :
    ∃ u' : H,
      u' ≠ xBar ∧
      f u' ≠ ⊤ ∧
      (f u').toReal ≤ (f u).toReal ∧
      ‖u' - u‖ = δ₀ * ‖u - xBar‖ ∧
      ‖u' - xBar‖ ≤ (1 + δ₀) * ‖u - xBar‖ ∧
      κ⁻¹ * (1 - 2 * δ₀) * δ₀ * ‖u - xBar‖ ^ 2 ≤ (f u).toReal - (f u').toReal ∧
      (c / 2) * |‖u' - xBar‖ ^ 2 - ‖u - xBar‖ ^ 2| ≤ (f u).toReal - (f u').toReal := by
  have hnu_pos : 0 < ‖u - xBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)
  have h1m2 : 0 < 1 - 2 * δ₀ := by linarith
  let γ : ℝ := κ⁻¹ * (1 - 2 * δ₀) * ‖u - xBar‖
  have hγ_pos : 0 < γ := by positivity
  let rad : ℝ := δ₀ * ‖u - xBar‖
  have hrad_pos : 0 < rad := by positivity
  let B : Set H := Metric.closedBall u rad
  have hB_sub_lsc : B ⊆ Metric.closedBall xBar ε_lsc := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    have htri : ‖x - xBar‖ ≤ ‖x - u‖ + ‖u - xBar‖ := by
      calc ‖x - xBar‖ = ‖(x - u) + (u - xBar)‖ := by abel_nf
        _ ≤ ‖x - u‖ + ‖u - xBar‖ := norm_add_le _ _
    have : (1 + δ₀) * ‖u - xBar‖ ≤ (1 + δ₀) * R := mul_le_mul_of_nonneg_left hu_R (by linarith)
    linarith
  let p : H → ℝ := fun x ↦ γ * ‖x - u‖
  have hp_cont : Continuous p := continuous_const.mul (continuous_id.sub continuous_const).norm
  have hp_nonneg : ∀ x ∈ B, 0 ≤ p x := fun x _ ↦ mul_nonneg hγ_pos.le (norm_nonneg _)
  have hu_mem : u ∈ B := Metric.mem_closedBall_self hrad_pos.le
  obtain ⟨u', hu'_mem, hu'_min⟩ := exists_isMinOn_add_continuous_of_localLsc
    hf_bot hε_lsc hclosed (isCompact_closedBall u rad) hB_sub_lsc hp_cont hp_nonneg
    hu_mem hu_top (by simpa [p] using hu_val)
  have hmin_u := hu'_min u hu_mem
  have hu'_dist_u : ‖u' - u‖ ≤ rad := by
    simpa [B, Metric.mem_closedBall, dist_eq_norm] using hu'_mem
  have hu'_top : f u' ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_coe] at hmin_u
    have hpu_zero : p u = 0 := by simp [p]
    rw [hpu_zero, EReal.coe_zero, add_zero] at hmin_u
    exact hu_top (top_le_iff.mp hmin_u)
  have hreal_ineq : (f u').toReal + γ * ‖u' - u‖ ≤ (f u).toReal := by
    have h1 : (((f u').toReal + γ * ‖u' - u‖ : ℝ) : EReal) ≤ ((f u).toReal : EReal) := by
      simpa [p, EReal.coe_add, EReal.coe_toReal hu'_top (hf_bot u'),
        EReal.coe_toReal hu_top (hf_bot u)] using hmin_u
    exact_mod_cast h1
  have hu'_val_le : (f u').toReal ≤ (f u).toReal := by nlinarith [norm_nonneg (u' - u)]
  have hu'_dist_xBar : ‖u' - xBar‖ ≤ (1 + δ₀) * ‖u - xBar‖ := by
    have htri : ‖u' - xBar‖ ≤ ‖u' - u‖ + ‖u - xBar‖ := by
      calc ‖u' - xBar‖ = ‖(u' - u) + (u - xBar)‖ := by abel_nf
        _ ≤ ‖u' - u‖ + ‖u - xBar‖ := norm_add_le _ _
    linarith
  have hu'_dist_lower : (1 - δ₀) * ‖u - xBar‖ ≤ ‖u' - xBar‖ := by
    have htri : ‖u - xBar‖ ≤ ‖u' - xBar‖ + ‖u' - u‖ := by
      calc ‖u - xBar‖ = ‖(u' - xBar) + (u - u')‖ := by abel_nf
        _ ≤ ‖u' - xBar‖ + ‖u - u'‖ := norm_add_le _ _
        _ = ‖u' - xBar‖ + ‖u' - u‖ := by rw [norm_sub_rev u u']
    linarith
  have hu'_ne : u' ≠ xBar := fun h ↦ by rw [h, sub_self, norm_zero] at hu'_dist_lower; nlinarith
  have hnorm_eq : ‖u' - u‖ = rad := by
    by_contra hne
    have hlt_rad : ‖u' - u‖ < rad := lt_of_le_of_ne hu'_dist_u hne
    have hg_min : IsLocalMin (fun x ↦ f x + (p x : EReal)) u' :=
      Filter.eventually_of_mem
        (Filter.mem_of_superset
          (Metric.isOpen_ball.mem_nhds (by simpa [dist_eq_norm] using hlt_rad))
          Metric.ball_subset_closedBall)
        hu'_min
    have h0_sub : (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ f x + (p x : EReal)) u' :=
      VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
        (zero_mem_innerFrechetSubdiff_of_isLocalMin
          (ereal_add_coe_ne_bot (hf_bot u')) (ereal_add_coe_ne_top hu'_top) hg_min)
    have hf_lsc_u' : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f u' :=
      isLocallyLowerSemicontinuousAt_of_closed_sublevels hε_lsc (hf_bot u') hu'_top hclosed
        (le_trans hu'_dist_xBar (le_trans (mul_le_mul_of_nonneg_left hu_R (by linarith)) hR_lsc))
        (le_trans hu'_val_le hu_val)
    have hp_lip_global : ∀ x y, |p x - p y| ≤ γ * ‖x - y‖ := fun x y ↦ by
      dsimp [p]
      rw [← mul_sub, abs_mul, abs_of_nonneg hγ_pos.le]
      have h1 : |‖x - u‖ - ‖y - u‖| ≤ ‖(x - u) - (y - u)‖ := abs_norm_sub_norm_le _ _
      rw [show (x - u) - (y - u) = x - y by abel] at h1
      exact mul_le_mul_of_nonneg_left h1 hγ_pos.le
    have hp_locLip : VariationalAnalysis.IsLocallyLipschitzAt p u' := by
      rw [VariationalAnalysis.isLocallyLipschitzAt_iff]
      refine ⟨γ, ?_⟩
      rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
      exact ⟨hγ_pos.le, Set.univ, Filter.univ_mem, fun x _ y _ ↦ hp_lip_global x y⟩
    have hsum :=
      VariationalAnalysis.innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
        hf_lsc_u' hp_locLip h0_sub
    rcases Set.mem_add.mp hsum with ⟨v, hv, w, hw, hvw⟩
    have hv_norm : ‖v‖ ≤ γ := by
      rw [eq_neg_of_add_eq_zero_left hvw, norm_neg]
      exact norm_le_of_mem_innerLimitingSubdiff_lipschitz hγ_pos.le hp_lip_global hw
    have hv_lt : ‖v‖ < ε_sub := lt_of_le_of_lt
      (le_trans hv_norm (mul_le_mul_of_nonneg_left hu_R (by positivity))) hR_γ
    have hu'_lt_sub : ‖u' - xBar‖ < ε_sub := lt_of_le_of_lt
      (le_trans hu'_dist_xBar (mul_le_mul_of_nonneg_left hu_R (by linarith))) hR_sub
    have hsub_u' := hsub u' v hv hu'_lt_sub hv_lt
    have hκγ : κ * γ = (1 - 2 * δ₀) * ‖u - xBar‖ := by dsimp [γ]; field_simp [hκ.ne']
    have h1 : ‖u' - xBar‖ ≤ (1 - 2 * δ₀) * ‖u - xBar‖ :=
      le_trans hsub_u' (hκγ ▸ mul_le_mul_of_nonneg_left hv_norm hκ.le)
    nlinarith
  have hdesc1 : κ⁻¹ * (1 - 2 * δ₀) * δ₀ * ‖u - xBar‖ ^ 2 ≤ (f u).toReal - (f u').toReal := by
    have : γ * ‖u' - u‖ = κ⁻¹ * (1 - 2 * δ₀) * δ₀ * ‖u - xBar‖ ^ 2 := by
      rw [hnorm_eq]; dsimp [γ, rad]; ring
    linarith
  have habs_sq : |‖u' - xBar‖ ^ 2 - ‖u - xBar‖ ^ 2| ≤ (2 + δ₀) * δ₀ * ‖u - xBar‖ ^ 2 := by
    have hdiff : |‖u' - xBar‖ - ‖u - xBar‖| ≤ δ₀ * ‖u - xBar‖ := by
      have h1 : |‖u' - xBar‖ - ‖u - xBar‖| ≤ ‖(u' - xBar) - (u - xBar)‖ :=
        abs_norm_sub_norm_le _ _
      rwa [show (u' - xBar) - (u - xBar) = u' - u by abel, hnorm_eq] at h1
    have hfac : ‖u' - xBar‖ ^ 2 - ‖u - xBar‖ ^ 2 =
        (‖u' - xBar‖ + ‖u - xBar‖) * (‖u' - xBar‖ - ‖u - xBar‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc (‖u' - xBar‖ + ‖u - xBar‖) * |‖u' - xBar‖ - ‖u - xBar‖|
        ≤ ((2 + δ₀) * ‖u - xBar‖) * (δ₀ * ‖u - xBar‖) :=
          mul_le_mul (by linarith) hdiff (abs_nonneg _) (by positivity)
      _ = (2 + δ₀) * δ₀ * ‖u - xBar‖ ^ 2 := by ring
  have hdesc2 : (c / 2) * |‖u' - xBar‖ ^ 2 - ‖u - xBar‖ ^ 2| ≤ (f u).toReal - (f u').toReal := by
    calc (c / 2) * |‖u' - xBar‖ ^ 2 - ‖u - xBar‖ ^ 2|
        ≤ ((c / 2) * (2 + δ₀)) * (δ₀ * ‖u - xBar‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left habs_sq (by linarith : 0 ≤ c / 2)
          linarith
      _ ≤ (κ⁻¹ * (1 - 2 * δ₀)) * (δ₀ * ‖u - xBar‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hδ₀_ineq (by positivity)
      _ ≤ (f u).toReal - (f u').toReal := by linarith
  exact ⟨u', hu'_ne, hu'_top, hu'_val_le, hnorm_eq, hu'_dist_xBar, hdesc1, hdesc2⟩

/-- Strong metric subregularity of the limiting subdifferential together with a quadratic lower
bound of rate `r < κ⁻¹` implies the quadratic growth condition with every modulus `α ∈ (0, κ⁻¹)`
for proper locally lower semicontinuous functions. -/
theorem lemma_4_1_dmn14 {f : H → EReal} {xBar : H} {κ r δ α : ℝ}
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hf_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f xBar)
    (hsub : IsStronglyMetricallySubregularWithAt
      (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 κ)
    (hr : r ∈ Set.Ioo (0 : ℝ) κ⁻¹)
    (hδ : 0 < δ)
    (hlow : ∀ x ∈ Metric.closedBall xBar δ,
      (((f xBar).toReal - (r / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x)
    (hα : α ∈ Set.Ioo (0 : ℝ) κ⁻¹) :
    IsStrongLocalMinWith f xBar α := by
  classical
  have hx_bot : f xBar ≠ ⊥ := hf_bot xBar
  have hx_top : f xBar ≠ ⊤ := hf_lsc.ne_top
  rcases hsub with ⟨_, hκ, ε_sub, hε_sub, hsub_ineq⟩
  have hsub' : ∀ x y, y ∈ VariationalAnalysis.innerLimitingSubdiff f x →
      ‖x - xBar‖ < ε_sub → ‖y‖ < ε_sub → ‖x - xBar‖ ≤ κ * ‖y‖ := fun x y hy hx hy' ↦ by
    simpa [sub_zero] using hsub_ineq x y hy hx (by simpa [sub_zero] using hy')
  rcases (VariationalAnalysis.isLocallyLowerSemicontinuousAt_iff.mp hf_lsc) with
    ⟨_, _, ε_lsc, hε_lsc, hclosed⟩
  let c : ℝ := (max r α + κ⁻¹) / 2
  have hr_lt_c : r < c := by dsimp [c]; linarith [le_max_left r α, hr.2, hα.2]
  have hα_lt_c : α < c := by dsimp [c]; linarith [le_max_right r α, hr.2, hα.2]
  have hc_pos : 0 < c := lt_trans hr.1 hr_lt_c
  have hc_lt : c < κ⁻¹ := by dsimp [c]; linarith [max_lt hr.2 hα.2]
  let δ₀ : ℝ := min (1 / 8) ((κ⁻¹ - c) / (2 * κ⁻¹ + c / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hδ₀_lt : δ₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ₀_ineq : (c / 2) * (2 + δ₀) ≤ κ⁻¹ * (1 - 2 * δ₀) := by
    have hle : δ₀ ≤ (κ⁻¹ - c) / (2 * κ⁻¹ + c / 2) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * κ⁻¹ + c / 2)).mp hle
    linarith
  have h1m2 : 0 < 1 - 2 * δ₀ := by linarith
  let R : ℝ := min (min (ε_sub / (2 * (1 + δ₀))) (δ / (1 + δ₀)))
    (min (ε_lsc / (2 * (1 + δ₀))) (ε_sub / (2 * (κ⁻¹ * (1 - 2 * δ₀)))))
  have hR_pos : 0 < R := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hR_sub : (1 + δ₀) * R < ε_sub := by
    have hle : R ≤ ε_sub / (2 * (1 + δ₀)) := le_trans (min_le_left _ _) (min_le_left _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + δ₀))).mp hle
    linarith
  have hR_δ : (1 + δ₀) * R ≤ δ := by
    have hle : R ≤ δ / (1 + δ₀) := le_trans (min_le_left _ _) (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + δ₀)).mp hle
    linarith
  have hR_lsc : (1 + δ₀) * R ≤ ε_lsc / 2 := by
    have hle : R ≤ ε_lsc / (2 * (1 + δ₀)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + δ₀))).mp hle
    linarith
  have hR_γ : κ⁻¹ * (1 - 2 * δ₀) * R < ε_sub := by
    have hle : R ≤ ε_sub / (2 * (κ⁻¹ * (1 - 2 * δ₀))) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (κ⁻¹ * (1 - 2 * δ₀)))).mp hle
    linarith
  let η : ℝ := min R (min (Real.sqrt (((c - r) / (c + α)) * R ^ 2)) (Real.sqrt (ε_lsc / α)))
  have hη_pos : 0 < η := by
    have hrad : 0 < ((c - r) / (c + α)) * R ^ 2 :=
      mul_pos (div_pos (by linarith) (by linarith [hα.1])) (sq_pos_of_pos hR_pos)
    exact lt_min hR_pos
      (lt_min (Real.sqrt_pos.mpr hrad) (Real.sqrt_pos.mpr (div_pos hε_lsc hα.1)))
  have hη_sq_1 : η ^ 2 ≤ ((c - r) / (c + α)) * R ^ 2 := by
    have hnonneg : 0 ≤ ((c - r) / (c + α)) * R ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) (by linarith [hα.1])) (sq_nonneg R)
    calc η ^ 2 ≤ (Real.sqrt (((c - r) / (c + α)) * R ^ 2)) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (((c - r) / (c + α)) * R ^ 2)])
            (le_trans (min_le_right _ _) (min_le_left _ _))
      _ = ((c - r) / (c + α)) * R ^ 2 := Real.sq_sqrt hnonneg
  have hη_sq_2 : (α / 2) * η ^ 2 ≤ ε_lsc / 2 := by
    have hsq : η ^ 2 ≤ ε_lsc / α := calc
      η ^ 2 ≤ (Real.sqrt (ε_lsc / α)) ^ 2 :=
        sq_le_sq' (by linarith [Real.sqrt_nonneg (ε_lsc / α)])
          (le_trans (min_le_right _ _) (min_le_right _ _))
      _ = ε_lsc / α := Real.sq_sqrt (div_nonneg hε_lsc.le hα.1.le)
    have := (le_div_iff₀ hα.1).mp hsq
    linarith
  refine ⟨hx_bot, hx_top, hα.1, η, hη_pos, fun x₀ hx₀ ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hx₀_dist : ‖x₀ - xBar‖ ≤ η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx₀
  have hx₀_ne : x₀ ≠ xBar := fun h ↦ by
    rw [h, sub_self, norm_zero] at hnot
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      EReal.coe_toReal hx_top hx_bot, lt_self_iff_false] at hnot
  have hx₀_top : f x₀ ≠ ⊤ := ne_top_of_lt hnot
  have hx₀_real : (f x₀).toReal < (f xBar).toReal + (α / 2) * ‖x₀ - xBar‖ ^ 2 := by
    rw [← EReal.coe_toReal hx₀_top (hf_bot x₀)] at hnot
    exact_mod_cast hnot
  have hx₀_val : (f x₀).toReal ≤ (f xBar).toReal + ε_lsc / 2 := by
    have hsq : ‖x₀ - xBar‖ ^ 2 ≤ η ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x₀ - xBar)]) hx₀_dist
    nlinarith [hα.1]
  let P : H → Prop := fun u ↦
    ‖u - xBar‖ ≤ R ∧ u ≠ xBar ∧ f u ≠ ⊤ ∧ (f u).toReal ≤ (f xBar).toReal + ε_lsc / 2
  let step : H → H := fun u ↦
    if hu : P u then
      Classical.choose (dmn14_one_step hf_bot hκ hc_pos hδ₀_pos hδ₀_lt hδ₀_ineq
        hR_sub hR_lsc hR_γ hε_lsc hclosed hsub' hu.1 hu.2.1 hu.2.2.1 hu.2.2.2)
    else u
  have hstep : ∀ u (hu : P u),
      step u ≠ xBar ∧ f (step u) ≠ ⊤ ∧ (f (step u)).toReal ≤ (f u).toReal ∧
      ‖step u - u‖ = δ₀ * ‖u - xBar‖ ∧ ‖step u - xBar‖ ≤ (1 + δ₀) * ‖u - xBar‖ ∧
      κ⁻¹ * (1 - 2 * δ₀) * δ₀ * ‖u - xBar‖ ^ 2 ≤ (f u).toReal - (f (step u)).toReal ∧
      (c / 2) * |‖step u - xBar‖ ^ 2 - ‖u - xBar‖ ^ 2| ≤ (f u).toReal - (f (step u)).toReal := by
    intro u hu
    have heq : step u = Classical.choose (dmn14_one_step hf_bot hκ hc_pos hδ₀_pos hδ₀_lt hδ₀_ineq
        hR_sub hR_lsc hR_γ hε_lsc hclosed hsub' hu.1 hu.2.1 hu.2.2.1 hu.2.2.2) := by
      dsimp [step]
      split_ifs
      rfl
    rw [heq]
    exact Classical.choose_spec (dmn14_one_step hf_bot hκ hc_pos hδ₀_pos hδ₀_lt hδ₀_ineq
      hR_sub hR_lsc hR_γ hε_lsc hclosed hsub' hu.1 hu.2.1 hu.2.2.1 hu.2.2.2)
  let xSeq : ℕ → H := fun k ↦ Nat.rec x₀ (fun _ u ↦ step u) k
  have hP0 : P (xSeq 0) := ⟨le_trans hx₀_dist (min_le_left _ _), hx₀_ne, hx₀_top, hx₀_val⟩
  rcases Classical.em (∀ k, P (xSeq k)) with hall | hall
  · have hstep_all : ∀ k,
        κ⁻¹ * (1 - 2 * δ₀) * δ₀ * ‖xSeq k - xBar‖ ^ 2 ≤
          (f (xSeq k)).toReal - (f (xSeq (k + 1))).toReal ∧
        (c / 2) * (‖xSeq k - xBar‖ ^ 2 - ‖xSeq (k + 1) - xBar‖ ^ 2) ≤
          (f (xSeq k)).toReal - (f (xSeq (k + 1))).toReal := fun k ↦ by
      have hst := hstep (xSeq k) (hall k)
      refine ⟨hst.2.2.2.2.2.1, ?_⟩
      have hneg := neg_le_abs (‖step (xSeq k) - xBar‖ ^ 2 - ‖xSeq k - xBar‖ ^ 2)
      have := le_trans (mul_le_mul_of_nonneg_left hneg (by linarith)) hst.2.2.2.2.2.2
      exact (by linarith : (c / 2) * (‖xSeq k - xBar‖ ^ 2 - ‖step (xSeq k) - xBar‖ ^ 2) ≤
        (f (xSeq k)).toReal - (f (step (xSeq k))).toReal)
    have hsum_bound : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (κ⁻¹ * (1 - 2 * δ₀) * δ₀ * ‖xSeq k - xBar‖ ^ 2) ≤
          (f x₀).toReal - (f xBar).toReal + (r / 2) * R ^ 2 := fun N ↦ by
      have htel : ∑ k ∈ Finset.range N, (κ⁻¹ * (1 - 2 * δ₀) * δ₀ * ‖xSeq k - xBar‖ ^ 2) ≤
          (f x₀).toReal - (f (xSeq N)).toReal := by
        induction N with
        | zero => simp [xSeq]
        | succ n ih => rw [Finset.sum_range_succ]; linarith [(hstep_all n).1]
      have hxN_δ : ‖xSeq N - xBar‖ ≤ δ := le_trans (hall N).1 (by nlinarith)
      have hlowN_er := hlow (xSeq N) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hxN_δ)
      have hlowN : (f xBar).toReal - (r / 2) * ‖xSeq N - xBar‖ ^ 2 ≤ (f (xSeq N)).toReal := by
        rw [← EReal.coe_toReal (hall N).2.2.1 (hf_bot (xSeq N))] at hlowN_er
        exact_mod_cast hlowN_er
      have hsq : ‖xSeq N - xBar‖ ^ 2 ≤ R ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (xSeq N - xBar)]) (hall N).1
      nlinarith [hr.1]
    have hsummable : Summable (fun k ↦ κ⁻¹ * (1 - 2 * δ₀) * δ₀ * ‖xSeq k - xBar‖ ^ 2) :=
      summable_of_sum_range_le (fun k ↦ by positivity) hsum_bound
    have hcoeff_pos : 0 < κ⁻¹ * (1 - 2 * δ₀) * δ₀ := by positivity
    have hsq_zero : Tendsto (fun k ↦ ‖xSeq k - xBar‖ ^ 2) atTop (𝓝 0) := by
      have h1 := hsummable.tendsto_atTop_zero.const_mul (κ⁻¹ * (1 - 2 * δ₀) * δ₀)⁻¹
      simp only [mul_zero] at h1
      exact h1.congr fun k ↦ by field_simp [hcoeff_pos.ne']
    have hxSeq_lim : Tendsto xSeq atTop (𝓝 xBar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_zero.sqrt
    have htelesc_down : ∀ N : ℕ,
        (c / 2) * (‖x₀ - xBar‖ ^ 2 - ‖xSeq N - xBar‖ ^ 2) ≤
          (f x₀).toReal - (f (xSeq N)).toReal := fun N ↦ by
      induction N with
      | zero => simp [xSeq]
      | succ n ih => linarith [(hstep_all n).2]
    have hgap : (f x₀).toReal - (c / 2) * ‖x₀ - xBar‖ ^ 2 < (f xBar).toReal := by
      have hnu0 : 0 < ‖x₀ - xBar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx₀_ne))
      nlinarith
    let θ : ℝ := ((f x₀).toReal - (c / 2) * ‖x₀ - xBar‖ ^ 2 + (f xBar).toReal) / 2
    have hθ_lt : (θ : EReal) < f xBar := by
      rw [← EReal.coe_toReal hx_top hx_bot]
      exact_mod_cast (by dsimp [θ]; linarith : θ < (f xBar).toReal)
    have hev_gt : ∀ᶠ N in atTop, (θ : EReal) < f (xSeq N) :=
      hxSeq_lim.eventually (hf_lsc.lowerSemicontinuousAt (θ : EReal) hθ_lt)
    have hev_le : ∀ᶠ N in atTop, f (xSeq N) ≤ (θ : EReal) := by
      have hlim_rhs : Tendsto
          (fun N ↦ (f x₀).toReal - (c / 2) * ‖x₀ - xBar‖ ^ 2 + (c / 2) * ‖xSeq N - xBar‖ ^ 2)
          atTop (𝓝 ((f x₀).toReal - (c / 2) * ‖x₀ - xBar‖ ^ 2)) := by
        simpa using (tendsto_const_nhds.add (hsq_zero.const_mul (c / 2)))
      have hlt_θ : (f x₀).toReal - (c / 2) * ‖x₀ - xBar‖ ^ 2 < θ := by dsimp [θ]; linarith
      filter_upwards [hlim_rhs.eventually (Iio_mem_nhds hlt_θ)] with N hN
      have htelN := htelesc_down N
      rw [← EReal.coe_toReal (hall N).2.2.1 (hf_bot (xSeq N))]
      exact_mod_cast (by linarith : (f (xSeq N)).toReal ≤ θ)
    rcases (hev_gt.and hev_le).exists with ⟨N, hgtN, hleN⟩
    exact not_lt_of_ge hleN hgtN
  · have hexit : ∃ k, ¬ P (xSeq k) := not_forall.mp hall
    have hdec : DecidablePred (fun k ↦ ¬ P (xSeq k)) := Classical.decPred _
    let N := @Nat.find (fun k ↦ ¬ P (xSeq k)) hdec hexit
    have hNP : ¬ P (xSeq N) := @Nat.find_spec (fun k ↦ ¬ P (xSeq k)) hdec hexit
    have hlt_P : ∀ k < N, P (xSeq k) :=
      fun k hk ↦ not_not.mp (@Nat.find_min (fun k ↦ ¬ P (xSeq k)) hdec hexit k hk)
    have hN_pos : 0 < N := Nat.pos_of_ne_zero (fun h0 ↦ hNP (h0 ▸ hP0))
    have hPprev := hlt_P (N - 1) (Nat.sub_lt hN_pos one_pos)
    have hprev := hstep (xSeq (N - 1)) hPprev
    have hxN_eq : xSeq N = step (xSeq (N - 1)) := by
      change xSeq N = xSeq ((N - 1) + 1)
      rw [Nat.sub_add_cancel hN_pos]
    rw [← hxN_eq] at hprev
    have hxN_gt_R : R < ‖xSeq N - xBar‖ := by
      by_contra hle
      push Not at hle
      exact hNP ⟨hle, hprev.1, hprev.2.1, le_trans hprev.2.2.1 hPprev.2.2.2⟩
    have hxN_le_δ : ‖xSeq N - xBar‖ ≤ δ :=
      le_trans hprev.2.2.2.2.1 (le_trans (mul_le_mul_of_nonneg_left hPprev.1 (by linarith)) hR_δ)
    have htelesc : ∀ m ≤ N,
        (c / 2) * (‖xSeq m - xBar‖ ^ 2 - ‖x₀ - xBar‖ ^ 2) ≤
          (f x₀).toReal - (f (xSeq m)).toReal := by
      intro m hm
      induction m with
      | zero => simp [xSeq]
      | succ k ih =>
        have hkN : k < N := Nat.lt_of_succ_le hm
        have hst := hstep (xSeq k) (hlt_P k hkN)
        have h1 : (c / 2) * (‖xSeq (k + 1) - xBar‖ ^ 2 - ‖xSeq k - xBar‖ ^ 2) ≤
            (f (xSeq k)).toReal - (f (xSeq (k + 1))).toReal :=
          le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith only [hc_pos]))
            hst.2.2.2.2.2.2
        linarith only [ih hkN.le, h1]
    have htelN := htelesc N le_rfl
    have hlowN_er := hlow (xSeq N) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hxN_le_δ)
    have hlowN : (f xBar).toReal - (r / 2) * ‖xSeq N - xBar‖ ^ 2 ≤ (f (xSeq N)).toReal := by
      rw [← EReal.coe_toReal hprev.2.1 (hf_bot (xSeq N))] at hlowN_er
      exact_mod_cast hlowN_er
    have hsq_R : R ^ 2 < ‖xSeq N - xBar‖ ^ 2 := by nlinarith only [hR_pos, hxN_gt_R]
    have hsq_η : ‖x₀ - xBar‖ ^ 2 ≤ η ^ 2 :=
      sq_le_sq' (by linarith only [hη_pos, norm_nonneg (x₀ - xBar)]) hx₀_dist
    have hkey : ((c + α) / 2) * ‖x₀ - xBar‖ ^ 2 < ((c - r) / 2) * ‖xSeq N - xBar‖ ^ 2 := by
      have hcα : 0 < c + α := by linarith only [hc_pos, hα.1]
      have h1 : (c + α) * η ^ 2 ≤ (c - r) * R ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_left hη_sq_1 hcα.le
        have hmul : (c + α) * (((c - r) / (c + α)) * R ^ 2) = (c - r) * R ^ 2 := by
          rw [← mul_assoc, mul_div_cancel₀ _ hcα.ne']
        linarith only [h2, hmul]
      have h3 : (c + α) * ‖x₀ - xBar‖ ^ 2 ≤ (c + α) * η ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_η hcα.le
      have h4 : (c - r) * R ^ 2 < (c - r) * ‖xSeq N - xBar‖ ^ 2 :=
        mul_lt_mul_of_pos_left hsq_R (sub_pos.mpr hr_lt_c)
      linarith only [h1, h3, h4]
    linarith only [htelN, hlowN, hx₀_real, hkey]

/-- Specialization of `lemma_4_1_dmn14` to globally lower semicontinuous proper functions. -/
theorem lemma_4_1_dmn14_of_lowerSemicontinuous {f : H → EReal} {xBar : H} {κ r δ α : ℝ}
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hf_lsc : LowerSemicontinuous f)
    (hx_top : f xBar ≠ ⊤)
    (hsub : IsStronglyMetricallySubregularWithAt
      (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 κ)
    (hr : r ∈ Set.Ioo (0 : ℝ) κ⁻¹)
    (hδ : 0 < δ)
    (hlow : ∀ x ∈ Metric.closedBall xBar δ,
      (((f xBar).toReal - (r / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x)
    (hα : α ∈ Set.Ioo (0 : ℝ) κ⁻¹) :
    IsStrongLocalMinWith f xBar α :=
  lemma_4_1_dmn14 hf_bot (hf_lsc.isLocallyLowerSemicontinuousAt (hf_bot xBar) hx_top)
    hsub hr hδ hlow hα

end Lemma41

section CHNT21Theorem32

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Every positive `c` strictly below `graphicalDerivInf f xBar` yields strong metric
subregularity of `innerLimitingSubdiff f` at `(xBar, 0)` with modulus `c⁻¹`. -/
theorem isStronglyMetricallySubregularWithAt_of_lt_graphicalDerivInf
    {f : H → EReal} {xBar : H} {c : ℝ}
    (h0 : (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f xBar)
    (hc_pos : 0 < c)
    (hc_lt : (c : EReal) < graphicalDerivInf f xBar) :
    IsStronglyMetricallySubregularWithAt
      (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 c⁻¹ := by
  refine ⟨h0, inv_pos.mpr hc_pos, ?_⟩
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ x y : H,
      y ∈ VariationalAnalysis.innerLimitingSubdiff f x ∧
      ‖x - xBar‖ < 1 / (k + 1 : ℝ) ∧ ‖y‖ < 1 / (k + 1 : ℝ) ∧ c⁻¹ * ‖y‖ < ‖x - xBar‖ := fun k ↦ by
    rcases hnot (1 / (k + 1 : ℝ)) (by positivity) with ⟨x, y, hy, hx, hy', hlt⟩
    exact ⟨x, y, hy, hx, by simpa [sub_zero] using hy', by simpa [sub_zero] using hlt⟩
  choose x y hy hx _ hlt using hseq
  let t : ℕ → ℝ := fun k ↦ ‖x k - xBar‖
  have ht_pos : ∀ k, 0 < t k := fun k ↦
    lt_of_le_of_lt (mul_nonneg (inv_nonneg.mpr hc_pos.le) (norm_nonneg (y k))) (hlt k)
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (hx k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let w : ℕ → H := fun k ↦ (t k)⁻¹ • (x k - xBar)
  let z : ℕ → H := fun k ↦ (t k)⁻¹ • y k
  have hw_sphere : ∀ k, w k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
    exact inv_mul_cancel₀ (ht_pos k).ne'
  have hz_ball : ∀ k, z k ∈ Metric.closedBall (0 : H) c := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
    have h1 : ‖y k‖ < c * t k := by
      have := mul_lt_mul_of_pos_left (hlt k) hc_pos
      rwa [mul_inv_cancel_left₀ hc_pos.ne'] at this
    exact le_of_lt ((inv_mul_lt_iff₀ (ht_pos k)).mpr (by linarith))
  have hK : IsCompact (Metric.sphere (0 : H) 1 ×ˢ Metric.closedBall (0 : H) c) :=
    (isCompact_sphere (0 : H) 1).prod (isCompact_closedBall (0 : H) c)
  rcases hK.tendsto_subseq (x := fun k ↦ (w k, z k)) (fun k ↦ ⟨hw_sphere k, hz_ball k⟩) with
    ⟨⟨wBar, zBar⟩, ⟨hwBar, hzBar⟩, φ, hφ, hlim⟩
  have hwBar_norm : ‖wBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hwBar
  have hwBar_ne : wBar ≠ 0 := fun h ↦ by rw [h, norm_zero] at hwBar_norm; norm_num at hwBar_norm
  have hzBar_norm : ‖zBar‖ ≤ c := by simpa [Metric.mem_closedBall, dist_zero_right] using hzBar
  have hmem_gd : zBar ∈ VariationalAnalysis.graphicalDeriv
      (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 wBar := by
    rw [VariationalAnalysis.mem_graphicalDeriv_iff,
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨t ∘ φ, fun k ↦ (w (φ k), z (φ k)), fun k ↦ ht_pos (φ k),
      ht_lim.comp hφ.tendsto_atTop, hlim, fun k ↦ ?_⟩
    have h1 : xBar + t (φ k) • w (φ k) = x (φ k) := by
      dsimp [w]; rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul, add_sub_cancel]
    have h2 : (0 : H) + t (φ k) • z (φ k) = y (φ k) := by
      dsimp [z]; rw [zero_add, smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul]
    change (xBar + t (φ k) • w (φ k), (0 : H) + t (φ k) • z (φ k)) ∈
      SetValuedMap.graph (VariationalAnalysis.innerLimitingSubdiff f)
    rw [h1, h2]; exact hy (φ k)
  have hinner_le : ⟪zBar, wBar⟫_ℝ / ‖wBar‖ ^ 2 ≤ c := by
    rw [hwBar_norm, one_pow, div_one]
    calc ⟪zBar, wBar⟫_ℝ ≤ ‖zBar‖ * ‖wBar‖ := real_inner_le_norm zBar wBar
      _ ≤ c := by rw [hwBar_norm, mul_one]; exact hzBar_norm
  exact not_lt_of_ge
    (le_trans (graphicalDerivInf_le_of_mem hwBar_ne hmem_gd) (by exact_mod_cast hinner_le)) hc_lt

/-- Positivity of the graphical derivative implies strong metric subregularity of the limiting
subdifferential at `(xBar, 0)` (Levy--Rockafellar criterion). -/
theorem isStronglyMetricallySubregularAt_of_graphicalDeriv_pos
    {f : H → EReal} {xBar : H}
    (h0 : (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f xBar)
    (hpos : ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
      (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 w, 0 < ⟪z, w⟫_ℝ) :
    VariationalAnalysis.IsStronglyMetricallySubregularAt
      (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 := by
  rw [VariationalAnalysis.isStronglyMetricallySubregularAt_iff]
  refine ⟨h0, ?_⟩
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ x y : H,
      y ∈ VariationalAnalysis.innerLimitingSubdiff f x ∧
      ‖x - xBar‖ < 1 / (k + 1 : ℝ) ∧ ‖y‖ < 1 / (k + 1 : ℝ) ∧
      ((k : ℝ) + 1) * ‖y‖ < ‖x - xBar‖ := fun k ↦ by
    rcases hnot ((k : ℝ) + 1) (by positivity) (1 / (k + 1 : ℝ)) (by positivity) with
      ⟨x, y, hy, hx, hy', hlt⟩
    exact ⟨x, y, hy, hx, by simpa [sub_zero] using hy', by simpa [sub_zero] using hlt⟩
  choose x y hy hx _ hlt using hseq
  let t : ℕ → ℝ := fun k ↦ ‖x k - xBar‖
  have ht_pos : ∀ k, 0 < t k := fun k ↦
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg (y k))) (hlt k)
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (hx k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let w : ℕ → H := fun k ↦ (t k)⁻¹ • (x k - xBar)
  let z : ℕ → H := fun k ↦ (t k)⁻¹ • y k
  have hw_sphere : ∀ k, w k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
    exact inv_mul_cancel₀ (ht_pos k).ne'
  have hz_lim : Tendsto z atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg (z k)) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
    have h1 : ‖y k‖ ≤ t k / ((k : ℝ) + 1) :=
      le_of_lt ((lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith [hlt k]))
    calc (t k)⁻¹ * ‖y k‖ ≤ (t k)⁻¹ * (t k / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (ht_pos k).le)
      _ = 1 / ((k : ℝ) + 1) := by field_simp [(ht_pos k).ne']
  rcases (isCompact_sphere (0 : H) 1).tendsto_subseq hw_sphere with ⟨wBar, hwBar, φ, hφ, hw_lim⟩
  have hwBar_norm : ‖wBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hwBar
  have hwBar_ne : wBar ≠ 0 := fun h ↦ by rw [h, norm_zero] at hwBar_norm; norm_num at hwBar_norm
  have hmem_gd : (0 : H) ∈ VariationalAnalysis.graphicalDeriv
      (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 wBar := by
    rw [VariationalAnalysis.mem_graphicalDeriv_iff,
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨t ∘ φ, fun k ↦ (w (φ k), z (φ k)), fun k ↦ ht_pos (φ k),
      ht_lim.comp hφ.tendsto_atTop, hw_lim.prodMk_nhds (hz_lim.comp hφ.tendsto_atTop), fun k ↦ ?_⟩
    have h1 : xBar + t (φ k) • w (φ k) = x (φ k) := by
      dsimp [w]; rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul, add_sub_cancel]
    have h2 : (0 : H) + t (φ k) • z (φ k) = y (φ k) := by
      dsimp [z]; rw [zero_add, smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul]
    change (xBar + t (φ k) • w (φ k), (0 : H) + t (φ k) • z (φ k)) ∈
      SetValuedMap.graph (VariationalAnalysis.innerLimitingSubdiff f)
    rw [h1, h2]; exact hy (φ k)
  have hgt := hpos wBar hwBar_ne 0 hmem_gd
  simp at hgt

omit [FiniteDimensional ℝ H] in
private theorem hasFDerivAt_quartic_barrier (xBar u : H) (a b : ℝ) :
    HasFDerivAt (fun x : H ↦ a * ‖x - xBar‖ ^ 2 + b * ‖x - xBar‖ ^ 4)
      (innerSL ℝ ((2 * a + 4 * b * ‖u - xBar‖ ^ 2) • (u - xBar))) u := by
  have hsq : HasFDerivAt (fun x : H ↦ ‖x - xBar‖ ^ 2) (2 • innerSL ℝ (u - xBar)) u :=
    TauCeti.hasFDerivAt_norm_sq_sub xBar u
  have hpow4 : HasFDerivAt (fun x : H ↦ ‖x - xBar‖ ^ 4)
      ((2 * ‖u - xBar‖ ^ 2) • (2 • innerSL ℝ (u - xBar))) u := by
    have h1 := hsq.pow 2
    have hfun : (fun x : H ↦ (‖x - xBar‖ ^ 2) ^ 2) = fun x : H ↦ ‖x - xBar‖ ^ 4 := by
      ext x; ring
    rw [hfun] at h1
    convert h1 using 1
    ext v
    simp only [smul_apply, nsmul_eq_mul, smul_eq_mul]
    ring
  have hsum := (hsq.const_mul a).add (hpow4.const_mul b)
  convert hsum using 1
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private theorem forall_pos_quadratic_lower_bound_of_graphicalDeriv_pos
    {f : H → EReal} {xBar : H}
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hf_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f xBar)
    (h0 : (0 : H) ∈ VariationalAnalysis.proximalSubdiff f xBar)
    (hpos : ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
      (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 w, 0 < ⟪z, w⟫_ℝ) :
    ∀ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
      (((f xBar).toReal - (r / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x := by
  have hx_bot : f xBar ≠ ⊥ := hf_bot xBar
  have hx_top : f xBar ≠ ⊤ := hf_lsc.ne_top
  rcases (VariationalAnalysis.isLocallyLowerSemicontinuousAt_iff.mp hf_lsc) with
    ⟨_, _, ε_lsc, hε_lsc, hclosed⟩
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
    (((f xBar).toReal - (s / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x}
  have hS_ne : S.Nonempty := by
    rw [VariationalAnalysis.mem_proximalSubdiff_iff] at h0
    rcases h0 with ⟨_, _, r₀, hr₀, δ₀, hδ₀, hbound⟩
    exact ⟨r₀, hr₀, δ₀, hδ₀, fun x hx ↦ by simpa [inner_zero_left, add_zero] using hbound x hx⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  let sBar : ℝ := sInf S
  have hsBar_eq_zero : sBar = 0 := by
    by_contra hne
    have hsBar_pos : 0 < sBar := lt_of_le_of_ne (le_csInf hS_ne fun _ hs ↦ hs.1) (Ne.symm hne)
    let ε : ℝ := sBar / 8
    have hε_pos : 0 < ε := by positivity
    rcases (csInf_lt_iff hS_bdd hS_ne).mp (by linarith : sBar < sBar + ε) with
      ⟨s₁, ⟨_, δ₁, hδ₁, hlow₁⟩, hs₁_lt⟩
    let δ : ℝ := min δ₁ (ε_lsc / 2)
    have hδ_pos : 0 < δ := lt_min hδ₁ (half_pos hε_lsc)
    have hnot_in : sBar - ε ∉ S := fun hmem ↦ by linarith [csInf_le hS_bdd hmem]
    have hx_ex : ∀ k : ℕ, ∃ x : H,
        ‖x - xBar‖ ≤ min (δ / 4) (1 / (k + 1 : ℝ)) ∧ x ≠ xBar ∧
        f x < (((f xBar).toReal - ((sBar - ε) / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) := fun k ↦ by
      have hρ : 0 < min (δ / 4) (1 / (k + 1 : ℝ)) := lt_min (by positivity) (by positivity)
      have hfail : ¬ ∀ x ∈ Metric.closedBall xBar (min (δ / 4) (1 / (k + 1 : ℝ))),
          (((f xBar).toReal - ((sBar - ε) / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ f x :=
        fun hall ↦ hnot_in ⟨by dsimp [ε]; linarith, min (δ / 4) (1 / (k + 1 : ℝ)), hρ, hall⟩
      push Not at hfail
      rcases hfail with ⟨x, hx_mem, hx_lt⟩
      have hx_ne : x ≠ xBar := fun h ↦ by
        rw [h, sub_self, norm_zero] at hx_lt
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
          EReal.coe_toReal hx_top hx_bot, lt_self_iff_false] at hx_lt
      exact ⟨x, by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_mem, hx_ne, hx_lt⟩
    choose x hx_dist hx_ne hx_lt using hx_ex
    let R : ℕ → ℝ := fun k ↦ 2 * ‖x k - xBar‖
    have hR_pos : ∀ k, 0 < R k := fun k ↦
      mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne k)))
    have hR_le_δ : ∀ k, R k ≤ δ / 2 := fun k ↦ by
      have := le_trans (hx_dist k) (min_le_left _ _); dsimp [R]; linarith
    have hR_lim : Tendsto R atTop (𝓝 0) := by
      have h2_lim : Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      refine squeeze_zero (fun k ↦ (hR_pos k).le) (fun k ↦ ?_) h2_lim
      have := le_trans (hx_dist k) (min_le_right _ _)
      dsimp [R]; linarith
    have hu_ex : ∀ k : ℕ, ∃ u : H,
        0 < ‖u - xBar‖ ∧ ‖u - xBar‖ < R k ∧
        -((sBar - 2 * ε + (6 * ε / (R k) ^ 2) * ‖u - xBar‖ ^ 2) • (u - xBar)) ∈
          VariationalAnalysis.innerLimitingSubdiff f u := fun k ↦ by
      let a : ℝ := (sBar - 2 * ε) / 2
      let b : ℝ := 3 * ε / (2 * (R k) ^ 2)
      have ha_pos : 0 < a := by dsimp [a, ε]; linarith
      have hb_pos : 0 < b := by have := hR_pos k; positivity
      let p : H → ℝ := fun y ↦ a * ‖y - xBar‖ ^ 2 + b * ‖y - xBar‖ ^ 4
      have hp_cont : Continuous p :=
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).add
          (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 4))
      have hp_nonneg : ∀ y ∈ Metric.closedBall xBar (R k), 0 ≤ p y := fun y _ ↦ by
        dsimp [p]; positivity
      have hK_sub : Metric.closedBall xBar (R k) ⊆ Metric.closedBall xBar ε_lsc :=
        Metric.closedBall_subset_closedBall (by linarith [hR_le_δ k, min_le_right δ₁ (ε_lsc / 2)])
      have hp_xBar : p xBar = 0 := by simp [p]
      obtain ⟨u, hu_mem, hu_min⟩ := exists_isMinOn_add_continuous_of_localLsc
        hf_bot hε_lsc hclosed (isCompact_closedBall xBar (R k)) hK_sub hp_cont hp_nonneg
        (Metric.mem_closedBall_self (hR_pos k).le) hx_top (by linarith [hp_xBar])
      have hu_dist : ‖u - xBar‖ ≤ R k := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hu_mem
      have hxk_mem : x k ∈ Metric.closedBall xBar (R k) := by
        rw [Metric.mem_closedBall, dist_eq_norm]; dsimp [R]; linarith [norm_nonneg (x k - xBar)]
      have hΦ_xk_lt : f (x k) + (p (x k) : EReal) < f xBar := by
        have hnorm : ‖x k - xBar‖ = R k / 2 := by dsimp [R]; ring
        have hpxk : p (x k) = ((4 * sBar - 5 * ε) / 32) * (R k) ^ 2 := by
          dsimp [p, a, b]; rw [hnorm]; field_simp [(hR_pos k).ne']; ring
        have hfxk_top : f (x k) ≠ ⊤ := ne_top_of_lt (hx_lt k)
        have hfxk_real : (f (x k)).toReal <
            (f xBar).toReal - ((sBar - ε) / 2) * (R k / 2) ^ 2 := by
          have hlt_k := hx_lt k
          rw [← EReal.coe_toReal hfxk_top (hf_bot (x k)), hnorm] at hlt_k
          exact_mod_cast hlt_k
        have hsum_lt : (f (x k)).toReal + p (x k) < (f xBar).toReal := by
          rw [hpxk]; nlinarith [sq_pos_of_pos (hR_pos k)]
        rw [← EReal.coe_toReal hfxk_top (hf_bot (x k)), ← EReal.coe_add,
          ← EReal.coe_toReal hx_top hx_bot]
        exact_mod_cast hsum_lt
      have hΦ_u_lt : f u + (p u : EReal) < f xBar :=
        lt_of_le_of_lt (hu_min (x k) hxk_mem) hΦ_xk_lt
      have hu_ne : u ≠ xBar := fun h ↦ by
        rw [h, hp_xBar, EReal.coe_zero, add_zero] at hΦ_u_lt
        exact lt_irrefl _ hΦ_u_lt
      have hu_lt_R : ‖u - xBar‖ < R k := lt_of_le_of_ne hu_dist fun heq ↦ by
        have hu_δ₁ : u ∈ Metric.closedBall xBar δ₁ := by
          rw [Metric.mem_closedBall, dist_eq_norm, heq]
          linarith [hR_le_δ k, min_le_left δ₁ (ε_lsc / 2)]
        have hpu_eq : p u = ((sBar + ε) / 2) * (R k) ^ 2 := by
          dsimp [p, a, b]; rw [heq]; field_simp [(hR_pos k).ne']; ring
        have hge : f xBar ≤ f u + (p u : EReal) := calc
          f xBar = ((f xBar).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
          _ = (((f xBar).toReal - (s₁ / 2) * (R k) ^ 2 : ℝ) : EReal) +
                (((s₁ / 2) * (R k) ^ 2 : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
          _ ≤ f u + (((s₁ / 2) * (R k) ^ 2 : ℝ) : EReal) := by
              rw [← heq]; exact add_le_add (hlow₁ u hu_δ₁) le_rfl
          _ ≤ f u + (p u : EReal) := add_le_add le_rfl (by
              rw [hpu_eq]
              exact_mod_cast (by nlinarith [sq_nonneg (R k)] :
                (s₁ / 2) * (R k) ^ 2 ≤ ((sBar + ε) / 2) * (R k) ^ 2))
        exact not_lt_of_ge hge hΦ_u_lt
      have hΦ_min : IsLocalMin (fun y ↦ f y + (p y : EReal)) u :=
        Filter.eventually_of_mem
          (Filter.mem_of_superset
            (Metric.isOpen_ball.mem_nhds (by simpa [dist_eq_norm] using hu_lt_R))
            Metric.ball_subset_closedBall)
          hu_min
      have h0_fsub : (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff
          (fun y ↦ f y + (p y : EReal)) u :=
        zero_mem_innerFrechetSubdiff_of_isLocalMin
          (ereal_add_coe_ne_bot (hf_bot u)) (ne_top_of_lt hΦ_u_lt) hΦ_min
      rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_zero] at h0_fsub
      have hfsub := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
        (hasFDerivAt_quartic_barrier xBar u a b)).mp h0_fsub
      rw [zero_sub, ← map_neg] at hfsub
      have hcoeff : 2 * a + 4 * b * ‖u - xBar‖ ^ 2 =
          sBar - 2 * ε + (6 * ε / (R k) ^ 2) * ‖u - xBar‖ ^ 2 := by
        dsimp [a, b]; field_simp [(hR_pos k).ne']; ring
      rw [hcoeff] at hfsub
      exact ⟨u, norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne), hu_lt_R,
        VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff f u
          (VariationalAnalysis.mem_innerFrechetSubdiff_iff.mpr hfsub)⟩
    choose u hu_pos hu_lt hv_mem using hu_ex
    let t : ℕ → ℝ := fun k ↦ ‖u k - xBar‖
    let w : ℕ → H := fun k ↦ (t k)⁻¹ • (u k - xBar)
    let c : ℕ → ℝ := fun k ↦ sBar - 2 * ε + (6 * ε / (R k) ^ 2) * (t k) ^ 2
    have ht_lim : Tendsto t atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hu_pos k).le) (fun k ↦ (hu_lt k).le) hR_lim
    have hw_sphere : ∀ k, w k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hu_pos k).le)]
      exact inv_mul_cancel₀ (hu_pos k).ne'
    have hc_Icc : ∀ k, c k ∈ Set.Icc (sBar - 2 * ε) (sBar + 4 * ε) := fun k ↦ by
      dsimp [c]
      have htsq : (t k) ^ 2 ≤ (R k) ^ 2 :=
        sq_le_sq' (by dsimp [t]; linarith [hu_pos k, hR_pos k]) (hu_lt k).le
      have hfrac_le : (6 * ε / (R k) ^ 2) * (t k) ^ 2 ≤ 6 * ε := by
        calc (6 * ε / (R k) ^ 2) * (t k) ^ 2 ≤ (6 * ε / (R k) ^ 2) * (R k) ^ 2 :=
              mul_le_mul_of_nonneg_left htsq (by positivity)
          _ = 6 * ε := by field_simp [(hR_pos k).ne']
      exact ⟨by linarith [mul_nonneg (by positivity : 0 ≤ 6 * ε / (R k) ^ 2) (sq_nonneg (t k))],
        by linarith⟩
    have hK : IsCompact (Metric.sphere (0 : H) 1 ×ˢ Set.Icc (sBar - 2 * ε) (sBar + 4 * ε)) :=
      (isCompact_sphere (0 : H) 1).prod isCompact_Icc
    rcases hK.tendsto_subseq (x := fun k ↦ (w k, c k)) (fun k ↦ ⟨hw_sphere k, hc_Icc k⟩) with
      ⟨⟨wBar, cBar⟩, ⟨hwBar, hcBar⟩, φ, hφ, hlim⟩
    have hwBar_norm : ‖wBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hwBar
    have hwBar_ne : wBar ≠ 0 := fun h ↦ by rw [h, norm_zero] at hwBar_norm; norm_num at hwBar_norm
    have hcBar_pos : 0 < cBar := by have := hcBar.1; dsimp [ε] at this; linarith
    have hw_lim : Tendsto (fun k ↦ w (φ k)) atTop (𝓝 wBar) :=
      (continuous_fst.tendsto (wBar, cBar)).comp hlim
    have hc_lim : Tendsto (fun k ↦ c (φ k)) atTop (𝓝 cBar) :=
      (continuous_snd.tendsto (wBar, cBar)).comp hlim
    have hz_lim : Tendsto (fun k ↦ -(c (φ k) • w (φ k))) atTop (𝓝 (-(cBar • wBar))) :=
      (hc_lim.smul hw_lim).neg
    have hmem_gd : -(cBar • wBar) ∈ VariationalAnalysis.graphicalDeriv
        (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 wBar := by
      rw [VariationalAnalysis.mem_graphicalDeriv_iff,
        VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
      refine ⟨t ∘ φ, fun k ↦ (w (φ k), -(c (φ k) • w (φ k))), fun k ↦ hu_pos (φ k),
        ht_lim.comp hφ.tendsto_atTop, hw_lim.prodMk_nhds hz_lim, fun k ↦ ?_⟩
      have h1 : xBar + t (φ k) • w (φ k) = u (φ k) := by
        dsimp [w]; rw [smul_smul, mul_inv_cancel₀ (hu_pos (φ k)).ne', one_smul, add_sub_cancel]
      have h2 : (0 : H) + t (φ k) • (-(c (φ k) • w (φ k))) = -(c (φ k) • (u (φ k) - xBar)) := by
        dsimp [w]
        rw [zero_add, smul_neg, smul_comm, smul_smul (t (φ k)),
          mul_inv_cancel₀ (hu_pos (φ k)).ne', one_smul]
      change (xBar + t (φ k) • w (φ k), (0 : H) + t (φ k) • (-(c (φ k) • w (φ k)))) ∈
        SetValuedMap.graph (VariationalAnalysis.innerLimitingSubdiff f)
      rw [h1, h2]; exact hv_mem (φ k)
    have hgt := hpos wBar hwBar_ne (-(cBar • wBar)) hmem_gd
    rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hwBar_norm] at hgt
    nlinarith
  intro r hr
  have hsInf_lt : sInf S < r := by change sBar < r; rwa [hsBar_eq_zero]
  rcases (csInf_lt_iff hS_bdd hS_ne).mp hsInf_lt with ⟨s, ⟨_, δ, hδ, hbound⟩, hsr⟩
  refine ⟨δ, hδ, fun x hx ↦ le_trans ?_ (hbound x hx)⟩
  exact_mod_cast (by nlinarith [sq_nonneg ‖x - xBar‖] :
    (f xBar).toReal - (r / 2) * ‖x - xBar‖ ^ 2 ≤ (f xBar).toReal - (s / 2) * ‖x - xBar‖ ^ 2)

/-- Positivity of the graphical derivative at a proximal stationary point of a proper locally
lower semicontinuous function implies strong metric subregularity of the limiting subdifferential,
local minimality (in fact quadratic growth), and the lower bound `graphicalDerivInf ≤ QG`. -/
theorem chnt21_theorem_3_2 {f : H → EReal} {xBar : H}
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hf_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f xBar)
    (h0 : (0 : H) ∈ VariationalAnalysis.proximalSubdiff f xBar)
    (hpos : ∀ w ≠ 0, ∀ z ∈ VariationalAnalysis.graphicalDeriv
      (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 w, 0 < ⟪z, w⟫_ℝ) :
    VariationalAnalysis.IsStronglyMetricallySubregularAt
        (VariationalAnalysis.innerLimitingSubdiff f) xBar 0 ∧
      IsLocalMin f xBar ∧
      graphicalDerivInf f xBar ≤ quadraticGrowthModulus f xBar := by
  have h0_lim : (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f xBar :=
    VariationalAnalysis.proximalSubdiff_subset_innerLimitingSubdiff f xBar h0
  have hsmr := isStronglyMetricallySubregularAt_of_graphicalDeriv_pos h0_lim hpos
  have hlow_all := forall_pos_quadratic_lower_bound_of_graphicalDeriv_pos hf_bot hf_lsc h0 hpos
  rcases isStronglyMetricallySubregularAt_iff_exists_with.mp hsmr with ⟨κ₀, hsub₀⟩
  have hκ₀_pos : 0 < κ₀ := hsub₀.2.1
  have hr₀_pos : 0 < κ₀⁻¹ / 2 := by positivity
  rcases hlow_all (κ₀⁻¹ / 2) hr₀_pos with ⟨δ₀, hδ₀, hlow₀⟩
  have hqgc₀ : IsStrongLocalMinWith f xBar (κ₀⁻¹ / 2) :=
    lemma_4_1_dmn14 hf_bot hf_lsc hsub₀ ⟨hr₀_pos, by linarith⟩ hδ₀ hlow₀ ⟨hr₀_pos, by linarith⟩
  refine ⟨hsmr, hqgc₀.isLocalMin, ?_⟩
  by_cases hgd_pos : (0 : EReal) < graphicalDerivInf f xBar
  · rw [le_quadraticGrowthModulus_iff hgd_pos]
    intro α hα_pos hα_lt
    obtain ⟨c, hαc, hc_lt⟩ := EReal.exists_between_coe_real hα_lt
    have hαc' : α < c := by exact_mod_cast hαc
    have hc_pos : 0 < c := lt_trans hα_pos hαc'
    have hsub_c :=
      isStronglyMetricallySubregularWithAt_of_lt_graphicalDerivInf h0_lim hc_pos hc_lt
    rcases hlow_all (c / 2) (half_pos hc_pos) with ⟨δc, hδc, hlowc⟩
    have hinv : (c⁻¹)⁻¹ = c := inv_inv c
    exact lemma_4_1_dmn14 hf_bot hf_lsc hsub_c
      ⟨half_pos hc_pos, by rw [hinv]; linarith⟩ hδc hlowc
      ⟨hα_pos, by rw [hinv]; exact hαc'⟩
  · push Not at hgd_pos
    calc graphicalDerivInf f xBar ≤ (0 : EReal) := hgd_pos
      _ ≤ ((κ₀⁻¹ / 2 : ℝ) : EReal) := by exact_mod_cast hr₀_pos.le
      _ ≤ quadraticGrowthModulus f xBar :=
        quadraticGrowthModulus_ge_of_isStrongLocalMinWith hqgc₀

end CHNT21Theorem32

section Lemma42

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Euler identity for the limiting subdifferential of a proper function that is positively
homogeneous of degree two on its effective domain. -/
theorem lemma_4_2_posHomTwo {h : H → EReal}
    (hh_bot : ∀ x, h x ≠ ⊥)
    (hhom : ∀ {c : ℝ} {u : H}, 0 < c → h u ≠ ⊥ → h u ≠ ⊤ →
      h (c • u) = ((c ^ 2 : ℝ) : EReal) * h u)
    {w z : H} (hz : z ∈ VariationalAnalysis.innerLimitingSubdiff h w) :
    ⟪z, w⟫_ℝ = 2 * (h w).toReal :=
  VariationalAnalysis.inner_eq_two_mul_of_posHomTwo
    (fun hc hu_top ↦ hhom hc (hh_bot _) hu_top) hz

end Lemma42

end Papers.arxiv_2109_03399

end

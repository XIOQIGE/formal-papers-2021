module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Variants of the A-HPE
   and large-step A-HPE algorithms for strongly convex problems with applications to accelerated
   high-order tensor methods", arXiv:2102.02045, https://arxiv.org/abs/2102.02045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves,
"Variants of the A-HPE and large-step A-HPE algorithms for strongly convex problems with
applications to accelerated high-order tensor methods", arXiv:2102.02045 (v2),
https://arxiv.org/abs/2102.02045. Original paper copyright (c) 2021 M. Marques Alves, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.Convex.Strong

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Composite Strongly Convex Optimization and Strongly Convex A-HPE Recurrences

This module develops the variational-analytic foundations and iterate recurrences for unconstrained
composite strongly convex minimization `min_x {h(x) := f(x) + g(x)}` on a real inner product or
Hilbert space `H`, where `f : H → EReal` is proper, lower semicontinuous, and convex and
`g : H → EReal` is proper, lower semicontinuous, and `μ`-strongly convex (`μ > 0`), together with
existence/uniqueness of `compositeMinimizer`, Hilbert-space convex projection bounds on
`Metric.nearestPointProj`, and the strongly convex A-HPE recurrences and trajectory API for
M. Marques Alves (`arXiv:2102.02045v2`), proved under standard Lean axioms.

## Main declarations

* `IsStronglyConvexEReal`,
  `isStronglyConvexEReal_iff_convex_epigraph_sub_sq`,
  `isStronglyConvexEReal_coe_iff`,
  `IsStronglyConvexEReal.convex_epigraph`,
  `IsStronglyConvexEReal.add_left`,
  `IsStronglyConvexEReal.add_inner_add_quad_le`,
  `IsStronglyConvexEReal.toReal_add_inner_add_quad_le`,
  `IsStronglyConvexEReal.quad_growth_of_isMinOn`,
  `IsStronglyConvexEReal.norm_sub_sq_le_of_isMinOn`.
* `isClosed_epigraph_iff_lowerSemicontinuous`,
  `existsUnique_isMinOn_univ_of_isStronglyConvexEReal`,
  `existsUnique_isMinOn_add_of_isStronglyConvexEReal`,
  `compositeMinimizer`, `isMinOn_compositeMinimizer`,
  `compositeMinimizer_add_ne_top`, `compositeMinimizer_left_ne_top`,
  `compositeMinimizer_right_ne_top`, `eq_compositeMinimizer_iff`,
  `norm_sub_compositeMinimizer_sq_le`.
* `nearestPointProj_mem_of_isClosed_convex`,
  `norm_sub_nearestPointProj_le`.
* `strongAHPEStepA`, `strongAHPECumA`,
  `strongAHPETildeX`, `strongAHPENextX`,
  `strongAHPEStepA_pos`, `strongAHPEStepA_quadratic_eq`,
  `strongAHPEStepA_ratio_sum_eq_one`, `strongAHPEStepA_sub_mu_mul_pos`,
  `strongAHPEStepA_zero_left`, `strongAHPECumA_one`,
  `IsStrongAHPESeq`.

## Source correspondence

Read against `main.tex` (`arXiv:2102.02045v2`):

* Problem `\eqref{eq:co}` and Section 2 composite setup (``, lines 280–290,
  361–376): `isClosed_epigraph_iff_lowerSemicontinuous`,
  `existsUnique_isMinOn_univ_of_isStronglyConvexEReal`,
  `existsUnique_isMinOn_add_of_isStronglyConvexEReal`,
  `compositeMinimizer`, `compositeMinimizer_def`,
  `isMinOn_compositeMinimizer`, `compositeMinimizer_add_ne_top`,
  `compositeMinimizer_left_ne_top`, `compositeMinimizer_right_ne_top`,
  `eq_compositeMinimizer_iff`, `norm_sub_compositeMinimizer_sq_le`.
* General notation and extended-real `μ`-strong convexity (`\eqref{eq:def.str}`, lines 337–358,
  629–644): `IsStronglyConvexEReal`, `isStronglyConvexEReal_def`,
  `isStronglyConvexEReal_iff`, `IsStronglyConvexEReal.mu_pos`,
  `IsStronglyConvexEReal.ne_bot`,
  `isStronglyConvexEReal_iff_convex_epigraph_sub_sq`,
  `isStronglyConvexEReal_coe_iff`,
  `IsStronglyConvexEReal.convex_epigraph`,
  `IsStronglyConvexEReal.add_left`,
  `IsStronglyConvexEReal.add_inner_add_quad_le`,
  `IsStronglyConvexEReal.toReal_add_inner_add_quad_le`,
  `IsStronglyConvexEReal.quad_growth_of_isMinOn`,
  `IsStronglyConvexEReal.norm_sub_sq_le_of_isMinOn`.
* Closed convex projection `P_Ω(x)` (`\eqref{eq:manu}`, ``,
  ``, lines 1880–1986):
  `nearestPointProj_mem_of_isClosed_convex`,
  `norm_sub_nearestPointProj_le`.
* Algorithm 1 (``, `\eqref{eq:alg_err}`–`\eqref{eq:alg_xne}`, lines 390–446),
  Remarks 2(v)–(vi) (`\eqref{eq:cond.lamb}`, `\eqref{eq:cond.lamb2}`, `\eqref{eq:A1a1}`,
  lines 504–533), and cumulative weight sum (`\eqref{eq:def.ak}`, lines 568–571):
  `strongAHPEStepA`, `strongAHPEStepA_def`,
  `strongAHPECumA`, `strongAHPETildeX`,
  `strongAHPETildeX_def`, `strongAHPENextX`,
  `strongAHPENextX_def`, `strongAHPEStepA_pos`,
  `strongAHPEStepA_quadratic_eq`, `strongAHPEStepA_ratio_sum_eq_one`,
  `strongAHPEStepA_sub_mu_mul_pos`, `strongAHPEStepA_zero_left`,
  `strongAHPECumA_one`, `IsStrongAHPESeq`,
  `isStrongAHPESeq_def`, `isStrongAHPESeq_iff`,
  `IsStrongAHPESeq.A_nonneg`, `IsStrongAHPESeq.A_pos`,
  `IsStrongAHPESeq.a_pos`, `IsStrongAHPESeq.A_mono`,
  `IsStrongAHPESeq.A_one_eq_lam_one`, `IsStrongAHPESeq.A_eq_sum`,
  `IsStrongAHPESeq.f_y_ne_top`, `IsStrongAHPESeq.g_y_ne_top`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Pointwise InnerProductSpace

namespace Papers.arxiv_2102_02045

/-! ### Private algebraic and variational helpers -/

section PrivateHelpers

private lemma norm_combo_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow]
  obtain rfl := eq_sub_of_add_eq hab
  ring

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ :=
  fun h ↦ (EReal.add_eq_bot_iff.mp h).elim ha hb

private lemma ereal_sub_coe_ne_bot {a : EReal} (ha : a ≠ ⊥) (c : ℝ) : a - (c : EReal) ≠ ⊥ := by
  rw [sub_eq_add_neg, ← EReal.coe_neg]; exact ereal_add_ne_bot ha (EReal.coe_ne_bot _)

private lemma ereal_sub_coe_ne_top {a : EReal} (ha : a ≠ ⊤) (c : ℝ) : a - (c : EReal) ≠ ⊤ := by
  rw [sub_eq_add_neg, ← EReal.coe_neg]; exact EReal.add_ne_top ha (EReal.coe_ne_top _)

private lemma ereal_sub_coe_le_coe_iff {z : EReal} {c r : ℝ} :
    z - (c : EReal) ≤ (r : EReal) ↔ z ≤ ((r + c : ℝ) : EReal) := by
  induction z with
  | bot | top => simp
  | coe u =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private lemma ereal_add_sub_coe {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊥) (c : ℝ) :
    u + v - (c : EReal) = u + (v - (c : EReal)) := by
  induction u with
  | bot => exact (hu rfl).elim
  | top =>
    rw [EReal.top_add_of_ne_bot hv, EReal.top_sub_coe,
      EReal.top_add_of_ne_bot (ereal_sub_coe_ne_bot hv c)]
  | coe r =>
    induction v with
    | bot => exact (hv rfl).elim
    | top => simp
    | coe s => norm_cast; ring

end PrivateHelpers

/-! ### Extended-real `μ`-strong convexity -/

section StronglyConvexEReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An extended-real functional `g : H → EReal` on a real inner product space `H` is
*`μ`-strongly convex* if `0 < μ`, `g` never takes the value `⊥`, and for all `x, y : H` and
`t ∈ [0, 1]`,
`g (t • x + (1 - t) • y) ≤ t * g x + (1 - t) * g y - (1 / 2) * μ * t * (1 - t) * ‖x - y‖ ^ 2`. -/
def IsStronglyConvexEReal (μ : ℝ) (g : H → EReal) : Prop :=
  0 < μ ∧ (∀ x : H, g x ≠ ⊥) ∧ ∀ (x y : H) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
    g (t • x + (1 - t) • y) ≤ (t : EReal) * g x + ((1 - t : ℝ) : EReal) * g y -
      (((1 / 2 : ℝ) * μ * t * (1 - t) * ‖x - y‖ ^ 2 : ℝ) : EReal)
/-- Explicit defining formula for `IsStronglyConvexEReal`. -/
theorem isStronglyConvexEReal_def (μ : ℝ) (g : H → EReal) :
    IsStronglyConvexEReal μ g ↔ 0 < μ ∧ (∀ x : H, g x ≠ ⊥) ∧
      ∀ (x y : H) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        g (t • x + (1 - t) • y) ≤ (t : EReal) * g x + ((1 - t : ℝ) : EReal) * g y -
          (((1 / 2 : ℝ) * μ * t * (1 - t) * ‖x - y‖ ^ 2 : ℝ) : EReal) := Iff.rfl
@[simp, grind =]
theorem isStronglyConvexEReal_iff {μ : ℝ} {g : H → EReal} :
    IsStronglyConvexEReal μ g ↔ 0 < μ ∧ (∀ x : H, g x ≠ ⊥) ∧
      ∀ (x y : H) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        g (t • x + (1 - t) • y) ≤ (t : EReal) * g x + ((1 - t : ℝ) : EReal) * g y -
          (((1 / 2 : ℝ) * μ * t * (1 - t) * ‖x - y‖ ^ 2 : ℝ) : EReal) := Iff.rfl
/-- The strong convexity modulus `μ` of an `IsStronglyConvexEReal μ g` functional is positive. -/
theorem IsStronglyConvexEReal.mu_pos {μ : ℝ} {g : H → EReal} (hg : IsStronglyConvexEReal μ g) :
    0 < μ := hg.1
/-- An `IsStronglyConvexEReal μ g` functional never takes the value `⊥`. -/
theorem IsStronglyConvexEReal.ne_bot {μ : ℝ} {g : H → EReal} (hg : IsStronglyConvexEReal μ g)
    (x : H) : g x ≠ ⊥ := hg.2.1 x
/-- Segment strong-convexity inequality for `IsStronglyConvexEReal μ g` on `t ∈ [0, 1]`. -/
theorem IsStronglyConvexEReal.apply_combo_le {μ : ℝ} {g : H → EReal}
    (hg : IsStronglyConvexEReal μ g) (x y : H) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g (t • x + (1 - t) • y) ≤ (t : EReal) * g x + ((1 - t : ℝ) : EReal) * g y -
      (((1 / 2 : ℝ) * μ * t * (1 - t) * ‖x - y‖ ^ 2 : ℝ) : EReal) := hg.2.2 x y ht

/-- Real-representative strong-convexity inequality on `{z : H | g z ≠ ⊤}`: at any convex
combination of two finite-valued points, `g` is finite and satisfies the real `μ`-strong
convexity bound. -/
theorem IsStronglyConvexEReal.toReal_combo_le {μ : ℝ} {g : H → EReal}
    (hg : IsStronglyConvexEReal μ g) {x y : H} (hx : g x ≠ ⊤) (hy : g y ≠ ⊤) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g (t • x + (1 - t) • y) ≠ ⊤ ∧ (g (t • x + (1 - t) • y)).toReal ≤
      t * (g x).toReal + (1 - t) * (g y).toReal -
        (1 / 2 : ℝ) * μ * t * (1 - t) * ‖x - y‖ ^ 2 := by
  have hle := hg.apply_combo_le x y ht
  rw [← EReal.coe_toReal hx (hg.ne_bot x), ← EReal.coe_toReal hy (hg.ne_bot y),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub] at hle
  have hne : g (t • x + (1 - t) • y) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  rw [← EReal.coe_toReal hne (hg.ne_bot _), EReal.coe_le_coe_iff] at hle
  exact ⟨hne, hle⟩

/-- Quadratic-tilt epigraph characterization of `IsStronglyConvexEReal`: `g` is `μ`-strongly
convex if and only if `0 < μ`, `g` avoids `⊥`, and `x ↦ g x - (μ / 2) * ‖x‖ ^ 2` has convex
real epigraph in `H × ℝ`. -/
theorem isStronglyConvexEReal_iff_convex_epigraph_sub_sq {μ : ℝ} {g : H → EReal} :
    IsStronglyConvexEReal μ g ↔
      0 < μ ∧ (∀ x : H, g x ≠ ⊥) ∧
        Convex ℝ {p : H × ℝ | g p.1 - (((μ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  rw [isStronglyConvexEReal_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hbot ↦ ⟨fun hsc ↦ ?_, fun hconv ↦ ?_⟩
  · rintro ⟨x, α⟩ hx ⟨y, β⟩ hy a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    rw [ereal_sub_coe_le_coe_iff] at hx hy ⊢
    have hx_top : g x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hx
    have hy_top : g y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hy
    obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    have hba : a + (1 - a) = 1 := add_sub_cancel a 1
    have h1a : 0 ≤ 1 - a := hb
    have hseg := hsc x y ⟨ha, sub_nonneg.mp h1a⟩
    rw [← EReal.coe_toReal hx_top (hbot x), ← EReal.coe_toReal hy_top (hbot y),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub] at hseg
    rw [← EReal.coe_toReal hx_top (hbot x), EReal.coe_le_coe_iff] at hx
    rw [← EReal.coe_toReal hy_top (hbot y), EReal.coe_le_coe_iff] at hy
    refine hseg.trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [norm_combo_sq x y ha h1a hba]
    have hmul1 : a * (g x).toReal ≤ a * (α + μ / 2 * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hx ha
    have hmul2 : (1 - a) * (g y).toReal ≤ (1 - a) * (β + μ / 2 * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hy h1a
    linarith
  · intro x y t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    by_cases htop : g x = ⊤ ∨ g y = ⊤
    · rw [EReal.coe_mul_add_coe_mul_eq_top ht0 h1t (hbot x) (hbot y) htop, EReal.top_sub_coe]
      exact le_top
    push Not at htop; obtain ⟨hx_top, hy_top⟩ := htop
    have hmem {z : H} (hz : g z ≠ ⊤) : (z, (g z).toReal - (μ / 2) * ‖z‖ ^ 2) ∈
        {p : H × ℝ | g p.1 - (((μ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
      simp only [mem_ofPred_eq, ereal_sub_coe_le_coe_iff, sub_add_cancel]
      exact EReal.le_coe_toReal hz
    have hcomb := hconv (hmem hx_top) (hmem hy_top) ht0.le h1t.le (add_sub_cancel t 1)
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, ereal_sub_coe_le_coe_iff] at hcomb
    rw [← EReal.coe_toReal hx_top (hbot x), ← EReal.coe_toReal hy_top (hbot y),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
    refine hcomb.trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [norm_combo_sq x y ht0.le h1t.le (add_sub_cancel t 1)]; linarith

/-- A real-valued function `u : H → ℝ` coerced into `EReal` satisfies `IsStronglyConvexEReal μ`
if and only if `0 < μ` and `StrongConvexOn Set.univ μ u`. -/
theorem isStronglyConvexEReal_coe_iff {μ : ℝ} (u : H → ℝ) :
    IsStronglyConvexEReal μ (fun x : H ↦ (u x : EReal)) ↔ 0 < μ ∧ StrongConvexOn Set.univ μ u := by
  rw [isStronglyConvexEReal_iff_convex_epigraph_sub_sq, strongConvexOn_iff_convex,
    convexOn_iff_convex_epigraph]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, forall_const, true_and, Set.mem_univ,
    ← EReal.coe_sub, EReal.coe_le_coe_iff]

/-- Every `μ`-strongly convex extended-real functional has convex real epigraph. -/
theorem IsStronglyConvexEReal.convex_epigraph {μ : ℝ} {g : H → EReal}
    (hg : IsStronglyConvexEReal μ g) :
    Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} := by
  rintro ⟨x, α⟩ hx ⟨y, β⟩ hy a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have hx_top : g x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hx
  have hy_top : g y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hy
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  have h1a : 0 ≤ 1 - a := hb
  obtain ⟨hcomb_top, hcomb⟩ := hg.toReal_combo_le hx_top hy_top ⟨ha, sub_nonneg.mp h1a⟩
  rw [← EReal.coe_toReal hcomb_top (hg.ne_bot _), EReal.coe_le_coe_iff]
  rw [← EReal.coe_toReal hx_top (hg.ne_bot x), EReal.coe_le_coe_iff] at hx
  rw [← EReal.coe_toReal hy_top (hg.ne_bot y), EReal.coe_le_coe_iff] at hy
  have hquad : 0 ≤ (1 / 2 : ℝ) * μ * a * (1 - a) * ‖x - y‖ ^ 2 := by
    have hμ := hg.mu_pos.le
    positivity
  have hmul1 : a * (g x).toReal ≤ a * α := mul_le_mul_of_nonneg_left hx ha
  have hmul2 : (1 - a) * (g y).toReal ≤ (1 - a) * β := mul_le_mul_of_nonneg_left hy h1a
  linarith

/-- Adding an extended-real functional `f` that avoids `⊥` and has convex real epigraph to a
`μ`-strongly convex functional `g` yields a `μ`-strongly convex functional `f + g`. -/
theorem IsStronglyConvexEReal.add_left {μ : ℝ} {f g : H → EReal} (hf_bot : ∀ x, f x ≠ ⊥)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hg : IsStronglyConvexEReal μ g) :
    IsStronglyConvexEReal μ (f + g) := by
  obtain ⟨hμ, hg_bot, hg_conv⟩ := isStronglyConvexEReal_iff_convex_epigraph_sub_sq.mp hg
  refine isStronglyConvexEReal_iff_convex_epigraph_sub_sq.mpr
    ⟨hμ, fun x ↦ ereal_add_ne_bot (hf_bot x) (hg_bot x), ?_⟩
  rintro ⟨x, α⟩ hx ⟨y, β⟩ hy a b ha hb hab
  simp only [mem_ofPred_eq, Pi.add_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  rw [ereal_add_sub_coe (hf_bot x) (hg_bot x)] at hx
  rw [ereal_add_sub_coe (hf_bot y) (hg_bot y)] at hy
  rw [ereal_add_sub_coe (hf_bot _) (hg_bot _)]
  let gTil : H → EReal := fun z ↦ g z - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  have hgTil_bot (z : H) : gTil z ≠ ⊥ := ereal_sub_coe_ne_bot (hg_bot z) _
  change f x + gTil x ≤ (α : EReal) at hx
  change f y + gTil y ≤ (β : EReal) at hy
  change f (a • x + b • y) + gTil (a • x + b • y) ≤ ((a * α + b * β : ℝ) : EReal)
  have hfx_top : f x ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top α (top_le_iff.mp ((EReal.top_add_of_ne_bot (hgTil_bot x)) ▸ htop ▸ hx))
  have hfy_top : f y ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top β (top_le_iff.mp ((EReal.top_add_of_ne_bot (hgTil_bot y)) ▸ htop ▸ hy))
  have hgx_top : gTil x ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top α (top_le_iff.mp ((EReal.add_top_of_ne_bot (hf_bot x)) ▸ htop ▸ hx))
  have hgy_top : gTil y ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top β (top_le_iff.mp ((EReal.add_top_of_ne_bot (hf_bot y)) ▸ htop ▸ hy))
  have hf_comb := TauCeti.le_coe_of_convex_epigraph hf_conv hfx_top hfy_top ha hb hab
  have hg_comb := TauCeti.le_coe_of_convex_epigraph hg_conv hgx_top hgy_top ha hb hab
  rw [← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hgx_top (hgTil_bot x),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
  rw [← EReal.coe_toReal hfy_top (hf_bot y), ← EReal.coe_toReal hgy_top (hgTil_bot y),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
  refine (add_le_add hf_comb hg_comb).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hmul1 : a * ((f x).toReal + (gTil x).toReal) ≤ a * α := mul_le_mul_of_nonneg_left hx ha
  have hmul2 : b * ((f y).toReal + (gTil y).toReal) ≤ b * β := mul_le_mul_of_nonneg_left hy hb
  linarith

/-- Real-representative strong subgradient inequality: if `g` is `μ`-strongly convex and
`s ∈ ∂g(y)` for the inner-product pairing, then for every `x` with `g x ≠ ⊤`,
`(g y).toReal + ⟪s, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 ≤ (g x).toReal`. -/
theorem IsStronglyConvexEReal.toReal_add_inner_add_quad_le {μ : ℝ} {g : H → EReal}
    (hg : IsStronglyConvexEReal μ g) {y s : H}
    (hs : s ∈ TauCeti.subdifferential (innerₗ H) g y) {x : H} (hx : g x ≠ ⊤) :
    (g y).toReal + ⟪s, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 ≤ (g x).toReal := by
  have hy : g y ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hs
  have hstep {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
      ⟪s, x - y⟫_ℝ + (μ / 2) * (1 - t) * ‖x - y‖ ^ 2 ≤ (g x).toReal - (g y).toReal := by
    obtain ⟨hz_top, hz_le⟩ := hg.toReal_combo_le hx hy ⟨ht0.le, ht1.le⟩
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hs hz_top
    have hdiff : t • x + (1 - t) • y - y = t • (x - y) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [innerₗ_apply_apply, hdiff, real_inner_smul_left, real_inner_comm] at hsub
    have hmul : t * (⟪s, x - y⟫_ℝ + (μ / 2) * (1 - t) * ‖x - y‖ ^ 2) ≤
        t * ((g x).toReal - (g y).toReal) := by linarith
    exact le_of_mul_le_mul_left hmul ht0
  by_contra! hlt
  set δ : ℝ := (g y).toReal + ⟪s, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 - (g x).toReal
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hμ : 0 < μ := hg.mu_pos
  rcases eq_or_lt_of_le (sq_nonneg ‖x - y‖) with hsq0 | hsq_pos
  · have hhalf := hstep (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [← hsq0] at hlt hhalf
    linarith
  · set t : ℝ := min (1 / 2) (δ / (μ * ‖x - y‖ ^ 2))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (mul_pos hμ hsq_pos))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht_bound : (μ / 2) * t * ‖x - y‖ ^ 2 ≤ δ / 2 := by
      have hle : t ≤ δ / (μ * ‖x - y‖ ^ 2) := min_le_right _ _
      have hpos : 0 < μ * ‖x - y‖ ^ 2 := mul_pos hμ hsq_pos
      calc (μ / 2) * t * ‖x - y‖ ^ 2
          = t * (μ * ‖x - y‖ ^ 2) / 2 := by ring
        _ ≤ (δ / (μ * ‖x - y‖ ^ 2) * (μ * ‖x - y‖ ^ 2)) / 2 := by gcongr
        _ = δ / 2 := by rw [div_mul_cancel₀ _ hpos.ne']
    have hst := hstep ht0 ht1
    have hδ_def : δ = (g y).toReal + ⟪s, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 - (g x).toReal := rfl
    have hexp : (μ / 2) * (1 - t) * ‖x - y‖ ^ 2 =
        (μ / 2) * ‖x - y‖ ^ 2 - (μ / 2) * t * ‖x - y‖ ^ 2 := by ring
    linarith

/-- Extended-real strong subgradient inequality: if `g` is `μ`-strongly convex and `s ∈ ∂g(y)`,
then `g y + (⟪s, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2) ≤ g x` for every `x : H`. -/
theorem IsStronglyConvexEReal.add_inner_add_quad_le {μ : ℝ} {g : H → EReal}
    (hg : IsStronglyConvexEReal μ g) {y s : H}
    (hs : s ∈ TauCeti.subdifferential (innerₗ H) g y) (x : H) :
    g y + ((⟪s, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤ g x := by
  rcases eq_or_ne (g x) ⊤ with hx | hx
  · rw [hx]
    exact le_top
  have hy : g y ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hs
  have hreal := hg.toReal_add_inner_add_quad_le hs hx
  rw [← EReal.coe_toReal hy (hg.ne_bot y), ← EReal.coe_toReal hx (hg.ne_bot x),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Extended-real quadratic growth of a `μ`-strongly convex functional `h` around any finite
global minimizer `xStar`: `h xStar + (μ / 2) * ‖x - xStar‖ ^ 2 ≤ h x` for all `x : H`. -/
theorem IsStronglyConvexEReal.quad_growth_of_isMinOn {μ : ℝ} {h : H → EReal}
    (hh : IsStronglyConvexEReal μ h) {xStar : H} (hxStar : h xStar ≠ ⊤)
    (hmin : IsMinOn h Set.univ xStar) (x : H) :
    h xStar + (((μ / 2) * ‖x - xStar‖ ^ 2 : ℝ) : EReal) ≤ h x := by
  have hzero : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) h xStar :=
    (TauCeti.zero_mem_subdifferential_iff_isMinOn (innerₗ H)
      (TauCeti.isProper_iff.mpr ⟨hh.ne_bot, xStar, hxStar⟩) xStar).mpr hmin
  simpa only [inner_zero_left, zero_add] using hh.add_inner_add_quad_le hzero x

/-- Squared-distance bound to a finite global minimizer `xStar` of a `μ`-strongly convex
functional `h`: for every `x` with `h x ≠ ⊤`,
`‖x - xStar‖ ^ 2 ≤ (2 / μ) * ((h x).toReal - (h xStar).toReal)`. -/
theorem IsStronglyConvexEReal.norm_sub_sq_le_of_isMinOn {μ : ℝ} {h : H → EReal}
    (hh : IsStronglyConvexEReal μ h) {xStar : H} (hxStar : h xStar ≠ ⊤)
    (hmin : IsMinOn h Set.univ xStar) {x : H} (hx : h x ≠ ⊤) :
    ‖x - xStar‖ ^ 2 ≤ (2 / μ) * ((h x).toReal - (h xStar).toReal) := by
  have hzero : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) h xStar :=
    (TauCeti.zero_mem_subdifferential_iff_isMinOn (innerₗ H)
      (TauCeti.isProper_iff.mpr ⟨hh.ne_bot, xStar, hxStar⟩) xStar).mpr hmin
  have hquad := hh.toReal_add_inner_add_quad_le hzero hx
  rw [inner_zero_left, add_zero] at hquad
  have hμ : 0 < μ := hh.mu_pos
  have hsub : (μ / 2) * ‖x - xStar‖ ^ 2 ≤ (h x).toReal - (h xStar).toReal := by linarith
  calc ‖x - xStar‖ ^ 2
      = (2 / μ) * ((μ / 2) * ‖x - xStar‖ ^ 2) := by field_simp [hμ.ne']
    _ ≤ (2 / μ) * ((h x).toReal - (h xStar).toReal) :=
      mul_le_mul_of_nonneg_left hsub (div_nonneg zero_le_two hμ.le)

end StronglyConvexEReal

/-! ### Existence, uniqueness, and canonical selection of the composite minimizer -/

section CompositeMinimizer

/-- For an extended-real functional `f : X → EReal` avoiding `⊥` on a topological space `X`,
closedness of its real epigraph `{p : X × ℝ | f p.1 ≤ p.2}` is equivalent to lower
semicontinuity of `f`. -/
theorem isClosed_epigraph_iff_lowerSemicontinuous {X : Type*} [TopologicalSpace X]
    {f : X → EReal} (hf_bot : ∀ x : X, f x ≠ ⊥) :
    IsClosed {p : X × ℝ | f p.1 ≤ p.2} ↔ LowerSemicontinuous f := by
  refine ⟨fun hcl ↦ lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ ?_, fun hlsc ↦
    hlsc.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))⟩
  induction a with
  | bot =>
    have hemp : f ⁻¹' Set.Iic ⊥ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hf_bot x (le_bot_iff.mp hx)
    rw [hemp]; exact isClosed_empty
  | top =>
    have huniv : f ⁻¹' Set.Iic ⊤ = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ Set.mem_preimage.mpr (Set.mem_Iic.mpr le_top)
    rw [huniv]; exact isClosed_univ
  | coe r => exact hcl.preimage (continuous_id.prodMk continuous_const)

section HilbertMinimizer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma lowerSemicontinuous_sub_quad {μ : ℝ} {h : H → EReal} (hh_bot : ∀ x, h x ≠ ⊥)
    (hh_lsc : LowerSemicontinuous h) :
    LowerSemicontinuous (fun x : H ↦ h x - (((μ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  have hbot' (x : H) : h x - (((μ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊥ :=
    ereal_sub_coe_ne_bot (hh_bot x) _
  rw [← isClosed_epigraph_iff_lowerSemicontinuous hbot']
  have hepi : IsClosed {q : H × ℝ | h q.1 ≤ q.2} :=
    (isClosed_epigraph_iff_lowerSemicontinuous hh_bot).mpr hh_lsc
  have hpre : {p : H × ℝ | h p.1 - (((μ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
      (fun p : H × ℝ ↦ (p.1, p.2 + (μ / 2) * ‖p.1‖ ^ 2)) ⁻¹' {q : H × ℝ | h q.1 ≤ q.2} := by
    ext ⟨x, r⟩
    simp only [mem_ofPred_eq, preimage_ofPred_eq, ereal_sub_coe_le_coe_iff]
  rw [hpre]
  exact hepi.preimage (continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2))))

private lemma bddBelow_image_toReal_of_isStronglyConvexEReal {μ : ℝ} {h : H → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_lsc : LowerSemicontinuous h)
    (hh_sc : IsStronglyConvexEReal μ h) :
    BddBelow ((fun x : H ↦ (h x).toReal) '' {x : H | h x ≠ ⊤}) := by
  obtain ⟨hμ, hh_bot, hh_conv⟩ := isStronglyConvexEReal_iff_convex_epigraph_sub_sq.mp hh_sc
  let hTil : H → EReal := fun x ↦ h x - (((μ / 2) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hhTil_bot (x : H) : hTil x ≠ ⊥ := ereal_sub_coe_ne_bot (hh_bot x) _
  obtain ⟨x₀, hx₀⟩ := hh_prop.exists_ne_top
  have hx₀_til : hTil x₀ ≠ ⊤ := ereal_sub_coe_ne_top hx₀ _
  have ht₀ : (((hTil x₀).toReal - 1 : ℝ) : EReal) < hTil x₀ :=
    (EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀_til (hhTil_bot x₀))
  obtain ⟨ℓ, c, hminor, -⟩ := TauCeti.exists_affine_le_of_lt hh_conv
    (lowerSemicontinuous_sub_quad hh_bot hh_lsc) hhTil_bot ht₀
  refine ⟨c - ‖ℓ‖ ^ 2 / (2 * μ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_minor := hminor x
  rw [← EReal.coe_toReal hx (hh_bot x), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hx_minor
  have hℓ : -‖ℓ‖ * ‖x‖ ≤ ℓ x := by
    have habs : |ℓ x| ≤ ‖ℓ‖ * ‖x‖ := ℓ.le_opNorm x
    linarith [neg_le_of_abs_le habs]
  have hsq : 0 ≤ (μ / 2) * (‖x‖ - ‖ℓ‖ / μ) ^ 2 := by positivity
  have hid : (μ / 2) * ‖x‖ ^ 2 - ‖ℓ‖ * ‖x‖ + ‖ℓ‖ ^ 2 / (2 * μ) =
      (μ / 2) * (‖x‖ - ‖ℓ‖ / μ) ^ 2 := by
    field_simp [hμ.ne']
    ring
  linarith

variable [CompleteSpace H]

/-- Every proper, lower semicontinuous, `μ`-strongly convex functional `h : H → EReal` on a
complete real inner product space `H` admits a unique global minimizer `xStar : H`. -/
theorem existsUnique_isMinOn_univ_of_isStronglyConvexEReal {μ : ℝ} {h : H → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_lsc : LowerSemicontinuous h)
    (hh_sc : IsStronglyConvexEReal μ h) :
    ∃! xStar : H, IsMinOn h Set.univ xStar := by
  set S : Set ℝ := (fun x : H ↦ (h x).toReal) '' {x : H | h x ≠ ⊤}
  obtain ⟨x₀, hx₀⟩ := hh_prop.exists_ne_top
  have hS_ne : S.Nonempty := ⟨(h x₀).toReal, x₀, hx₀, rfl⟩
  have hS_bdd : BddBelow S := bddBelow_image_toReal_of_isStronglyConvexEReal hh_prop hh_lsc hh_sc
  set vStar : ℝ := sInf S
  have hvStar_le {x : H} (hx : h x ≠ ⊤) : vStar ≤ (h x).toReal := csInf_le hS_bdd ⟨x, hx, rfl⟩
  have hex_seq (n : ℕ) : ∃ z : H, h z ≠ ⊤ ∧ (h z).toReal ≤ vStar + 1 / ((n : ℝ) + 1) := by
    have hlt : vStar < vStar + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right vStar (by positivity)
    obtain ⟨r, ⟨z, hz, rfl⟩, hzr⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨z, hz, hzr.le⟩
  choose z hz_top hz_val using hex_seq
  have hμ : 0 < μ := hh_sc.mu_pos
  have hdist_sq (n m : ℕ) :
      ‖z n - z m‖ ^ 2 ≤ (4 / μ) * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) := by
    obtain ⟨hw_top, hw_le⟩ := hh_sc.toReal_combo_le (hz_top n) (hz_top m)
      ⟨by norm_num, (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
    have hw_min : vStar ≤ (h ((1 / 2 : ℝ) • z n + (1 - 1 / 2 : ℝ) • z m)).toReal :=
      hvStar_le hw_top
    have hzn := hz_val n
    have hzm := hz_val m
    have hmid : (μ / 8) * ‖z n - z m‖ ^ 2 ≤
        (1 / 2) * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) := by linarith
    calc ‖z n - z m‖ ^ 2
        = (8 / μ) * ((μ / 8) * ‖z n - z m‖ ^ 2) := by field_simp [hμ.ne']
      _ ≤ (8 / μ) * ((1 / 2) * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hmid (by positivity)
      _ = (4 / μ) * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) := by ring
  have hcauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((8 / μ) / ε ^ 2)
    have h1bound {j : ℕ} (hj : N ≤ j) : 1 / ((j : ℝ) + 1) < ε ^ 2 * μ / 8 := by
      have hj_pos : (8 / μ) / ε ^ 2 < (j : ℝ) + 1 :=
        hN.trans (by exact_mod_cast Nat.lt_succ_of_le hj)
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hj_pos
      calc (1 : ℝ) = (8 / μ) * (μ / 8) := by field_simp [hμ.ne']
        _ < ((j : ℝ) + 1) * ε ^ 2 * (μ / 8) := mul_lt_mul_of_pos_right hj_pos (by positivity)
        _ = ε ^ 2 * μ / 8 * ((j : ℝ) + 1) := by ring
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hsq_lt : ‖z n - z m‖ ^ 2 < ε ^ 2 := by
      calc ‖z n - z m‖ ^ 2
          ≤ (4 / μ) * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) := hdist_sq n m
        _ < (4 / μ) * (ε ^ 2 * μ / 8 + ε ^ 2 * μ / 8) :=
          mul_lt_mul_of_pos_left (add_lt_add (h1bound hn) (h1bound hm)) (by positivity)
        _ = ε ^ 2 := by field_simp [hμ.ne']; ring
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (z n - z m)]
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hepi_closed : IsClosed {p : H × ℝ | h p.1 ≤ p.2} :=
    (isClosed_epigraph_iff_lowerSemicontinuous hh_sc.ne_bot).mpr hh_lsc
  have hxStar_le_add {δ : ℝ} (hδ : 0 < δ) : h xStar ≤ ((vStar + δ : ℝ) : EReal) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hmem : ∀ᶠ n in atTop, (z n, vStar + δ) ∈ {p : H × ℝ | h p.1 ≤ p.2} := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      simp only [mem_ofPred_eq]
      rw [← EReal.coe_toReal (hz_top n) (hh_sc.ne_bot (z n)), EReal.coe_le_coe_iff]
      have hn' : 1 / δ < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
      have h1n : 1 / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hδ] at hn'; linarith
      linarith [hz_val n]
    exact hepi_closed.mem_of_tendsto (hxStar_lim.prodMk_nhds tendsto_const_nhds) hmem
  have hxStar_top : h xStar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hxStar_le_add one_pos)
  have hxStar_val : (h xStar).toReal ≤ vStar := le_of_forall_pos_le_add fun δ hδ ↦ by
    have hle := hxStar_le_add hδ
    rwa [← EReal.coe_toReal hxStar_top (hh_sc.ne_bot xStar), EReal.coe_le_coe_iff] at hle
  have hmin : IsMinOn h Set.univ xStar := isMinOn_univ_iff.mpr fun x ↦ by
    rcases eq_or_ne (h x) ⊤ with hx | hx
    · rw [hx]; exact le_top
    · rw [← EReal.coe_toReal hxStar_top (hh_sc.ne_bot xStar),
        ← EReal.coe_toReal hx (hh_sc.ne_bot x), EReal.coe_le_coe_iff]
      exact hxStar_val.trans (hvStar_le hx)
  refine ⟨xStar, hmin, fun y hy ↦ ?_⟩
  have hy_le : h y ≤ h xStar := isMinOn_univ_iff.mp hy xStar
  have hy_top : h y ≠ ⊤ := ne_top_of_le_ne_top hxStar_top hy_le
  have hy_eq : h y = h xStar := le_antisymm hy_le (isMinOn_univ_iff.mp hmin y)
  have hnorm_sq := hh_sc.norm_sub_sq_le_of_isMinOn hxStar_top hmin hy_top
  rw [hy_eq, sub_self, mul_zero] at hnorm_sq
  have hnorm_zero : ‖y - xStar‖ = 0 := by nlinarith [norm_nonneg (y - xStar), sq_nonneg ‖y - xStar‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- Existence and uniqueness of the global minimizer of a composite objective `f + g` on a
complete real inner product space `H`, where `f` avoids `⊥`, is lower semicontinuous, and has
convex real epigraph, `g` is lower semicontinuous and `μ`-strongly convex, and `dom(f + g)` is
nonempty. -/
theorem existsUnique_isMinOn_add_of_isStronglyConvexEReal {μ : ℝ} {f g : H → EReal}
    (hf_bot : ∀ x : H, f x ≠ ⊥) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hg_sc : IsStronglyConvexEReal μ g) (hdom : ∃ x₀ : H, f x₀ + g x₀ ≠ ⊤) :
    ∃! xStar : H, IsMinOn (f + g) Set.univ xStar :=
  existsUnique_isMinOn_univ_of_isStronglyConvexEReal
    (TauCeti.isProper_iff.mpr ⟨fun x ↦ ereal_add_ne_bot (hf_bot x) (hg_sc.ne_bot x), hdom⟩)
    (LowerSemicontinuous.add' hf_lsc hg_lsc fun x ↦
      EReal.continuousAt_add (.inr (hg_sc.ne_bot x)) (.inl (hf_bot x)))
    (hg_sc.add_left hf_bot hf_conv)
end HilbertMinimizer

/-- Canonical global minimizer selector for a composite objective `f + g : H → EReal`, returning
a global minimizer of `f + g` on `Set.univ` whenever one exists and `0` otherwise. -/
noncomputable def compositeMinimizer {H : Type*} [Zero H] (f g : H → EReal) : H := by
  classical exact if h : ∃ xStar : H, IsMinOn (f + g) Set.univ xStar then h.choose else 0
/-- Explicit choice formula for `compositeMinimizer`. -/
theorem compositeMinimizer_def {H : Type*} [Zero H] (f g : H → EReal) :
    compositeMinimizer f g = by
      classical exact if h : ∃ xStar : H, IsMinOn (f + g) Set.univ xStar then h.choose else 0 := by
  rfl

section CompositeMinimizerAPI
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : ℝ} {f g : H → EReal}

/-- Under the composite strongly convex assumptions, `compositeMinimizer f g` globally minimizes
`f + g` on `Set.univ`. -/
theorem isMinOn_compositeMinimizer (hf_bot : ∀ x : H, f x ≠ ⊥) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hg_sc : IsStronglyConvexEReal μ g) (hdom : ∃ x₀ : H, f x₀ + g x₀ ≠ ⊤) :
    IsMinOn (f + g) Set.univ (compositeMinimizer f g) := by
  classical
  have hex := (existsUnique_isMinOn_add_of_isStronglyConvexEReal hf_bot hf_lsc hf_conv hg_lsc
    hg_sc hdom).exists
  simp only [compositeMinimizer_def, hex, ↓reduceDIte]; exact hex.choose_spec
/-- Under the composite strongly convex assumptions, `f (compositeMinimizer f g) +
g (compositeMinimizer f g) ≠ ⊤`. -/
theorem compositeMinimizer_add_ne_top (hf_bot : ∀ x : H, f x ≠ ⊥)
    (hf_lsc : LowerSemicontinuous f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hg_sc : IsStronglyConvexEReal μ g)
    (hdom : ∃ x₀ : H, f x₀ + g x₀ ≠ ⊤) :
    f (compositeMinimizer f g) + g (compositeMinimizer f g) ≠ ⊤ :=
  let ⟨x₀, hx₀⟩ := hdom
  ne_top_of_le_ne_top hx₀
    (isMinOn_univ_iff.mp (isMinOn_compositeMinimizer hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom) x₀)
/-- Under the composite strongly convex assumptions, `f (compositeMinimizer f g) ≠ ⊤`. -/
theorem compositeMinimizer_left_ne_top (hf_bot : ∀ x : H, f x ≠ ⊥)
    (hf_lsc : LowerSemicontinuous f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hg_sc : IsStronglyConvexEReal μ g)
    (hdom : ∃ x₀ : H, f x₀ + g x₀ ≠ ⊤) : f (compositeMinimizer f g) ≠ ⊤ := fun htop ↦
  compositeMinimizer_add_ne_top hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom
    (by rw [htop, EReal.top_add_of_ne_bot (hg_sc.ne_bot _)])
/-- Under the composite strongly convex assumptions, `g (compositeMinimizer f g) ≠ ⊤`. -/
theorem compositeMinimizer_right_ne_top (hf_bot : ∀ x : H, f x ≠ ⊥)
    (hf_lsc : LowerSemicontinuous f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hg_sc : IsStronglyConvexEReal μ g)
    (hdom : ∃ x₀ : H, f x₀ + g x₀ ≠ ⊤) : g (compositeMinimizer f g) ≠ ⊤ := fun htop ↦
  compositeMinimizer_add_ne_top hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom
    (by rw [htop, EReal.add_top_of_ne_bot (hf_bot _)])
/-- Characterization of `compositeMinimizer f g` as the unique global minimizer of `f + g`. -/
theorem eq_compositeMinimizer_iff (hf_bot : ∀ x : H, f x ≠ ⊥) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hg_sc : IsStronglyConvexEReal μ g) (hdom : ∃ x₀ : H, f x₀ + g x₀ ≠ ⊤) {x : H} :
    x = compositeMinimizer f g ↔ IsMinOn (f + g) Set.univ x :=
  let heu := existsUnique_isMinOn_add_of_isStronglyConvexEReal hf_bot hf_lsc hf_conv hg_lsc hg_sc
    hdom
  let hmin := isMinOn_compositeMinimizer hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom
  ⟨fun hx ↦ hx ▸ hmin, fun hx ↦ heu.unique hx hmin⟩
/-- Squared-distance bound to `compositeMinimizer f g` at any point `x` in `dom(f + g)`. -/
theorem norm_sub_compositeMinimizer_sq_le (hf_bot : ∀ x : H, f x ≠ ⊥)
    (hf_lsc : LowerSemicontinuous f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hg_sc : IsStronglyConvexEReal μ g)
    (hdom : ∃ x₀ : H, f x₀ + g x₀ ≠ ⊤) {x : H} (hx : f x + g x ≠ ⊤) :
    ‖x - compositeMinimizer f g‖ ^ 2 ≤
      (2 / μ) * ((f x + g x).toReal -
        (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal) :=
  (hg_sc.add_left hf_bot hf_conv).norm_sub_sq_le_of_isMinOn
    (compositeMinimizer_add_ne_top hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom)
    (isMinOn_compositeMinimizer hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom) hx
end CompositeMinimizerAPI
end CompositeMinimizer

/-! ### Closed convex nearest-point projection on Hilbert spaces -/

section ConvexProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a complete real inner product space `H`, the metric nearest-point projection
`Metric.nearestPointProj Ω x` onto any nonempty closed convex subset `Ω` belongs to `Ω`. -/
theorem nearestPointProj_mem_of_isClosed_convex {Ω : Set H} (hΩ_ne : Ω.Nonempty)
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (x : H) :
    Metric.nearestPointProj Ω x ∈ Ω := by
  have hx : x ∈ Metric.unpSet Ω := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hΩ_ne hΩ_closed hΩ_conv]; exact Set.mem_univ x
  exact Metric.nearestPointProj_mem_of_mem_unpSet hx

/-- Nonexpansiveness toward points of `Ω`: for any nonempty closed convex subset `Ω` of a
complete real inner product space `H`, `x : H`, and `y ∈ Ω`,
`‖y - Metric.nearestPointProj Ω x‖ ≤ ‖y - x‖`. -/
theorem norm_sub_nearestPointProj_le {Ω : Set H} (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (x : H) {y : H} (hy : y ∈ Ω) :
    ‖y - Metric.nearestPointProj Ω x‖ ≤ ‖y - x‖ := by
  set z : H := Metric.nearestPointProj Ω x
  have hx : x ∈ Metric.unpSet Ω := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hΩ_ne hΩ_closed hΩ_conv]; exact Set.mem_univ x
  have hz_proj : z ∈ Metric.metricProjSet Ω x := by
    rw [Metric.metricProjSet_eq_singleton_of_mem_unpSet hx]; exact Set.mem_singleton z
  have hinner : ⟪x - z, y - z⟫_ℝ ≤ 0 :=
    ((Metric.mem_metricProjSet_iff_inner_le_zero hΩ_conv).mp hz_proj).2 y hy
  have hyx : y - x = (y - z) - (x - z) := by abel
  have hsq : ‖y - z‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
    rw [hyx, norm_sub_sq_real (y - z) (x - z), real_inner_comm (x - z) (y - z)]
    nlinarith [sq_nonneg ‖x - z‖]
  nlinarith [norm_nonneg (y - z), norm_nonneg (y - x)]
end ConvexProjection

/-! ### Strongly convex A-HPE step weights, iterate updates, and trajectories -/

section StrongAHPE

/-- Scalar step-weight update
`((1 + 2 * μ * A) * lam + √((1 + 2 * μ * A)^2 * lam^2 + 4 * (1 + μ * A) * A * lam)) / 2`
for strongly convex accelerated HPE. -/
noncomputable def strongAHPEStepA (μ A lam : ℝ) : ℝ :=
  ((1 + 2 * μ * A) * lam +
    Real.sqrt ((1 + 2 * μ * A) ^ 2 * lam ^ 2 + 4 * (1 + μ * A) * A * lam)) / 2
/-- Explicit formula for `strongAHPEStepA`. -/
theorem strongAHPEStepA_def (μ A lam : ℝ) :
    strongAHPEStepA μ A lam = ((1 + 2 * μ * A) * lam +
      Real.sqrt ((1 + 2 * μ * A) ^ 2 * lam ^ 2 + 4 * (1 + μ * A) * A * lam)) / 2 := by rfl
/-- Canonical cumulative weight sequence `A_k` initialized at `A_0 = 0` and updated by
`A_{k+1} = A_k + strongAHPEStepA μ A_k (lam (k + 1))`. -/
noncomputable def strongAHPECumA (μ : ℝ) (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => strongAHPECumA μ lam k + strongAHPEStepA μ (strongAHPECumA μ lam k) (lam (k + 1))
@[simp, grind =]
theorem strongAHPECumA_zero (μ : ℝ) (lam : ℕ → ℝ) : strongAHPECumA μ lam 0 = 0 := by rfl
@[simp, grind =]
theorem strongAHPECumA_succ (μ : ℝ) (lam : ℕ → ℝ) (k : ℕ) :
    strongAHPECumA μ lam (k + 1) =
      strongAHPECumA μ lam k + strongAHPEStepA μ (strongAHPECumA μ lam k) (lam (k + 1)) := by rfl
/-- Auxiliary convex-combination anchor
`((a - μ * A * lam) / (A + a)) • x + ((A + μ * A * lam) / (A + a)) • y`
for strongly convex accelerated HPE. -/
noncomputable def strongAHPETildeX {H : Type*} [AddCommGroup H] [Module ℝ H] (μ A a lam : ℝ)
    (x y : H) : H :=
  ((a - μ * A * lam) / (A + a)) • x + ((A + μ * A * lam) / (A + a)) • y
/-- Explicit formula for `strongAHPETildeX`. -/
theorem strongAHPETildeX_def {H : Type*} [AddCommGroup H] [Module ℝ H] (μ A a lam : ℝ) (x y : H) :
    strongAHPETildeX μ A a lam x y =
      ((a - μ * A * lam) / (A + a)) • x + ((A + μ * A * lam) / (A + a)) • y := by rfl
/-- Primal anchor update
`((1 + μ * A_prev) / (1 + μ * A_next)) • x + ((μ * a) / (1 + μ * A_next)) • y_next -
  (a / (1 + μ * A_next)) • v_next` for strongly convex accelerated HPE. -/
noncomputable def strongAHPENextX {H : Type*} [AddCommGroup H] [Module ℝ H]
    (μ A_prev A_next a : ℝ) (x y_next v_next : H) : H :=
  ((1 + μ * A_prev) / (1 + μ * A_next)) • x + ((μ * a) / (1 + μ * A_next)) • y_next -
    (a / (1 + μ * A_next)) • v_next
/-- Explicit formula for `strongAHPENextX`. -/
theorem strongAHPENextX_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (μ A_prev A_next a : ℝ) (x y_next v_next : H) :
    strongAHPENextX μ A_prev A_next a x y_next v_next =
      ((1 + μ * A_prev) / (1 + μ * A_next)) • x + ((μ * a) / (1 + μ * A_next)) • y_next -
        (a / (1 + μ * A_next)) • v_next := by rfl
/-- For `0 ≤ μ`, `0 ≤ A`, and `0 < lam`, the step weight `strongAHPEStepA μ A lam` is strictly
positive. -/
theorem strongAHPEStepA_pos {μ A lam : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) (hlam : 0 < lam) :
    0 < strongAHPEStepA μ A lam := by
  rw [strongAHPEStepA_def]
  have hlin : 0 < (1 + 2 * μ * A) * lam := mul_pos (by positivity) hlam
  linarith [Real.sqrt_nonneg ((1 + 2 * μ * A) ^ 2 * lam ^ 2 + 4 * (1 + μ * A) * A * lam)]
/-- Quadratic root identity satisfied by `a = strongAHPEStepA μ A lam` when `0 ≤ μ`, `0 ≤ A`,
and `0 ≤ lam`: `a ^ 2 - (1 + 2 * μ * A) * lam * a - (1 + μ * A) * A * lam = 0`. -/
theorem strongAHPEStepA_quadratic_eq {μ A lam : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) (hlam : 0 ≤ lam) :
    strongAHPEStepA μ A lam ^ 2 - (1 + 2 * μ * A) * lam * strongAHPEStepA μ A lam -
      (1 + μ * A) * A * lam = 0 := by
  rw [strongAHPEStepA_def]
  set Δ : ℝ := (1 + 2 * μ * A) ^ 2 * lam ^ 2 + 4 * (1 + μ * A) * A * lam
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (by positivity)
  calc (((1 + 2 * μ * A) * lam + Real.sqrt Δ) / 2) ^ 2 -
        (1 + 2 * μ * A) * lam * (((1 + 2 * μ * A) * lam + Real.sqrt Δ) / 2) -
        (1 + μ * A) * A * lam
      = (Real.sqrt Δ ^ 2 - ((1 + 2 * μ * A) ^ 2 * lam ^ 2 + 4 * (1 + μ * A) * A * lam)) / 4 := by
          ring
    _ = 0 := by rw [hsq]; ring
/-- Normalized step-weight identity for `a = strongAHPEStepA μ A lam` when `0 ≤ μ`, `0 ≤ A`,
and `0 < lam`: `((1 + μ * A) * (A + a) * lam) / a ^ 2 + (μ * A * lam) / a = 1`. -/
theorem strongAHPEStepA_ratio_sum_eq_one {μ A lam : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A)
    (hlam : 0 < lam) :
    ((1 + μ * A) * (A + strongAHPEStepA μ A lam) * lam) / strongAHPEStepA μ A lam ^ 2 +
      (μ * A * lam) / strongAHPEStepA μ A lam = 1 := by
  set a : ℝ := strongAHPEStepA μ A lam
  have ha : 0 < a := strongAHPEStepA_pos hμ hA hlam
  have hquad := strongAHPEStepA_quadratic_eq hμ hA hlam.le
  rw [div_add_div _ _ (pow_ne_zero 2 ha.ne') ha.ne', div_eq_one_iff_eq (mul_ne_zero
    (pow_ne_zero 2 ha.ne') ha.ne')]
  linear_combination -a * hquad
/-- Strict positivity of `strongAHPEStepA μ A lam - μ * A * lam` for `0 ≤ μ`, `0 ≤ A`, and
`0 < lam`, ensuring that the weight on `x` in `strongAHPETildeX` is strictly positive. -/
theorem strongAHPEStepA_sub_mu_mul_pos {μ A lam : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) (hlam : 0 < lam) :
    0 < strongAHPEStepA μ A lam - μ * A * lam := by
  set a : ℝ := strongAHPEStepA μ A lam
  have ha : 0 < a := strongAHPEStepA_pos hμ hA hlam
  have hrat := strongAHPEStepA_ratio_sum_eq_one hμ hA hlam
  have hfirst_pos : 0 < ((1 + μ * A) * (A + a) * lam) / a ^ 2 := by positivity
  have hlt : μ * A * lam < a := (div_lt_one ha).mp (by linarith)
  linarith
/-- Whenever `x, y ∈ Ω` for a convex set `Ω` and `0 ≤ μ`, `0 ≤ A`, `0 < lam`, the auxiliary
anchor `strongAHPETildeX μ A (strongAHPEStepA μ A lam) lam x y` belongs to `Ω`. -/
theorem strongAHPETildeX_mem_of_convex {H : Type*} [AddCommGroup H] [Module ℝ H] {Ω : Set H}
    (hΩ : Convex ℝ Ω) {μ A lam : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) (hlam : 0 < lam) {x y : H}
    (hx : x ∈ Ω) (hy : y ∈ Ω) :
    strongAHPETildeX μ A (strongAHPEStepA μ A lam) lam x y ∈ Ω := by
  rw [strongAHPETildeX_def]
  set a : ℝ := strongAHPEStepA μ A lam
  have hden : 0 < A + a := by linarith [strongAHPEStepA_pos hμ hA hlam]
  have hw1 : 0 ≤ (a - μ * A * lam) / (A + a) :=
    div_nonneg (strongAHPEStepA_sub_mu_mul_pos hμ hA hlam).le hden.le
  have hw2 : 0 ≤ (A + μ * A * lam) / (A + a) := div_nonneg (by positivity) hden.le
  have hsum : (a - μ * A * lam) / (A + a) + (A + μ * A * lam) / (A + a) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hden.ne']; ring
  exact hΩ hx hy hw1 hw2 hsum
/-- At `A = 0` and `0 ≤ lam`, `strongAHPEStepA μ 0 lam = lam`. -/
theorem strongAHPEStepA_zero_left (μ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    strongAHPEStepA μ 0 lam = lam := by
  rw [strongAHPEStepA_def]; simp only [mul_zero, add_zero, one_mul, one_pow, zero_mul]
  rw [Real.sqrt_sq hlam]; ring
/-- For `0 ≤ lam 1`, the first cumulative weight satisfies `strongAHPECumA μ lam 1 = lam 1`. -/
theorem strongAHPECumA_one (μ : ℝ) {lam : ℕ → ℝ} (hlam : 0 ≤ lam 1) :
    strongAHPECumA μ lam 1 = lam 1 := by
  rw [strongAHPECumA_succ, strongAHPECumA_zero, zero_add, strongAHPEStepA_zero_left μ hlam]

section Trajectory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Predicate asserting that `(x, y, v, lam, ε, a, A)` is an iterate and parameter trajectory
generated by the strongly convex A-HPE method for `(f, g)` with strong-convexity parameter `μ`
and relative-error tolerance `σ`. -/
def IsStrongAHPESeq (f g : H → EReal) (μ σ : ℝ) (x y v : ℕ → H) (lam ε a A : ℕ → ℝ) : Prop :=
  0 < μ ∧ σ ∈ Set.Icc (0 : ℝ) 1 ∧ A 0 = 0 ∧ ∀ k : ℕ,
    0 < lam (k + 1) ∧ 0 ≤ ε (k + 1) ∧ a (k + 1) = strongAHPEStepA μ (A k) (lam (k + 1)) ∧
    A (k + 1) = A k + a (k + 1) ∧
    v (k + 1) ∈ TauCeti.epsSubdifferential (innerₗ H) f (ε (k + 1)) (y (k + 1)) +
      TauCeti.subdifferential (innerₗ H) g (y (k + 1)) ∧
    ‖lam (k + 1) • v (k + 1) + y (k + 1) -
        strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2 /
        (1 + lam (k + 1) * μ) + 2 * lam (k + 1) * ε (k + 1) ≤
      σ ^ 2 * ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2 ∧
    x (k + 1) = strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1))
/-- Explicit defining formula for `IsStrongAHPESeq`. -/
theorem isStrongAHPESeq_def (f g : H → EReal) (μ σ : ℝ) (x y v : ℕ → H) (lam ε a A : ℕ → ℝ) :
    IsStrongAHPESeq f g μ σ x y v lam ε a A ↔
      0 < μ ∧ σ ∈ Set.Icc (0 : ℝ) 1 ∧ A 0 = 0 ∧ ∀ k : ℕ,
        0 < lam (k + 1) ∧ 0 ≤ ε (k + 1) ∧ a (k + 1) = strongAHPEStepA μ (A k) (lam (k + 1)) ∧
        A (k + 1) = A k + a (k + 1) ∧
        v (k + 1) ∈ TauCeti.epsSubdifferential (innerₗ H) f (ε (k + 1)) (y (k + 1)) +
          TauCeti.subdifferential (innerₗ H) g (y (k + 1)) ∧
        ‖lam (k + 1) • v (k + 1) + y (k + 1) -
            strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2 /
            (1 + lam (k + 1) * μ) + 2 * lam (k + 1) * ε (k + 1) ≤
          σ ^ 2 * ‖y (k + 1) -
            strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2 ∧
        x (k + 1) =
          strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1)) := Iff.rfl
@[simp, grind =]
theorem isStrongAHPESeq_iff {f g : H → EReal} {μ σ : ℝ} {x y v : ℕ → H} {lam ε a A : ℕ → ℝ} :
    IsStrongAHPESeq f g μ σ x y v lam ε a A ↔
      0 < μ ∧ σ ∈ Set.Icc (0 : ℝ) 1 ∧ A 0 = 0 ∧ ∀ k : ℕ,
        0 < lam (k + 1) ∧ 0 ≤ ε (k + 1) ∧ a (k + 1) = strongAHPEStepA μ (A k) (lam (k + 1)) ∧
        A (k + 1) = A k + a (k + 1) ∧
        v (k + 1) ∈ TauCeti.epsSubdifferential (innerₗ H) f (ε (k + 1)) (y (k + 1)) +
          TauCeti.subdifferential (innerₗ H) g (y (k + 1)) ∧
        ‖lam (k + 1) • v (k + 1) + y (k + 1) -
            strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2 /
            (1 + lam (k + 1) * μ) + 2 * lam (k + 1) * ε (k + 1) ≤
          σ ^ 2 * ‖y (k + 1) -
            strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2 ∧
        x (k + 1) =
          strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1)) := Iff.rfl

namespace IsStrongAHPESeq

variable {f g : H → EReal} {μ σ : ℝ} {x y v : ℕ → H} {lam ε a A : ℕ → ℝ}

/-- Positivity of the strong convexity parameter `μ` in `IsStrongAHPESeq`. -/
theorem mu_pos (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) : 0 < μ := hS.1
/-- Membership `σ ∈ [0, 1]` of the relative-error parameter in `IsStrongAHPESeq`. -/
theorem sigma_mem_Icc (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) : σ ∈ Set.Icc (0 : ℝ) 1 :=
  hS.2.1
/-- Nonnegativity `0 ≤ σ` of the relative-error parameter in `IsStrongAHPESeq`. -/
theorem sigma_nonneg (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) : 0 ≤ σ := hS.2.1.1
/-- Upper bound `σ ≤ 1` on the relative-error parameter in `IsStrongAHPESeq`. -/
theorem sigma_le_one (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) : σ ≤ 1 := hS.2.1.2
/-- Initial cumulative weight `A 0 = 0` in `IsStrongAHPESeq`. -/
theorem A_zero (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) : A 0 = 0 := hS.2.2.1
/-- Step-size positivity `0 < lam (k + 1)` at iteration `k`. -/
theorem lam_succ_pos (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) : 0 < lam (k + 1) :=
  (hS.2.2.2 k).1
/-- Step-size positivity `0 < lam k` for every `k ≥ 1`. -/
theorem lam_pos (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) {k : ℕ} (hk : 1 ≤ k) : 0 < lam k :=
  Nat.sub_add_cancel hk ▸ hS.lam_succ_pos (k - 1)
/-- Nonnegativity `0 ≤ ε (k + 1)` of the approximate subdifferential tolerance at iteration `k`. -/
theorem eps_succ_nonneg (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) : 0 ≤ ε (k + 1) :=
  (hS.2.2.2 k).2.1
/-- Nonnegativity `0 ≤ ε k` of the approximate subdifferential tolerance for every `k ≥ 1`. -/
theorem eps_nonneg (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ ε k := Nat.sub_add_cancel hk ▸ hS.eps_succ_nonneg (k - 1)
/-- Step-weight recurrence `a (k + 1) = strongAHPEStepA μ (A k) (lam (k + 1))`. -/
theorem a_succ_eq (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    a (k + 1) = strongAHPEStepA μ (A k) (lam (k + 1)) := (hS.2.2.2 k).2.2.1
/-- Cumulative weight recurrence `A (k + 1) = A k + a (k + 1)`. -/
theorem A_succ_eq (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    A (k + 1) = A k + a (k + 1) := (hS.2.2.2 k).2.2.2.1
/-- Approximate composite subdifferential inclusion at iteration `k + 1`. -/
theorem v_succ_mem (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    v (k + 1) ∈ TauCeti.epsSubdifferential (innerₗ H) f (ε (k + 1)) (y (k + 1)) +
      TauCeti.subdifferential (innerₗ H) g (y (k + 1)) := (hS.2.2.2 k).2.2.2.2.1
/-- Decomposition of `v (k + 1)` as `r + s` with `r ∈ ∂_{ε (k + 1)} f (y (k + 1))` and
`s ∈ ∂g (y (k + 1))`. -/
theorem exists_subgradients (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    ∃ r ∈ TauCeti.epsSubdifferential (innerₗ H) f (ε (k + 1)) (y (k + 1)),
      ∃ s ∈ TauCeti.subdifferential (innerₗ H) g (y (k + 1)), r + s = v (k + 1) :=
  Set.mem_add.mp (hS.v_succ_mem k)
/-- Relative-error proximal stopping inequality at iteration `k + 1`. -/
theorem rel_err_le (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    ‖lam (k + 1) • v (k + 1) + y (k + 1) -
        strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2 /
        (1 + lam (k + 1) * μ) + 2 * lam (k + 1) * ε (k + 1) ≤
      σ ^ 2 * ‖y (k + 1) -
        strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2 :=
  (hS.2.2.2 k).2.2.2.2.2.1
/-- Primal anchor recurrence `x (k + 1) = strongAHPENextX ...` at iteration `k`. -/
theorem x_succ_eq (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    x (k + 1) = strongAHPENextX μ (A k) (A (k + 1)) (a (k + 1)) (x k) (y (k + 1)) (v (k + 1)) :=
  (hS.2.2.2 k).2.2.2.2.2.2

/-- Agreement of the cumulative weight sequence `A` with `strongAHPECumA μ lam`. -/
theorem A_eq_strongAHPECumA (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    A k = strongAHPECumA μ lam k := by
  induction k with
  | zero => exact hS.A_zero
  | succ k ih => rw [hS.A_succ_eq k, hS.a_succ_eq k, ih, strongAHPECumA_succ]
/-- Nonnegativity `0 ≤ A k` of all cumulative weights along `IsStrongAHPESeq`. -/
theorem A_nonneg (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) : 0 ≤ A k := by
  induction k with
  | zero => rw [hS.A_zero]
  | succ k ih =>
    rw [hS.A_succ_eq k, hS.a_succ_eq k]
    linarith [strongAHPEStepA_pos hS.mu_pos.le ih (hS.lam_succ_pos k)]
/-- Strict positivity `0 < a (k + 1)` of every step weight `a (k + 1)`. -/
theorem a_succ_pos (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) : 0 < a (k + 1) :=
  hS.a_succ_eq k ▸ strongAHPEStepA_pos hS.mu_pos.le (hS.A_nonneg k) (hS.lam_succ_pos k)
/-- Strict positivity `0 < a k` of the step weight `a k` for every `k ≥ 1`. -/
theorem a_pos (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) {k : ℕ} (hk : 1 ≤ k) : 0 < a k :=
  Nat.sub_add_cancel hk ▸ hS.a_succ_pos (k - 1)
/-- Strict positivity `0 < A (k + 1)` of cumulative weights from step `1` onward. -/
theorem A_succ_pos (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) : 0 < A (k + 1) := by
  rw [hS.A_succ_eq k]; linarith [hS.A_nonneg k, hS.a_succ_pos k]
/-- Strict positivity `0 < A k` of cumulative weights for every `k ≥ 1`. -/
theorem A_pos (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) {k : ℕ} (hk : 1 ≤ k) : 0 < A k :=
  Nat.sub_add_cancel hk ▸ hS.A_succ_pos (k - 1)
/-- Monotonicity of the cumulative weight sequence `A` along `IsStrongAHPESeq`. -/
theorem A_mono (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) : Monotone A :=
  monotone_nat_of_le_succ fun k ↦ by rw [hS.A_succ_eq k]; linarith [hS.a_succ_pos k]
/-- First step-weight identity `a 1 = lam 1` along `IsStrongAHPESeq`. -/
theorem a_one_eq_lam_one (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) : a 1 = lam 1 := by
  rw [hS.a_succ_eq 0, hS.A_zero, strongAHPEStepA_zero_left μ (hS.lam_succ_pos 0).le]
/-- First cumulative-weight identity `A 1 = lam 1` along `IsStrongAHPESeq`. -/
theorem A_one_eq_lam_one (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) : A 1 = lam 1 := by
  rw [hS.A_eq_strongAHPECumA 1, strongAHPECumA_one μ (hS.lam_succ_pos 0).le]
/-- Cumulative-sum identity `A k = ∑ j ∈ Finset.Icc 1 k, a j` along `IsStrongAHPESeq`. -/
theorem A_eq_sum (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    A k = ∑ j ∈ Finset.Icc 1 k, a j := by
  induction k with
  | zero => simp [hS.A_zero]
  | succ k ih => rw [hS.A_succ_eq k, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
/-- Quadratic step-weight identity along `IsStrongAHPESeq` at iteration `k`. -/
theorem quadratic_eq (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    a (k + 1) ^ 2 - (1 + 2 * μ * A k) * lam (k + 1) * a (k + 1) -
      (1 + μ * A k) * A k * lam (k + 1) = 0 :=
  hS.a_succ_eq k ▸ strongAHPEStepA_quadratic_eq hS.mu_pos.le (hS.A_nonneg k) (hS.lam_succ_pos k).le
/-- Normalized ratio-sum identity along `IsStrongAHPESeq` at iteration `k`. -/
theorem ratio_sum_eq_one (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    ((1 + μ * A k) * A (k + 1) * lam (k + 1)) / a (k + 1) ^ 2 +
      (μ * A k * lam (k + 1)) / a (k + 1) = 1 := by
  rw [hS.A_succ_eq k, hS.a_succ_eq k]
  exact strongAHPEStepA_ratio_sum_eq_one hS.mu_pos.le (hS.A_nonneg k) (hS.lam_succ_pos k)
/-- Finiteness `f (y (k + 1)) ≠ ⊤` of `f` at iterate `y (k + 1)`. -/
theorem f_y_succ_ne_top (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    f (y (k + 1)) ≠ ⊤ :=
  let ⟨_, hr, _, _, _⟩ := hS.exists_subgradients k
  TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) hr
/-- Finiteness `f (y k) ≠ ⊤` of `f` at iterate `y k` for every `k ≥ 1`. -/
theorem f_y_ne_top (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) {k : ℕ} (hk : 1 ≤ k) :
    f (y k) ≠ ⊤ := Nat.sub_add_cancel hk ▸ hS.f_y_succ_ne_top (k - 1)
/-- Finiteness `g (y (k + 1)) ≠ ⊤` of `g` at iterate `y (k + 1)`. -/
theorem g_y_succ_ne_top (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) :
    g (y (k + 1)) ≠ ⊤ :=
  let ⟨_, _, _, hs, _⟩ := hS.exists_subgradients k
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hs
/-- Finiteness `g (y k) ≠ ⊤` of `g` at iterate `y k` for every `k ≥ 1`. -/
theorem g_y_ne_top (hS : IsStrongAHPESeq f g μ σ x y v lam ε a A) {k : ℕ} (hk : 1 ≤ k) :
    g (y k) ≠ ⊤ := Nat.sub_add_cancel hk ▸ hS.g_y_succ_ne_top (k - 1)
end IsStrongAHPESeq
end Trajectory
end StrongAHPE
end Papers.arxiv_2102_02045

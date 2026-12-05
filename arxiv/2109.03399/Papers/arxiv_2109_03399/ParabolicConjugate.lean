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

public import PaperLib.Analysis.Convex.EpiConvergence
public import PaperLib.Optimization.VariationalAnalysis.ParabolicSubderivative
public import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Analysis.Variational.MoreauDecomposition
import PaperLib.Optimization.NonsmoothOptimization.CompositeWeakMoreau
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Fenchel Conjugate of the Parabolic Subderivative

This module formalizes Lemma 3.2 of Chieu, Trang, and Tuan (arXiv:2109.03399):
for a proper, lower semicontinuous, convex function `f : H → EReal` on a finite-dimensional real
inner product space `H`, if `f xBar ∈ ℝ`, `vBar ∈ ∂f(xBar)`, `w ∈ K_f(xBar, vBar)`, and `f` is
parabolically epi-differentiable at `xBar` for `w`, then:

1. `parabolicSubderiv f xBar w` is proper, lower semicontinuous, and convex;
2. for every `v ∉ activeSubgradSet f xBar w`, the Fenchel conjugate of `parabolicSubderiv f xBar w`
   at `v` equals `⊤`;
3. for every `v ∈ activeSubgradSet f xBar w` such that `f` is parabolically regular at `xBar` for
   `v`, the Fenchel conjugate of `parabolicSubderiv f xBar w` at `v` equals
   `-secondSubderiv f xBar v w`.

All proofs use standard Lean axioms only.
-/

open Filter Topology
open scoped InnerProductSpace

public section

namespace Papers.arxiv_2109_03399

section ActiveSubgrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The active subgradient set `𝒜(x̄, w) := {v ∈ ∂f(x̄) | df(x̄)(w) = ⟪v, w⟫}` associated with a
point `xBar` and a direction `w`. -/
def activeSubgradSet (f : H → EReal) (xBar w : H) : Set H :=
  {v | v ∈ VariationalAnalysis.innerLimitingSubdiff f xBar ∧
    VariationalAnalysis.subderiv f xBar w = (⟪v, w⟫_ℝ : EReal)}

/-- Defining formula for `activeSubgradSet`. -/
theorem activeSubgradSet_def (f : H → EReal) (xBar w : H) :
    activeSubgradSet f xBar w =
      {v | v ∈ VariationalAnalysis.innerLimitingSubdiff f xBar ∧
        VariationalAnalysis.subderiv f xBar w = (⟪v, w⟫_ℝ : EReal)} := by
  rfl

/-- Membership characterization for `activeSubgradSet`. -/
@[simp]
theorem mem_activeSubgradSet_iff {f : H → EReal} {xBar w v : H} :
    v ∈ activeSubgradSet f xBar w ↔
      v ∈ VariationalAnalysis.innerLimitingSubdiff f xBar ∧
        VariationalAnalysis.subderiv f xBar w = (⟪v, w⟫_ℝ : EReal) := by
  rfl

end ActiveSubgrad

section PrivateHelpers

private lemma ereal_coe_mul_le_coe_mul_of_pos {α : ℝ} (hα : 0 < α) {a b : EReal} (h : a ≤ b) :
    ((α : ℝ) : EReal) * a ≤ ((α : ℝ) : EReal) * b := by
  have hp : (0 : EReal) < (α : EReal) := EReal.coe_pos.mpr hα
  cases a with
  | bot => rw [EReal.mul_bot_of_pos hp]; exact bot_le
  | top =>
    have hb : b = ⊤ := top_le_iff.mp h
    rw [hb, EReal.mul_top_of_pos hp]
  | coe x =>
    cases b with
    | bot => exact absurd h (not_le.mpr (EReal.bot_lt_coe x))
    | top => rw [EReal.mul_top_of_pos hp]; exact le_top
    | coe y =>
      rw [EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left h hα.le

/-- Positive affine rescaling on `EReal`, `a ↦ α * a + K`, as an order isomorphism for `α > 0`. -/
private noncomputable def erealAffineOrderIso (α : ℝ) (hα : 0 < α) (K : ℝ) : EReal ≃o EReal where
  toFun a := ((α : ℝ) : EReal) * a + (K : EReal)
  invFun b := ((α⁻¹ : ℝ) : EReal) * b + ((-(α⁻¹ * K) : ℝ) : EReal)
  left_inv a := by
    dsimp only
    cases a with
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hα, EReal.bot_add,
        EReal.coe_mul_bot_of_pos (inv_pos.mpr hα), EReal.bot_add]
    | top =>
      rw [EReal.coe_mul_top_of_pos hα, EReal.top_add_coe,
        EReal.coe_mul_top_of_pos (inv_pos.mpr hα), EReal.top_add_coe]
    | coe x =>
      rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; field_simp [hα.ne']; ring
  right_inv b := by
    dsimp only
    cases b with
    | bot =>
      rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hα), EReal.bot_add,
        EReal.coe_mul_bot_of_pos hα, EReal.bot_add]
    | top =>
      rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hα), EReal.top_add_coe,
        EReal.coe_mul_top_of_pos hα, EReal.top_add_coe]
    | coe y =>
      rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; field_simp [hα.ne']; ring
  map_rel_iff' {a b} := by
    change ((α : ℝ) : EReal) * a + (K : EReal) ≤ ((α : ℝ) : EReal) * b + (K : EReal) ↔ a ≤ b
    have hinv : 0 < α⁻¹ := inv_pos.mpr hα
    constructor
    · intro h
      have h1 : ((α⁻¹ : ℝ) : EReal) * (((α : ℝ) : EReal) * a + (K : EReal)) +
          ((-(α⁻¹ * K) : ℝ) : EReal) ≤
          ((α⁻¹ : ℝ) : EReal) * (((α : ℝ) : EReal) * b + (K : EReal)) +
          ((-(α⁻¹ * K) : ℝ) : EReal) :=
        add_le_add_left (ereal_coe_mul_le_coe_mul_of_pos hinv h) _
      have hl : ∀ x : EReal, ((α⁻¹ : ℝ) : EReal) * (((α : ℝ) : EReal) * x + (K : EReal)) +
          ((-(α⁻¹ * K) : ℝ) : EReal) = x := fun x ↦ by
        cases x with
        | bot =>
          rw [EReal.coe_mul_bot_of_pos hα, EReal.bot_add,
            EReal.coe_mul_bot_of_pos hinv, EReal.bot_add]
        | top =>
          rw [EReal.coe_mul_top_of_pos hα, EReal.top_add_coe,
            EReal.coe_mul_top_of_pos hinv, EReal.top_add_coe]
        | coe r =>
          rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
          congr 1; field_simp [hα.ne']; ring
      rwa [hl a, hl b] at h1
    · intro h
      exact add_le_add_left (ereal_coe_mul_le_coe_mul_of_pos hα h) _

private lemma erealAffineOrderIso_apply (α : ℝ) (hα : 0 < α) (K : ℝ) (a : EReal) :
    erealAffineOrderIso α hα K a = ((α : ℝ) : EReal) * a + (K : EReal) :=
  rfl

private lemma ereal_mul_add_coe_eq (α : ℝ) (hα : 0 < α) (C : ℝ) (a : EReal) :
    ((α : ℝ) : EReal) * (a + (C : EReal)) = ((α : ℝ) : EReal) * a + ((α * C : ℝ) : EReal) := by
  cases a with
  | bot =>
    rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hα, EReal.bot_add]
  | top =>
    rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hα, EReal.top_add_coe]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring

private lemma ereal_neg_add_coe_neg (a : EReal) (r : ℝ) :
    -(a + ((-r : ℝ) : EReal)) = (r : EReal) - a := by
  cases a with
  | bot =>
    rw [EReal.bot_add, EReal.neg_bot, sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top]
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub]; congr 1; ring

private lemma ereal_neg_iInf {ι : Type*} (g : ι → EReal) :
    -(⨅ i, g i) = ⨆ i, -(g i) := by
  refine le_antisymm ?_ ?_
  · rw [← EReal.neg_le_neg_iff, neg_neg]
    exact le_iInf fun i ↦ by
      rw [← EReal.neg_le_neg_iff, neg_neg]
      exact le_iSup (fun j ↦ -(g j)) i
  · exact iSup_le fun i ↦ EReal.neg_le_neg_iff.mpr (iInf_le g i)

private lemma tendsto_ereal_top_of_eventually_coe_le {a : ℕ → EReal} {b : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) (hle : ∀ᶠ k in atTop, (b k : EReal) ≤ a k) :
    Tendsto a atTop (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro M
  filter_upwards [hb.eventually_gt_atTop M, hle] with k hMk hbk
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hMk) hbk

private lemma isClosedConvexProper_of_hyp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal}
    (hproper : (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤))
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph f)) :
    NonsmoothOptimization.IsClosedConvexProper f := by
  rw [NonsmoothOptimization.isClosedConvexProper_iff, TauCeti.isProper_iff,
    ← VariationalAnalysis.epigraph_def]
  exact ⟨hproper, hlsc, hconv⟩

private lemma secondSubderiv_nonneg_of_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {xBar v : H}
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) f xBar) (w : H) :
    (0 : EReal) ≤ VariationalAnalysis.secondSubderiv f xBar v w := by
  have hbot : f xBar ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hv
  have htop : f xBar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv
  have hq := VariationalAnalysis.quadratic_lower_le_secondSubderiv (f := f) (xBar := xBar)
    (v := v) (c := 0) (γ := 1) zero_lt_one (fun x _ ↦ by
      have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hv x
      rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_toReal htop hbot] at hsub
      simpa [EReal.coe_add] using hsub) w
  simpa using hq

private lemma isProperClosedConvex_parabolicDiffQuotient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {xBar w : H}
    (hproper : (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤))
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph f))
    {t : ℝ} (ht : 0 < t) :
    Convex.IsProperClosedConvex (VariationalAnalysis.parabolicDiffQuotient f xBar w t) := by
  have hα : 0 < 2 / t ^ 2 := by positivity
  set C : ℝ := -(f xBar).toReal - t * (VariationalAnalysis.subderiv f xBar w).toReal
  set T : EReal ≃o EReal := erealAffineOrderIso (2 / t ^ 2) hα ((2 / t ^ 2) * C)
  set φ : H → H := fun z ↦ xBar + t • w + ((1 / 2) * t ^ 2) • z
  have hval : ∀ z : H, VariationalAnalysis.parabolicDiffQuotient f xBar w t z = T (f (φ z)) := by
    intro z
    rw [VariationalAnalysis.parabolicDiffQuotient_apply, ereal_mul_add_coe_eq (2 / t ^ 2) hα C,
      erealAffineOrderIso_apply]
  rw [Convex.isProperClosedConvex_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hepi : ∀ p : H × ℝ, VariationalAnalysis.parabolicDiffQuotient f xBar w t p.1 ≤ p.2 ↔
        (φ p.1, p.2 / (2 / t ^ 2) - C) ∈ VariationalAnalysis.epigraph f := fun p ↦ by
      rw [VariationalAnalysis.epigraph_def, Set.mem_ofPred_eq, hval p.1]
      have hT : T (((p.2 / (2 / t ^ 2) - C : ℝ) : EReal)) = (p.2 : EReal) := by
        rw [erealAffineOrderIso_apply, ← EReal.coe_mul, ← EReal.coe_add]
        congr 1; field_simp [hα.ne']; ring
      rw [← hT, T.le_iff_le]
    have hp₁' := (hepi p₁).mp hp₁
    have hp₂' := (hepi p₂).mp hp₂
    have hcomb := hconv hp₁' hp₂' ha hb hab
    refine (hepi (a • p₁ + b • p₂)).mpr ?_
    have h1 : φ (a • p₁.1 + b • p₂.1) = a • φ p₁.1 + b • φ p₂.1 := by
      dsimp only [φ]
      have hx : a • xBar + b • xBar = xBar := by rw [← add_smul, hab, one_smul]
      have hw : a • (t • w) + b • (t • w) = t • w := by rw [← add_smul, hab, one_smul]
      calc xBar + t • w + (1 / 2 * t ^ 2) • (a • p₁.1 + b • p₂.1)
          = (a • xBar + b • xBar) + (a • (t • w) + b • (t • w)) +
              ((1 / 2 * t ^ 2 * a) • p₁.1 + (1 / 2 * t ^ 2 * b) • p₂.1) := by
            rw [hx, hw, smul_add, smul_smul, smul_smul]
        _ = a • (xBar + t • w + (1 / 2 * t ^ 2) • p₁.1) +
              b • (xBar + t • w + (1 / 2 * t ^ 2) • p₂.1) := by
            rw [smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul,
              smul_smul, smul_smul, mul_comm (1 / 2 * t ^ 2) a, mul_comm (1 / 2 * t ^ 2) b]
            abel
    have h2 : (a * p₁.2 + b * p₂.2) / (2 / t ^ 2) - C =
        a * (p₁.2 / (2 / t ^ 2) - C) + b * (p₂.2 / (2 / t ^ 2) - C) := by
      have : a * C + b * C = C := by linear_combination C * hab
      ring_nf; linarith
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    simpa only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h1, h2]
      using hcomb
  · intro z y hy
    have hφ_cont : Continuous φ := by fun_prop
    have hy' : T.symm y < f (φ z) := by
      rw [hval z] at hy
      exact (T.symm.lt_iff_lt.mpr hy).trans_eq (T.symm_apply_apply _)
    have hev := (hlsc.comp hφ_cont) z (T.symm y) hy'
    filter_upwards [hev] with z' hz'
    rw [hval z']
    exact (T.apply_symm_apply y).symm.trans_lt (T.lt_iff_lt.mpr hz')
  · intro z
    rw [hval z]
    have hbot : T ⊥ = ⊥ := by
      rw [erealAffineOrderIso_apply, EReal.coe_mul_bot_of_pos hα, EReal.bot_add]
    rw [← hbot]
    exact T.injective.ne (hproper.1 (φ z))
  · obtain ⟨x₀, hx₀⟩ := hproper.2
    refine ⟨(2 / t ^ 2) • (x₀ - xBar - t • w), ?_⟩
    have hφ_inv : φ ((2 / t ^ 2) • (x₀ - xBar - t • w)) = x₀ := by
      simp only [φ, smul_smul]
      rw [show (1 / 2 : ℝ) * t ^ 2 * (2 / t ^ 2) = 1 by field_simp [ht.ne'], one_smul]
      abel
    rw [hval, hφ_inv]
    have htop : T ⊤ = ⊤ := by
      rw [erealAffineOrderIso_apply, EReal.coe_mul_top_of_pos hα, EReal.top_add_coe]
    rw [← htop]
    exact T.injective.ne hx₀

end PrivateHelpers

section ParabolicConjugateTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit Fenchel conjugate formula for the parabolic difference quotient at `t > 0`:
`(υ_t)^*(u) = (2 / t^2) (f(x̄) + f^*(u) - ⟪u, x̄⟫) + (2 / t) (df(x̄)(w) - ⟪u, w⟫)`. -/
theorem fenchelConjugate_parabolicDiffQuotient {f : H → EReal} {xBar w : H}
    (hfx_bot : f xBar ≠ ⊥) (hfx_top : f xBar ≠ ⊤)
    (hdf_bot : VariationalAnalysis.subderiv f xBar w ≠ ⊥)
    (hdf_top : VariationalAnalysis.subderiv f xBar w ≠ ⊤)
    {t : ℝ} (ht : 0 < t) (u : H) :
    TauCeti.fenchelConjugate (innerₗ H) (VariationalAnalysis.parabolicDiffQuotient f xBar w t) u =
      ((2 / t ^ 2 : ℝ) : EReal) *
          (f xBar + TauCeti.fenchelConjugate (innerₗ H) f u + (-(⟪u, xBar⟫_ℝ) : ℝ)) +
        ((2 / t : ℝ) : EReal) *
          (VariationalAnalysis.subderiv f xBar w + (-(⟪u, w⟫_ℝ) : ℝ)) := by
  have hα : 0 < 2 / t ^ 2 := by positivity
  set c : ℝ := (f xBar).toReal
  set d : ℝ := (VariationalAnalysis.subderiv f xBar w).toReal
  set K : ℝ := (2 / t ^ 2) * (c - ⟪u, xBar⟫_ℝ) + (2 / t) * (d - ⟪u, w⟫_ℝ)
  set T : EReal ≃o EReal := erealAffineOrderIso (2 / t ^ 2) hα K
  let φ : H ≃ H :=
    { toFun := fun z ↦ xBar + t • w + ((1 / 2) * t ^ 2) • z
      invFun := fun x ↦ (2 / t ^ 2) • (x - xBar - t • w)
      left_inv := fun z ↦ by
        dsimp only
        have hsub : xBar + t • w + ((1 / 2) * t ^ 2) • z - xBar - t • w =
            ((1 / 2) * t ^ 2) • z := by abel
        rw [hsub, smul_smul,
          show (2 / t ^ 2) * ((1 / 2) * t ^ 2) = 1 by field_simp [ht.ne'], one_smul]
      right_inv := fun x ↦ by
        simp only [smul_smul]
        rw [show (1 / 2) * t ^ 2 * (2 / t ^ 2) = 1 by field_simp [ht.ne'], one_smul]
        abel }
  have hterm : ∀ z : H,
      (innerₗ H z u : EReal) - VariationalAnalysis.parabolicDiffQuotient f xBar w t z =
        T ((innerₗ H (φ z) u : EReal) - f (φ z)) := by
    intro z
    rw [VariationalAnalysis.parabolicDiffQuotient_apply, erealAffineOrderIso_apply,
      innerₗ_apply_apply, innerₗ_apply_apply]
    have hz_eq : z = (2 / t ^ 2) • (φ z - xBar - t • w) := (φ.symm_apply_apply z).symm
    have hinner : ⟪z, u⟫_ℝ = (2 / t ^ 2) * (⟪φ z, u⟫_ℝ - ⟪u, xBar⟫_ℝ - t * ⟪u, w⟫_ℝ) := by
      conv_lhs => rw [hz_eq]
      rw [inner_smul_left, inner_sub_left, inner_sub_left, inner_smul_left,
        real_inner_comm xBar u, real_inner_comm w u]
      simp
    cases hfz : f (φ z) with
    | bot =>
      rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hα, sub_eq_add_neg, EReal.neg_bot,
        EReal.coe_add_top, sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top,
        EReal.coe_mul_top_of_pos hα, EReal.top_add_coe]
    | top =>
      rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hα, sub_eq_add_neg, EReal.neg_top,
        EReal.add_bot, sub_eq_add_neg, EReal.neg_top, EReal.add_bot,
        EReal.coe_mul_bot_of_pos hα, EReal.bot_add]
    | coe y =>
      rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub,
        ← EReal.coe_mul, ← EReal.coe_add]
      congr 1
      rw [hinner]
      simp only [c, d, K]
      field_simp [ht.ne']
      ring
  rw [TauCeti.fenchelConjugate_apply]
  have hsup : ⨆ z : H, ((innerₗ H z u : EReal) -
        VariationalAnalysis.parabolicDiffQuotient f xBar w t z) =
      T (TauCeti.fenchelConjugate (innerₗ H) f u) := by
    calc ⨆ z : H, ((innerₗ H z u : EReal) -
            VariationalAnalysis.parabolicDiffQuotient f xBar w t z)
        = ⨆ z : H, T ((innerₗ H (φ z) u : EReal) - f (φ z)) := by
          simp_rw [hterm]
      _ = ⨆ x : H, T ((innerₗ H x u : EReal) - f x) :=
          φ.iSup_comp (g := fun x ↦ T ((innerₗ H x u : EReal) - f x))
      _ = T (⨆ x : H, ((innerₗ H x u : EReal) - f x)) := (T.map_iSup _).symm
      _ = T (TauCeti.fenchelConjugate (innerₗ H) f u) := by rw [← TauCeti.fenchelConjugate_apply]
  rw [hsup, erealAffineOrderIso_apply, ← EReal.coe_toReal hfx_top hfx_bot,
    ← EReal.coe_toReal hdf_top hdf_bot]
  cases hfc : TauCeti.fenchelConjugate (innerₗ H) f u with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hα, EReal.bot_add, EReal.add_bot, EReal.bot_add,
      EReal.coe_mul_bot_of_pos hα, ← EReal.coe_add, ← EReal.coe_mul, EReal.bot_add]
  | top =>
    rw [EReal.coe_mul_top_of_pos hα, EReal.top_add_coe, EReal.coe_add_top, EReal.top_add_coe,
      EReal.coe_mul_top_of_pos hα, ← EReal.coe_add, ← EReal.coe_mul, EReal.top_add_coe]
  | coe s =>
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    simp only [c, d, K]
    ring

/-- Part 1 of the parabolic conjugate theorem: under properness, lower semicontinuity, convexity,
and parabolic epi-differentiability along a critical direction, `parabolicSubderiv f xBar w` is
proper, lower semicontinuous, and convex. -/
theorem parabolicSubderiv_proper_lsc_convex {f : H → EReal} {xBar vBar w : H}
    (hproper : (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤))
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph f))
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff f xBar)
    (hw : w ∈ VariationalAnalysis.criticalCone f xBar vBar)
    (hped : VariationalAnalysis.IsParabolicallyEpiDiffAtFor f xBar w) :
    Convex.IsProperClosedConvex (VariationalAnalysis.parabolicSubderiv f xBar w) := by
  have hccp := isClosedConvexProper_of_hyp hproper hlsc hconv
  have hvBar_sub : vBar ∈ TauCeti.subdifferential (innerₗ H) f xBar := by
    rwa [← NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper
      hccp xBar]
  have hfx_bot : f xBar ≠ ⊥ := VariationalAnalysis.ne_bot_of_mem_limitingSubdiff
    (VariationalAnalysis.mem_innerLimitingSubdiff_iff.mp hvBar)
  have hfx_top : f xBar ≠ ⊤ := VariationalAnalysis.ne_top_of_mem_limitingSubdiff
    (VariationalAnalysis.mem_innerLimitingSubdiff_iff.mp hvBar)
  have h0_le : (0 : EReal) ≤ VariationalAnalysis.secondSubderiv f xBar vBar w :=
    secondSubderiv_nonneg_of_mem_subdifferential hvBar_sub w
  rw [Convex.isProperClosedConvex_iff]
  refine ⟨?_, VariationalAnalysis.lowerSemicontinuous_parabolicSubderiv f xBar w, ?_,
    (VariationalAnalysis.isParabolicallyEpiDiffAtFor_iff.mp hped).2.2.2.2.1⟩
  · rw [← VariationalAnalysis.epigraph_def]
    exact VariationalAnalysis.convex_epigraph_parabolicSubderiv_of_convex hconv hped
  · intro z hbot
    have hle := h0_le.trans
      (VariationalAnalysis.secondSubderiv_le_parabolicSubderiv_sub_inner hfx_bot hfx_top hw z)
    rw [hbot, EReal.bot_add] at hle
    exact (EReal.bot_lt_coe (0 : ℝ)).not_ge hle

variable [FiniteDimensional ℝ H]

/-- Part 3 of the parabolic conjugate theorem: for every active subgradient
`v ∈ activeSubgradSet f xBar w` at which `f` is parabolically regular, the Fenchel conjugate of
`parabolicSubderiv f xBar w` at `v` equals `-secondSubderiv f xBar v w`. -/
theorem fenchelConjugate_parabolicSubderiv_of_mem {f : H → EReal} {xBar w v : H}
    (hproper : (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤))
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph f))
    (hv : v ∈ activeSubgradSet f xBar w)
    (hreg : VariationalAnalysis.IsParabolicallyRegularAtFor f xBar v) :
    TauCeti.fenchelConjugate (innerₗ H) (VariationalAnalysis.parabolicSubderiv f xBar w) v =
      -(VariationalAnalysis.secondSubderiv f xBar v w) := by
  have hccp := isClosedConvexProper_of_hyp hproper hlsc hconv
  have hv_sub : v ∈ TauCeti.subdifferential (innerₗ H) f xBar := by
    rw [← NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper
      hccp xBar]
    exact hv.1
  have hv_prox : v ∈ VariationalAnalysis.proximalSubdiff f xBar :=
    VariationalAnalysis.convex_subdiff_subset_proximalSubdiff f xBar hv_sub
  have hw_crit : w ∈ VariationalAnalysis.criticalCone f xBar v :=
    VariationalAnalysis.mem_criticalCone_iff.mpr hv.2
  rw [VariationalAnalysis.secondSubderiv_eq_iInf_parabolicSubderiv_of_isParabolicallyRegularAtFor
      hv_prox hreg hw_crit,
    ereal_neg_iInf, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun z ↦ ?_
  rw [innerₗ_apply_apply, ereal_neg_add_coe_neg]

/-- Part 2 of the parabolic conjugate theorem: for every `v ∉ activeSubgradSet f xBar w`, the
Fenchel conjugate of `parabolicSubderiv f xBar w` at `v` equals `⊤`. -/
theorem fenchelConjugate_parabolicSubderiv_of_notMem {f : H → EReal} {xBar vBar w v : H}
    (hproper : (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤))
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph f))
    (hfx_bot : f xBar ≠ ⊥) (hfx_top : f xBar ≠ ⊤)
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff f xBar)
    (hw : w ∈ VariationalAnalysis.criticalCone f xBar vBar)
    (hped : VariationalAnalysis.IsParabolicallyEpiDiffAtFor f xBar w)
    (hv : v ∉ activeSubgradSet f xBar w) :
    TauCeti.fenchelConjugate (innerₗ H) (VariationalAnalysis.parabolicSubderiv f xBar w) v = ⊤ := by
  have hccp := isClosedConvexProper_of_hyp hproper hlsc hconv
  have hped' := VariationalAnalysis.isParabolicallyEpiDiffAtFor_iff.mp hped
  have hdf_bot : VariationalAnalysis.subderiv f xBar w ≠ ⊥ := hped'.2.2.1
  have hdf_top : VariationalAnalysis.subderiv f xBar w ≠ ⊤ := hped'.2.2.2.1
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp only [t]; positivity
  have ht_zero : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let υ : ℕ → H → EReal := fun k ↦ VariationalAnalysis.parabolicDiffQuotient f xBar w (t k)
  have hυ_pcc : ∀ k, Convex.IsProperClosedConvex (υ k) := fun k ↦
    isProperClosedConvex_parabolicDiffQuotient hproper hlsc hconv (ht_pos k)
  have hp_pcc : Convex.IsProperClosedConvex (VariationalAnalysis.parabolicSubderiv f xBar w) :=
    parabolicSubderiv_proper_lsc_convex hproper hlsc hconv hvBar hw hped
  have hepi : Convex.EpiTendsto υ (VariationalAnalysis.parabolicSubderiv f xBar w) :=
    VariationalAnalysis.epiTendsto_parabolicDiffQuotient hped ht_pos ht_zero
  have hepi_conj :
      Convex.EpiTendsto (fun k ↦ TauCeti.fenchelConjugate (innerₗ H) (υ k))
        (TauCeti.fenchelConjugate (innerₗ H) (VariationalAnalysis.parabolicSubderiv f xBar w)) :=
    (Convex.epiTendsto_iff_epiTendsto_fenchelConjugate hυ_pcc hp_pcc).mp hepi
  obtain ⟨vSeq, hvSeq_tend, hlim⟩ := hepi_conj.exists_tendsto v
  let gap : H → EReal := fun u ↦
    f xBar + TauCeti.fenchelConjugate (innerₗ H) f u + (-(⟪u, xBar⟫_ℝ) : ℝ)
  have hfc_ne_bot : ∀ u : H, TauCeti.fenchelConjugate (innerₗ H) f u ≠ ⊥ := fun u ↦
    TauCeti.fenchelConjugate_ne_bot (B := innerₗ H) hfx_top u
  have hgap_nonneg : ∀ u : H, (0 : EReal) ≤ gap u := fun u ↦ by
    have hfy := TauCeti.le_add_fenchelConjugate (B := innerₗ H) (f := f) (x := xBar) (y := u)
      hfx_bot (hfc_ne_bot u)
    rw [innerₗ_apply_apply, real_inner_comm] at hfy
    have hadd := add_le_add_left hfy ((-(⟪u, xBar⟫_ℝ) : ℝ) : EReal)
    have h0 : ((⟪u, xBar⟫_ℝ : EReal) + (-(⟪u, xBar⟫_ℝ) : ℝ)) = 0 := by
      rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    rwa [h0] at hadd
  have hconj_eq : ∀ k, TauCeti.fenchelConjugate (innerₗ H) (υ k) (vSeq k) =
      ((2 * ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) * gap (vSeq k) +
        ((2 * ((k : ℝ) + 1) *
          ((VariationalAnalysis.subderiv f xBar w).toReal - ⟪vSeq k, w⟫_ℝ) : ℝ) : EReal) := by
    intro k
    have h1 := fenchelConjugate_parabolicDiffQuotient hfx_bot hfx_top hdf_bot hdf_top
      (ht_pos k) (vSeq k)
    have ht1 : 2 / t k = 2 * ((k : ℝ) + 1) := by dsimp only [t]; field_simp
    have ht2 : 2 / (t k) ^ 2 = 2 * ((k : ℝ) + 1) ^ 2 := by dsimp only [t]; field_simp
    rw [h1, ht1, ht2, ← EReal.coe_toReal hdf_top hdf_bot, ← EReal.coe_add, ← EReal.coe_mul]
    congr 2
  have hb_tend : Tendsto (fun k ↦ (VariationalAnalysis.subderiv f xBar w).toReal - ⟪vSeq k, w⟫_ℝ)
      atTop (𝓝 ((VariationalAnalysis.subderiv f xBar w).toReal - ⟪v, w⟫_ℝ)) :=
    tendsto_const_nhds.sub (((continuous_id.inner continuous_const).tendsto v).comp hvSeq_tend)
  have htop_lim : Tendsto (fun k ↦ TauCeti.fenchelConjugate (innerₗ H) (υ k) (vSeq k))
      atTop (𝓝 ⊤) := by
    by_cases hv_sub : v ∈ VariationalAnalysis.innerLimitingSubdiff f xBar
    · -- Subcase 2b: `v ∈ ∂f(x̄)` and `df(x̄)(w) ≠ ⟪v, w⟫`
      have hv_ne : VariationalAnalysis.subderiv f xBar w ≠ (⟪v, w⟫_ℝ : EReal) :=
        fun heq ↦ hv ⟨hv_sub, heq⟩
      have hv_frechet : v ∈ VariationalAnalysis.innerFrechetSubdiff f xBar := by
        rw [NonsmoothOptimization.innerFrechetSubdiff_eq_subdifferential_of_isClosedConvexProper
          hccp xBar,
          ← NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper
            hccp xBar]
        exact hv_sub
      have hle_sub := VariationalAnalysis.inner_le_subderiv_of_mem_innerFrechetSubdiff hv_frechet w
      have hlt_sub : (⟪v, w⟫_ℝ : EReal) < VariationalAnalysis.subderiv f xBar w :=
        lt_of_le_of_ne hle_sub hv_ne.symm
      rw [← EReal.coe_toReal hdf_top hdf_bot, EReal.coe_lt_coe_iff] at hlt_sub
      set b₀ : ℝ := (VariationalAnalysis.subderiv f xBar w).toReal - ⟪v, w⟫_ℝ
      have hb₀ : 0 < b₀ := sub_pos.mpr hlt_sub
      set δ : ℝ := b₀ / 2
      have hδ : 0 < δ := half_pos hb₀
      have hlin_top : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1) * δ) atTop atTop := by
        have hnat : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        refine (hnat.const_mul_atTop (by positivity : (0 : ℝ) < 2 * δ)).congr fun k ↦ by ring
      refine tendsto_ereal_top_of_eventually_coe_le hlin_top ?_
      filter_upwards [hb_tend.eventually (Ioi_mem_nhds (half_lt_self hb₀))] with k hbk
      rw [hconj_eq k]
      have h1 : (0 : EReal) ≤ ((2 * ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) * gap (vSeq k) := by
        simpa using ereal_coe_mul_le_coe_mul_of_pos
          (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1) ^ 2) (hgap_nonneg (vSeq k))
      have h2 : ((2 * ((k : ℝ) + 1) * δ : ℝ) : EReal) ≤
          ((2 * ((k : ℝ) + 1) *
            ((VariationalAnalysis.subderiv f xBar w).toReal - ⟪vSeq k, w⟫_ℝ) : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (le_of_lt hbk) (by positivity)
      simpa using add_le_add h1 h2
    · -- Subcase 2a: `v ∉ ∂f(x̄)`, so `gap v > 0`
      have hv_not_sub : v ∉ TauCeti.subdifferential (innerₗ H) f xBar := by
        rwa [← NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper
          hccp xBar]
      have hgap_pos : (0 : EReal) < gap v := by
        refine lt_of_le_of_ne (hgap_nonneg v) fun hzero ↦ hv_not_sub ?_
        rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply,
          real_inner_comm]
        have hsum : (f xBar + TauCeti.fenchelConjugate (innerₗ H) f v) +
            ((-(⟪v, xBar⟫_ℝ) : ℝ) : EReal) = 0 := hzero.symm
        cases hfc : TauCeti.fenchelConjugate (innerₗ H) f v with
        | bot =>
          exact absurd hfc (hfc_ne_bot v)
        | top =>
          rw [hfc, ← EReal.coe_toReal hfx_top hfx_bot, EReal.coe_add_top, EReal.top_add_coe] at hsum
          exact absurd hsum (by simp)
        | coe s =>
          rw [hfc, ← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_add, ← EReal.coe_add,
            ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hsum
          rw [← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_add, EReal.coe_eq_coe_iff]
          linarith
      have hfc_gt : ((⟪v, xBar⟫_ℝ - (f xBar).toReal : ℝ) : EReal) <
          TauCeti.fenchelConjugate (innerₗ H) f v := by
        cases hfc : TauCeti.fenchelConjugate (innerₗ H) f v with
        | bot => exact absurd hfc (hfc_ne_bot v)
        | top => exact EReal.coe_lt_top _
        | coe s =>
          dsimp only [gap] at hgap_pos
          rw [hfc, ← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_add, ← EReal.coe_add,
            ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hgap_pos
          rw [EReal.coe_lt_coe_iff]
          linarith
      obtain ⟨δ, hδ, hfc_gt2⟩ : ∃ δ : ℝ, 0 < δ ∧
          ((⟪v, xBar⟫_ℝ - (f xBar).toReal + 2 * δ : ℝ) : EReal) <
            TauCeti.fenchelConjugate (innerₗ H) f v := by
        cases hfc : TauCeti.fenchelConjugate (innerₗ H) f v with
        | bot => exact absurd hfc (hfc_ne_bot v)
        | top => exact ⟨1, one_pos, EReal.coe_lt_top _⟩
        | coe s =>
          rw [hfc, EReal.coe_lt_coe_iff] at hfc_gt
          refine ⟨(s - (⟪v, xBar⟫_ℝ - (f xBar).toReal)) / 3, by linarith, ?_⟩
          rw [EReal.coe_lt_coe_iff]; linarith
      have hlsc_fc : ∀ᶠ k in atTop,
          ((⟪v, xBar⟫_ℝ - (f xBar).toReal + 2 * δ : ℝ) : EReal) <
            TauCeti.fenchelConjugate (innerₗ H) f (vSeq k) :=
        hvSeq_tend.eventually
          (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f v _ hfc_gt2)
      have hinner_tend : Tendsto (fun k ↦ ⟪vSeq k, xBar⟫_ℝ) atTop (𝓝 ⟪v, xBar⟫_ℝ) :=
        ((continuous_id.inner continuous_const).tendsto v).comp hvSeq_tend
      have hinner_ev : ∀ᶠ k in atTop, ⟪vSeq k, xBar⟫_ℝ < ⟪v, xBar⟫_ℝ + δ :=
        hinner_tend.eventually (Iio_mem_nhds (by linarith))
      have hgap_ev : ∀ᶠ k in atTop, (δ : EReal) ≤ gap (vSeq k) := by
        filter_upwards [hlsc_fc, hinner_ev] with k hk_fc hk_in
        dsimp only [gap]
        rw [← EReal.coe_toReal hfx_top hfx_bot]
        cases hfc : TauCeti.fenchelConjugate (innerₗ H) f (vSeq k) with
        | bot => exact absurd hfc (hfc_ne_bot (vSeq k))
        | top => rw [EReal.coe_add_top, EReal.top_add_coe]; exact le_top
        | coe s =>
          rw [hfc, EReal.coe_lt_coe_iff] at hk_fc
          rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith
      set b₀ : ℝ := (VariationalAnalysis.subderiv f xBar w).toReal - ⟪v, w⟫_ℝ
      have hb_ev : ∀ᶠ k in atTop,
          b₀ - 1 < (VariationalAnalysis.subderiv f xBar w).toReal - ⟪vSeq k, w⟫_ℝ :=
        hb_tend.eventually (Ioi_mem_nhds (by linarith))
      have hquad_top : Tendsto (fun k : ℕ ↦
          2 * ((k : ℝ) + 1) ^ 2 * δ + 2 * ((k : ℝ) + 1) * (b₀ - 1)) atTop atTop := by
        have hnat : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have hlin : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * δ + (b₀ - 1)) atTop atTop :=
          (hnat.atTop_mul_const hδ).atTop_add tendsto_const_nhds
        have hprod : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 1)) * (((k : ℝ) + 1) * δ + (b₀ - 1)))
            atTop atTop :=
          (hnat.const_mul_atTop two_pos).atTop_mul_atTop₀ hlin
        refine hprod.congr fun k ↦ by ring
      refine tendsto_ereal_top_of_eventually_coe_le hquad_top ?_
      filter_upwards [hgap_ev, hb_ev] with k hgk hbk
      rw [hconj_eq k]
      have h1 : ((2 * ((k : ℝ) + 1) ^ 2 * δ : ℝ) : EReal) ≤
          ((2 * ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) * gap (vSeq k) := by
        rw [EReal.coe_mul]
        exact ereal_coe_mul_le_coe_mul_of_pos
          (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1) ^ 2) hgk
      have h2 : ((2 * ((k : ℝ) + 1) * (b₀ - 1) : ℝ) : EReal) ≤
          ((2 * ((k : ℝ) + 1) *
            ((VariationalAnalysis.subderiv f xBar w).toReal - ⟪vSeq k, w⟫_ℝ) : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (le_of_lt hbk) (by positivity)
      simpa [EReal.coe_add] using add_le_add h1 h2
  exact tendsto_nhds_unique hlim htop_lim

/-- Combined statement of the parabolic conjugate lemma: for a proper, lower semicontinuous,
convex function `f : H → EReal` with `f xBar ∈ ℝ`, `vBar ∈ ∂f(xBar)`, `w ∈ K_f(xBar, vBar)`,
and `f` parabolically epi-differentiable at `xBar` for `w`, the parabolic subderivative
`parabolicSubderiv f xBar w` is proper, lower semicontinuous, and convex, and its Fenchel
conjugate is `⊤` outside `activeSubgradSet f xBar w` and `-secondSubderiv f xBar v w` at every
`v ∈ activeSubgradSet f xBar w` where `f` is parabolically regular. -/
theorem lemma_3_2_parabolicConjugate {f : H → EReal} {xBar vBar w : H}
    (hproper : (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤))
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph f))
    (hfx_bot : f xBar ≠ ⊥) (hfx_top : f xBar ≠ ⊤)
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff f xBar)
    (hw : w ∈ VariationalAnalysis.criticalCone f xBar vBar)
    (hped : VariationalAnalysis.IsParabolicallyEpiDiffAtFor f xBar w) :
    Convex.IsProperClosedConvex (VariationalAnalysis.parabolicSubderiv f xBar w) ∧
      LowerSemicontinuous (VariationalAnalysis.parabolicSubderiv f xBar w) ∧
      Convex ℝ (VariationalAnalysis.epigraph (VariationalAnalysis.parabolicSubderiv f xBar w)) ∧
      (∀ z : H, VariationalAnalysis.parabolicSubderiv f xBar w z ≠ ⊥) ∧
      (∃ z : H, VariationalAnalysis.parabolicSubderiv f xBar w z ≠ ⊤) ∧
      (∀ v : H, v ∉ activeSubgradSet f xBar w →
        TauCeti.fenchelConjugate (innerₗ H)
          (VariationalAnalysis.parabolicSubderiv f xBar w) v = ⊤) ∧
      (∀ v : H, v ∈ activeSubgradSet f xBar w →
        VariationalAnalysis.IsParabolicallyRegularAtFor f xBar v →
        TauCeti.fenchelConjugate (innerₗ H)
          (VariationalAnalysis.parabolicSubderiv f xBar w) v =
          -(VariationalAnalysis.secondSubderiv f xBar v w)) := by
  have hpcc := parabolicSubderiv_proper_lsc_convex hproper hlsc hconv hvBar hw hped
  refine ⟨hpcc, hpcc.lowerSemicontinuous, ?_, hpcc.ne_bot, hpcc.exists_ne_top, ?_, ?_⟩
  · rw [VariationalAnalysis.epigraph_def]
    exact hpcc.convex_epigraph
  · intro v hv
    exact fenchelConjugate_parabolicSubderiv_of_notMem hproper hlsc hconv hfx_bot hfx_top
      hvBar hw hped hv
  · intro v hv hreg
    exact fenchelConjugate_parabolicSubderiv_of_mem hproper hlsc hconv hv hreg

end ParabolicConjugateTheorems

end Papers.arxiv_2109_03399

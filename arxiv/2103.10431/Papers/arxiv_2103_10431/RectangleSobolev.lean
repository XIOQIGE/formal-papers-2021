module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Klibanov, V. A. Khoa, A. V. Smirnov,
   L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, V. N. Astratov, "Convexification
   inversion method for nonlinear SAR imaging with experimentally collected data",
   arXiv:2103.10431 (v1), https://arxiv.org/abs/2103.10431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import PaperLib.Analysis.Sobolev.WkpHilbert
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Planar Rectangle Sobolev Spaces, Smooth Density, and `H⁴(R) ↪ C²(\bar R)` Embedding

This module establishes the planar Sobolev Hilbert framework on the open space-time rectangle
`R = (0, b) × (0, Ttilde)` and the Carleman triangle `R_{β, μ, b}` for `arXiv:2103.10431v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_10431.planePt`, `Papers.arxiv_2103_10431.eY`,
  `Papers.arxiv_2103_10431.eT`, `Papers.arxiv_2103_10431.intervalOpens`,
  `Papers.arxiv_2103_10431.rectOpens`, `Papers.arxiv_2103_10431.triangleOpens`:
  planar Euclidean coordinates, open 1D intervals, open space-time rectangle `R`, and open
  Carleman triangle `R_{β, μ, b}`.
* `Papers.arxiv_2103_10431.partialYCLM`, `Papers.arxiv_2103_10431.partialTCLM`,
  `Papers.arxiv_2103_10431.partialYYCLM`, `Papers.arxiv_2103_10431.partialYTCLM`,
  `Papers.arxiv_2103_10431.partialTTCLM`:
  continuous linear weak partial derivative operators on `MeasureTheory.WkpHilbert`.
* `Papers.arxiv_2103_10431.ofRectContDiffOn`, `Papers.arxiv_2103_10431.ofRectSmooth`,
  `Papers.arxiv_2103_10431.isLipschitzDomainWith_rectOpens`,
  `Papers.arxiv_2103_10431.ofRectTestFunction`,
  `Papers.arxiv_2103_10431.denseRange_ofRectTestFunction`:
  classical `C^k(\bar R)` embeddings into `H^k(R)` and Lipschitz-domain density of smooth
  whole-plane test functions.
* `Papers.arxiv_2103_10431.rectHolderEmbedCLM`, `Papers.arxiv_2103_10431.h4EvalCLM`,
  `Papers.arxiv_2103_10431.h4EvalYCLM`, `Papers.arxiv_2103_10431.h4EvalTCLM`,
  `Papers.arxiv_2103_10431.h4EvalYYCLM`, `Papers.arxiv_2103_10431.h4EvalYTCLM`,
  `Papers.arxiv_2103_10431.h4EvalTTCLM`, `Papers.arxiv_2103_10431.c2EmbedConst`,
  `Papers.arxiv_2103_10431.abs_h4Eval_le_c2EmbedConst`:
  Sobolev–Morrey–Hölder embedding `H²(R) →L[ℝ] C^{0, 1/2}(\bar R)` and uniform `C²(\bar R)` bounds
  on `H⁴(R)`.

## Source correspondence

* `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.2
  (`\eqref{R1}`, `\eqref{R2}`, ``, ``, lines 706–829).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_10431

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Planar coordinates, intervals, rectangle `R`, Carleman triangle, and Fubini -/

local notation "Plane2" => WithLp 2 (ℝ × ℝ)
local notation "shVal(" Ω ", " k ")" => WkpHilbert.valueCLM Ω k
local notation "shLine(" Ω ", " k ", " v ")" => WkpHilbert.lineDerivCLM Ω k v

/-- Construct a point `(y, t)` in `WithLp 2 (ℝ × ℝ)`. -/
@[expose] def planePt (y t : ℝ) : Plane2 := WithLp.toLp 2 (y, t)

/-- Unfolded definition of `planePt`. -/
theorem planePt_def (y t : ℝ) : planePt y t = WithLp.toLp 2 (y, t) := rfl

@[simp] theorem planePt_fst (y t : ℝ) : (planePt y t).fst = y := rfl
@[simp] theorem planePt_snd (y t : ℝ) : (planePt y t).snd = t := rfl
theorem ofLp_planePt_fst (y t : ℝ) : (WithLp.ofLp (planePt y t)).1 = y := rfl
theorem ofLp_planePt_snd (y t : ℝ) : (WithLp.ofLp (planePt y t)).2 = t := rfl

@[simp] theorem planePt_fst_snd (x : Plane2) : planePt x.fst x.snd = x := rfl
theorem planePt_ofLp (x : Plane2) :
    planePt (WithLp.ofLp x).1 (WithLp.ofLp x).2 = x := rfl

/-- Squared Euclidean norm of `planePt y t`. -/
theorem norm_planePt_sq (y t : ℝ) : ‖planePt y t‖ ^ 2 = y ^ 2 + t ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (planePt y t)
  change ‖planePt y t‖ ^ 2 = ‖y‖ ^ 2 + ‖t‖ ^ 2 at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Smoothness of `y ↦ planePt y t`. -/
theorem contDiff_planePt_left (t : ℝ) : ContDiff ℝ ∞ (fun y : ℝ ↦ planePt y t) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.comp
    (contDiff_id.prodMk contDiff_const)

/-- Smoothness of `t ↦ planePt y t`. -/
theorem contDiff_planePt_right (y : ℝ) : ContDiff ℝ ∞ (fun t : ℝ ↦ planePt y t) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.comp
    (contDiff_const.prodMk contDiff_id)

/-- First unit coordinate vector `(1, 0)` in `WithLp 2 (ℝ × ℝ)`. -/
@[expose] def eY : Plane2 := WithLp.toLp 2 (1, 0)

/-- Second unit coordinate vector `(0, 1)` in `WithLp 2 (ℝ × ℝ)`. -/
@[expose] def eT : Plane2 := WithLp.toLp 2 (0, 1)

@[simp] theorem norm_eY : ‖eY‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ((norm_planePt_sq 1 0).trans (by ring))

@[simp] theorem norm_eT : ‖eT‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ((norm_planePt_sq 0 1).trans (by ring))

private def planeToFin2LIE : Plane2 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![(WithLp.ofLp x).1, (WithLp.ofLp x).2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun v := WithLp.toLp 2 (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, WithLp.prod_norm_sq_eq_of_L2]
    change (WithLp.ofLp x).1 ^ 2 + (WithLp.ofLp x).2 ^ 2 =
      ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2
    simp [Real.norm_eq_abs, sq_abs]

private def planarOrthonormalBasis : OrthonormalBasis (Fin 2) ℝ Plane2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).map planeToFin2LIE.symm

private theorem planarOrthonormalBasis_zero : planarOrthonormalBasis 0 = eY :=
  planeToFin2LIE.injective <| by
    rw [planarOrthonormalBasis, OrthonormalBasis.map_apply, planeToFin2LIE.apply_symm_apply]
    ext i; fin_cases i <;> simp [planeToFin2LIE, eY]

private theorem planarOrthonormalBasis_one : planarOrthonormalBasis 1 = eT :=
  planeToFin2LIE.injective <| by
    rw [planarOrthonormalBasis, OrthonormalBasis.map_apply, planeToFin2LIE.apply_symm_apply]
    ext i; fin_cases i <;> simp [planeToFin2LIE, eT]

/-- Real dimension of `WithLp 2 (ℝ × ℝ)` is `2`. -/
theorem finrank_plane2 : Module.finrank ℝ Plane2 = 2 :=
  planeToFin2LIE.toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))

/-- The open real interval `(a, c)` as an element of `Opens ℝ`. -/
@[expose] def intervalOpens (a c : ℝ) : Opens ℝ := ⟨Ioo a c, isOpen_Ioo⟩

@[simp] theorem coe_intervalOpens (a c : ℝ) : (intervalOpens a c : Set ℝ) = Ioo a c := rfl
@[simp] theorem mem_intervalOpens {a c x : ℝ} : x ∈ intervalOpens a c ↔ x ∈ Ioo a c := Iff.rfl

/-- Inclusion of `intervalOpens` under endpoint monotonicity. -/
theorem intervalOpens_mono {a₁ a₂ c₁ c₂ : ℝ} (ha : a₂ ≤ a₁) (hc : c₁ ≤ c₂) :
    intervalOpens a₁ c₁ ≤ intervalOpens a₂ c₂ := Ioo_subset_Ioo ha hc

/-- Right-endpoint monotonicity of `intervalOpens`. -/
theorem intervalOpens_le_right {a c d : ℝ} (hcd : c ≤ d) :
    intervalOpens a c ≤ intervalOpens a d := Ioo_subset_Ioo_right hcd

/-- The open space-time rectangle `R = (0, b) × (0, Ttilde)` in `WithLp 2 (ℝ × ℝ)`. -/
@[expose] def rectOpens (b Ttilde : ℝ) : Opens Plane2 where
  carrier := {x | (WithLp.ofLp x).1 ∈ Ioo 0 b ∧ (WithLp.ofLp x).2 ∈ Ioo 0 Ttilde}
  is_open' := (isOpen_Ioo.preimage (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ))).inter
    (isOpen_Ioo.preimage (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)))

local notation "rectH(" b ", " T ", " k ")" => WkpHilbert (rectOpens b T) k
local notation "rectCl(" b ", " T ")" => closure (rectOpens b T : Set Plane2)
local notation "rectHold(" b ", " T ")" =>
  TauCeti.HolderSpace (1 / 2) (closure (rectOpens b T : Set Plane2)) ℝ
local notation "intH(" a ", " c ", " k ")" => WkpHilbert (intervalOpens a c) k

@[simp] theorem mem_rectOpens {b Ttilde : ℝ} {x : Plane2} :
    x ∈ rectOpens b Ttilde ↔
      (WithLp.ofLp x).1 ∈ Ioo 0 b ∧ (WithLp.ofLp x).2 ∈ Ioo 0 Ttilde := Iff.rfl

theorem planePt_mem_rectOpens {b Ttilde y t : ℝ} :
    planePt y t ∈ rectOpens b Ttilde ↔ y ∈ Ioo 0 b ∧ t ∈ Ioo 0 Ttilde := Iff.rfl

/-- Convexity of the open rectangle `rectOpens b Ttilde`. -/
theorem convex_rectOpens (b Ttilde : ℝ) : Convex ℝ (rectOpens b Ttilde : Set Plane2) :=
  fun _ hx _ hy _ _ ha hc hac ↦
    ⟨convex_Ioo 0 b hx.1 hy.1 ha hc hac, convex_Ioo 0 Ttilde hx.2 hy.2 ha hc hac⟩

/-- Boundedness of the open rectangle `rectOpens b Ttilde`. -/
theorem isBounded_rectOpens (b Ttilde : ℝ) :
    Bornology.IsBounded (rectOpens b Ttilde : Set Plane2) := by
  refine isBounded_iff_forall_norm_le.2 ⟨|b| + |Ttilde|, fun x hx ↦
    (sq_le_sq₀ (norm_nonneg x) (by positivity)).1 ?_⟩
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2 ≤ (|b| + |Ttilde|) ^ 2
  have hy := (Real.norm_eq_abs (WithLp.ofLp x).1).trans_le
    (abs_le.2 ⟨by linarith [hx.1.1, abs_nonneg b], hx.1.2.le.trans (le_abs_self b)⟩)
  have ht := (Real.norm_eq_abs (WithLp.ofLp x).2).trans_le
    (abs_le.2 ⟨by linarith [hx.2.1, abs_nonneg Ttilde], hx.2.2.le.trans (le_abs_self Ttilde)⟩)
  nlinarith [norm_nonneg (WithLp.ofLp x).1, norm_nonneg (WithLp.ofLp x).2]

/-- Compactness of the closed rectangle `closure (rectOpens b Ttilde)`. -/
theorem isCompact_closure_rectOpens (b Ttilde : ℝ) : IsCompact rectCl(b, Ttilde) :=
  (isBounded_rectOpens b Ttilde).isCompact_closure

/-- Characterization of `closure (rectOpens b Ttilde)` as `[0, b] × [0, Ttilde]`. -/
theorem closure_rectOpens_eq {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectCl(b, Ttilde) = {x | (WithLp.ofLp x).1 ∈ Icc 0 b ∧ (WithLp.ofLp x).2 ∈ Icc 0 Ttilde} := by
  let hhomeo : Plane2 ≃ₜ ℝ × ℝ := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph
  have hpre : (rectOpens b Ttilde : Set Plane2) = hhomeo ⁻¹' (Ioo 0 b ×ˢ Ioo 0 Ttilde) := rfl
  rw [hpre, ← hhomeo.preimage_closure, closure_prod_eq, closure_Ioo hb.ne, closure_Ioo hT.ne]
  rfl

/-- Unique differentiability of the closed rectangle `closure (rectOpens b Ttilde)`. -/
theorem uniqueDiffOn_closure_rectOpens {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    UniqueDiffOn ℝ rectCl(b, Ttilde) :=
  uniqueDiffOn_convex (convex_rectOpens b Ttilde).closure
    ⟨planePt (b / 2) (Ttilde / 2), interior_maximal subset_closure (rectOpens b Ttilde).isOpen
      (planePt_mem_rectOpens.2 ⟨⟨half_pos hb, half_lt_self hb⟩, ⟨half_pos hT, half_lt_self hT⟩⟩)⟩

/-- Membership of `planePt y t` in `closure (rectOpens b Ttilde)`. -/
theorem planePt_mem_closure_rectOpens {b Ttilde y t : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (hy : y ∈ Icc 0 b) (ht : t ∈ Icc 0 Ttilde) : planePt y t ∈ rectCl(b, Ttilde) := by
  rw [closure_rectOpens_eq hb hT]; exact ⟨hy, ht⟩

/-- The open Carleman triangle `{(y, t) | y > 0, t > 0, y + β t < 2 β b - μ}`. -/
@[expose] def triangleOpens (β μ b : ℝ) : Opens Plane2 where
  carrier := {x | 0 < (WithLp.ofLp x).1 ∧ 0 < (WithLp.ofLp x).2 ∧
    (WithLp.ofLp x).1 + β * (WithLp.ofLp x).2 < 2 * β * b - μ}
  is_open' := (isOpen_Ioi.preimage (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ))).inter
    ((isOpen_Ioi.preimage (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ))).inter
      (isOpen_lt ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)).add
        (continuous_const.mul (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ))))
        continuous_const))

@[simp] theorem mem_triangleOpens {β μ b : ℝ} {x : Plane2} :
    x ∈ triangleOpens β μ b ↔ 0 < (WithLp.ofLp x).1 ∧ 0 < (WithLp.ofLp x).2 ∧
      (WithLp.ofLp x).1 + β * (WithLp.ofLp x).2 < 2 * β * b - μ := Iff.rfl

/-- Inclusion `R_{β, μ, b} ⊆ R` whenever `0 < β < 1 / 2`, `0 < μ`, and `2 b ≤ Ttilde`. -/
theorem triangleOpens_le_rectOpens {β μ b Ttilde : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hbT : 2 * b ≤ Ttilde) : triangleOpens β μ b ≤ rectOpens b Ttilde :=
  fun _ ⟨hy0, ht0, _⟩ ↦ ⟨⟨hy0, by nlinarith⟩, ⟨ht0, by nlinarith⟩⟩

private theorem rectOpens_eq_image_prod (b Ttilde : ℝ) :
    (rectOpens b Ttilde : Set Plane2) =
      (@WithLp.toLp 2 (ℝ × ℝ)) '' (Ioo 0 b ×ˢ Ioo 0 Ttilde) := by
  ext x; exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨_, hp, hEq⟩ ↦ hEq ▸ hp⟩

private theorem measurableEmbedding_toLp_plane2 : MeasurableEmbedding (@WithLp.toLp 2 (ℝ × ℝ)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toHomeomorph.isClosedEmbedding
    |>.measurableEmbedding

/-- Equivalence between `IntegrableOn` on `rectOpens b Ttilde` and on `Ioo 0 b ×ˢ Ioo 0 Ttilde`. -/
theorem integrableOn_rectOpens_iff {b Ttilde : ℝ} {g : Plane2 → ℝ} :
    IntegrableOn g (rectOpens b Ttilde) volume ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ g (planePt p.1 p.2)) (Ioo 0 b ×ˢ Ioo 0 Ttilde) volume := by
  rw [rectOpens_eq_image_prod]
  exact (WithLp.volume_preserving_toLp (U := ℝ) (V := ℝ)).integrableOn_image
    measurableEmbedding_toLp_plane2

/-- Equality between set integral over `rectOpens b Ttilde` and over `Ioo 0 b ×ˢ Ioo 0 Ttilde`. -/
theorem integral_rectOpens_eq_prod {b Ttilde : ℝ} (g : Plane2 → ℝ) :
    ∫ x in (rectOpens b Ttilde : Set Plane2), g x =
      ∫ p in Ioo 0 b ×ˢ Ioo 0 Ttilde, g (planePt p.1 p.2) := by
  rw [rectOpens_eq_image_prod,
    (WithLp.volume_preserving_toLp (U := ℝ) (V := ℝ)).setIntegral_image_emb
      measurableEmbedding_toLp_plane2]
  rfl

/-- Iterated `(y, t)` Fubini identity on `rectOpens b Ttilde`. -/
theorem integral_rectOpens_eq_iterated_yt {b Ttilde : ℝ} {g : Plane2 → ℝ}
    (hg : IntegrableOn g (rectOpens b Ttilde) volume) :
    ∫ x in (rectOpens b Ttilde : Set Plane2), g x =
      ∫ y in Ioo 0 b, ∫ t in Ioo 0 Ttilde, g (planePt y t) := by
  rw [integral_rectOpens_eq_prod]; have hp := integrableOn_rectOpens_iff.1 hg
  rw [Measure.volume_eq_prod ℝ ℝ] at hp ⊢; exact setIntegral_prod _ hp

/-- Iterated `(t, y)` Fubini identity on `rectOpens b Ttilde`. -/
theorem integral_rectOpens_eq_iterated_ty {b Ttilde : ℝ} {g : Plane2 → ℝ}
    (hg : IntegrableOn g (rectOpens b Ttilde) volume) :
    ∫ x in (rectOpens b Ttilde : Set Plane2), g x =
      ∫ t in Ioo 0 Ttilde, ∫ y in Ioo 0 b, g (planePt y t) := by
  rw [integral_rectOpens_eq_prod]; have hp := integrableOn_rectOpens_iff.1 hg
  rw [Measure.volume_eq_prod ℝ ℝ] at hp ⊢
  rw [← setIntegral_prod_swap (f := fun p : ℝ × ℝ ↦ g (planePt p.1 p.2))]
  exact setIntegral_prod _ hp.swap

/-! ### Weak partial derivative operators and Hilbert `H¹` squared-norm identities -/

/-- Weak partial derivative `∂_y : H^{k+1}(Ω) →L[ℝ] H^k(Ω)` along `eY = (1, 0)`. -/
@[expose] def partialYCLM (Ω : Opens Plane2) (k : ℕ) :
    WkpHilbert Ω (k + 1) →L[ℝ] WkpHilbert Ω k := shLine(Ω, k, eY)

/-- Weak partial derivative `∂_t : H^{k+1}(Ω) →L[ℝ] H^k(Ω)` along `eT = (0, 1)`. -/
@[expose] def partialTCLM (Ω : Opens Plane2) (k : ℕ) :
    WkpHilbert Ω (k + 1) →L[ℝ] WkpHilbert Ω k := shLine(Ω, k, eT)

/-- Second weak partial derivative `∂_{yy} : H^{k+2}(Ω) →L[ℝ] H^k(Ω)`. -/
@[expose] def partialYYCLM (Ω : Opens Plane2) (k : ℕ) :
    WkpHilbert Ω (k + 2) →L[ℝ] WkpHilbert Ω k :=
  (partialYCLM Ω k).comp (partialYCLM Ω (k + 1))

/-- Mixed second weak partial derivative `∂_{yt} = ∂_t ∂_y : H^{k+2}(Ω) →L[ℝ] H^k(Ω)`. -/
@[expose] def partialYTCLM (Ω : Opens Plane2) (k : ℕ) :
    WkpHilbert Ω (k + 2) →L[ℝ] WkpHilbert Ω k :=
  (partialTCLM Ω k).comp (partialYCLM Ω (k + 1))

/-- Second weak partial derivative `∂_{tt} : H^{k+2}(Ω) →L[ℝ] H^k(Ω)`. -/
@[expose] def partialTTCLM (Ω : Opens Plane2) (k : ℕ) :
    WkpHilbert Ω (k + 2) →L[ℝ] WkpHilbert Ω k :=
  (partialTCLM Ω k).comp (partialTCLM Ω (k + 1))

/-- Unfolded definition of `partialYCLM`. -/
theorem partialYCLM_def (Ω : Opens Plane2) (k : ℕ) : partialYCLM Ω k = shLine(Ω, k, eY) := rfl

/-- Unfolded definition of `partialTCLM`. -/
theorem partialTCLM_def (Ω : Opens Plane2) (k : ℕ) : partialTCLM Ω k = shLine(Ω, k, eT) := rfl

@[simp] theorem partialYYCLM_apply (Ω : Opens Plane2) (k : ℕ) (u : WkpHilbert Ω (k + 2)) :
    partialYYCLM Ω k u = partialYCLM Ω k (partialYCLM Ω (k + 1) u) := rfl

@[simp] theorem partialYTCLM_apply (Ω : Opens Plane2) (k : ℕ) (u : WkpHilbert Ω (k + 2)) :
    partialYTCLM Ω k u = partialTCLM Ω k (partialYCLM Ω (k + 1) u) := rfl

@[simp] theorem partialTTCLM_apply (Ω : Opens Plane2) (k : ℕ) (u : WkpHilbert Ω (k + 2)) :
    partialTTCLM Ω k u = partialTCLM Ω k (partialTCLM Ω (k + 1) u) := rfl

section GenericWkpHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Symmetry of weak directional derivatives on `WkpHilbert`. -/
theorem lineDerivCLM_comm (Ω : Opens E) (k : ℕ) (v w : E) (u : WkpHilbert Ω (k + 2)) :
    shLine(Ω, k, v) (shLine(Ω, k + 1, w) u) = shLine(Ω, k, w) (shLine(Ω, k + 1, v) u) := by
  symm; rw [WkpHilbert.eq_lineDerivCLM_iff]
  exact (WkpHilbert.hasWeakLineDerivOn_lineDerivCLM v u).comm
    (WkpHilbert.hasWeakLineDerivOn_lineDerivCLM w (shLine(Ω, k + 1, v) u))
    (WkpHilbert.hasWeakLineDerivOn_lineDerivCLM w u)

/-- Commutation of weak directional derivatives with open-subdomain restriction. -/
theorem lineDerivCLM_restrictCLM {U Ω : Opens E} (hU : U ≤ Ω) (k : ℕ) (v : E)
    (u : WkpHilbert Ω (k + 1)) :
    shLine(U, k, v) (WkpHilbert.restrictCLM hU (k + 1) u) =
      WkpHilbert.restrictCLM hU k (shLine(Ω, k, v) u) := by
  symm; rw [WkpHilbert.eq_lineDerivCLM_iff]
  exact (((WkpHilbert.hasWeakLineDerivOn_lineDerivCLM v u).mono hU).congr_ae
    (WkpHilbert.valueCLM_restrictCLM_ae hU (k + 1) u).symm).congr_ae_deriv
    (WkpHilbert.valueCLM_restrictCLM_ae hU k (shLine(Ω, k, v) u)).symm

/-- Commutation of weak directional derivatives with order-forgetting casts. -/
theorem castOrderLECLM_lineDerivCLM {Ω : Opens E} {j k : ℕ} (hjk : j ≤ k) (v : E)
    (u : WkpHilbert Ω (k + 1)) :
    WkpHilbert.castOrderLECLM hjk (shLine(Ω, k, v) u) =
      shLine(Ω, j, v) (WkpHilbert.castOrderLECLM (Nat.succ_le_succ hjk) u) := by
  rw [WkpHilbert.eq_lineDerivCLM_iff, WkpHilbert.valueCLM_castOrderLECLM,
    WkpHilbert.valueCLM_castOrderLECLM]
  exact WkpHilbert.hasWeakLineDerivOn_lineDerivCLM v u
end GenericWkpHilbert

/-- Symmetry `∂_y ∂_t u = ∂_t ∂_y u` in `WkpHilbert`. -/
theorem partialYCLM_partialTCLM (Ω : Opens Plane2) (k : ℕ) (u : WkpHilbert Ω (k + 2)) :
    partialYCLM Ω k (partialTCLM Ω (k + 1) u) = partialYTCLM Ω k u :=
  lineDerivCLM_comm Ω k eY eT u

/-- Contraction bound `‖∂_y u‖ ≤ ‖u‖` on `WkpHilbert`. -/
theorem norm_partialYCLM_le {Ω : Opens Plane2} {k : ℕ} (u : WkpHilbert Ω (k + 1)) :
    ‖partialYCLM Ω k u‖ ≤ ‖u‖ := by
  simpa [partialYCLM, norm_eY] using WkpHilbert.norm_lineDerivCLM_le eY u

/-- Contraction bound `‖∂_t u‖ ≤ ‖u‖` on `WkpHilbert`. -/
theorem norm_partialTCLM_le {Ω : Opens Plane2} {k : ℕ} (u : WkpHilbert Ω (k + 1)) :
    ‖partialTCLM Ω k u‖ ≤ ‖u‖ := by
  simpa [partialTCLM, norm_eT] using WkpHilbert.norm_lineDerivCLM_le eT u

/-- Squared `L²` norm as the integral of the pointwise square. -/
theorem norm_sq_lp_two {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by change f x * f x = (f x) ^ 2; ring)

private theorem norm_sq_WkpHilbert_one_basis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (b' : OrthonormalBasis ι ℝ E) (Ω : Opens E) (u : WkpHilbert Ω 1) :
    ‖u‖ ^ 2 = ‖shVal(Ω, 1) u‖ ^ 2 + ∑ i : ι, ‖shVal(Ω, 0) (shLine(Ω, 0, b' i) u)‖ ^ 2 := by
  rw [WkpHilbert.norm_one_eq,
    TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 u.toWkp]
  have hval : TauCeti.Wkp.lowerOrder 0 u.toWkp = shVal(Ω, 1) u := by
    rw [WkpHilbert.valueCLM_apply, TauCeti.Wkp.value_succ 0, TauCeti.Wkp.value_zero]
  rw [hval]; congr 1; let G := TauCeti.Wkp.iteratedGradient 0 u.toWkp
  have hG_sq : ‖G‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 ∂(volume : Measure E).restrict Ω := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (G x))
  have hae (i : ι) : (shVal(Ω, 0) (shLine(Ω, 0, b' i) u) : E → ℝ)
      =ᵐ[(volume : Measure E).restrict Ω] fun x ↦ ⟪G x, b' i⟫_ℝ := by
    have h1 := WkpHilbert.hasWeakLineDerivOn_lineDerivCLM (b' i) u
    rw [WkpHilbert.valueCLM_apply] at h1
    exact h1.ae_eq ((TauCeti.Wkp.hasWeakFDerivOn_value u.toWkp).hasWeakLineDerivOn (b' i))
  have hcsq (i : ι) : ‖shVal(Ω, 0) (shLine(Ω, 0, b' i) u)‖ ^ 2 =
      ∫ x, ⟪G x, b' i⟫_ℝ ^ 2 ∂(volume : Measure E).restrict Ω :=
    (norm_sq_lp_two _).trans (integral_congr_ae ((hae i).mono fun _ hx ↦ congrArg (· ^ 2) hx))
  have hint (i : ι) : Integrable (fun x ↦ ⟪G x, b' i⟫_ℝ ^ 2) ((volume : Measure E).restrict Ω) :=
    (Lp.memLp (shVal(Ω, 0) (shLine(Ω, 0, b' i) u))).integrable_sq.congr
      ((hae i).mono fun _ hx ↦ congrArg (· ^ 2) hx)
  rw [hG_sq]; simp_rw [hcsq]; rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← real_inner_self_eq_norm_sq, ← b'.sum_inner_mul_inner (G x) (G x)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b' i), sq]

/-- Squared `H¹(a, c)` norm decomposition into `L²` value and `L²` weak derivative. -/
theorem norm_sq_WkpHilbert_one_intervalOpens {a c : ℝ} (u : intH(a, c, 1)) :
    ‖u‖ ^ 2 = ‖shVal(intervalOpens a c, 1) u‖ ^ 2 +
      ‖shVal(intervalOpens a c, 0) (shLine(intervalOpens a c, 0, (1 : ℝ)) u)‖ ^ 2 := by
  let b1 : OrthonormalBasis (Fin 1) ℝ ℝ :=
    OrthonormalBasis.mk (v := fun _ : Fin 1 ↦ (1 : ℝ))
      ⟨fun _ ↦ by simp, fun ⦃i j⦄ hij ↦ absurd (Subsingleton.elim i j) hij⟩
      (fun x _ ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun _ ↦ x, by simp⟩)
  have hb0 : b1 0 = 1 := congrFun (OrthonormalBasis.coe_mk _ _) 0
  simpa [hb0] using norm_sq_WkpHilbert_one_basis b1 (intervalOpens a c) u

/-- Squared planar `H¹(Ω)` norm decomposition into `u`, `∂_y u`, and `∂_t u`. -/
theorem norm_sq_WkpHilbert_one_planar (Ω : Opens Plane2) (u : WkpHilbert Ω 1) :
    ‖u‖ ^ 2 = ‖shVal(Ω, 1) u‖ ^ 2 + ‖shVal(Ω, 0) (partialYCLM Ω 0 u)‖ ^ 2 +
      ‖shVal(Ω, 0) (partialTCLM Ω 0 u)‖ ^ 2 := by
  rw [norm_sq_WkpHilbert_one_basis planarOrthonormalBasis Ω u, Fin.sum_univ_two,
    planarOrthonormalBasis_zero, planarOrthonormalBasis_one, ← add_assoc]
  rfl

/-! ### Classical `C^k(\bar R)` constructors and Lipschitz-domain smooth density -/

private theorem memLp_iteratedFDeriv_of_contDiffOn_closure (b Ttilde : ℝ) (k : ℕ) {f : Plane2 → ℝ}
    (hf : ContDiffOn ℝ k f rectCl(b, Ttilde)) :
    ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2
      ((volume : Measure Plane2).restrict (rectOpens b Ttilde)) := fun i hi ↦ by
  by_cases hne : (rectOpens b Ttilde : Set Plane2).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hb : 0 < b := by linarith [hx₀.1.1, hx₀.1.2]
    have hT : 0 < Ttilde := by linarith [hx₀.2.1, hx₀.2.2]
    have hcont := hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi)
      (uniqueDiffOn_closure_rectOpens hb hT)
    have hfin : Fact (volume (rectOpens b Ttilde : Set Plane2) < ⊤) :=
      ⟨(isBounded_rectOpens b Ttilde).measure_lt_top⟩
    obtain ⟨C, hC⟩ := (isCompact_closure_rectOpens b Ttilde).exists_bound_of_continuousOn hcont
    refine (MemLp.of_bound ((hcont.mono subset_closure).aestronglyMeasurable
      (rectOpens b Ttilde).isOpen.measurableSet) C
      ((ae_restrict_iff' (rectOpens b Ttilde).isOpen.measurableSet).2
        (Eventually.of_forall fun x hx ↦ hC x (subset_closure hx)))).ae_eq ?_
    filter_upwards [ae_restrict_mem (rectOpens b Ttilde).isOpen.measurableSet] with x hx
    exact (iteratedFDerivWithin_congr_set
      (Filter.eventuallyEqSet_iff.2
        (eventually_of_mem ((rectOpens b Ttilde).isOpen.mem_nhds hx) fun _ hy ↦
          ⟨fun _ ↦ hy, fun h ↦ subset_closure h⟩)) i).trans
      (iteratedFDerivWithin_of_isOpen i (rectOpens b Ttilde).isOpen hx)
  · rw [not_nonempty_iff_eq_empty.1 hne, Measure.restrict_empty]; exact memLp_measure_zero

/-- Embed a function `f ∈ C^k(\bar R)` into `WkpHilbert (rectOpens b Ttilde) k`. -/
def ofRectContDiffOn (b Ttilde : ℝ) (k : ℕ) (f : Plane2 → ℝ)
    (hf : ContDiffOn ℝ k f rectCl(b, Ttilde)) : rectH(b, Ttilde, k) :=
  WkpHilbert.ofContDiffOn (rectOpens b Ttilde) k f (hf.mono subset_closure)
    (memLp_iteratedFDeriv_of_contDiffOn_closure b Ttilde k hf)

/-- Embed `f ∈ C^∞(ℝ²)` into `WkpHilbert (rectOpens b Ttilde) k`. -/
def ofRectSmooth (b Ttilde : ℝ) (k : ℕ) (f : Plane2 → ℝ) (hf : ContDiff ℝ ∞ f) :
    rectH(b, Ttilde, k) := ofRectContDiffOn b Ttilde k f (hf.of_le (by simp)).contDiffOn

/-- Almost-everywhere agreement of `ofRectContDiffOn` with `f` on `rectOpens b Ttilde`. -/
theorem value_ofRectContDiffOn_ae (b Ttilde : ℝ) (k : ℕ) (f : Plane2 → ℝ)
    (hf : ContDiffOn ℝ k f rectCl(b, Ttilde)) :
    (shVal(rectOpens b Ttilde, k) (ofRectContDiffOn b Ttilde k f hf) : Plane2 → ℝ)
      =ᵐ[(volume : Measure Plane2).restrict (rectOpens b Ttilde)] f :=
  WkpHilbert.valueCLM_ofContDiffOn_ae (rectOpens b Ttilde) k f (hf.mono subset_closure)
    (memLp_iteratedFDeriv_of_contDiffOn_closure b Ttilde k hf)

/-- Almost-everywhere agreement of `ofRectSmooth` with `f` on `rectOpens b Ttilde`. -/
theorem value_ofRectSmooth_ae (b Ttilde : ℝ) (k : ℕ) (f : Plane2 → ℝ) (hf : ContDiff ℝ ∞ f) :
    (shVal(rectOpens b Ttilde, k) (ofRectSmooth b Ttilde k f hf) : Plane2 → ℝ)
      =ᵐ[(volume : Measure Plane2).restrict (rectOpens b Ttilde)] f :=
  value_ofRectContDiffOn_ae b Ttilde k f (hf.of_le (by simp)).contDiffOn

/-- Compatibility of `ofRectContDiffOn` with order-forgetting casts. -/
theorem castOrderLECLM_ofRectContDiffOn {b Ttilde : ℝ} {j k : ℕ} (hjk : j ≤ k) (f : Plane2 → ℝ)
    (hf : ContDiffOn ℝ k f rectCl(b, Ttilde)) :
    WkpHilbert.castOrderLECLM hjk (ofRectContDiffOn b Ttilde k f hf) =
      ofRectContDiffOn b Ttilde j f (hf.of_le (by exact_mod_cast hjk)) := by
  rw [ofRectContDiffOn, ofRectContDiffOn, WkpHilbert.eq_ofContDiffOn_iff,
    WkpHilbert.valueCLM_castOrderLECLM]
  exact value_ofRectContDiffOn_ae b Ttilde k f hf

/-- Subtraction identity for `ofRectContDiffOn`. -/
theorem ofRectContDiffOn_sub {b Ttilde : ℝ} (k : ℕ) {f g : Plane2 → ℝ}
    (hf : ContDiffOn ℝ k f rectCl(b, Ttilde)) (hg : ContDiffOn ℝ k g rectCl(b, Ttilde)) :
    ofRectContDiffOn b Ttilde k f hf - ofRectContDiffOn b Ttilde k g hg =
      ofRectContDiffOn b Ttilde k (f - g) (hf.sub hg) := by
  apply WkpHilbert.valueCLM_injective (rectOpens b Ttilde) k
  rw [map_sub]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (shVal(rectOpens b Ttilde, k) (ofRectContDiffOn b Ttilde k f hf))
      (shVal(rectOpens b Ttilde, k) (ofRectContDiffOn b Ttilde k g hg)),
    value_ofRectContDiffOn_ae b Ttilde k f hf,
    value_ofRectContDiffOn_ae b Ttilde k g hg,
    value_ofRectContDiffOn_ae b Ttilde k (f - g) (hf.sub hg)] with x hsub hfx hgx hfgx
  rw [hsub, Pi.sub_apply, hfx, hgx, hfgx, Pi.sub_apply]

/-- Weak directional derivative of `ofRectContDiffOn` from classical `HasLineDerivAt`. -/
theorem lineDerivCLM_ofRectContDiffOn (b Ttilde : ℝ) (k : ℕ) (v : Plane2)
    {f df : Plane2 → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f rectCl(b, Ttilde))
    (hdf : ContDiffOn ℝ k df rectCl(b, Ttilde))
    (hderiv : ∀ x ∈ rectOpens b Ttilde, HasLineDerivAt ℝ f (df x) x v) :
    shLine(rectOpens b Ttilde, k, v) (ofRectContDiffOn b Ttilde (k + 1) f hf) =
      ofRectContDiffOn b Ttilde k df hdf := by
  symm; rw [WkpHilbert.eq_lineDerivCLM_iff]
  exact ((TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    ((hf.continuousOn.mono subset_closure).locallyIntegrableOn
      (rectOpens b Ttilde).isOpen.measurableSet)
    ((hdf.continuousOn.mono subset_closure).locallyIntegrableOn
      (rectOpens b Ttilde).isOpen.measurableSet) hderiv).congr_ae
    (value_ofRectContDiffOn_ae b Ttilde (k + 1) f hf).symm).congr_ae_deriv
    (value_ofRectContDiffOn_ae b Ttilde k df hdf).symm

/-- Weak `∂_y` derivative of `ofRectContDiffOn` from classical directional derivative. -/
theorem partialYCLM_ofRectContDiffOn (b Ttilde : ℝ) (k : ℕ) {f df : Plane2 → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f rectCl(b, Ttilde))
    (hdf : ContDiffOn ℝ k df rectCl(b, Ttilde))
    (hderiv : ∀ x ∈ rectOpens b Ttilde, HasLineDerivAt ℝ f (df x) x eY) :
    partialYCLM (rectOpens b Ttilde) k (ofRectContDiffOn b Ttilde (k + 1) f hf) =
      ofRectContDiffOn b Ttilde k df hdf :=
  lineDerivCLM_ofRectContDiffOn b Ttilde k eY hf hdf hderiv

/-- Weak `∂_t` derivative of `ofRectContDiffOn` from classical directional derivative. -/
theorem partialTCLM_ofRectContDiffOn (b Ttilde : ℝ) (k : ℕ) {f df : Plane2 → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f rectCl(b, Ttilde))
    (hdf : ContDiffOn ℝ k df rectCl(b, Ttilde))
    (hderiv : ∀ x ∈ rectOpens b Ttilde, HasLineDerivAt ℝ f (df x) x eT) :
    partialTCLM (rectOpens b Ttilde) k (ofRectContDiffOn b Ttilde (k + 1) f hf) =
      ofRectContDiffOn b Ttilde k df hdf :=
  lineDerivCLM_ofRectContDiffOn b Ttilde k eT hf hdf hderiv

/-- Weak `∂_y` derivative of `ofRectSmooth`. -/
theorem partialYCLM_ofRectSmooth (b Ttilde : ℝ) (k : ℕ) (f : Plane2 → ℝ) (hf : ContDiff ℝ ∞ f) :
    partialYCLM (rectOpens b Ttilde) k (ofRectSmooth b Ttilde (k + 1) f hf) =
      ofRectSmooth b Ttilde k (fun x ↦ fderiv ℝ f x eY)
        (((contDiff_infty_iff_fderiv.1 hf).2).clm_apply contDiff_const) :=
  partialYCLM_ofRectContDiffOn b Ttilde k _ _ fun x _ ↦
    ((hf.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt eY

/-- Weak `∂_t` derivative of `ofRectSmooth`. -/
theorem partialTCLM_ofRectSmooth (b Ttilde : ℝ) (k : ℕ) (f : Plane2 → ℝ) (hf : ContDiff ℝ ∞ f) :
    partialTCLM (rectOpens b Ttilde) k (ofRectSmooth b Ttilde (k + 1) f hf) =
      ofRectSmooth b Ttilde k (fun x ↦ fderiv ℝ f x eT)
        (((contDiff_infty_iff_fderiv.1 hf).2).clm_apply contDiff_const) :=
  partialTCLM_ofRectContDiffOn b Ttilde k _ _ fun x _ ↦
    ((hf.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt eT

/-- Every non-degenerate open rectangle `R = (0, b) × (0, Ttilde)` is a bounded Lipschitz domain. -/
theorem isLipschitzDomainWith_rectOpens {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    (rectOpens b Ttilde : Set Plane2).IsLipschitzDomainWith
      ((3 * (b + Ttilde) / min (b / 2) (Ttilde / 2)).toNNReal) := by
  let x₀ := planePt (b / 2) (Ttilde / 2)
  let r := min (b / 2) (Ttilde / 2)
  have hr : 0 < r := lt_min (half_pos hb) (half_pos hT)
  have hball : ball x₀ r ⊆ (rectOpens b Ttilde : Set Plane2) := fun x hx ↦ by
    have h1 := (sq_lt_sq₀ (norm_nonneg (x - x₀)) hr.le).2 (by simpa [dist_eq_norm] using hx)
    rw [WithLp.prod_norm_sq_eq_of_L2] at h1
    have h1' : ((WithLp.ofLp x).1 - b / 2) ^ 2 + ((WithLp.ofLp x).2 - Ttilde / 2) ^ 2 <
        r ^ 2 := by simpa [Real.norm_eq_abs, sq_abs, x₀, planePt] using h1
    have hrb : r ^ 2 ≤ (b / 2) ^ 2 := (sq_le_sq₀ hr.le (half_pos hb).le).2 (min_le_left _ _)
    have hrT : r ^ 2 ≤ (Ttilde / 2) ^ 2 := (sq_le_sq₀ hr.le (half_pos hT).le).2 (min_le_right _ _)
    have hy := abs_lt_of_sq_lt_sq'
      (show ((WithLp.ofLp x).1 - b / 2) ^ 2 < (b / 2) ^ 2 by
        linarith [sq_nonneg ((WithLp.ofLp x).2 - Ttilde / 2)])
      (half_pos hb).le
    have ht := abs_lt_of_sq_lt_sq'
      (show ((WithLp.ofLp x).2 - Ttilde / 2) ^ 2 < (Ttilde / 2) ^ 2 by
        linarith [sq_nonneg ((WithLp.ofLp x).1 - b / 2)])
      (half_pos hT).le
    exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hΩR : (rectOpens b Ttilde : Set Plane2) ⊆ ball x₀ (b + Ttilde) := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm]; refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp x).1 - b / 2‖ ^ 2 + ‖(WithLp.ofLp x).2 - Ttilde / 2‖ ^ 2 <
      (b + Ttilde) ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  exact Convex.isLipschitzDomainWith_three_mul_div (convex_rectOpens b Ttilde)
    (rectOpens b Ttilde).isOpen hr hball hΩR

/-- Existence of a Lipschitz constant for `rectOpens b Ttilde`. -/
theorem exists_isLipschitzDomainWith_rectOpens {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    ∃ L : ℝ≥0, (rectOpens b Ttilde : Set Plane2).IsLipschitzDomainWith L :=
  ⟨_, isLipschitzDomainWith_rectOpens hb hT⟩

/-- Linear restriction of whole-plane test functions `𝓓(⊤, ℝ)` into `H^k(R)`. -/
def ofRectTestFunction (b Ttilde : ℝ) (k : ℕ) :
    𝓓((⊤ : Opens Plane2), ℝ) →ₗ[ℝ] rectH(b, Ttilde, k) :=
  ((WkpHilbert.ofWkpCLM (rectOpens b Ttilde) k).toLinearMap.comp
    (TauCeti.Wkp.restrictL (le_top : rectOpens b Ttilde ≤ ⊤) k).toLinearMap).comp
    (TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure Plane2)) (Omega := ⊤) (p := 2) k)

/-- Agreement of `ofRectTestFunction` with `ofRectSmooth`. -/
theorem ofRectTestFunction_eq_ofRectSmooth (b Ttilde : ℝ) (k : ℕ)
    (psi : 𝓓((⊤ : Opens Plane2), ℝ)) :
    ofRectTestFunction b Ttilde k psi = ofRectSmooth b Ttilde k psi psi.contDiff := by
  rw [ofRectSmooth, ofRectContDiffOn, WkpHilbert.eq_ofContDiffOn_iff,
    WkpHilbert.valueCLM_apply]
  change (TauCeti.Wkp.value k ((WkpHilbert.ofWkpCLM (rectOpens b Ttilde) k
    (TauCeti.Wkp.restrictL (le_top : rectOpens b Ttilde ≤ ⊤) k
      (TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure Plane2)) (Omega := ⊤)
        (p := 2) k psi))).toWkp) : Plane2 → ℝ) =ᵐ[_] psi
  rw [WkpHilbert.ofWkpCLM_apply]
  refine (TauCeti.Wkp.value_restrictL_ae (le_top : rectOpens b Ttilde ≤ ⊤) k _).trans ?_
  rw [TauCeti.Wkp.value_ofTestFunctionₗ]
  exact (TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure Plane2)) 2 psi).filter_mono
    (ae_mono (Measure.restrict_mono (subset_univ _) le_rfl))

/-- Density of restricted whole-plane smooth test functions in `H^k(R)`. -/
theorem denseRange_ofRectTestFunction {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (k : ℕ) :
    DenseRange (ofRectTestFunction b Ttilde k) := by
  have hd := TauCeti.Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := (volume : Measure Plane2)) (p := 2) (by simp)
    (isLipschitzDomainWith_rectOpens hb hT) (isBounded_rectOpens b Ttilde) k
  let e := (WkpHilbert.toWkpCLE (rectOpens b Ttilde) k).symm
  let g := (TauCeti.Wkp.restrictL (le_top : rectOpens b Ttilde ≤ ⊤) k).toLinearMap.comp
    (TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure Plane2)) (Omega := ⊤) (p := 2) k)
  have hfun : ⇑(ofRectTestFunction b Ttilde k) = ⇑e ∘ ⇑g := by
    ext psi; simp [ofRectTestFunction, e, g, WkpHilbert.ofWkpCLM_def]
  rw [hfun]; exact e.surjective.denseRange.comp hd e.continuous

/-! ### Sobolev–Morrey–Hölder embedding `H²(R) ↪ C^{0, 1/2}(\bar R)` and `H⁴(R) ↪ C²(\bar R)` -/

private theorem exists_rectHolderEmbedWkp {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    ∃ T : TauCeti.Wkp volume (rectOpens b Ttilde) 2 2 →L[ℝ] rectHold(b, Ttilde),
      ∀ u, ∀ᵐ x ∂(volume : Measure Plane2), ∀ hx : x ∈ rectOpens b Ttilde,
        T u ⟨x, subset_closure hx⟩ = TauCeti.Wkp.value 2 u x := by
  have hkp : (Module.finrank ℝ Plane2 : ℝ≥0) < (2 : ℕ) * (2 : ℝ≥0) := by
    rw [finrank_plane2]; norm_num
  have h12 : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hex := TauCeti.Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith (p := (2 : ℝ≥0))
    (k := 2) hkp (isLipschitzDomainWith_rectOpens hb hT) (isBounded_rectOpens b Ttilde)
  have hα : (1 - (Module.finrank ℝ Plane2 : ℝ≥0) / ((2 : ℕ) * (2 : ℝ≥0))) = (1 / 2 : ℝ≥0) := by
    rw [finrank_plane2]; ext; push_cast; norm_num
  rwa [hα] at hex

/-- Sobolev–Morrey–Hölder continuous linear embedding `H²(R) →L[ℝ] C^{0, 1/2}(\bar R)`. -/
def rectHolderEmbedCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 2) →L[ℝ] rectHold(b, Ttilde) :=
  (exists_rectHolderEmbedWkp hb hT).choose.comp
    (WkpHilbert.toWkpCLE (rectOpens b Ttilde) 2).toContinuousLinearMap

/-- Almost-everywhere agreement of `rectHolderEmbedCLM` with `WkpHilbert.valueCLM` on `R`. -/
theorem rectHolderEmbedCLM_ae_eq {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 2)) :
    ∀ᵐ x ∂(volume : Measure Plane2), ∀ hx : x ∈ rectOpens b Ttilde,
      rectHolderEmbedCLM hb hT u ⟨x, subset_closure hx⟩ = shVal(rectOpens b Ttilde, 2) u x := by
  filter_upwards [(exists_rectHolderEmbedWkp hb hT).choose_spec u.toWkp] with x hx hxR
  dsimp only [rectHolderEmbedCLM]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WkpHilbert.toWkpCLE_apply, WkpHilbert.valueCLM_apply]
  exact hx hxR

/-- Restricted `R`-measure a.e. agreement of `rectHolderEmbedCLM` with `valueCLM`. -/
theorem rectHolderEmbedCLM_restrict_ae {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 2)) :
    ∀ᵐ x ∂(volume : Measure Plane2).restrict (rectOpens b Ttilde),
      ∀ hx : x ∈ rectOpens b Ttilde,
        rectHolderEmbedCLM hb hT u ⟨x, subset_closure hx⟩ = shVal(rectOpens b Ttilde, 2) u x :=
  (rectHolderEmbedCLM_ae_eq hb hT u).filter_mono (ae_mono Measure.restrict_le_self)

/-- Pointwise agreement of `rectHolderEmbedCLM` on `closure R` with a continuous representative. -/
theorem rectHolderEmbedCLM_eq_of_continuousOn {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 2)) {f : Plane2 → ℝ} (hf : ContinuousOn f rectCl(b, Ttilde))
    (hu : (shVal(rectOpens b Ttilde, 2) u : Plane2 → ℝ)
      =ᵐ[(volume : Measure Plane2).restrict (rectOpens b Ttilde)] f)
    (z : rectCl(b, Ttilde)) : rectHolderEmbedCLM hb hT u z = f z.1 := by
  let g : rectCl(b, Ttilde) → ℝ := rectHolderEmbedCLM hb hT u
  have hg_c : Continuous g := TauCeti.HolderSpace.continuous (rectHolderEmbedCLM hb hT u)
  have hf_c : Continuous (fun w : rectCl(b, Ttilde) ↦ f w.1) :=
    hf.comp_continuous continuous_subtype_val Subtype.prop
  have hint_eq : ∀ x (hx : x ∈ rectOpens b Ttilde), g ⟨x, subset_closure hx⟩ = f x := by
    intro x hx; by_contra hne
    let U : Set Plane2 := {y | ∃ hy : y ∈ rectOpens b Ttilde, g ⟨y, subset_closure hy⟩ ≠ f y}
    have hUo : IsOpen U := by
      have hsub : IsOpen {w : rectOpens b Ttilde | g ⟨w.1, subset_closure w.2⟩ ≠ f w.1} :=
        isOpen_ne_fun (hg_c.comp (continuous_subtype_val.subtype_mk fun w ↦ subset_closure w.2))
          ((hf.mono subset_closure).comp_continuous continuous_subtype_val Subtype.prop)
      have himg : U = Subtype.val ''
          {w : rectOpens b Ttilde | g ⟨w.1, subset_closure w.2⟩ ≠ f w.1} := by
        ext y; exact ⟨fun ⟨hy, hny⟩ ↦ ⟨⟨y, hy⟩, hny, rfl⟩, fun ⟨w, hw, hwy⟩ ↦ hwy ▸ ⟨w.2, hw⟩⟩
      rw [himg]; exact (rectOpens b Ttilde).isOpen.isOpenMap_subtype_val _ hsub
    have hae : ∀ᵐ y ∂(volume : Measure Plane2),
        ∀ hy : y ∈ rectOpens b Ttilde, g ⟨y, subset_closure hy⟩ = f y := by
      filter_upwards [rectHolderEmbedCLM_ae_eq hb hT u,
        (ae_restrict_iff' (rectOpens b Ttilde).isOpen.measurableSet).1 hu] with y hy1 hy2 hyR
      exact (hy1 hyR).trans (hy2 hyR)
    have hsubU : U ⊆ {y | ¬ ∀ hy : y ∈ rectOpens b Ttilde,
        g ⟨y, subset_closure hy⟩ = f y} := fun _ ⟨hyR, hny⟩ hyeq ↦ hny (hyeq hyR)
    have hnull : volume {y | ¬ ∀ hy : y ∈ rectOpens b Ttilde,
        g ⟨y, subset_closure hy⟩ = f y} = 0 := ae_iff.1 hae
    exact hUo.measure_ne_zero volume ⟨x, hx, hne⟩ (measure_mono_null hsubU hnull)
  have hK : IsClosed (Subtype.val '' {w : rectCl(b, Ttilde) | g w = f w.1}) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq hg_c hf_c)
  have hsubR : (rectOpens b Ttilde : Set Plane2) ⊆
      Subtype.val '' {w : rectCl(b, Ttilde) | g w = f w.1} :=
    fun x hx ↦ ⟨⟨x, subset_closure hx⟩, hint_eq x hx, rfl⟩
  obtain ⟨w, hwK, hwz⟩ := closure_minimal hsubR hK z.2
  exact (Subtype.ext hwz : w = z) ▸ hwK

/-- Continuous evaluation `H⁴(R) →L[ℝ] C^{0, 1/2}(\bar R)` for `u`. -/
def h4EvalCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 4) →L[ℝ] rectHold(b, Ttilde) :=
  (rectHolderEmbedCLM hb hT).comp (WkpHilbert.castOrderLECLM (by decide : 2 ≤ 4))

/-- Continuous evaluation `H⁴(R) →L[ℝ] C^{0, 1/2}(\bar R)` for `∂_y u`. -/
def h4EvalYCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 4) →L[ℝ] rectHold(b, Ttilde) :=
  (rectHolderEmbedCLM hb hT).comp
    ((WkpHilbert.castOrderLECLM (by decide : 2 ≤ 3)).comp (partialYCLM (rectOpens b Ttilde) 3))

/-- Continuous evaluation `H⁴(R) →L[ℝ] C^{0, 1/2}(\bar R)` for `∂_t u`. -/
def h4EvalTCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 4) →L[ℝ] rectHold(b, Ttilde) :=
  (rectHolderEmbedCLM hb hT).comp
    ((WkpHilbert.castOrderLECLM (by decide : 2 ≤ 3)).comp (partialTCLM (rectOpens b Ttilde) 3))

/-- Continuous evaluation `H⁴(R) →L[ℝ] C^{0, 1/2}(\bar R)` for `∂_{yy} u`. -/
def h4EvalYYCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 4) →L[ℝ] rectHold(b, Ttilde) :=
  (rectHolderEmbedCLM hb hT).comp (partialYYCLM (rectOpens b Ttilde) 2)

/-- Continuous evaluation `H⁴(R) →L[ℝ] C^{0, 1/2}(\bar R)` for `∂_{yt} u`. -/
def h4EvalYTCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 4) →L[ℝ] rectHold(b, Ttilde) :=
  (rectHolderEmbedCLM hb hT).comp (partialYTCLM (rectOpens b Ttilde) 2)

/-- Continuous evaluation `H⁴(R) →L[ℝ] C^{0, 1/2}(\bar R)` for `∂_{tt} u`. -/
def h4EvalTTCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    rectH(b, Ttilde, 4) →L[ℝ] rectHold(b, Ttilde) :=
  (rectHolderEmbedCLM hb hT).comp (partialTTCLM (rectOpens b Ttilde) 2)

/-- Unfolded definition of `h4EvalCLM`. -/
theorem h4EvalCLM_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    h4EvalCLM hb hT =
      (rectHolderEmbedCLM hb hT).comp (WkpHilbert.castOrderLECLM (by decide : 2 ≤ 4)) := by
  rfl

/-- Unfolded definition of `h4EvalYCLM`. -/
theorem h4EvalYCLM_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    h4EvalYCLM hb hT = (rectHolderEmbedCLM hb hT).comp
      ((WkpHilbert.castOrderLECLM (by decide : 2 ≤ 3)).comp
        (partialYCLM (rectOpens b Ttilde) 3)) := by
  rfl

/-- Unfolded definition of `h4EvalTCLM`. -/
theorem h4EvalTCLM_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    h4EvalTCLM hb hT = (rectHolderEmbedCLM hb hT).comp
      ((WkpHilbert.castOrderLECLM (by decide : 2 ≤ 3)).comp
        (partialTCLM (rectOpens b Ttilde) 3)) := by
  rfl

/-- Unfolded definition of `h4EvalYYCLM`. -/
theorem h4EvalYYCLM_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    h4EvalYYCLM hb hT = (rectHolderEmbedCLM hb hT).comp (partialYYCLM (rectOpens b Ttilde) 2) := by
  rfl

/-- Unfolded definition of `h4EvalYTCLM`. -/
theorem h4EvalYTCLM_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    h4EvalYTCLM hb hT = (rectHolderEmbedCLM hb hT).comp (partialYTCLM (rectOpens b Ttilde) 2) := by
  rfl

/-- Unfolded definition of `h4EvalTTCLM`. -/
theorem h4EvalTTCLM_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    h4EvalTTCLM hb hT = (rectHolderEmbedCLM hb hT).comp (partialTTCLM (rectOpens b Ttilde) 2) := by
  rfl

/-- Positive uniform `H⁴(R) ↪ C²(\bar R)` embedding constant `‖rectHolderEmbedCLM‖ + 1`. -/
def c2EmbedConst {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) : ℝ :=
  ‖rectHolderEmbedCLM hb hT‖ + 1

/-- Positivity of `c2EmbedConst`. -/
theorem c2EmbedConst_pos {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    0 < c2EmbedConst hb hT :=
  add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one

/-- Unfolded formula for `c2EmbedConst`. -/
theorem c2EmbedConst_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    c2EmbedConst hb hT = ‖rectHolderEmbedCLM hb hT‖ + 1 := by rfl

/-- Uniform lower bound `1 ≤ c2EmbedConst`. -/
theorem one_le_c2EmbedConst {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    1 ≤ c2EmbedConst hb hT := by
  rw [c2EmbedConst_def]; linarith [norm_nonneg (rectHolderEmbedCLM hb hT)]

private theorem norm_rectHolderEmbed_le_c2EmbedConst {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {v : rectH(b, Ttilde, 2)} {B : ℝ} (hB : 0 ≤ B) (hv : ‖v‖ ≤ B) (z : rectCl(b, Ttilde)) :
    |rectHolderEmbedCLM hb hT v z| ≤ c2EmbedConst hb hT * B := by
  have h1 : |rectHolderEmbedCLM hb hT v z| ≤ ‖rectHolderEmbedCLM hb hT v‖ := by
    simpa [Real.norm_eq_abs] using
      TauCeti.HolderSpace.norm_apply_le (rectHolderEmbedCLM hb hT v) z
  exact h1.trans ((((rectHolderEmbedCLM hb hT).le_opNorm v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_right
      (show ‖rectHolderEmbedCLM hb hT‖ ≤ c2EmbedConst hb hT by dsimp only [c2EmbedConst]; linarith)
      hB))

/-- Uniform pointwise `C²(\bar R)` bounds for `u ∈ H⁴(R)` and all weak partials up to order `2`. -/
theorem abs_h4Eval_le_c2EmbedConst {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 4)) (z : rectCl(b, Ttilde)) :
    |h4EvalCLM hb hT u z| ≤ c2EmbedConst hb hT * ‖u‖ ∧
      |h4EvalYCLM hb hT u z| ≤ c2EmbedConst hb hT * ‖u‖ ∧
      |h4EvalTCLM hb hT u z| ≤ c2EmbedConst hb hT * ‖u‖ ∧
      |h4EvalYYCLM hb hT u z| ≤ c2EmbedConst hb hT * ‖u‖ ∧
      |h4EvalYTCLM hb hT u z| ≤ c2EmbedConst hb hT * ‖u‖ ∧
      |h4EvalTTCLM hb hT u z| ≤ c2EmbedConst hb hT * ‖u‖ :=
  ⟨norm_rectHolderEmbed_le_c2EmbedConst hb hT (norm_nonneg u)
      (WkpHilbert.norm_castOrderLECLM_le _ u) z,
    norm_rectHolderEmbed_le_c2EmbedConst hb hT (norm_nonneg u)
      ((WkpHilbert.norm_castOrderLECLM_le _ _).trans (norm_partialYCLM_le u)) z,
    norm_rectHolderEmbed_le_c2EmbedConst hb hT (norm_nonneg u)
      ((WkpHilbert.norm_castOrderLECLM_le _ _).trans (norm_partialTCLM_le u)) z,
    norm_rectHolderEmbed_le_c2EmbedConst hb hT (norm_nonneg u)
      ((norm_partialYCLM_le _).trans (norm_partialYCLM_le u)) z,
    norm_rectHolderEmbed_le_c2EmbedConst hb hT (norm_nonneg u)
      ((norm_partialTCLM_le _).trans (norm_partialYCLM_le u)) z,
    norm_rectHolderEmbed_le_c2EmbedConst hb hT (norm_nonneg u)
      ((norm_partialTCLM_le _).trans (norm_partialTCLM_le u)) z⟩

end Papers.arxiv_2103_10431

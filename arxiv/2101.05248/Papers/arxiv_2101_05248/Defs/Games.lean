module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2101_05248.Defs.Sigmoid

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hidden Convex-Concave Games, Bilinear Games, and GDA Dynamics

Separable block-operator Hidden Convex-Concave (HCC) games, Hidden Bilinear
Zero-Sum Games, partial derivatives, GDA vector fields, blockwise gradient
chain rules, and `C¹` / locally Lipschitz regularity.

## Main declarations

* **PiLp Block Calculus**:
  `contDiff_piLp_toLp`, `hasDerivWithinAt_piLp_iff`.
* **Hidden Games & GDA Dynamics**:
  `MinParam`, `MaxParam`, `HiddenGame`,
  `partialMin`, `partialMax`,
  `HiddenGame.evalMin`, `HiddenGame.evalMax`,
  `HiddenGame.payoff`, `HiddenGame.gdaMinVec`,
  `HiddenGame.gdaMaxVec`, `HiddenGame.gdaVec`,
  `HiddenGame.contDiff_evalMin`,
  `HiddenGame.contDiff_evalMax`,
  `HiddenGame.contDiff_payoff`,
  `HiddenGame.contDiff_gdaMinVec`,
  `HiddenGame.contDiff_gdaMaxVec`,
  `HiddenGame.contDiff_gdaVec`,
  `HiddenGame.locallyLipschitz_gdaVec`,
  `HiddenGame.locallyLipschitzOn_gdaVec`,
  `HiddenGame.hasDerivWithinAt_gdaVec_iff`,
  `HiddenGame.gradient_payoff_min`,
  `HiddenGame.partial_theta_payoff`,
  `HiddenGame.gradient_payoff_max`,
  `HiddenGame.partial_phi_payoff`,
  `HiddenGame.gdaMinVec_eq_neg_gradient`,
  `HiddenGame.gdaMaxVec_eq_gradient`.
* **Hidden Bilinear Games**:
  `bilinearPayoff`, `contDiff_bilinearPayoff`,
  `isConvexConcave_bilinearPayoff`, `bilinearHiddenGame`,
  `HiddenBilinearGame`, `HiddenBilinearGame.payoff`,
  `HiddenBilinearGame.contDiff_payoff`,
  `HiddenBilinearGame.ofSeparable`,
  `HiddenBilinearGame.payoff_ofSeparable_eq`.

## Source correspondence

Anchored to `arXiv:2101.05248v1`:

* GDA dynamics (`contents/preliminaries.tex`):
  `HiddenGame`, `HiddenGame.gdaMinVec`,
  `HiddenGame.gdaMaxVec`, `HiddenGame.gdaVec`.
* Appendix D.3 (`appendix/RockPaperScissor.tex`):
  `HiddenBilinearGame`, `bilinearHiddenGame`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2101_05248

section PiLpCalculusHelpers

private noncomputable def piLpSingleCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℝ (β i)]
    (i : ι) : β i →L[ℝ] PiLp 2 β where
  toFun x := PiLp.single 2 i x
  map_add' _ _ := PiLp.single_add 2 i
  map_smul' c x := by
    ext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  cont := Isometry.continuous <| isometry_iff_dist_eq.mpr fun x y ↦ by
    simp only [dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single]

private lemma piLpSingleCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℝ (β i)]
    (i : ι) (x : β i) : piLpSingleCLM β i x = PiLp.single 2 i x :=
  rfl

private lemma piLp_eq_sum_singleCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℝ (β i)]
    (x : PiLp 2 β) : x = ∑ i : ι, piLpSingleCLM β i (x i) := by
  ext j
  rw [PiLp.toLp_apply, WithLp.ofLp_sum]
  simp [piLpSingleCLM_apply]

private lemma piLp_toLp_eq_sum_singleCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℝ (β i)]
    (v : ∀ i, β i) : WithLp.toLp 2 v = ∑ i : ι, piLpSingleCLM β i (v i) :=
  piLp_eq_sum_singleCLM (WithLp.toLp 2 v)

/-- A map into `PiLp 2 β` is `C^n` whenever each coordinate map is `C^n`. -/
theorem contDiff_piLp_toLp {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℝ (β i)]
    {n : WithTop ℕ∞} {F : ∀ i, E → β i} (hF : ∀ i, ContDiff ℝ n (F i)) :
    ContDiff ℝ n (fun x ↦ WithLp.toLp 2 (fun i ↦ F i x)) := by
  classical
  have heq : (fun x ↦ WithLp.toLp 2 (fun i ↦ F i x)) =
      fun x ↦ ∑ i : ι, piLpSingleCLM β i (F i x) :=
    funext fun x ↦ piLp_toLp_eq_sum_singleCLM (fun i ↦ F i x)
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (piLpSingleCLM β i).contDiff.comp (hF i)

private lemma hasFDerivAt_piLp_toLp {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℝ (β i)]
    {F : ∀ i, E → β i} {F' : ∀ i, E →L[ℝ] β i} {x : E}
    (hF : ∀ i, HasFDerivAt (F i) (F' i) x) :
    HasFDerivAt (fun y ↦ WithLp.toLp 2 (fun i ↦ F i y))
      (∑ i : ι, (piLpSingleCLM β i).comp (F' i)) x := by
  have heq : (fun y ↦ WithLp.toLp 2 (fun i ↦ F i y)) =
      fun y ↦ ∑ i : ι, piLpSingleCLM β i (F i y) :=
    funext fun y ↦ piLp_toLp_eq_sum_singleCLM (fun i ↦ F i y)
  rw [heq]
  exact HasFDerivAt.fun_sum fun i _ ↦ (piLpSingleCLM β i).hasFDerivAt.comp x (hF i)

/-- A curve into `PiLp 2 β` over `Fin N` has derivative `d` within `s` at `t` iff each coordinate
has derivative `d i` within `s` at `t`. -/
theorem hasDerivWithinAt_piLp_iff {N : ℕ}
    {β : Fin N → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℝ (β i)]
    {γ : ℝ → PiLp 2 β} {d : PiLp 2 β} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt γ d s t ↔ ∀ i, HasDerivWithinAt (fun u ↦ γ u i) (d i) s t := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, PiLp.proj_apply] using
      (PiLp.proj 2 β i).hasFDerivAt.comp_hasDerivWithinAt t h
  · have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (A := fun i u ↦ piLpSingleCLM β i (γ u i)) (A' := fun i ↦ piLpSingleCLM β i (d i))
      fun i _ ↦ (piLpSingleCLM β i).hasFDerivAt.comp_hasDerivWithinAt t (h i)
    have hcongr : (fun u ↦ ∑ i : Fin N, piLpSingleCLM β i (γ u i)) = γ :=
      funext fun u ↦ (piLp_eq_sum_singleCLM (γ u)).symm
    rw [hcongr, ← piLp_eq_sum_singleCLM d] at hsum
    exact hsum

private lemma gradient_comp_piLp_blocks {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℝ (β i)]
    [∀ i, CompleteSpace (β i)]
    {h_block : ∀ i, β i → ℝ} {L_slice : EuclideanSpace ℝ ι → ℝ} (θ : PiLp 2 β)
    (h_diff : ∀ i, DifferentiableAt ℝ (h_block i) (θ i))
    (hL_diff : DifferentiableAt ℝ L_slice (WithLp.toLp 2 (fun i ↦ h_block i (θ i)))) :
    gradient (fun θ' : PiLp 2 β ↦ L_slice (WithLp.toLp 2 (fun i ↦ h_block i (θ' i)))) θ =
      WithLp.toLp 2 (fun i ↦
        gradient L_slice (WithLp.toLp 2 (fun k ↦ h_block k (θ k))) i •
          gradient (h_block i) (θ i)) := by
  classical
  let x₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ h_block i (θ i))
  let gL : EuclideanSpace ℝ ι := gradient L_slice x₀
  let g : PiLp 2 β := WithLp.toLp 2 (fun i ↦ gL i • gradient (h_block i) (θ i))
  let D : PiLp 2 β →L[ℝ] EuclideanSpace ℝ ι :=
    ∑ i : ι, (piLpSingleCLM (fun _ ↦ ℝ) i).comp
      ((fderiv ℝ (h_block i) (θ i)).comp (PiLp.proj 2 β i))
  have heval : HasFDerivAt (fun θ' : PiLp 2 β ↦ WithLp.toLp 2 (fun i ↦ h_block i (θ' i))) D θ :=
    hasFDerivAt_piLp_toLp fun i ↦ (h_diff i).hasFDerivAt.comp θ (PiLp.proj 2 β i).hasFDerivAt
  have hcomp := hL_diff.hasGradientAt.hasFDerivAt.comp θ heval
  have hdual_L : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) gL = innerSL ℝ gL := by
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hdual_g : InnerProductSpace.toDual ℝ (PiLp 2 β) g = innerSL ℝ g := by
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hlin : (innerSL ℝ gL).comp D = innerSL ℝ g := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, D, sum_apply,
      piLpSingleCLM_apply, PiLp.proj_apply]
    rw [inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ⟪gL, PiLp.single 2 i (fderiv ℝ (h_block i) (θ i) (h i))⟫_ℝ =
        gL i * fderiv ℝ (h_block i) (θ i) (h i) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [RCLike.inner_apply, mul_comm]
      · intro k _ hk
        rw [PiLp.single_eq_of_ne 2 hk]
        simp
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hi, ← inner_gradient_left]
    simp only [g, inner_smul_left, RCLike.conj_to_real]
  have hgrad : HasGradientAt
      (fun θ' : PiLp 2 β ↦ L_slice (WithLp.toLp 2 (fun i ↦ h_block i (θ' i)))) g θ := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual_g, ← hlin, ← hdual_L]
    exact hcomp
  exact hgrad.gradient

end PiLpCalculusHelpers

section HiddenGameDefs

/-- Block-Euclidean parameter space for the minimizing player: `ℓ₂` product of `Fin N` blocks of
dimensions `n₁ i`. -/
abbrev MinParam {N : ℕ} (n₁ : Fin N → ℕ) :=
  PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (n₁ i)))

/-- Block-Euclidean parameter space for the maximizing player: `ℓ₂` product of `Fin M` blocks of
dimensions `m₁ j`. -/
abbrev MaxParam {M : ℕ} (m₁ : Fin M → ℕ) :=
  PiLp 2 (fun j : Fin M ↦ EuclideanSpace ℝ (Fin (m₁ j)))

/-- A separable block-operator **Hidden Convex-Concave (HCC) game** with `N` minimizing blocks of
dimensions `n₁ i`, `M` maximizing blocks of dimensions `m₁ j`, `C²` block operators `f i` and
`g j`, and a `C²` convex-concave utility `L`. -/
@[ext]
structure HiddenGame (N M : ℕ) (n₁ : Fin N → ℕ) (m₁ : Fin M → ℕ) where
  /-- Block operator functions for the minimizing player. -/
  f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n₁ i)) → ℝ
  /-- Block operator functions for the maximizing player. -/
  g : ∀ j : Fin M, EuclideanSpace ℝ (Fin (m₁ j)) → ℝ
  /-- Convex-concave utility function in the operator outputs. -/
  L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ
  /-- Each minimizing block operator `f i` is `C²`. -/
  fContDiff : ∀ i, ContDiff ℝ 2 (f i)
  /-- Each maximizing block operator `g j` is `C²`. -/
  gContDiff : ∀ j, ContDiff ℝ 2 (g j)
  /-- The utility `L` is jointly `C²`. -/
  LContDiff : ContDiff ℝ 2 (Function.uncurry L)
  /-- The utility `L` is convex-concave on `EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)`. -/
  LConvexConcave : IsConvexConcave L

/-- Partial derivative `∂L / ∂xᵢ` of `L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ`
at `(x, y)` in coordinate `i : Fin N`. -/
noncomputable def partialMin {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) (i : Fin N) : ℝ :=
  gradient (fun u ↦ L u y) x i

/-- Defining equality for `partialMin`. -/
theorem partialMin_def {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    partialMin L x y i = gradient (fun u ↦ L u y) x i :=
  rfl

@[simp, grind =]
theorem partialMin_apply {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    partialMin L x y i = gradient (fun u ↦ L u y) x i :=
  rfl

/-- Partial derivative `∂L / ∂yⱼ` of `L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ`
at `(x, y)` in coordinate `j : Fin M`. -/
noncomputable def partialMax {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) (j : Fin M) : ℝ :=
  gradient (fun v ↦ L x v) y j

/-- Defining equality for `partialMax`. -/
theorem partialMax_def {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    partialMax L x y j = gradient (fun v ↦ L x v) y j :=
  rfl

@[simp, grind =]
theorem partialMax_apply {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    partialMax L x y j = gradient (fun v ↦ L x v) y j :=
  rfl

/-- Expression of `partialMin L x y i` as the directional Fréchet derivative of
`Function.uncurry L` along `(EuclideanSpace.single i 1, 0)`. -/
theorem partialMin_eq_fderiv_uncurry {N M : ℕ}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin M)}
    (hL : DifferentiableAt ℝ (Function.uncurry L) (x, y)) (i : Fin N) :
    partialMin L x y i =
      fderiv ℝ (Function.uncurry L) (x, y) (EuclideanSpace.single i 1, 0) := by
  have hmap : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ (u, y))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hL' : HasFDerivAt (Function.uncurry L) (fderiv ℝ (Function.uncurry L) (x, y))
      ((fun u ↦ (u, y)) x) :=
    hL.hasFDerivAt
  have hcomp := hL'.comp x hmap
  have hf : fderiv ℝ (fun u ↦ L u y) x =
      (fderiv ℝ (Function.uncurry L) (x, y)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))) :=
    hcomp.fderiv
  have hin : partialMin L x y i =
      ⟪gradient (fun u ↦ L u y) x, EuclideanSpace.single i 1⟫_ℝ := by
    rw [partialMin_apply, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
      star_trivial]
  rw [hin, inner_gradient_left, hf, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]

/-- Expression of `partialMax L x y j` as the directional Fréchet derivative of
`Function.uncurry L` along `(0, EuclideanSpace.single j 1)`. -/
theorem partialMax_eq_fderiv_uncurry {N M : ℕ}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {y : EuclideanSpace ℝ (Fin M)}
    (hL : DifferentiableAt ℝ (Function.uncurry L) (x, y)) (j : Fin M) :
    partialMax L x y j =
      fderiv ℝ (Function.uncurry L) (x, y) (0, EuclideanSpace.single j 1) := by
  have hmap : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin M) ↦ (x, v))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hL' : HasFDerivAt (Function.uncurry L) (fderiv ℝ (Function.uncurry L) (x, y))
      ((fun v ↦ (x, v)) y) :=
    hL.hasFDerivAt
  have hcomp := hL'.comp y hmap
  have hf : fderiv ℝ (fun v ↦ L x v) y =
      (fderiv ℝ (Function.uncurry L) (x, y)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))) :=
    hcomp.fderiv
  have hin : partialMax L x y j =
      ⟪gradient (fun v ↦ L x v) y, EuclideanSpace.single j 1⟫_ℝ := by
    rw [partialMax_apply, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
      star_trivial]
  rw [hin, inner_gradient_left, hf, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]

/-- Joint `C¹` regularity of `(x, y) ↦ partialMin L x y i` when `L` is jointly `C²`. -/
theorem contDiff_partialMin {N M : ℕ}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hL : ContDiff ℝ 2 (Function.uncurry L)) (i : Fin N) :
    ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ partialMin L p.1 p.2 i) := by
  have hdiff : ∀ p, DifferentiableAt ℝ (Function.uncurry L) p := fun p ↦
    hL.differentiable (by decide) p
  have heq : (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      partialMin L p.1 p.2 i) =
      fun p ↦ fderiv ℝ (Function.uncurry L) p (EuclideanSpace.single i 1, 0) :=
    funext fun p ↦ partialMin_eq_fderiv_uncurry (hdiff p) i
  rw [heq]
  exact (hL.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

/-- Joint `C¹` regularity of `(x, y) ↦ partialMax L x y j` when `L` is jointly `C²`. -/
theorem contDiff_partialMax {N M : ℕ}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hL : ContDiff ℝ 2 (Function.uncurry L)) (j : Fin M) :
    ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ partialMax L p.1 p.2 j) := by
  have hdiff : ∀ p, DifferentiableAt ℝ (Function.uncurry L) p := fun p ↦
    hL.differentiable (by decide) p
  have heq : (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      partialMax L p.1 p.2 j) =
      fun p ↦ fderiv ℝ (Function.uncurry L) p (0, EuclideanSpace.single j 1) :=
    funext fun p ↦ partialMax_eq_fderiv_uncurry (hdiff p) j
  rw [heq]
  exact (hL.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

namespace HiddenGame

variable {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ} (G : HiddenGame N M n₁ m₁)

/-- Minimizing player's aggregated operator vector `F(θ) ∈ EuclideanSpace ℝ (Fin N)`. -/
def evalMin (θ : MinParam n₁) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ G.f i (θ i))

/-- Defining equality for `HiddenGame.evalMin`. -/
theorem evalMin_def (θ : MinParam n₁) :
    G.evalMin θ = WithLp.toLp 2 (fun i ↦ G.f i (θ i)) :=
  rfl

@[simp, grind =]
theorem evalMin_apply (θ : MinParam n₁) (i : Fin N) :
    G.evalMin θ i = G.f i (θ i) :=
  rfl

/-- Maximizing player's aggregated operator vector `G(φ) ∈ EuclideanSpace ℝ (Fin M)`. -/
def evalMax (φ : MaxParam m₁) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun j ↦ G.g j (φ j))

/-- Defining equality for `HiddenGame.evalMax`. -/
theorem evalMax_def (φ : MaxParam m₁) :
    G.evalMax φ = WithLp.toLp 2 (fun j ↦ G.g j (φ j)) :=
  rfl

@[simp, grind =]
theorem evalMax_apply (φ : MaxParam m₁) (j : Fin M) :
    G.evalMax φ j = G.g j (φ j) :=
  rfl

/-- Total payoff `L (F θ) (G φ)` in parameter space. -/
def payoff (θ : MinParam n₁) (φ : MaxParam m₁) : ℝ :=
  G.L (G.evalMin θ) (G.evalMax φ)

/-- Defining equality for `HiddenGame.payoff`. -/
theorem payoff_def (θ : MinParam n₁) (φ : MaxParam m₁) :
    G.payoff θ φ = G.L (G.evalMin θ) (G.evalMax φ) :=
  rfl

@[simp, grind =]
theorem payoff_apply (θ : MinParam n₁) (φ : MaxParam m₁) :
    G.payoff θ φ = G.L (G.evalMin θ) (G.evalMax φ) :=
  rfl

/-- Minimizing player's GDA vector field component:
`θ_i ↦ -(∂L / ∂x_i)(F θ, G φ) • ∇f_i(θ_i)`. -/
noncomputable def gdaMinVec (θ : MinParam n₁) (φ : MaxParam m₁) : MinParam n₁ :=
  WithLp.toLp 2 (fun i ↦
    -(partialMin G.L (G.evalMin θ) (G.evalMax φ) i) • gradient (G.f i) (θ i))

/-- Defining equality for `HiddenGame.gdaMinVec`. -/
theorem gdaMinVec_def (θ : MinParam n₁) (φ : MaxParam m₁) :
    G.gdaMinVec θ φ = WithLp.toLp 2 (fun i ↦
      -(partialMin G.L (G.evalMin θ) (G.evalMax φ) i) • gradient (G.f i) (θ i)) :=
  rfl

@[simp, grind =]
theorem gdaMinVec_apply (θ : MinParam n₁) (φ : MaxParam m₁) (i : Fin N) :
    G.gdaMinVec θ φ i =
      -(partialMin G.L (G.evalMin θ) (G.evalMax φ) i) • gradient (G.f i) (θ i) :=
  rfl

/-- Maximizing player's GDA vector field component:
`φ_j ↦ (∂L / ∂y_j)(F θ, G φ) • ∇g_j(φ_j)`. -/
noncomputable def gdaMaxVec (θ : MinParam n₁) (φ : MaxParam m₁) : MaxParam m₁ :=
  WithLp.toLp 2 (fun j ↦
    (partialMax G.L (G.evalMin θ) (G.evalMax φ) j) • gradient (G.g j) (φ j))

/-- Defining equality for `HiddenGame.gdaMaxVec`. -/
theorem gdaMaxVec_def (θ : MinParam n₁) (φ : MaxParam m₁) :
    G.gdaMaxVec θ φ = WithLp.toLp 2 (fun j ↦
      (partialMax G.L (G.evalMin θ) (G.evalMax φ) j) • gradient (G.g j) (φ j)) :=
  rfl

@[simp, grind =]
theorem gdaMaxVec_apply (θ : MinParam n₁) (φ : MaxParam m₁) (j : Fin M) :
    G.gdaMaxVec θ φ j =
      (partialMax G.L (G.evalMin θ) (G.evalMax φ) j) • gradient (G.g j) (φ j) :=
  rfl

/-- Joint GDA vector field `(gdaMinVec θ φ, gdaMaxVec θ φ)` on `MinParam n₁ × MaxParam m₁`. -/
noncomputable def gdaVec (p : MinParam n₁ × MaxParam m₁) : MinParam n₁ × MaxParam m₁ :=
  (G.gdaMinVec p.1 p.2, G.gdaMaxVec p.1 p.2)

/-- Defining equality for `HiddenGame.gdaVec`. -/
theorem gdaVec_def (p : MinParam n₁ × MaxParam m₁) :
    G.gdaVec p = (G.gdaMinVec p.1 p.2, G.gdaMaxVec p.1 p.2) :=
  rfl

@[simp, grind =]
theorem gdaVec_apply (p : MinParam n₁ × MaxParam m₁) :
    G.gdaVec p = (G.gdaMinVec p.1 p.2, G.gdaMaxVec p.1 p.2) :=
  rfl

/-- `G.evalMin` is `C²` on `MinParam n₁`. -/
theorem contDiff_evalMin : ContDiff ℝ 2 G.evalMin :=
  contDiff_piLp_toLp fun i ↦
    (G.fContDiff i).comp (PiLp.proj (𝕜 := ℝ) 2 (fun k ↦ EuclideanSpace ℝ (Fin (n₁ k))) i).contDiff

/-- `G.evalMax` is `C²` on `MaxParam m₁`. -/
theorem contDiff_evalMax : ContDiff ℝ 2 G.evalMax :=
  contDiff_piLp_toLp fun j ↦
    (G.gContDiff j).comp (PiLp.proj (𝕜 := ℝ) 2 (fun k ↦ EuclideanSpace ℝ (Fin (m₁ k))) j).contDiff

/-- Joint `C²` regularity of `payoff` on `MinParam n₁ × MaxParam m₁`. -/
theorem contDiff_payoff :
    ContDiff ℝ 2 (fun p : MinParam n₁ × MaxParam m₁ ↦ G.payoff p.1 p.2) :=
  G.LContDiff.comp
    ((G.contDiff_evalMin.comp contDiff_fst).prodMk (G.contDiff_evalMax.comp contDiff_snd))

/-- Joint `C¹` regularity of `G.gdaMinVec`. -/
theorem contDiff_gdaMinVec :
    ContDiff ℝ 1 (fun p : MinParam n₁ × MaxParam m₁ ↦ G.gdaMinVec p.1 p.2) := by
  refine contDiff_piLp_toLp fun i ↦ ?_
  have hpart : ContDiff ℝ 1 (fun p : MinParam n₁ × MaxParam m₁ ↦
      -(partialMin G.L (G.evalMin p.1) (G.evalMax p.2) i)) :=
    ((contDiff_partialMin G.LContDiff i).comp
      ((G.contDiff_evalMin.of_le (by decide)).comp contDiff_fst |>.prodMk
        ((G.contDiff_evalMax.of_le (by decide)).comp contDiff_snd))).neg
  have hgrad : ContDiff ℝ 1 (fun p : MinParam n₁ × MaxParam m₁ ↦
      gradient (G.f i) (p.1 i)) :=
    ((G.fContDiff i).gradient_right (m := 1) le_rfl).comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun k ↦ EuclideanSpace ℝ (Fin (n₁ k))) i).contDiff.comp contDiff_fst)
  exact hpart.smul hgrad

/-- Joint `C¹` regularity of `G.gdaMaxVec`. -/
theorem contDiff_gdaMaxVec :
    ContDiff ℝ 1 (fun p : MinParam n₁ × MaxParam m₁ ↦ G.gdaMaxVec p.1 p.2) := by
  refine contDiff_piLp_toLp fun j ↦ ?_
  have hpart : ContDiff ℝ 1 (fun p : MinParam n₁ × MaxParam m₁ ↦
      partialMax G.L (G.evalMin p.1) (G.evalMax p.2) j) :=
    (contDiff_partialMax G.LContDiff j).comp
      ((G.contDiff_evalMin.of_le (by decide)).comp contDiff_fst |>.prodMk
        ((G.contDiff_evalMax.of_le (by decide)).comp contDiff_snd))
  have hgrad : ContDiff ℝ 1 (fun p : MinParam n₁ × MaxParam m₁ ↦
      gradient (G.g j) (p.2 j)) :=
    ((G.gContDiff j).gradient_right (m := 1) le_rfl).comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun k ↦ EuclideanSpace ℝ (Fin (m₁ k))) j).contDiff.comp contDiff_snd)
  exact hpart.smul hgrad

/-- The GDA vector field `G.gdaVec` is `C¹` on `MinParam n₁ × MaxParam m₁`. -/
theorem contDiff_gdaVec : ContDiff ℝ 1 G.gdaVec :=
  G.contDiff_gdaMinVec.prodMk G.contDiff_gdaMaxVec

/-- The GDA vector field `G.gdaVec` is locally Lipschitz on `MinParam n₁ × MaxParam m₁`. -/
theorem locallyLipschitz_gdaVec : LocallyLipschitz G.gdaVec :=
  G.contDiff_gdaVec.locallyLipschitz

/-- `G.gdaVec` is locally Lipschitz on any subset `Ω`. -/
theorem locallyLipschitzOn_gdaVec (Ω : Set (MinParam n₁ × MaxParam m₁)) :
    LocallyLipschitzOn Ω G.gdaVec :=
  G.locallyLipschitz_gdaVec.locallyLipschitzOn

/-- Equivalence between `HasDerivWithinAt` for the joint GDA curve `(θ, φ)` and blockwise
`HasDerivWithinAt` for each `θ_i` and `φ_j`. -/
theorem hasDerivWithinAt_gdaVec_iff {θ : ℝ → MinParam n₁} {φ : ℝ → MaxParam m₁}
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun u ↦ (θ u, φ u)) (G.gdaVec (θ t, φ t)) s t ↔
      (∀ i, HasDerivWithinAt (fun u ↦ θ u i) (G.gdaMinVec (θ t) (φ t) i) s t) ∧
        (∀ j, HasDerivWithinAt (fun u ↦ φ u j) (G.gdaMaxVec (θ t) (φ t) j) s t) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hθ, hφ⟩ ↦ ?_⟩
  · exact (hasDerivWithinAt_piLp_iff.mp
      ((ContinuousLinearMap.fst ℝ (MinParam n₁) (MaxParam m₁)).hasFDerivAt.comp_hasDerivWithinAt
        t h))
  · exact (hasDerivWithinAt_piLp_iff.mp
      ((ContinuousLinearMap.snd ℝ (MinParam n₁) (MaxParam m₁)).hasFDerivAt.comp_hasDerivWithinAt
        t h))
  · exact (hasDerivWithinAt_piLp_iff.mpr hθ).prodMk (hasDerivWithinAt_piLp_iff.mpr hφ)

/-- Chain rule for the gradient of `θ ↦ G.payoff θ φ` with respect to the minimizing parameter. -/
theorem gradient_payoff_min (θ : MinParam n₁) (φ : MaxParam m₁) :
    gradient (fun θ' ↦ G.payoff θ' φ) θ =
      WithLp.toLp 2 (fun i ↦
        partialMin G.L (G.evalMin θ) (G.evalMax φ) i • gradient (G.f i) (θ i)) :=
  gradient_comp_piLp_blocks θ
    (fun i ↦ (G.fContDiff i).differentiable (by decide) (θ i))
    (((G.LContDiff.differentiable (by decide)).differentiableAt).comp (G.evalMin θ)
      (differentiableAt_id.prodMk (differentiableAt_const _)))

/-- Blockwise gradient chain rule: `(∇_θ payoff)(θ, φ)ᵢ = (∂L / ∂fᵢ) • ∇fᵢ(θᵢ)`. -/
theorem partial_theta_payoff (θ : MinParam n₁) (φ : MaxParam m₁) (i : Fin N) :
    gradient (fun θ' ↦ G.payoff θ' φ) θ i =
      partialMin G.L (G.evalMin θ) (G.evalMax φ) i • gradient (G.f i) (θ i) := by
  rw [G.gradient_payoff_min θ φ, PiLp.toLp_apply]

/-- Chain rule for the gradient of `φ ↦ G.payoff θ φ` with respect to the maximizing parameter. -/
theorem gradient_payoff_max (θ : MinParam n₁) (φ : MaxParam m₁) :
    gradient (fun φ' ↦ G.payoff θ φ') φ =
      WithLp.toLp 2 (fun j ↦
        partialMax G.L (G.evalMin θ) (G.evalMax φ) j • gradient (G.g j) (φ j)) :=
  gradient_comp_piLp_blocks φ
    (fun j ↦ (G.gContDiff j).differentiable (by decide) (φ j))
    (((G.LContDiff.differentiable (by decide)).differentiableAt).comp (G.evalMax φ)
      ((differentiableAt_const _).prodMk differentiableAt_id))

/-- Blockwise gradient chain rule: `(∇_φ payoff)(θ, φ)ⱼ = (∂L / ∂gⱼ) • ∇gⱼ(φⱼ)`. -/
theorem partial_phi_payoff (θ : MinParam n₁) (φ : MaxParam m₁) (j : Fin M) :
    gradient (fun φ' ↦ G.payoff θ φ') φ j =
      partialMax G.L (G.evalMin θ) (G.evalMax φ) j • gradient (G.g j) (φ j) := by
  rw [G.gradient_payoff_max θ φ, PiLp.toLp_apply]

/-- `G.gdaMinVec θ φ` equals `-∇_θ (G.payoff · φ) θ`. -/
theorem gdaMinVec_eq_neg_gradient (θ : MinParam n₁) (φ : MaxParam m₁) :
    G.gdaMinVec θ φ = -gradient (fun θ' ↦ G.payoff θ' φ) θ := by
  ext i
  rw [PiLp.neg_apply, G.partial_theta_payoff θ φ i, gdaMinVec_apply, neg_smul]

/-- `G.gdaMaxVec θ φ` equals `∇_φ (G.payoff θ ·) φ`. -/
theorem gdaMaxVec_eq_gradient (θ : MinParam n₁) (φ : MaxParam m₁) :
    G.gdaMaxVec θ φ = gradient (fun φ' ↦ G.payoff θ φ') φ := by
  ext j
  rw [G.partial_phi_payoff θ φ j, gdaMaxVec_apply]

end HiddenGame

end HiddenGameDefs

section HiddenBilinear

/-- Bilinear zero-sum payoff `(x, y) ↦ x ⬝ᵥ (U *ᵥ y)` on `EuclideanSpace ℝ`. -/
def bilinearPayoff {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  dotProduct x.ofLp (U *ᵥ y.ofLp)

/-- Defining equality for `bilinearPayoff`. -/
theorem bilinearPayoff_def {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    bilinearPayoff U x y = dotProduct x.ofLp (U *ᵥ y.ofLp) :=
  rfl

@[simp, grind =]
theorem bilinearPayoff_apply {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    bilinearPayoff U x y = dotProduct x.ofLp (U *ᵥ y.ofLp) :=
  rfl

/-- `bilinearPayoff U` is jointly `C^n` for every order `n` (being continuous bilinear). -/
theorem contDiff_bilinearPayoff {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (bilinearPayoff U)) := by
  have heq : Function.uncurry (bilinearPayoff U) =
      fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        ∑ i : Fin N, ∑ j : Fin M, p.1 i * U i j * p.2 j := by
    ext ⟨x, y⟩
    simp only [Function.uncurry_apply_pair, bilinearPayoff_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  have hp1 : ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ p.1 i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).contDiff.comp contDiff_fst
  have hp2 : ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦ p.2 j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).contDiff.comp contDiff_snd
  exact (hp1.mul contDiff_const).mul hp2

/-- Every matrix bilinear payoff `bilinearPayoff U` is convex-concave on `Set.univ ×ˢ Set.univ`. -/
theorem isConvexConcave_bilinearPayoff {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℝ) :
    IsConvexConcave (bilinearPayoff U) := by
  refine ⟨fun y ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩,
    fun x ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ _ ↦ ?_⟩⟩
  · apply le_of_eq
    simp only [bilinearPayoff_apply, WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
  · apply le_of_eq
    simp only [bilinearPayoff_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Construct a separable `HiddenGame` with bilinear payoff `bilinearPayoff U`. -/
def bilinearHiddenGame {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (U : Matrix (Fin N) (Fin M) ℝ)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n₁ i)) → ℝ)
    (g : ∀ j : Fin M, EuclideanSpace ℝ (Fin (m₁ j)) → ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ j, ContDiff ℝ 2 (g j)) :
    HiddenGame N M n₁ m₁ where
  f := f
  g := g
  L := bilinearPayoff U
  fContDiff := hf
  gContDiff := hg
  LContDiff := contDiff_bilinearPayoff U
  LConvexConcave := isConvexConcave_bilinearPayoff U

/-- A **hidden bilinear zero-sum game** with `C²` feature maps
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)`,
`G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M)`, and payoff matrix
`U : Matrix (Fin N) (Fin M) ℝ`. -/
@[ext]
structure HiddenBilinearGame (n m N M : ℕ) where
  /-- Feature map for the minimizing player. -/
  F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)
  /-- Feature map for the maximizing player. -/
  G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M)
  /-- Bilinear payoff matrix. -/
  U : Matrix (Fin N) (Fin M) ℝ
  /-- The feature map `F` is `C²`. -/
  FContDiff : ContDiff ℝ 2 F
  /-- The feature map `G` is `C²`. -/
  GContDiff : ContDiff ℝ 2 G

namespace HiddenBilinearGame

/-- Parameter-space payoff `dotProduct (B.F θ).ofLp (B.U *ᵥ (B.G φ).ofLp)` of a hidden bilinear
zero-sum game. -/
def payoff {n m N M : ℕ} (B : HiddenBilinearGame n m N M)
    (θ : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  bilinearPayoff B.U (B.F θ) (B.G φ)

/-- Defining equality for `HiddenBilinearGame.payoff`. -/
theorem payoff_def {n m N M : ℕ} (B : HiddenBilinearGame n m N M)
    (θ : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin m)) :
    B.payoff θ φ = dotProduct (B.F θ).ofLp (B.U *ᵥ (B.G φ).ofLp) :=
  rfl

@[simp, grind =]
theorem payoff_apply {n m N M : ℕ} (B : HiddenBilinearGame n m N M)
    (θ : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin m)) :
    B.payoff θ φ = dotProduct (B.F θ).ofLp (B.U *ᵥ (B.G φ).ofLp) :=
  rfl

/-- The parameter-space payoff of a `HiddenBilinearGame` is jointly `C²`. -/
theorem contDiff_payoff {n m N M : ℕ} (B : HiddenBilinearGame n m N M) :
    ContDiff ℝ 2 (Function.uncurry B.payoff) :=
  (contDiff_bilinearPayoff B.U).comp
    ((B.FContDiff.comp contDiff_fst).prodMk (B.GContDiff.comp contDiff_snd))

/-- Construct a separable `HiddenBilinearGame N M N M` from scalar coordinate activations `f`, `g`
and payoff matrix `U`, matching `bilinearHiddenGame U`. -/
def ofSeparable {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℝ)
    (f : Fin N → ℝ → ℝ) (g : Fin M → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ j, ContDiff ℝ 2 (g j)) :
    HiddenBilinearGame N M N M where
  F x := WithLp.toLp 2 (fun i ↦ f i (x i))
  G y := WithLp.toLp 2 (fun j ↦ g j (y j))
  U := U
  FContDiff := contDiff_piLp_toLp fun i ↦
    (hf i).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).contDiff
  GContDiff := contDiff_piLp_toLp fun j ↦
    (hg j).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).contDiff

/-- Payoff of a separable `HiddenBilinearGame` agrees with the corresponding
`bilinearHiddenGame`. -/
theorem payoff_ofSeparable_eq {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℝ)
    (f : Fin N → ℝ → ℝ) (g : Fin M → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ j, ContDiff ℝ 2 (g j))
    (θ : MinParam (fun _ : Fin N ↦ 1)) (φ : MaxParam (fun _ : Fin M ↦ 1)) :
    (ofSeparable U f g hf hg).payoff
        (WithLp.toLp 2 (fun i ↦ θ i 0)) (WithLp.toLp 2 (fun j ↦ φ j 0)) =
      (bilinearHiddenGame U (fun i x ↦ f i (x 0)) (fun j y ↦ g j (y 0))
        (fun i ↦ (hf i).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff)
        (fun j ↦ (hg j).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff)).payoff
        θ φ :=
  rfl

end HiddenBilinearGame

end HiddenBilinear

end Papers.arxiv_2101_05248

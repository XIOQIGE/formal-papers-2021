module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Burger, "Variational Regularization in Inverse Problems and Machine Learning",
arXiv:2112.04591 (v1), https://arxiv.org/abs/2112.04591. Original paper copyright (c) 2021
Martin Burger, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Normed.Module.WeakDual.Metric

/-!
# Variational Regularization: Functionals, Bregman Distances, and Optimality

This module formalizes the foundational setup, variational functionals, generalized and symmetric
Bregman distances, subdifferential optimality conditions, predual regularity, and output
uniqueness from Section 3.1 of Martin Burger, *"Variational Regularization in Inverse Problems and
Machine Learning"* (`arXiv:2112.04591v1`, `main.tex`,
lines 305--355):

1. **Predual Fenchel conjugates, adjoints, and weak-star compactness**: the Legendre--Fenchel
   conjugate $J(u) = \sup_{w \in \mathcal{W}} (\langle u, w \rangle - H(w))$ on
   $\mathcal{U} = \mathrm{StrongDual}\;\mathbb{R}\;\mathcal{W}$
   (`Papers.arxiv_2112_04591.fenchelConjugatePredual`), convexity of its epigraph, weak-star
   lower semicontinuity, adjoint operators from a predual
   (`Papers.arxiv_2112_04591.adjointFromPredual`) and into the dual
   (`Papers.arxiv_2112_04591.hilbertBanachAdjoint`), and weak-star sequential compactness on
   bounded sets (`Papers.arxiv_2112_04591.exists_weakStar_subseq_of_bounded`,
   `Papers.arxiv_2112_04591.metrizableSpace_weakDual_of_isBounded_of_separableSpace`).
2. **Tikhonov functionals and Bregman distances**: the quadratic Tikhonov functional
   $D_\alpha(u) = \frac{1}{2}\|Fu - v\|^2 + \alpha J(u)$
   (`Papers.arxiv_2112_04591.tikhonovFunctional`, Eq. (3.1)), its rescaled form
   $E_\alpha$ (`Papers.arxiv_2112_04591.rescaledTikhonovFunctional`), the limit functionals
   $D_0$ (`Papers.arxiv_2112_04591.limitDiscrepancy`) and $E_0$
   (`Papers.arxiv_2112_04591.constrainedRegFunctional`), the regularization operator
   $\Phi_\alpha$ (`Papers.arxiv_2112_04591.tikhonovArgMin`), and generalized and symmetric
   Bregman distances (`Papers.arxiv_2112_04591.bregmanDist`,
   `Papers.arxiv_2112_04591.symBregmanDist`).
3. **Subdifferential optimality conditions and output uniqueness**: equivalence between
   $u \in \Phi_\alpha(v)$ and $F^*(Fu - v) + \alpha p = 0$ with $p \in \partial J(u)$
   (`Papers.arxiv_2112_04591.mem_tikhonovArgMin_iff_subdifferential`), predual regularity
   $p \in \mathcal{W} \hookrightarrow \mathcal{W}^{**}$
   (`Papers.arxiv_2112_04591.exists_predual_subgradient_of_mem_tikhonovArgMin`), and output
   uniqueness $\|F(u_1 - u_2)\|^2 + \alpha d_J^{p_1, p_2}(u_1, u_2) = 0$
   (`Papers.arxiv_2112_04591.symBregmanDist_eq_zero_of_mem_tikhonovArgMin`,
   `Papers.arxiv_2112_04591.eq_of_mem_tikhonovArgMin`).

## Main declarations

- `Papers.arxiv_2112_04591.fenchelConjugatePredual`,
  `Papers.arxiv_2112_04591.adjointFromPredual`, `Papers.arxiv_2112_04591.hilbertBanachAdjoint`,
  `Papers.arxiv_2112_04591.metrizableSpace_weakDual_of_isBounded_of_separableSpace`,
  `Papers.arxiv_2112_04591.exists_weakStar_subseq_of_bounded`.
- `Papers.arxiv_2112_04591.tikhonovFunctional`,
  `Papers.arxiv_2112_04591.rescaledTikhonovFunctional`,
  `Papers.arxiv_2112_04591.limitDiscrepancy`,
  `Papers.arxiv_2112_04591.constrainedRegFunctional`,
  `Papers.arxiv_2112_04591.tikhonovArgMin`, `Papers.arxiv_2112_04591.bregmanDist`,
  `Papers.arxiv_2112_04591.symBregmanDist`, `Papers.arxiv_2112_04591.bregmanDist_nonneg`,
  `Papers.arxiv_2112_04591.bregmanDist_add_bregmanDist`,
  `Papers.arxiv_2112_04591.symBregmanDist_nonneg`.
- `Papers.arxiv_2112_04591.mem_tikhonovArgMin_of_subdifferential`,
  `Papers.arxiv_2112_04591.exists_subdifferential_of_mem_tikhonovArgMin`,
  `Papers.arxiv_2112_04591.mem_tikhonovArgMin_iff_subdifferential`,
  `Papers.arxiv_2112_04591.exists_predual_subgradient_of_mem_tikhonovArgMin`,
  `Papers.arxiv_2112_04591.symBregmanDist_eq_zero_of_mem_tikhonovArgMin`,
  `Papers.arxiv_2112_04591.eq_of_mem_tikhonovArgMin`.

## Source correspondence

From `main.tex` (Section 3 and Section 3.1, lines 305--355):
- Standing Section 3 setup (lines 308--317) and Eq. (3.1):
  `fenchelConjugatePredual`, `adjointFromPredual`, `hilbertBanachAdjoint`,
  `tikhonovFunctional`, `rescaledTikhonovFunctional`, `limitDiscrepancy`,
  `constrainedRegFunctional`, `tikhonovArgMin`.
- Subdifferential optimality condition, predual regularity, generalized and symmetric Bregman
  distances, and uniqueness of $F u$ (lines 337--354):
  `bregmanDist`, `symBregmanDist`, `bregmanDist_nonneg`, `bregmanDist_add_bregmanDist`,
  `symBregmanDist_nonneg`, `mem_tikhonovArgMin_of_subdifferential`,
  `exists_subdifferential_of_mem_tikhonovArgMin`, `mem_tikhonovArgMin_iff_subdifferential`,
  `exists_predual_subgradient_of_mem_tikhonovArgMin`,
  `symBregmanDist_eq_zero_of_mem_tikhonovArgMin`, `eq_of_mem_tikhonovArgMin`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_04591

/-! ### Predual Fenchel Conjugates, Adjoints, and Weak-Star Compactness -/

section PredualAndAdjoints

/-- Legendre--Fenchel conjugate $J(u) = \sup_{w \in \mathcal{W}} (\langle u, w \rangle - H(w))$
of a real-valued functional $H : \mathcal{W} \to \mathbb{R}$ on the dual space
$\mathcal{U} = \mathrm{StrongDual}\;\mathbb{R}\;\mathcal{W}$. -/
noncomputable def fenchelConjugatePredual {𝒲 : Type*} [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (H : 𝒲 → ℝ) : StrongDual ℝ 𝒲 → EReal :=
  TauCeti.fenchelConjugate (topDualPairing ℝ 𝒲).flip (fun w : 𝒲 ↦ (H w : EReal))

/-- Definitional unfolding of `Papers.arxiv_2112_04591.fenchelConjugatePredual`. -/
lemma fenchelConjugatePredual_def {𝒲 : Type*} [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (H : 𝒲 → ℝ) :
    fenchelConjugatePredual H =
      TauCeti.fenchelConjugate (topDualPairing ℝ 𝒲).flip (fun w : 𝒲 ↦ (H w : EReal)) := rfl

/-- Pointwise supremum formula for `Papers.arxiv_2112_04591.fenchelConjugatePredual`. -/
@[simp, grind =]
lemma fenchelConjugatePredual_apply {𝒲 : Type*} [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (H : 𝒲 → ℝ) (u : StrongDual ℝ 𝒲) :
    fenchelConjugatePredual H u = ⨆ w : 𝒲, ((u w : EReal) - (H w : EReal)) :=
  TauCeti.fenchelConjugate_apply (topDualPairing ℝ 𝒲).flip (fun w : 𝒲 ↦ (H w : EReal)) u

/-- The Fenchel conjugate of a real-valued functional on $\mathcal{W}$ never takes $-\infty$. -/
theorem fenchelConjugatePredual_ne_bot {𝒲 : Type*} [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (H : 𝒲 → ℝ) (u : StrongDual ℝ 𝒲) :
    fenchelConjugatePredual H u ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (topDualPairing ℝ 𝒲).flip (x := (0 : 𝒲)) (EReal.coe_ne_top _) u

/-- The real epigraph of `Papers.arxiv_2112_04591.fenchelConjugatePredual` is convex. -/
theorem convex_epigraph_fenchelConjugatePredual {𝒲 : Type*}
    [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲] (H : 𝒲 → ℝ) :
    Convex ℝ {p : StrongDual ℝ 𝒲 × ℝ | fenchelConjugatePredual H p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate (topDualPairing ℝ 𝒲).flip (fun w : 𝒲 ↦ (H w : EReal))

/-- `Papers.arxiv_2112_04591.fenchelConjugatePredual` is weak-star lower semicontinuous on
`WeakDual ℝ 𝒲`. -/
theorem lowerSemicontinuous_fenchelConjugatePredual {𝒲 : Type*}
    [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲] (H : 𝒲 → ℝ) :
    LowerSemicontinuous
      (fun u : WeakDual ℝ 𝒲 ↦ fenchelConjugatePredual H (WeakDual.toStrongDual u)) := by
  let B : 𝒲 →ₗ[ℝ] WeakDual ℝ 𝒲 →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦
        { toFun := fun u ↦ u w
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_add' := fun w₁ w₂ ↦ by
        ext u
        exact map_add u w₁ w₂
      map_smul' := fun c w ↦ by
        ext u
        exact map_smul u c w }
  have hB : ∀ w : 𝒲, Continuous (B w) := fun w ↦ WeakDual.eval_continuous w
  have heq : (fun u : WeakDual ℝ 𝒲 ↦ fenchelConjugatePredual H (WeakDual.toStrongDual u)) =
      TauCeti.fenchelConjugate B (fun w : 𝒲 ↦ (H w : EReal)) := by
    ext u
    rw [fenchelConjugatePredual_apply, TauCeti.fenchelConjugate_apply]
    rfl
  rw [heq]
  exact TauCeti.lowerSemicontinuous_fenchelConjugate B hB (fun w : 𝒲 ↦ (H w : EReal))

/-- If $H(0) \le 0$, then $J = H^\star$ is nonnegative everywhere on $\mathcal{W}^*$. -/
theorem fenchelConjugatePredual_nonneg_of_apply_zero_nonpos {𝒲 : Type*}
    [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲] {H : 𝒲 → ℝ} (hH : H 0 ≤ 0) (u : StrongDual ℝ 𝒲) :
    0 ≤ fenchelConjugatePredual H u := by
  have h0 : (0 : EReal) ≤ ((u (0 : 𝒲) : ℝ) : EReal) - (H 0 : EReal) := by
    rw [map_zero, EReal.coe_zero, zero_sub, ← EReal.coe_neg, EReal.coe_nonneg]
    linarith
  exact h0.trans (TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ 𝒲).flip
    (fun w : 𝒲 ↦ (H w : EReal)) 0 u)

/-- Boundedness of positive sublevel sets $\{u \in \mathcal{W}^* \mid J(u) \le C\}$ ($C > 0$)
extends to all real levels $C \in \mathbb{R}$. -/
theorem isBounded_sublevel_of_forall_pos {𝒰 : Type*} [NormedAddCommGroup 𝒰]
    {J : 𝒰 → EReal}
    (hJ_coercive : ∀ C : ℝ, 0 < C → Bornology.IsBounded {u : 𝒰 | J u ≤ (C : EReal)})
    (C : ℝ) :
    Bornology.IsBounded {u : 𝒰 | J u ≤ (C : EReal)} := by
  by_cases hC : 0 < C
  · exact hJ_coercive C hC
  · refine (hJ_coercive 1 zero_lt_one).subset fun u hu ↦ ?_
    have hle : (C : EReal) ≤ (1 : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
    exact hu.trans hle

/-- Adjoint operator $F = E^* : \mathrm{StrongDual}\;\mathbb{R}\;\mathcal{W} \toL[\mathbb{R}]
\mathcal{V}$ induced by a bounded linear operator $E : \mathcal{V} \toL[\mathbb{R}] \mathcal{W}$
into a real Hilbert space $\mathcal{V}$, characterized by $\langle F u, y \rangle_{\mathcal{V}} =
u(E y)$. -/
noncomputable def adjointFromPredual {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [CompleteSpace 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (E : 𝒱 →L[ℝ] 𝒲) : StrongDual ℝ 𝒲 →L[ℝ] 𝒱 :=
  (InnerProductSpace.toDual ℝ 𝒱).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.precomp ℝ E)

/-- Definitional unfolding of `Papers.arxiv_2112_04591.adjointFromPredual`. -/
lemma adjointFromPredual_def {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [CompleteSpace 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (E : 𝒱 →L[ℝ] 𝒲) :
    adjointFromPredual E =
      (InnerProductSpace.toDual ℝ 𝒱).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.precomp ℝ E) := rfl

/-- Fundamental adjoint identity $\langle E^* u, y \rangle_{\mathcal{V}} = u(E y)$ for
`Papers.arxiv_2112_04591.adjointFromPredual`. -/
@[simp, grind =]
lemma inner_adjointFromPredual {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [CompleteSpace 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (E : 𝒱 →L[ℝ] 𝒲) (u : StrongDual ℝ 𝒲) (y : 𝒱) :
    inner ℝ (adjointFromPredual E u) y = u (E y) := by
  rw [adjointFromPredual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply]

/-- Hilbert-to-Banach-dual adjoint $F^* : \mathcal{V} \toL[\mathbb{R}]
\mathrm{StrongDual}\;\mathbb{R}\;\mathcal{U}$ of a bounded linear operator
$F : \mathcal{U} \toL[\mathbb{R}] \mathcal{V}$ from a real normed space $\mathcal{U}$ into a real
inner product space $\mathcal{V}$, given by $(F^* y)(u) = \langle F u, y \rangle_{\mathcal{V}}$. -/
noncomputable def hilbertBanachAdjoint {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) : 𝒱 →L[ℝ] StrongDual ℝ 𝒰 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ (innerSL ℝ y).comp F
      map_add' := fun y₁ y₂ ↦ by
        ext u
        simp
      map_smul' := fun c y ↦ by
        ext u
        simp }
    ‖F‖
    (fun y ↦ by
      refine ((innerSL ℝ y).opNorm_comp_le F).trans ?_
      rw [innerSL_apply_norm, mul_comm])

/-- Definitional unfolding of `Papers.arxiv_2112_04591.hilbertBanachAdjoint`. -/
lemma hilbertBanachAdjoint_def {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] (F : 𝒰 →L[ℝ] 𝒱) :
    hilbertBanachAdjoint F =
      LinearMap.mkContinuous
        { toFun := fun y ↦ (innerSL ℝ y).comp F
          map_add' := fun y₁ y₂ ↦ by
            ext u
            simp
          map_smul' := fun c y ↦ by
            ext u
            simp }
        ‖F‖
        (fun y ↦ by
          refine ((innerSL ℝ y).opNorm_comp_le F).trans ?_
          rw [innerSL_apply_norm, mul_comm]) := rfl

/-- Evaluation of `Papers.arxiv_2112_04591.hilbertBanachAdjoint`:
$(F^* y)(u) = \langle F u, y \rangle_{\mathcal{V}}$. -/
@[simp, grind =]
lemma hilbertBanachAdjoint_apply_apply {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (y : 𝒱) (u : 𝒰) :
    hilbertBanachAdjoint F y u = inner ℝ (F u) y := by
  rw [hilbertBanachAdjoint_def, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]

/-- Operator norm bound $\|F^*\| \le \|F\|$ for `Papers.arxiv_2112_04591.hilbertBanachAdjoint`. -/
theorem norm_hilbertBanachAdjoint_le {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] (F : 𝒰 →L[ℝ] 𝒱) :
    ‖hilbertBanachAdjoint F‖ ≤ ‖F‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg F) _

/-- When $F : \mathcal{W}^* \toL[\mathbb{R}] \mathcal{V}$ is the adjoint of
$E : \mathcal{V} \toL[\mathbb{R}] \mathcal{W}$, $F^*$ factors through the canonical isometric
embedding $\mathcal{W} \hookrightarrow \mathcal{W}^{**}$ as $F^* y = \iota_{\mathcal{W}}(E y)$. -/
theorem hilbertBanachAdjoint_eq_inclusionInDoubleDual {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱) (E : 𝒱 →L[ℝ] 𝒲)
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y)) (y : 𝒱) :
    hilbertBanachAdjoint F y = NormedSpace.inclusionInDoubleDual ℝ 𝒲 (E y) := by
  ext u
  rw [hilbertBanachAdjoint_apply_apply, hFE, NormedSpace.dual_def]

/-- When $\mathcal{U}$ is itself a real Hilbert space,
`Papers.arxiv_2112_04591.hilbertBanachAdjoint` agrees via Riesz representation with
`ContinuousLinearMap.adjoint`. -/
theorem hilbertBanachAdjoint_eq_toDual_adjoint {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [InnerProductSpace ℝ 𝒰] [CompleteSpace 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    [CompleteSpace 𝒱] (F : 𝒰 →L[ℝ] 𝒱) (y : 𝒱) :
    hilbertBanachAdjoint F y = InnerProductSpace.toDual ℝ 𝒰 (ContinuousLinearMap.adjoint F y) := by
  ext u
  rw [hilbertBanachAdjoint_apply_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- When the predual $\mathcal{W}$ is separable, every norm-bounded subset of `WeakDual ℝ 𝒲` is
metrizable in the induced weak-star topology. -/
theorem metrizableSpace_weakDual_of_isBounded_of_separableSpace {𝒲 : Type*}
    [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲] [TopologicalSpace.SeparableSpace 𝒲]
    {s : Set (WeakDual ℝ 𝒲)} (hs : Bornology.IsBounded s) :
    TopologicalSpace.MetrizableSpace s := by
  have hcl : IsCompact (closure s) :=
    WeakDual.isCompact_of_bounded_of_closed (WeakDual.isBounded_closure hs) isClosed_closure
  have hmetr : TopologicalSpace.MetrizableSpace (closure s) :=
    WeakDual.metrizable_of_isCompact ℝ 𝒲 (closure s) hcl
  exact (Topology.IsEmbedding.inclusion subset_closure).metrizableSpace

/-- Any bounded weak-star closed subset of `WeakDual ℝ 𝒲` is sequentially compact when the
weak-star topology is metrizable on bounded sets. -/
theorem isSeqCompact_of_isBounded_of_isClosed_of_metrizable {𝒲 : Type*}
    [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (hmetr : ∀ s : Set (WeakDual ℝ 𝒲),
      Bornology.IsBounded s → TopologicalSpace.MetrizableSpace s)
    {s : Set (WeakDual ℝ 𝒲)} (hb : Bornology.IsBounded s) (hc : IsClosed s) :
    IsSeqCompact s := by
  have : CompactSpace s :=
    isCompact_iff_compactSpace.mp (WeakDual.isCompact_of_bounded_of_closed hb hc)
  have : TopologicalSpace.MetrizableSpace s := hmetr s hb
  have seq_cont_phi : SeqContinuous (fun φ : s ↦ (φ : WeakDual ℝ 𝒲)) :=
    continuous_iff_seqContinuous.mp continuous_subtype_val
  simpa using IsSeqCompact.range seq_cont_phi

/-- Sequential Banach--Alaoglu extraction: if the weak-star topology on $\mathcal{W}^*$ is
metrizable on bounded sets, every norm-bounded sequence in $\mathcal{W}^*$ admits a weak-star
convergent subsequence. -/
theorem exists_weakStar_subseq_of_bounded {𝒲 : Type*}
    [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    (hmetr : ∀ s : Set (WeakDual ℝ 𝒲),
      Bornology.IsBounded s → TopologicalSpace.MetrizableSpace s)
    (u : ℕ → StrongDual ℝ 𝒲) {R : ℝ} (hR : ∀ n : ℕ, ‖u n‖ ≤ R) :
    ∃ (u₀ : StrongDual ℝ 𝒲) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun k ↦ StrongDual.toWeakDual (u (φ k))) atTop
          (𝓝 (StrongDual.toWeakDual u₀)) := by
  let r : ℝ := max R 0
  let K : Set (WeakDual ℝ 𝒲) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ 𝒲) r
  have hseq : IsSeqCompact K :=
    isSeqCompact_of_isBounded_of_isClosed_of_metrizable hmetr
      (WeakDual.isBounded_closedBall 0 r) (WeakDual.isClosed_closedBall 0 r)
  have huK : ∀ n : ℕ, StrongDual.toWeakDual (u n) ∈ K := fun n ↦
    mem_closedBall_zero_iff.mpr ((hR n).trans (le_max_left R 0))
  obtain ⟨u₀, -, φ, hφ, hlim⟩ := hseq huK
  exact ⟨WeakDual.toStrongDual u₀, φ, hφ, hlim⟩

end PredualAndAdjoints

/-! ### Tikhonov Functionals, Bregman Distances, and Optimality Conditions -/

section TikhonovAndBregman

/-- Quadratic Tikhonov variational regularization functional
$D_\alpha(u) = \frac{1}{2}\|F u - v\|^2 + \alpha J(u)$. -/
noncomputable def tikhonovFunctional {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α : ℝ) (v : 𝒱) (u : 𝒰) : EReal :=
  (((1 / 2 : ℝ) * ‖F u - v‖ ^ 2 : ℝ) : EReal) + (α : EReal) * J u

/-- Definitional unfolding of `Papers.arxiv_2112_04591.tikhonovFunctional`. -/
lemma tikhonovFunctional_def {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α : ℝ) (v : 𝒱) :
    tikhonovFunctional F J α v =
      fun u ↦ (((1 / 2 : ℝ) * ‖F u - v‖ ^ 2 : ℝ) : EReal) + (α : EReal) * J u := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.tikhonovFunctional`. -/
@[simp, grind =]
lemma tikhonovFunctional_apply {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α : ℝ) (v : 𝒱) (u : 𝒰) :
    tikhonovFunctional F J α v u =
      (((1 / 2 : ℝ) * ‖F u - v‖ ^ 2 : ℝ) : EReal) + (α : EReal) * J u := rfl

/-- Rescaled Tikhonov functional $E_\alpha(u) = \frac{1}{2\alpha}\|F u - v\|^2 + J(u)$. -/
noncomputable def rescaledTikhonovFunctional {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α : ℝ) (v : 𝒱) (u : 𝒰) : EReal :=
  (((1 / (2 * α) : ℝ) * ‖F u - v‖ ^ 2 : ℝ) : EReal) + J u

/-- Definitional unfolding of `Papers.arxiv_2112_04591.rescaledTikhonovFunctional`. -/
lemma rescaledTikhonovFunctional_def {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α : ℝ) (v : 𝒱) :
    rescaledTikhonovFunctional F J α v =
      fun u ↦ (((1 / (2 * α) : ℝ) * ‖F u - v‖ ^ 2 : ℝ) : EReal) + J u := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.rescaledTikhonovFunctional`. -/
@[simp, grind =]
lemma rescaledTikhonovFunctional_apply {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α : ℝ) (v : 𝒱) (u : 𝒰) :
    rescaledTikhonovFunctional F J α v u =
      (((1 / (2 * α) : ℝ) * ‖F u - v‖ ^ 2 : ℝ) : EReal) + J u := rfl

/-- Limit quadratic data-discrepancy functional $D_0(u) = \frac{1}{2}\|F u - v^*\|^2$. -/
noncomputable def limitDiscrepancy {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (v : 𝒱) (u : 𝒰) : ℝ :=
  (1 / 2 : ℝ) * ‖F u - v‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2112_04591.limitDiscrepancy`. -/
lemma limitDiscrepancy_def {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (v : 𝒱) :
    limitDiscrepancy F v = fun u ↦ (1 / 2 : ℝ) * ‖F u - v‖ ^ 2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.limitDiscrepancy`. -/
@[simp, grind =]
lemma limitDiscrepancy_apply {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (v : 𝒱) (u : 𝒰) :
    limitDiscrepancy F v u = (1 / 2 : ℝ) * ‖F u - v‖ ^ 2 := rfl

/-- Constrained limit functional $E_0(u) = J(u)$ if $F u = v^*$ and $+\infty$ otherwise. -/
noncomputable def constrainedRegFunctional {𝒰 𝒱 : Type*} (F : 𝒰 → 𝒱) (J : 𝒰 → EReal)
    (v : 𝒱) (u : 𝒰) : EReal :=
  ⨅ (_ : F u = v), J u

/-- Definitional unfolding of `Papers.arxiv_2112_04591.constrainedRegFunctional`. -/
lemma constrainedRegFunctional_def {𝒰 𝒱 : Type*} (F : 𝒰 → 𝒱) (J : 𝒰 → EReal) (v : 𝒱) :
    constrainedRegFunctional F J v = fun u ↦ ⨅ (_ : F u = v), J u := rfl

/-- On the constraint set $F u = v$, `constrainedRegFunctional F J v u` equals $J(u)$. -/
@[simp, grind =]
lemma constrainedRegFunctional_of_eq {𝒰 𝒱 : Type*} {F : 𝒰 → 𝒱} {J : 𝒰 → EReal}
    {v : 𝒱} {u : 𝒰} (h : F u = v) :
    constrainedRegFunctional F J v u = J u := by
  have : Nonempty (F u = v) := ⟨h⟩
  exact iInf_const

/-- Off the constraint set $F u \neq v$, `constrainedRegFunctional F J v u` equals $\top$. -/
@[simp, grind =]
lemma constrainedRegFunctional_of_ne {𝒰 𝒱 : Type*} {F : 𝒰 → 𝒱} {J : 𝒰 → EReal}
    {v : 𝒱} {u : 𝒰} (h : F u ≠ v) :
    constrainedRegFunctional F J v u = ⊤ := by
  have : IsEmpty (F u = v) := ⟨h⟩
  exact iInf_of_empty _

/-- The regularization functional $J$ lies below `constrainedRegFunctional F J v`. -/
theorem le_constrainedRegFunctional {𝒰 𝒱 : Type*} (F : 𝒰 → 𝒱) (J : 𝒰 → EReal)
    (v : 𝒱) (u : 𝒰) :
    J u ≤ constrainedRegFunctional F J v u :=
  le_iInf fun _ ↦ le_rfl

/-- Set-valued variational regularization operator
$\Phi_\alpha(v) = \arg\min_{u \in \mathcal{U}} D_\alpha(u)$. -/
def tikhonovArgMin {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α : ℝ) (v : 𝒱) : Set 𝒰 :=
  {u : 𝒰 | IsMinOn (tikhonovFunctional F J α v) Set.univ u}

/-- Definitional unfolding of `Papers.arxiv_2112_04591.tikhonovArgMin`. -/
lemma tikhonovArgMin_def {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α : ℝ) (v : 𝒱) :
    tikhonovArgMin F J α v = {u : 𝒰 | IsMinOn (tikhonovFunctional F J α v) Set.univ u} := rfl

/-- Membership characterization for `Papers.arxiv_2112_04591.tikhonovArgMin`. -/
@[simp, grind =]
lemma mem_tikhonovArgMin_iff {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal} {α : ℝ} {v : 𝒱} {u : 𝒰} :
    u ∈ tikhonovArgMin F J α v ↔
      ∀ u' : 𝒰, tikhonovFunctional F J α v u ≤ tikhonovFunctional F J α v u' :=
  isMinOn_univ_iff

/-- For $\alpha > 0$, `rescaledTikhonovFunctional F J α v` equals $\alpha^{-1} D_\alpha$. -/
theorem rescaledTikhonovFunctional_eq_inv_mul {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) {α : ℝ} (hα : 0 < α) (v : 𝒱) (u : 𝒰) :
    rescaledTikhonovFunctional F J α v u = ((α⁻¹ : ℝ) : EReal) * tikhonovFunctional F J α v u := by
  simp only [rescaledTikhonovFunctional_apply, tikhonovFunctional_apply]
  induction hJu : J u with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hα, EReal.add_bot, EReal.add_bot,
      EReal.coe_mul_bot_of_pos (inv_pos.mpr hα)]
  | top =>
    rw [EReal.coe_mul_top_of_pos hα, EReal.coe_add_top, EReal.coe_add_top,
      EReal.coe_mul_top_of_pos (inv_pos.mpr hα)]
  | coe r =>
    simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have hα0 : α ≠ 0 := hα.ne'
    field_simp

/-- For $\alpha > 0$, minimizing $D_\alpha$ is equivalent to minimizing $E_\alpha$. -/
theorem mem_tikhonovArgMin_iff_isMinOn_rescaled {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) {α : ℝ} (hα : 0 < α) (v : 𝒱) (u : 𝒰) :
    u ∈ tikhonovArgMin F J α v ↔
      IsMinOn (rescaledTikhonovFunctional F J α v) Set.univ u := by
  simp only [mem_tikhonovArgMin_iff, isMinOn_univ_iff, rescaledTikhonovFunctional_eq_inv_mul F J hα]
  exact forall_congr' fun u' ↦ (EReal.coe_mul_le_coe_mul_iff (inv_pos.mpr hα) _ _).symm

/-- Generalized Bregman distance $d_J^p(\tilde{u}, u) = J(\tilde{u}) - J(u) -
\langle p, \tilde{u} - u \rangle$ associated with $J : \mathcal{U} \to \mathbb{R} \cup \{+\infty\}$
and a subgradient $p \in \partial J(u)$. -/
noncomputable def bregmanDist {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    (J : 𝒰 → EReal) (p : StrongDual ℝ 𝒰) (u_tilde u : 𝒰) : EReal :=
  J u_tilde - J u - ((p (u_tilde - u) : ℝ) : EReal)

/-- Definitional unfolding of `Papers.arxiv_2112_04591.bregmanDist`. -/
lemma bregmanDist_def {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    (J : 𝒰 → EReal) (p : StrongDual ℝ 𝒰) (u_tilde u : 𝒰) :
    bregmanDist J p u_tilde u = J u_tilde - J u - ((p (u_tilde - u) : ℝ) : EReal) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.bregmanDist`. -/
@[simp, grind =]
lemma bregmanDist_apply {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    (J : 𝒰 → EReal) (p : StrongDual ℝ 𝒰) (u_tilde u : 𝒰) :
    bregmanDist J p u_tilde u = J u_tilde - J u - ((p (u_tilde - u) : ℝ) : EReal) := rfl

/-- Symmetric Bregman distance $d_J^{\tilde{p}, p}(\tilde{u}, u) =
\langle \tilde{p} - p, \tilde{u} - u \rangle$ for $p \in \partial J(u)$ and
$\tilde{p} \in \partial J(\tilde{u})$. -/
def symBregmanDist {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    (p_tilde p : StrongDual ℝ 𝒰) (u_tilde u : 𝒰) : ℝ :=
  (p_tilde - p) (u_tilde - u)

/-- Definitional unfolding of `Papers.arxiv_2112_04591.symBregmanDist`. -/
lemma symBregmanDist_def {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    (p_tilde p : StrongDual ℝ 𝒰) (u_tilde u : 𝒰) :
    symBregmanDist p_tilde p u_tilde u = (p_tilde - p) (u_tilde - u) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.symBregmanDist`. -/
@[simp, grind =]
lemma symBregmanDist_apply {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    (p_tilde p : StrongDual ℝ 𝒰) (u_tilde u : 𝒰) :
    symBregmanDist p_tilde p u_tilde u = (p_tilde - p) (u_tilde - u) := rfl

/-- Nonnegativity $0 \le d_J^p(\tilde{u}, u)$ of the generalized Bregman distance when
$p \in \partial J(u)$. -/
theorem bregmanDist_nonneg {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    {J : 𝒰 → EReal} {p : StrongDual ℝ 𝒰} {u : 𝒰}
    (hp : p ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u) (u_tilde : 𝒰) :
    0 ≤ bregmanDist J p u_tilde u := by
  have hbot : J u ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential _ hp
  have htop : J u ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential _ hp
  rcases eq_or_ne (J u_tilde) ⊤ with hut | hut
  · rw [bregmanDist_apply, hut, ← EReal.coe_toReal htop hbot, EReal.top_sub_coe, EReal.top_sub_coe]
    exact le_top
  · have hubot : J u_tilde ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential _ hp u_tilde
    have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hp hut
    rw [LinearMap.flip_apply, topDualPairing_apply] at hle
    rw [bregmanDist_apply]
    conv_rhs => rw [← EReal.coe_toReal hut hubot, ← EReal.coe_toReal htop hbot]
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_nonneg]
    linarith

/-- Real-valued formula for $d_J^p(\tilde{u}, u)$ when $p \in \partial J(u)$ and
$J(\tilde{u}) \neq \top$. -/
theorem bregmanDist_eq_coe_of_ne_top {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    {J : 𝒰 → EReal} {p : StrongDual ℝ 𝒰} {u u_tilde : 𝒰}
    (hp : p ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u) (hut : J u_tilde ≠ ⊤) :
    bregmanDist J p u_tilde u =
      (((J u_tilde).toReal - (J u).toReal - p (u_tilde - u) : ℝ) : EReal) := by
  have hbot : J u ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential _ hp
  have htop : J u ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential _ hp
  have hubot : J u_tilde ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential _ hp u_tilde
  rw [bregmanDist_apply]
  conv_lhs => rw [← EReal.coe_toReal hut hubot, ← EReal.coe_toReal htop hbot]
  rw [← EReal.coe_sub, ← EReal.coe_sub]

/-- Real representative of $d_J^p(\tilde{u}, u)$ when $p \in \partial J(u)$ and
$J(\tilde{u}) \neq \top$. -/
theorem toReal_bregmanDist_of_ne_top {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    {J : 𝒰 → EReal} {p : StrongDual ℝ 𝒰} {u u_tilde : 𝒰}
    (hp : p ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u) (hut : J u_tilde ≠ ⊤) :
    (bregmanDist J p u_tilde u).toReal = (J u_tilde).toReal - (J u).toReal - p (u_tilde - u) := by
  rw [bregmanDist_eq_coe_of_ne_top hp hut, EReal.toReal_coe]

/-- At equal points with finite $J(u)$, $d_J^p(u, u) = 0$. -/
theorem bregmanDist_self {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    {J : 𝒰 → EReal} (p : StrongDual ℝ 𝒰) {u : 𝒰} (hbot : J u ≠ ⊥) (htop : J u ≠ ⊤) :
    bregmanDist J p u u = 0 := by
  rw [bregmanDist_apply, sub_self, map_zero, EReal.coe_zero, sub_zero]
  conv_lhs => rw [← EReal.coe_toReal htop hbot]
  rw [← EReal.coe_sub, sub_self, EReal.coe_zero]

/-- The symmetric Bregman distance equals the sum of the two directional generalized Bregman
distances: $d_J^p(\tilde{u}, u) + d_J^{\tilde{p}}(u, \tilde{u}) =
d_J^{\tilde{p}, p}(\tilde{u}, u)$. -/
theorem bregmanDist_add_bregmanDist {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    {J : 𝒰 → EReal} {p p_tilde : StrongDual ℝ 𝒰} {u u_tilde : 𝒰}
    (hp : p ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u)
    (hp_tilde : p_tilde ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_tilde) :
    bregmanDist J p u_tilde u + bregmanDist J p_tilde u u_tilde =
      ((symBregmanDist p_tilde p u_tilde u : ℝ) : EReal) := by
  rw [bregmanDist_eq_coe_of_ne_top hp (TauCeti.ne_top_of_mem_subdifferential _ hp_tilde),
    bregmanDist_eq_coe_of_ne_top hp_tilde (TauCeti.ne_top_of_mem_subdifferential _ hp),
    ← EReal.coe_add, symBregmanDist_apply, sub_apply, ← neg_sub u_tilde u, map_neg]
  congr 1
  ring

/-- Real-representative sum identity $(d_J^p(\tilde{u}, u)).\mathrm{toReal} +
(d_J^{\tilde{p}}(u, \tilde{u})).\mathrm{toReal} = d_J^{\tilde{p}, p}(\tilde{u}, u)$. -/
theorem toReal_bregmanDist_add {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    {J : 𝒰 → EReal} {p p_tilde : StrongDual ℝ 𝒰} {u u_tilde : 𝒰}
    (hp : p ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u)
    (hp_tilde : p_tilde ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_tilde) :
    (bregmanDist J p u_tilde u).toReal + (bregmanDist J p_tilde u u_tilde).toReal =
      symBregmanDist p_tilde p u_tilde u := by
  have h1 := bregmanDist_eq_coe_of_ne_top hp (TauCeti.ne_top_of_mem_subdifferential _ hp_tilde)
  have h2 := bregmanDist_eq_coe_of_ne_top hp_tilde (TauCeti.ne_top_of_mem_subdifferential _ hp)
  rw [h1, h2, EReal.toReal_coe, EReal.toReal_coe, symBregmanDist_apply,
    sub_apply, ← neg_sub u_tilde u, map_neg]
  ring

/-- Nonnegativity $0 \le d_J^{\tilde{p}, p}(\tilde{u}, u)$ of the symmetric Bregman distance for
subgradients $p \in \partial J(u)$ and $\tilde{p} \in \partial J(\tilde{u})$. -/
theorem symBregmanDist_nonneg {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    {J : 𝒰 → EReal} {p p_tilde : StrongDual ℝ 𝒰} {u u_tilde : 𝒰}
    (hp : p ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u)
    (hp_tilde : p_tilde ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_tilde) :
    0 ≤ symBregmanDist p_tilde p u_tilde u := by
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (topDualPairing ℝ 𝒰).flip hp hp_tilde
  simp only [LinearMap.flip_apply, topDualPairing_apply] at hmono
  rw [symBregmanDist_apply, sub_apply]
  linarith

/-- Symmetry $d_J^{\tilde{p}, p}(\tilde{u}, u) = d_J^{p, \tilde{p}}(u, \tilde{u})$. -/
theorem symBregmanDist_comm {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    (p_tilde p : StrongDual ℝ 𝒰) (u_tilde u : 𝒰) :
    symBregmanDist p_tilde p u_tilde u = symBregmanDist p p_tilde u u_tilde := by
  simp only [symBregmanDist_apply, sub_apply, ← neg_sub u_tilde u, map_neg]
  ring

/-- Diagonal vanishing $d_J^{p, p}(u, u) = 0$. -/
theorem symBregmanDist_self {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    (p : StrongDual ℝ 𝒰) (u : 𝒰) :
    symBregmanDist p p u u = 0 := by
  simp [symBregmanDist_apply]

/-- Sufficiency of the subdifferential optimality condition: if $\alpha > 0$ and
$p \in \partial J(u)$ satisfies $F^*(F u - v) + \alpha p = 0$, then $u \in \Phi_\alpha(v)$. -/
theorem mem_tikhonovArgMin_of_subdifferential {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal} {α : ℝ} (hα : 0 < α) {v : 𝒱} {u : 𝒰}
    {p : StrongDual ℝ 𝒰} (hp : p ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u)
    (hopt : hilbertBanachAdjoint F (F u - v) + α • p = 0) :
    u ∈ tikhonovArgMin F J α v := by
  rw [mem_tikhonovArgMin_iff]
  intro u'
  have hubot : J u ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential _ hp
  have hutop : J u ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential _ hp
  rcases eq_or_ne (J u') ⊤ with hu't | hu't
  · rw [tikhonovFunctional_apply, tikhonovFunctional_apply, hu't,
      EReal.coe_mul_top_of_pos hα, EReal.coe_add_top]
    exact le_top
  · have hu'bot : J u' ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential _ hp u'
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hp hu't
    rw [LinearMap.flip_apply, topDualPairing_apply] at hsub
    have heval : inner ℝ (F u - v) (F (u' - u)) + α * p (u' - u) = 0 := by
      have h0 := DFunLike.congr_fun hopt (u' - u)
      rw [add_apply, smul_apply, hilbertBanachAdjoint_apply_apply, smul_eq_mul,
        real_inner_comm] at h0
      exact h0
    have hquad : (1 / 2 : ℝ) * ‖F u - v‖ ^ 2 + inner ℝ (F u - v) (F (u' - u)) ≤
        (1 / 2 : ℝ) * ‖F u' - v‖ ^ 2 := by
      have hdiff : F u' - v = (F u - v) + F (u' - u) := by
        rw [map_sub]
        abel
      rw [hdiff, norm_add_sq_real]
      nlinarith [sq_nonneg ‖F (u' - u)‖]
    simp only [tikhonovFunctional_apply]
    rw [← EReal.coe_toReal hutop hubot, ← EReal.coe_toReal hu't hu'bot,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith

/-- Necessity of the subdifferential optimality condition: if $\alpha > 0$, $J$ is convex and
proper, and $u \in \Phi_\alpha(v)$, then there exists $p \in \partial J(u)$ with
$F^*(F u - v) + \alpha p = 0$. -/
theorem exists_subdifferential_of_mem_tikhonovArgMin {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    (hJ_conv : Convex ℝ {p : 𝒰 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : 𝒰, J w ≠ ⊥) (hJ_top : ∃ u₀ : 𝒰, J u₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) {v : 𝒱} {u : 𝒰}
    (hu : u ∈ tikhonovArgMin F J α v) :
    ∃ p ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u,
      hilbertBanachAdjoint F (F u - v) + α • p = 0 := by
  rw [mem_tikhonovArgMin_iff] at hu
  have hutop : J u ≠ ⊤ := by
    rcases hJ_top with ⟨u₀, hu₀⟩
    have hle := hu u₀
    intro htop
    rw [tikhonovFunctional_apply, htop, EReal.coe_mul_top_of_pos hα, EReal.coe_add_top,
      top_le_iff] at hle
    have hu₀_top : tikhonovFunctional F J α v u₀ ≠ ⊤ := by
      rw [tikhonovFunctional_apply, ← EReal.coe_toReal hu₀ (hJ_bot u₀), ← EReal.coe_mul,
        ← EReal.coe_add]
      exact EReal.coe_ne_top _
    exact hu₀_top hle
  let p : StrongDual ℝ 𝒰 := (-α⁻¹) • hilbertBanachAdjoint F (F u - v)
  have hopt : hilbertBanachAdjoint F (F u - v) + α • p = 0 := by
    ext w
    simp only [p, add_apply, smul_apply, zero_apply, smul_eq_mul]
    have hα0 : α ≠ 0 := hα.ne'
    field_simp
    ring
  refine ⟨p, ?_, hopt⟩
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ hJ_bot hutop]
  intro u' hu't
  rw [LinearMap.flip_apply, topDualPairing_apply]
  have hseq : ∀ n : ℕ, 0 ≤
      inner ℝ (F u - v) (F (u' - u)) +
        (1 / (2 * ((n : ℝ) + 2))) * ‖F (u' - u)‖ ^ 2 +
        α * ((J u').toReal - (J u).toReal) := by
    intro n
    let t : ℝ := 1 / ((n : ℝ) + 2)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    let u_t : 𝒰 := (1 - t) • u + t • u'
    have hconv_mem : (u_t, (1 - t) * (J u).toReal + t * (J u').toReal) ∈
        {q : 𝒰 × ℝ | J q.1 ≤ (q.2 : EReal)} := by
      have hp1 : (u, (J u).toReal) ∈ {q : 𝒰 × ℝ | J q.1 ≤ (q.2 : EReal)} := by
        simp [EReal.coe_toReal hutop (hJ_bot u)]
      have hp2 : (u', (J u').toReal) ∈ {q : 𝒰 × ℝ | J q.1 ≤ (q.2 : EReal)} := by
        simp [EReal.coe_toReal hu't (hJ_bot u')]
      simpa [u_t, Prod.smul_mk] using hJ_conv hp1 hp2 h1t ht0.le (sub_add_cancel 1 t)
    have hJut_le : J u_t ≤ (((1 - t) * (J u).toReal + t * (J u').toReal : ℝ) : EReal) :=
      hconv_mem
    have hJut_top : J u_t ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hJut_le
    have hJut_real : (J u_t).toReal ≤ (1 - t) * (J u).toReal + t * (J u').toReal := by
      have htr := EReal.toReal_le_toReal hJut_le (hJ_bot u_t) (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at htr
    have hmin_ut := hu u_t
    simp only [tikhonovFunctional_apply] at hmin_ut
    rw [← EReal.coe_toReal hutop (hJ_bot u), ← EReal.coe_toReal hJut_top (hJ_bot u_t),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmin_ut
    have hut_eq : F u_t - v = (F u - v) + t • F (u' - u) := by
      have hvec : u_t = u + t • (u' - u) := by
        simp only [u_t, sub_smul, one_smul, smul_sub]
        abel
      rw [hvec, map_add, map_smul]
      abel
    rw [hut_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
      inner_smul_right] at hmin_ut
    have hcomb : 0 ≤ t * (inner ℝ (F u - v) (F (u' - u)) +
        (t / 2) * ‖F (u' - u)‖ ^ 2 + α * ((J u').toReal - (J u).toReal)) := by
      nlinarith [mul_le_mul_of_nonneg_left hJut_real hα.le]
    have hpos := nonneg_of_mul_nonneg_right hcomb ht0
    have ht_half : t / 2 = 1 / (2 * ((n : ℝ) + 2)) := by
      dsimp only [t]
      field_simp
    rwa [ht_half] at hpos
  have hlim : Tendsto
      (fun n : ℕ ↦ inner ℝ (F u - v) (F (u' - u)) +
        (1 / (2 * ((n : ℝ) + 2))) * ‖F (u' - u)‖ ^ 2 +
        α * ((J u').toReal - (J u).toReal))
      atTop
      (𝓝 (inner ℝ (F u - v) (F (u' - u)) + 0 + α * ((J u').toReal - (J u).toReal))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / (2 * ((n : ℝ) + 2))) * ‖F (u' - u)‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        refine hc.congr fun n ↦ ?_
        dsimp
        push_cast
        ring
      have h2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2)) * ‖F (u' - u)‖ ^ 2)
          atTop (𝓝 0) := by
        simpa using (h1.const_mul (1 / 2 : ℝ)).mul_const (‖F (u' - u)‖ ^ 2)
      refine h2.congr fun n ↦ ?_
      field_simp
    exact (tendsto_const_nhds.add h0).add tendsto_const_nhds
  have hlim_nonneg : 0 ≤ inner ℝ (F u - v) (F (u' - u)) + α * ((J u').toReal - (J u).toReal) := by
    have := ge_of_tendsto' hlim hseq
    linarith
  simp only [p, smul_apply, hilbertBanachAdjoint_apply_apply, smul_eq_mul]
  have hα0 : α ≠ 0 := hα.ne'
  rw [← mul_le_mul_iff_of_pos_left hα]
  calc α * ((J u).toReal + -α⁻¹ * inner ℝ (F (u' - u)) (F u - v))
      = α * (J u).toReal - (α * α⁻¹) * inner ℝ (F u - v) (F (u' - u)) := by
        rw [real_inner_comm]
        ring
    _ = α * (J u).toReal - inner ℝ (F u - v) (F (u' - u)) := by rw [mul_inv_cancel₀ hα0, one_mul]
    _ ≤ α * (J u').toReal := by linarith

/-- Equivalence between Tikhonov minimization $u \in \Phi_\alpha(v)$ and the subdifferential
optimality condition $F^*(F u - v) + \alpha p = 0$, $p \in \partial J(u)$ for $\alpha > 0$. -/
theorem mem_tikhonovArgMin_iff_subdifferential {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    (hJ_conv : Convex ℝ {p : 𝒰 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : 𝒰, J w ≠ ⊥) (hJ_top : ∃ u₀ : 𝒰, J u₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) {v : 𝒱} {u : 𝒰} :
    u ∈ tikhonovArgMin F J α v ↔
      ∃ p ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u,
        hilbertBanachAdjoint F (F u - v) + α • p = 0 :=
  ⟨exists_subdifferential_of_mem_tikhonovArgMin hJ_conv hJ_bot hJ_top hα,
    fun ⟨_, hp, hopt⟩ ↦ mem_tikhonovArgMin_of_subdifferential hα hp hopt⟩

/-- Predual regularity of optimal subgradients: when
$F : \mathcal{W}^* \toL[\mathbb{R}] \mathcal{V}$ is the adjoint of
$E : \mathcal{V} \toL[\mathbb{R}] \mathcal{W}$, any $u \in \Phi_\alpha(v)$ admits a subgradient
$p \in \partial J(u)$ in the image of $\mathcal{W} \hookrightarrow \mathcal{W}^{**}$. -/
theorem exists_predual_subgradient_of_mem_tikhonovArgMin {𝒱 𝒲 : Type*} [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] [NormedAddCommGroup 𝒲] [NormedSpace ℝ 𝒲]
    {F : StrongDual ℝ 𝒲 →L[ℝ] 𝒱} {E : 𝒱 →L[ℝ] 𝒲}
    (hFE : ∀ (u : StrongDual ℝ 𝒲) (y : 𝒱), inner ℝ (F u) y = u (E y))
    {J : StrongDual ℝ 𝒲 → EReal}
    (hJ_conv : Convex ℝ {p : StrongDual ℝ 𝒲 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : StrongDual ℝ 𝒲, J w ≠ ⊥)
    (hJ_top : ∃ u₀ : StrongDual ℝ 𝒲, J u₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) {v : 𝒱} {u : StrongDual ℝ 𝒲}
    (hu : u ∈ tikhonovArgMin F J α v) :
    ∃ w_p : 𝒲,
      NormedSpace.inclusionInDoubleDual ℝ 𝒲 w_p ∈
        TauCeti.subdifferential (topDualPairing ℝ (StrongDual ℝ 𝒲)).flip J u ∧
      E (F u - v) + α • w_p = 0 := by
  obtain ⟨p, hp, hopt⟩ := exists_subdifferential_of_mem_tikhonovArgMin hJ_conv hJ_bot hJ_top hα hu
  refine ⟨(-α⁻¹) • E (F u - v), ?_, ?_⟩
  · have hp_eq : NormedSpace.inclusionInDoubleDual ℝ 𝒲 ((-α⁻¹) • E (F u - v)) = p := by
      rw [map_smul, ← hilbertBanachAdjoint_eq_inclusionInDoubleDual F E hFE]
      have h0 := congrArg ((-α⁻¹) • ·) hopt
      simp only [smul_add, smul_zero, smul_smul] at h0
      have hα0 : α ≠ 0 := hα.ne'
      have hinv : -α⁻¹ * α = -1 := by field_simp
      rw [hinv, neg_one_smul, add_neg_eq_zero] at h0
      exact h0
    rwa [hp_eq]
  · simp only [smul_smul]
    have hα0 : α ≠ 0 := hα.ne'
    have hinv : α * -α⁻¹ = -1 := by field_simp
    rw [hinv, neg_one_smul, add_neg_cancel]

/-- Output uniqueness and vanishing symmetric Bregman distance for any two Tikhonov minimizers
$u_1, u_2 \in \Phi_\alpha(v)$ with $\alpha > 0$:
$\|F(u_1 - u_2)\|^2 + \alpha \, d_J^{p_1, p_2}(u_1, u_2) = 0$, $F u_1 = F u_2$, and
$d_J^{p_1, p_2}(u_1, u_2) = 0$. -/
theorem symBregmanDist_eq_zero_of_mem_tikhonovArgMin {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    (hJ_conv : Convex ℝ {p : 𝒰 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : 𝒰, J w ≠ ⊥) (hJ_top : ∃ u₀ : 𝒰, J u₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) {v : 𝒱} {u₁ u₂ : 𝒰}
    (hu₁ : u₁ ∈ tikhonovArgMin F J α v) (hu₂ : u₂ ∈ tikhonovArgMin F J α v) :
    ∃ p₁ ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u₁,
      ∃ p₂ ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u₂,
        ‖F (u₁ - u₂)‖ ^ 2 + α * symBregmanDist p₁ p₂ u₁ u₂ = 0 ∧
          F u₁ = F u₂ ∧ symBregmanDist p₁ p₂ u₁ u₂ = 0 := by
  obtain ⟨p₁, hp₁, hopt₁⟩ :=
    exists_subdifferential_of_mem_tikhonovArgMin hJ_conv hJ_bot hJ_top hα hu₁
  obtain ⟨p₂, hp₂, hopt₂⟩ :=
    exists_subdifferential_of_mem_tikhonovArgMin hJ_conv hJ_bot hJ_top hα hu₂
  have hdiff : hilbertBanachAdjoint F (F (u₁ - u₂)) + α • (p₁ - p₂) = 0 := by
    have hsub := congrArg₂ (· - ·) hopt₁ hopt₂
    simp only [sub_self] at hsub
    rw [← hsub]
    ext w
    simp only [sub_apply, add_apply, smul_apply, hilbertBanachAdjoint_apply_apply, map_sub,
      smul_eq_mul]
    ring
  have heq : ‖F (u₁ - u₂)‖ ^ 2 + α * symBregmanDist p₁ p₂ u₁ u₂ = 0 := by
    have h0 := DFunLike.congr_fun hdiff (u₁ - u₂)
    rw [add_apply, smul_apply, hilbertBanachAdjoint_apply_apply, real_inner_self_eq_norm_sq,
      smul_eq_mul, zero_apply] at h0
    simpa [symBregmanDist_apply] using h0
  have hbreg_nonneg : 0 ≤ symBregmanDist p₁ p₂ u₁ u₂ := symBregmanDist_nonneg hp₂ hp₁
  have hnorm_zero : ‖F (u₁ - u₂)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖F (u₁ - u₂)‖, mul_nonneg hα.le hbreg_nonneg]
  have hFu : F u₁ = F u₂ := by
    have h0 : ‖F u₁ - F u₂‖ = 0 := by
      rw [← map_sub]
      exact sq_eq_zero_iff.mp hnorm_zero
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hbreg_zero : symBregmanDist p₁ p₂ u₁ u₂ = 0 := by
    nlinarith [hnorm_zero, hα]
  exact ⟨p₁, hp₁, p₂, hp₂, heq, hFu, hbreg_zero⟩

/-- Uniqueness of predicted forward data $F u_1 = F u_2$ across all minimizers
$u_1, u_2 \in \Phi_\alpha(v)$ for $\alpha > 0$. -/
theorem eq_of_mem_tikhonovArgMin {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    (hJ_conv : Convex ℝ {p : 𝒰 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : 𝒰, J w ≠ ⊥) (hJ_top : ∃ u₀ : 𝒰, J u₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) {v : 𝒱} {u₁ u₂ : 𝒰}
    (hu₁ : u₁ ∈ tikhonovArgMin F J α v) (hu₂ : u₂ ∈ tikhonovArgMin F J α v) :
    F u₁ = F u₂ :=
  (symBregmanDist_eq_zero_of_mem_tikhonovArgMin
    hJ_conv hJ_bot hJ_top hα hu₁ hu₂).choose_spec.2.choose_spec.2.2.1

end TikhonovAndBregman

end Papers.arxiv_2112_04591

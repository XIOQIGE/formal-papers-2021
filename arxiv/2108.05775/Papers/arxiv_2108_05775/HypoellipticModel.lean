module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Clairon, Adeline Samson, "Optimal
   control for parameter estimation in partially observed hypoelliptic stochastic differential
   equations", arXiv:2108.05775 (v1), https://arxiv.org/abs/2108.05775. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.HormanderCondition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Split Hypoelliptic SDEs, Connexity Paths, Discretization Delay, and Lagged Pseudo-Linear Rollout

This module formalizes under standard Lean axioms the continuous-time and Euler--Maruyama
discretized hypoelliptic stochastic differential equation framework of Clairon and Samson
(`arXiv:2108.05775v1`, Section 2) on `EuclideanSpace ℝ (Fin dV ⊕ Fin dU)`.

## Main declarations

- `Papers.arxiv_2108_05775.smoothPart`, `Papers.arxiv_2108_05775.roughPart`,
  `Papers.arxiv_2108_05775.joinState`, `Papers.arxiv_2108_05775.splitDrift`,
  `Papers.arxiv_2108_05775.splitDiffusionMat`, `Papers.arxiv_2108_05775.splitDiffusionCol`.
- `Papers.arxiv_2108_05775.lieBracket_ofLp_eq_sum_fderiv`,
  `Papers.arxiv_2108_05775.SatisfiesWeakHormanderAt`,
  `Papers.arxiv_2108_05775.IsEllipticSplitSDE`,
  `Papers.arxiv_2108_05775.IsHypoellipticSplitSDE`.
- `Papers.arxiv_2108_05775.smoothPartialV`, `Papers.arxiv_2108_05775.smoothPartialU`,
  `Papers.arxiv_2108_05775.connexityProd`, `Papers.arxiv_2108_05775.HasJacobianDichotomyOn`,
  `Papers.arxiv_2108_05775.exists_connexityProd_ne_zero_of_weakHormander`,
  `Papers.arxiv_2108_05775.dichotomyCounterexample_weakHormander_and_connexityProd_zero`.
- `Papers.arxiv_2108_05775.IsDissipativeDrift`, `Papers.arxiv_2108_05775.lyapunovQuad`,
  `Papers.arxiv_2108_05775.itoDiffusionOp`,
  `Papers.arxiv_2108_05775.itoDiffusionOp_lyapunovQuad_le`.
- `Papers.arxiv_2108_05775.eulerMaruyamaStep`,
  `Papers.arxiv_2108_05775.eulerMaruyamaRolloutFrom`,
  `Papers.arxiv_2108_05775.eulerMaruyamaRollout`,
  `Papers.arxiv_2108_05775.emSmoothPartialRough`,
  `Papers.arxiv_2108_05775.IsUniqueMinimalConnexitySeq`,
  `Papers.arxiv_2108_05775.emSmoothPartialRough_eq_zero_and_ne_zero`.
- `Papers.arxiv_2108_05775.IsPseudoLinearDecomp`, `Papers.arxiv_2108_05775.discreteTransMat`,
  `Papers.arxiv_2108_05775.seqLeftProd`, `Papers.arxiv_2108_05775.seqLeftProdIcc`,
  `Papers.arxiv_2108_05775.lagged_pseudoLinear_expansion`,
  `Papers.arxiv_2108_05775.eulerMaruyamaRollout_lagged_pseudoLinear`.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 2, excluding Assumption 1):
- Equation (1), Definitions 1--2: `smoothPart`, `roughPart`,
  `joinState`, `splitDrift`, `splitDiffusionMat`, `splitDiffusionCol`, `SatisfiesWeakHormanderAt`,
  `IsEllipticSplitSDE`, `IsHypoellipticSplitSDE`, `satisfiesWeakHormanderAt_of_isEllipticSplitSDE`.
- Proposition 1: `smoothPartialV`,
  `smoothPartialU`, `connexityProd`, `HasJacobianDichotomyOn`,
  `iteratedBracketSet_smooth_eq_zero_of_closed`, `exists_connexityProd_ne_zero_of_weakHormander`.
- Section 2.2 ($L(z) = 1 + \|z\|^2$): `IsDissipativeDrift`, `lyapunovQuad`, `fderiv_lyapunovQuad`,
  `itoDiffusionOp`, `itoDiffusionOp_lyapunovQuad_le`.
- Section 2.3, Proposition 2: `eulerMaruyamaStep`, `eulerMaruyamaRolloutFrom`,
  `eulerMaruyamaRollout`, `emSmoothPartialRough`, `IsUniqueMinimalConnexitySeq`,
  `maxConnexityDelay`, `emSmoothPartialRough_eq_zero_and_ne_zero`.
- Section 2.4, Proposition 3: `IsPseudoLinearDecomp`, `discreteTransMat`,
  `seqLeftProd`, `seqLeftProdIcc`, `lagged_pseudoLinear_expansion`,
  `eulerMaruyamaRollout_lagged_pseudoLinear`.

## Formalization Notes

In `arXiv:2108.05775v1`, Proposition 1 in Section 2.2 (`Manuscript.tex`, lines 238–247) states
pointwise that hypoellipticity implies a non-vanishing first-order partial-derivative product
(\text{Eq. (2)}), without imposing local Jacobian non-degeneracy on an open neighborhood
(`HasJacobianDichotomyOn`, requiring each partial derivative of $g_\theta$ on an open set to be
either identically zero or nowhere zero). Without that dichotomy, for $d_V = d_U = 1$,
$g(V, U) = U^2 / 2$, $h = 0$, $B = 1$, the system is $C^\infty$ and spans $\mathbb{R}^2$ at
bracket depth $k = 2$, yet every connexity product vanishes at $Z_0 = (0, 0)$
(`dichotomyCounterexample_weakHormander_and_connexityProd_zero`).
-/

public section

open Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2108_05775

/-! ### Section 2.1: Split Euclidean State Space, Drift, Diffusion, and Hörmander Condition -/

section SplitStateSpace

variable {dV dU : ℕ}

/-- Smooth-coordinate projection $Z = (V, U) \mapsto V$ onto `EuclideanSpace ℝ (Fin dV)`. -/
@[expose] noncomputable def smoothPart
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) : EuclideanSpace ℝ (Fin dV) :=
  WithLp.toLp 2 fun l ↦ z.ofLp (Sum.inl l)
/-- Function-level definitional equation for `smoothPart`. -/
lemma smoothPart_def :
    smoothPart (dV := dV) (dU := dU) = fun z ↦ WithLp.toLp 2 fun l ↦ z.ofLp (Sum.inl l) := rfl
/-- Coordinate evaluation of `smoothPart`. -/
@[simp, grind =] lemma smoothPart_apply (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (l : Fin dV) :
    (smoothPart z).ofLp l = z.ofLp (Sum.inl l) := rfl

/-- Rough-coordinate projection $Z = (V, U) \mapsto U$ onto `EuclideanSpace ℝ (Fin dU)`. -/
@[expose] noncomputable def roughPart
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) : EuclideanSpace ℝ (Fin dU) :=
  WithLp.toLp 2 fun j ↦ z.ofLp (Sum.inr j)
/-- Function-level definitional equation for `roughPart`. -/
lemma roughPart_def :
    roughPart (dV := dV) (dU := dU) = fun z ↦ WithLp.toLp 2 fun j ↦ z.ofLp (Sum.inr j) := rfl
/-- Coordinate evaluation of `roughPart`. -/
@[simp, grind =] lemma roughPart_apply (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (j : Fin dU) :
    (roughPart z).ofLp j = z.ofLp (Sum.inr j) := rfl

/-- Isometric block assembly $(V, U) \mapsto Z = (V, U)$ in `EuclideanSpace ℝ (Fin dV ⊕ Fin dU)`. -/
@[expose] noncomputable def joinState
    (v : EuclideanSpace ℝ (Fin dV)) (u : EuclideanSpace ℝ (Fin dU)) :
    EuclideanSpace ℝ (Fin dV ⊕ Fin dU) := WithLp.toLp 2 (Sum.elim v.ofLp u.ofLp)
/-- Function-level definitional equation for `joinState`. -/
lemma joinState_def :
    joinState (dV := dV) (dU := dU) = fun v u ↦ WithLp.toLp 2 (Sum.elim v.ofLp u.ofLp) := rfl
/-- Left (`Sum.inl`) coordinate evaluation of `joinState`. -/
@[simp, grind =] lemma joinState_apply_inl (v : EuclideanSpace ℝ (Fin dV))
    (u : EuclideanSpace ℝ (Fin dU)) (l : Fin dV) :
    (joinState v u).ofLp (Sum.inl l) = v.ofLp l := rfl
/-- Right (`Sum.inr`) coordinate evaluation of `joinState`. -/
@[simp, grind =] lemma joinState_apply_inr (v : EuclideanSpace ℝ (Fin dV))
    (u : EuclideanSpace ℝ (Fin dU)) (j : Fin dU) :
    (joinState v u).ofLp (Sum.inr j) = u.ofLp j := rfl
/-- Projecting `joinState v u` onto the smooth block recovers `v`. -/
@[simp, grind =] lemma smoothPart_joinState (v : EuclideanSpace ℝ (Fin dV))
    (u : EuclideanSpace ℝ (Fin dU)) : smoothPart (joinState v u) = v := by ext; rfl
/-- Projecting `joinState v u` onto the rough block recovers `u`. -/
@[simp, grind =] lemma roughPart_joinState (v : EuclideanSpace ℝ (Fin dV))
    (u : EuclideanSpace ℝ (Fin dU)) : roughPart (joinState v u) = u := by ext; rfl
/-- Reassembling the smooth and rough blocks of `z` recovers `z`. -/
@[simp, grind =] lemma joinState_smoothPart_roughPart (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) :
    joinState (smoothPart z) (roughPart z) = z := by ext k; cases k <;> rfl
/-- `smoothPart` maps `0` to `0`. -/
@[simp] lemma smoothPart_zero : smoothPart (0 : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) = 0 := by
  ext; rfl
/-- Additivity of `smoothPart`. -/
@[simp] lemma smoothPart_add (z₁ z₂ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) :
    smoothPart (z₁ + z₂) = smoothPart z₁ + smoothPart z₂ := by ext; rfl
/-- Scalar homogeneity of `smoothPart`. -/
@[simp] lemma smoothPart_smul (c : ℝ) (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) :
    smoothPart (c • z) = c • smoothPart z := by ext; rfl
/-- `roughPart` maps `0` to `0`. -/
@[simp] lemma roughPart_zero : roughPart (0 : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) = 0 := by ext; rfl
/-- Additivity of `roughPart`. -/
@[simp] lemma roughPart_add (z₁ z₂ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) :
    roughPart (z₁ + z₂) = roughPart z₁ + roughPart z₂ := by ext; rfl
/-- Scalar homogeneity of `roughPart`. -/
@[simp] lemma roughPart_smul (c : ℝ) (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) :
    roughPart (c • z) = c • roughPart z := by ext; rfl
/-- Embedding a standard smooth basis vector via `joinState · 0`. -/
@[simp] lemma joinState_single_left (l : Fin dV) (a : ℝ) :
    joinState (EuclideanSpace.single l a) (0 : EuclideanSpace ℝ (Fin dU)) =
      EuclideanSpace.single (Sum.inl l) a := by ext k; cases k <;> simp [PiLp.single_apply]
/-- Embedding a standard rough basis vector via `joinState 0 ·`. -/
@[simp] lemma joinState_single_right (j : Fin dU) (a : ℝ) :
    joinState (0 : EuclideanSpace ℝ (Fin dV)) (EuclideanSpace.single j a) =
      EuclideanSpace.single (Sum.inr j) a := by ext k; cases k <;> simp [PiLp.single_apply]
/-- Squared-norm Pythagorean identity `‖joinState v u‖ ^ 2 = ‖v‖ ^ 2 + ‖u‖ ^ 2`. -/
theorem norm_joinState_sq (v : EuclideanSpace ℝ (Fin dV)) (u : EuclideanSpace ℝ (Fin dU)) :
    ‖joinState v u‖ ^ 2 = ‖v‖ ^ 2 + ‖u‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type,
    joinState_apply_inl, joinState_apply_inr]
/-- `smoothPart` is $C^n$ smooth for every $n$. -/
theorem contDiff_smoothPart {n : WithTop ℕ∞} : ContDiff ℝ n (smoothPart (dV := dV) (dU := dU)) :=
  contDiff_euclidean.mpr fun l ↦
    (EuclideanSpace.proj (Sum.inl l) : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) →L[ℝ] ℝ).contDiff
/-- `roughPart` is $C^n$ smooth for every $n$. -/
theorem contDiff_roughPart {n : WithTop ℕ∞} : ContDiff ℝ n (roughPart (dV := dV) (dU := dU)) :=
  contDiff_euclidean.mpr fun j ↦
    (EuclideanSpace.proj (Sum.inr j) : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) →L[ℝ] ℝ).contDiff
/-- Pointwise Fréchet differentiability of `joinState` compositions. -/
theorem differentiableAt_joinState_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fv : E → EuclideanSpace ℝ (Fin dV)} {fu : E → EuclideanSpace ℝ (Fin dU)} {x : E}
    (hv : DifferentiableAt ℝ fv x) (hu : DifferentiableAt ℝ fu x) :
    DifferentiableAt ℝ (fun y ↦ joinState (fv y) (fu y)) x :=
  differentiableAt_euclidean.mpr <| Sum.rec (fun l ↦ differentiableAt_euclidean.mp hv l)
    (fun j ↦ differentiableAt_euclidean.mp hu j)
/-- Uncurried `joinState` on the product space is $C^n$ smooth for every $n$. -/
theorem contDiff_joinState {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin dV) × EuclideanSpace ℝ (Fin dU) ↦ joinState p.1 p.2) :=
  contDiff_euclidean.mpr <| Sum.rec (fun l ↦ contDiff_euclidean.mp contDiff_fst l)
    (fun j ↦ contDiff_euclidean.mp contDiff_snd j)

/-- Split drift vector field $f_\theta(Z, t) = (g_\theta(V, U, t), h_\theta(V, U, t))$. -/
@[expose] noncomputable def splitDrift
    (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
    (h : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dU))
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) :=
  joinState (g (smoothPart z) (roughPart z) t) (h (smoothPart z) (roughPart z) t)
/-- Degenerate split diffusion matrix $\Gamma_\sigma(Z, t) = (0_{d_V, d_U}; B_\sigma(Z, t))$. -/
@[expose] def splitDiffusionMat
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) : Matrix (Fin dV ⊕ Fin dU) (Fin dU) ℝ :=
  Matrix.fromRows 0 (B z t)
/-- The $j$-th column vector field $\Gamma_{\sigma, j}(Z, t)$ of `splitDiffusionMat B`. -/
@[expose] noncomputable def splitDiffusionCol
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (j : Fin dU) (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) :
    EuclideanSpace ℝ (Fin dV ⊕ Fin dU) := WithLp.toLp 2 fun k ↦ splitDiffusionMat B z t k j

section SplitDriftDiffusionAPI
variable
  (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
  (h : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dU))
  (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
/-- Function-level definitional equation for `splitDrift`. -/
lemma splitDrift_def : splitDrift g h = fun z t ↦
    joinState (g (smoothPart z) (roughPart z) t) (h (smoothPart z) (roughPart z) t) := rfl
/-- Pointwise evaluation of `splitDrift`. -/
@[simp, grind =] lemma splitDrift_apply (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) :
    splitDrift g h z t =
      joinState (g (smoothPart z) (roughPart z) t) (h (smoothPart z) (roughPart z) t) := rfl
/-- Function-level definitional equation for `splitDiffusionMat`. -/
lemma splitDiffusionMat_def : splitDiffusionMat B = fun z t ↦ Matrix.fromRows 0 (B z t) := rfl
/-- Smooth-row entries of `splitDiffusionMat` vanish identically. -/
@[simp, grind =] lemma splitDiffusionMat_inl (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ)
    (l : Fin dV) (j : Fin dU) : splitDiffusionMat B z t (Sum.inl l) j = 0 := rfl
/-- Rough-row entries of `splitDiffusionMat` equal the corresponding entries of `B z t`. -/
@[simp, grind =] lemma splitDiffusionMat_inr (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ)
    (r j : Fin dU) : splitDiffusionMat B z t (Sum.inr r) j = B z t r j := rfl
/-- Applying `splitDiffusionMat B z t` to any rough increment produces zero smooth component. -/
@[simp, grind =] lemma smoothPart_toEuclideanLin_splitDiffusionMat
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) (u : EuclideanSpace ℝ (Fin dU)) :
    smoothPart ((splitDiffusionMat B z t).toEuclideanLin u) = 0 := by
  ext l; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
/-- Applying `splitDiffusionMat B z t` to a rough increment acts as `B z t` on the rough block. -/
@[simp, grind =] lemma roughPart_toEuclideanLin_splitDiffusionMat
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) (u : EuclideanSpace ℝ (Fin dU)) :
    roughPart ((splitDiffusionMat B z t).toEuclideanLin u) = (B z t).toEuclideanLin u := by
  ext r; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
/-- Function-level definitional equation for `splitDiffusionCol`. -/
lemma splitDiffusionCol_def (j : Fin dU) :
    splitDiffusionCol B j = fun z t ↦ WithLp.toLp 2 fun k ↦ splitDiffusionMat B z t k j := rfl
/-- Coordinate evaluation of `splitDiffusionCol`. -/
@[simp, grind =] lemma splitDiffusionCol_apply (j : Fin dU)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) (k : Fin dV ⊕ Fin dU) :
    (splitDiffusionCol B j z t).ofLp k = splitDiffusionMat B z t k j := rfl
end SplitDriftDiffusionAPI

private lemma euclidean_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : v = ∑ m : ι, v.ofLp m • EuclideanSpace.single m 1 := by
  ext k
  change (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ) v =
    (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ)
      (∑ m : ι, v.ofLp m • EuclideanSpace.single m 1)
  rw [map_sum]; simp [PiLp.single_apply]

private lemma fderiv_euclidean_ofLp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ι] {H : E → EuclideanSpace ℝ ι} {x : E} (hH : DifferentiableAt ℝ H x)
    (l : ι) (v : E) : (fderiv ℝ H x v).ofLp l = fderiv ℝ (fun y ↦ (H y).ofLp l) x v := by
  have _ := Fintype.ofFinite ι
  let p : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj l
  have hp : HasFDerivAt (fun y ↦ (H y).ofLp l) (p.comp (fderiv ℝ H x)) x :=
    p.hasFDerivAt.comp x hH.hasFDerivAt
  rw [hp.fderiv]; rfl

private lemma clm_apply_euclidean_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (v : EuclideanSpace ℝ ι) :
    L v = ∑ m : ι, L (EuclideanSpace.single m 1) * v.ofLp m := by
  conv_lhs => rw [euclidean_eq_sum_single v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Coordinate partial-derivative expansion of the vector-field Lie bracket
`([F, G](z))_l = ∑_m (∂G_l/∂z_m)(z) F_m(z) - ∑_m (∂F_l/∂z_m)(z) G_m(z)` on `EuclideanSpace ℝ ι`
when `F` and `G` are Fréchet differentiable at `z`. -/
theorem lieBracket_ofLp_eq_sum_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {z : EuclideanSpace ℝ ι}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (l : ι) :
    (VectorField.lieBracket ℝ F G z).ofLp l =
      ∑ m : ι, fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ (G x).ofLp l) z
        (EuclideanSpace.single m 1) * (F z).ofLp m -
      ∑ m : ι, fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ (F x).ofLp l) z
        (EuclideanSpace.single m 1) * (G z).ofLp m := by
  rw [VectorField.lieBracket, PiLp.sub_apply, fderiv_euclidean_ofLp hG l (F z),
    fderiv_euclidean_ofLp hF l (G z),
    clm_apply_euclidean_eq_sum _ (F z), clm_apply_euclidean_eq_sum _ (G z)]

/-- Pointwise weak Hörmander condition at `(z, t)`: at some finite bracket depth `k`, the iterated
Lie brackets of `x ↦ f x t` and `x ↦ splitDiffusionCol B j x t` span the state space. -/
@[expose] def SatisfiesWeakHormanderAt
    (f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) : Prop :=
  ∃ k : ℕ, ProbabilityTheory.iteratedBracketSpanAt
    (fun x ↦ f x t) (fun j x ↦ splitDiffusionCol B j x t) k z = ⊤

/-- Global-in-space weak Hörmander condition at time `t`. -/
@[expose] def SatisfiesWeakHormanderOnTime
    (f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ) (t : ℝ) : Prop :=
  ProbabilityTheory.SatisfiesHormanderCondition
    (fun x ↦ f x t) (fun j x ↦ splitDiffusionCol B j x t)

/-- Elliptic split-SDE specification at `(z, t)`: `dV = 0` and `IsUnit (B z t)`. -/
@[expose] def IsEllipticSplitSDE
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) : Prop :=
  dV = 0 ∧ IsUnit (B z t)

/-- Hypoelliptic split-SDE specification at `(z, t)`: `0 < dV`, `IsUnit (B z t)`, and
`SatisfiesWeakHormanderAt f B z t`. -/
@[expose] def IsHypoellipticSplitSDE
    (f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) : Prop :=
  0 < dV ∧ IsUnit (B z t) ∧ SatisfiesWeakHormanderAt f B z t

section HormanderAPI
variable
  (f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
  (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
/-- Definitional characterization of `SatisfiesWeakHormanderAt`. -/
@[simp, grind =] lemma satisfiesWeakHormanderAt_iff (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (t : ℝ) : SatisfiesWeakHormanderAt f B z t ↔
      ∃ k : ℕ, ProbabilityTheory.iteratedBracketSpanAt
        (fun x ↦ f x t) (fun j x ↦ splitDiffusionCol B j x t) k z = ⊤ := Iff.rfl
/-- Equivalence between `SatisfiesWeakHormanderOnTime` and pointwise `SatisfiesWeakHormanderAt`. -/
@[simp, grind =] lemma satisfiesWeakHormanderOnTime_iff (t : ℝ) :
    SatisfiesWeakHormanderOnTime f B t ↔ ∀ z, SatisfiesWeakHormanderAt f B z t := Iff.rfl
/-- Definitional characterization of `IsEllipticSplitSDE`. -/
@[simp, grind =] lemma isEllipticSplitSDE_iff (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) :
    IsEllipticSplitSDE B z t ↔ dV = 0 ∧ IsUnit (B z t) := Iff.rfl
/-- Definitional characterization of `IsHypoellipticSplitSDE`. -/
@[simp, grind =] lemma isHypoellipticSplitSDE_iff (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) :
    IsHypoellipticSplitSDE f B z t ↔
      0 < dV ∧ IsUnit (B z t) ∧ SatisfiesWeakHormanderAt f B z t := Iff.rfl
/-- Every elliptic split SDE (`dV = 0` and `IsUnit (B z t)`) spans the state space at depth `0`. -/
theorem iteratedBracketSpanAt_zero_of_isEllipticSplitSDE
    {z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} {t : ℝ} (hEll : IsEllipticSplitSDE B z t) :
    ProbabilityTheory.iteratedBracketSpanAt
      (fun x ↦ f x t) (fun j x ↦ splitDiffusionCol B j x t) 0 z = ⊤ := by
  rcases hEll with ⟨hdV, ⟨uB, huB⟩⟩; subst hdV; rw [eq_top_iff]; intro w _
  let c : Fin dU → ℝ := (↑uB⁻¹ : Matrix (Fin dU) (Fin dU) ℝ) *ᵥ (roughPart w).ofLp
  have hmul : B z t *ᵥ c = (roughPart w).ofLp := by
    dsimp [c]; rw [← huB, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hw_eq : w = ∑ j : Fin dU, c j • splitDiffusionCol B j z t := by
    ext (l | r)
    · exact Fin.elim0 l
    · change (EuclideanSpace.proj (Sum.inr r) : EuclideanSpace ℝ (Fin 0 ⊕ Fin dU) →L[ℝ] ℝ) w =
        (EuclideanSpace.proj (Sum.inr r) : EuclideanSpace ℝ (Fin 0 ⊕ Fin dU) →L[ℝ] ℝ)
          (∑ j : Fin dU, c j • splitDiffusionCol B j z t)
      rw [map_sum]; have hr := congr_fun hmul r
      simp only [Matrix.mulVec, dotProduct, roughPart_apply] at hr; simpa [mul_comm] using hr.symm
  rw [hw_eq]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j)
    (Submodule.subset_span ⟨fun x ↦ splitDiffusionCol B j x t, ⟨j, rfl⟩, rfl⟩)
/-- Every elliptic split SDE satisfies `SatisfiesWeakHormanderAt` (at bracket depth `k = 0`). -/
theorem satisfiesWeakHormanderAt_of_isEllipticSplitSDE
    {z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} {t : ℝ} (hEll : IsEllipticSplitSDE B z t) :
    SatisfiesWeakHormanderAt f B z t :=
  ⟨0, iteratedBracketSpanAt_zero_of_isEllipticSplitSDE f B hEll⟩
/-- Whenever `0 < dV`, the depth-`0` diffusion span of any split SDE is a proper subspace. -/
theorem iteratedBracketSpanAt_zero_ne_top_of_dV_pos (hdV : 0 < dV)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) :
    ProbabilityTheory.iteratedBracketSpanAt
      (fun x ↦ f x t) (fun j x ↦ splitDiffusionCol B j x t) 0 z ≠ ⊤ := by
  intro htop
  let l₀ : Fin dV := ⟨0, hdV⟩
  let p₀ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ (Sum.inl l₀)
  have hle : ProbabilityTheory.iteratedBracketSpanAt
      (fun x ↦ f x t) (fun j x ↦ splitDiffusionCol B j x t) 0 z ≤ LinearMap.ker p₀ := by
    rw [ProbabilityTheory.iteratedBracketSpanAt_apply, ProbabilityTheory.iteratedBracketSet_zero,
      Submodule.span_le]; rintro _ ⟨_, ⟨_, rfl⟩, rfl⟩; rfl
  have he : (EuclideanSpace.single (Sum.inl l₀ : Fin dV ⊕ Fin dU) (1 : ℝ)) ∈ LinearMap.ker p₀ := by
    apply hle; rw [htop]; trivial
  change (EuclideanSpace.single (Sum.inl l₀ : Fin dV ⊕ Fin dU) (1 : ℝ)) (Sum.inl l₀) = 0 at he
  simp at he
end HormanderAPI

end SplitStateSpace

/-! ### Section 2.2 (Part 1): Connexity Property and Dichotomy Sharpness -/

section ConnexityProperty

variable {dV dU : ℕ}

/-- Smooth-to-smooth partial derivative $\partial g_l / \partial V_q$ evaluated at `(z, t)`. -/
@[expose] noncomputable def smoothPartialV
    (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
    (l q : Fin dV) (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) : ℝ :=
  fderiv ℝ (fun v ↦ (g v (roughPart z) t).ofLp l) (smoothPart z) (EuclideanSpace.single q 1)
/-- Smooth-to-rough partial derivative $\partial g_l / \partial U_j$ evaluated at `(z, t)`. -/
@[expose] noncomputable def smoothPartialU
    (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
    (l : Fin dV) (j : Fin dU) (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) : ℝ :=
  fderiv ℝ (fun u ↦ (g (smoothPart z) u t).ofLp l) (roughPart z) (EuclideanSpace.single j 1)
/-- Directed partial-derivative product
$(\partial g_l / \partial V_{q_1}) \cdots (\partial g_{q_m} / \partial U_j)$ along `q`. -/
@[expose] noncomputable def connexityProd
    (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
    (l : Fin dV) : List (Fin dV) → Fin dU → EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → ℝ
  | [], j, z, t => smoothPartialU g l j z t
  | q₁ :: qs, j, z, t => smoothPartialV g l q₁ z t * connexityProd g q₁ qs j z t
/-- Local Jacobian-dichotomy property on `Zset` at time `t`: each smooth partial derivative
`smoothPartialV g a b · t` and `smoothPartialU g a j · t` either vanishes identically on `Zset` or
is nowhere zero on `Zset`. -/
@[expose] def HasJacobianDichotomyOn
    (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
    (t : ℝ) (Zset : Set (EuclideanSpace ℝ (Fin dV ⊕ Fin dU))) : Prop :=
  (∀ a b : Fin dV,
    (∀ z ∈ Zset, smoothPartialV g a b z t = 0) ∨ (∀ z ∈ Zset, smoothPartialV g a b z t ≠ 0)) ∧
  (∀ (a : Fin dV) (j : Fin dU),
    (∀ z ∈ Zset, smoothPartialU g a j z t = 0) ∨ (∀ z ∈ Zset, smoothPartialU g a j z t ≠ 0))

section ConnexityAPI
variable
  (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
/-- Pointwise evaluation of `smoothPartialV`. -/
@[grind =] lemma smoothPartialV_apply (l q : Fin dV) (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (t : ℝ) : smoothPartialV g l q z t =
      fderiv ℝ (fun v ↦ (g v (roughPart z) t).ofLp l) (smoothPart z)
        (EuclideanSpace.single q 1) := rfl
/-- Pointwise evaluation of `smoothPartialU`. -/
@[grind =] lemma smoothPartialU_apply (l : Fin dV) (j : Fin dU)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) : smoothPartialU g l j z t =
      fderiv ℝ (fun u ↦ (g (smoothPart z) u t).ofLp l) (roughPart z)
        (EuclideanSpace.single j 1) := rfl
/-- Empty-chain base case of `connexityProd`: `smoothPartialU g l j z t`. -/
@[simp, grind =] lemma connexityProd_nil (l : Fin dV) (j : Fin dU)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) :
    connexityProd g l [] j z t = smoothPartialU g l j z t := rfl
/-- Recursive cons equation for `connexityProd`. -/
@[simp, grind =] lemma connexityProd_cons (l q₁ : Fin dV) (qs : List (Fin dV)) (j : Fin dU)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) :
    connexityProd g l (q₁ :: qs) j z t =
      smoothPartialV g l q₁ z t * connexityProd g q₁ qs j z t := rfl
/-- Definitional characterization of `HasJacobianDichotomyOn`. -/
@[simp, grind =] lemma hasJacobianDichotomyOn_iff (t : ℝ)
    (Zset : Set (EuclideanSpace ℝ (Fin dV ⊕ Fin dU))) :
    HasJacobianDichotomyOn g t Zset ↔
      (∀ a b : Fin dV,
        (∀ z ∈ Zset, smoothPartialV g a b z t = 0) ∨ (∀ z ∈ Zset, smoothPartialV g a b z t ≠ 0)) ∧
      (∀ (a : Fin dV) (j : Fin dU),
        (∀ z ∈ Zset, smoothPartialU g a j z t = 0) ∨
          (∀ z ∈ Zset, smoothPartialU g a j z t ≠ 0)) := Iff.rfl
end ConnexityAPI

section ConnexityProofs

variable
  {g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV)}
  {h : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dU)}
  {B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ}

/-- Whenever all first-order partials of `g` are constant on `Zset`, `HasJacobianDichotomyOn` holds
automatically. -/
theorem hasJacobianDichotomyOn_of_const_partials {t : ℝ}
    {Zset : Set (EuclideanSpace ℝ (Fin dV ⊕ Fin dU))}
    (hV : ∀ a b : Fin dV, ∃ c : ℝ, ∀ z ∈ Zset, smoothPartialV g a b z t = c)
    (hU : ∀ (a : Fin dV) (j : Fin dU), ∃ c : ℝ, ∀ z ∈ Zset, smoothPartialU g a j z t = c) :
    HasJacobianDichotomyOn g t Zset := by
  refine ⟨fun a b ↦ ?_, fun a j ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hV a b
    exact if hc0 : c = 0 then Or.inl fun z hz ↦ (hc z hz).trans hc0
      else Or.inr fun z hz h0 ↦ hc0 ((hc z hz).symm.trans h0)
  · obtain ⟨c, hc⟩ := hU a j
    exact if hc0 : c = 0 then Or.inl fun z hz ↦ (hc z hz).trans hc0
      else Or.inr fun z hz h0 ↦ hc0 ((hc z hz).symm.trans h0)

private lemma hasFDerivAt_joinState_left (v₀ : EuclideanSpace ℝ (Fin dV))
    (u₀ : EuclideanSpace ℝ (Fin dU)) :
    ∃ L : EuclideanSpace ℝ (Fin dV) →L[ℝ] EuclideanSpace ℝ (Fin dV ⊕ Fin dU),
      HasFDerivAt (fun v ↦ joinState v u₀) L v₀ ∧ ∀ w, L w = joinState w 0 := by
  let L := ({ toFun := fun w ↦ joinState w (0 : EuclideanSpace ℝ (Fin dU))
              map_add' := fun x y ↦ by ext k; cases k <;> simp
              map_smul' := fun c x ↦ by ext k; cases k <;> simp } :
    EuclideanSpace ℝ (Fin dV) →ₗ[ℝ] EuclideanSpace ℝ (Fin dV ⊕ Fin dU)).toContinuousLinearMap
  have heq : (fun v ↦ joinState v u₀) = fun v ↦ L v + joinState 0 u₀ := by
    ext v k; cases k <;> simp [L]
  exact ⟨L, by rw [heq]; simpa using L.hasFDerivAt.add_const (joinState 0 u₀), fun _ ↦ rfl⟩

private lemma hasFDerivAt_joinState_right (v₀ : EuclideanSpace ℝ (Fin dV))
    (u₀ : EuclideanSpace ℝ (Fin dU)) :
    ∃ L : EuclideanSpace ℝ (Fin dU) →L[ℝ] EuclideanSpace ℝ (Fin dV ⊕ Fin dU),
      HasFDerivAt (fun u ↦ joinState v₀ u) L u₀ ∧ ∀ w, L w = joinState 0 w := by
  let L := ({ toFun := fun w ↦ joinState (0 : EuclideanSpace ℝ (Fin dV)) w
              map_add' := fun x y ↦ by ext k; cases k <;> simp
              map_smul' := fun c x ↦ by ext k; cases k <;> simp } :
    EuclideanSpace ℝ (Fin dU) →ₗ[ℝ] EuclideanSpace ℝ (Fin dV ⊕ Fin dU)).toContinuousLinearMap
  have heq : (fun u ↦ joinState v₀ u) = fun u ↦ joinState v₀ 0 + L u := by
    ext u k; cases k <;> simp [L]
  exact ⟨L, by rw [heq]; simpa using L.hasFDerivAt.const_add (joinState v₀ 0), fun _ ↦ rfl⟩

/-- Expresses `fderiv` of the $l$-th smooth coordinate of `splitDrift g h · t` along `w` in terms
of `smoothPartialV` and `smoothPartialU` when `splitDrift g h · t` is differentiable at `z`. -/
theorem fderiv_splitDrift_inl_apply {z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} {t : ℝ}
    (hDiff : DifferentiableAt ℝ (fun x ↦ splitDrift g h x t) z)
    (l : Fin dV) (w : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) :
    fderiv ℝ (fun x ↦ (splitDrift g h x t).ofLp (Sum.inl l)) z w =
      (∑ q : Fin dV, smoothPartialV g l q z t * w.ofLp (Sum.inl q)) +
        ∑ j : Fin dU, smoothPartialU g l j z t * w.ofLp (Sum.inr j) := by
  let φ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ := fun x ↦ (splitDrift g h x t).ofLp (Sum.inl l)
  have hφ : DifferentiableAt ℝ φ z := differentiableAt_euclidean.mp hDiff (Sum.inl l)
  have hφ' : HasFDerivAt φ (fderiv ℝ φ z) (joinState (smoothPart z) (roughPart z)) := by
    simpa only [joinState_smoothPart_roughPart] using hφ.hasFDerivAt
  have hV : ∀ q : Fin dV,
      fderiv ℝ φ z (EuclideanSpace.single (Sum.inl q) 1) = smoothPartialV g l q z t := fun q ↦ by
    obtain ⟨L, hL, hL_app⟩ := hasFDerivAt_joinState_left (smoothPart z) (roughPart z)
    have hcomp :
        (fun v ↦ (g v (roughPart z) t).ofLp l) = φ ∘ (fun v ↦ joinState v (roughPart z)) := by
      ext v; simp [φ]
    have hdf : HasFDerivAt (fun v ↦ (g v (roughPart z) t).ofLp l)
        ((fderiv ℝ φ z).comp L) (smoothPart z) := by rw [hcomp]; exact hφ'.comp (smoothPart z) hL
    rw [smoothPartialV_apply, hdf.fderiv, ContinuousLinearMap.comp_apply, hL_app,
      joinState_single_left]
  have hU : ∀ j : Fin dU,
      fderiv ℝ φ z (EuclideanSpace.single (Sum.inr j) 1) = smoothPartialU g l j z t := fun j ↦ by
    obtain ⟨L, hL, hL_app⟩ := hasFDerivAt_joinState_right (smoothPart z) (roughPart z)
    have hcomp :
        (fun u ↦ (g (smoothPart z) u t).ofLp l) = φ ∘ (fun u ↦ joinState (smoothPart z) u) := by
      ext u; simp [φ]
    have hdf : HasFDerivAt (fun u ↦ (g (smoothPart z) u t).ofLp l)
        ((fderiv ℝ φ z).comp L) (roughPart z) := by rw [hcomp]; exact hφ'.comp (roughPart z) hL
    rw [smoothPartialU_apply, hdf.fderiv, ContinuousLinearMap.comp_apply, hL_app,
      joinState_single_right]
  rw [clm_apply_euclidean_eq_sum (fderiv ℝ φ z) w, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ ↦ by rw [hV q])
    (Finset.sum_congr rfl fun j _ ↦ by rw [hU j])

private noncomputable def smoothChainV
    (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
    (l : Fin dV) : List (Fin dV) → Fin dV → EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → ℝ
  | [], b, z, t => smoothPartialV g l b z t
  | x :: xs, b, z, t => smoothPartialV g l x z t * smoothChainV g x xs b z t
private lemma connexityProd_append_cons (l : Fin dV) (xs : List (Fin dV)) (b : Fin dV)
    (ys : List (Fin dV)) (j : Fin dU) (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) :
    connexityProd g l (xs ++ b :: ys) j z t =
      smoothChainV g l xs b z t * connexityProd g b ys j z t := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, connexityProd_cons, smoothChainV, ih, mul_assoc]
private lemma fderiv_inl_eq_zero_of_eqOn_zero
    {Y : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)}
    {Zset : Set (EuclideanSpace ℝ (Fin dV ⊕ Fin dU))}
    {z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} (hOpen : IsOpen Zset) (hz : z ∈ Zset)
    {p : Fin dV} (hY0 : ∀ x ∈ Zset, (Y x).ofLp (Sum.inl p) = 0)
    (v : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) : (fderiv ℝ Y z v).ofLp (Sum.inl p) = 0 := by
  by_cases hDiffY : DifferentiableAt ℝ Y z
  · rw [fderiv_euclidean_ofLp hDiffY (Sum.inl p) v]
    have hev : (fun x ↦ (Y x).ofLp (Sum.inl p)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hOpen.mem_nhds hz) fun x hx ↦ hY0 x hx
    rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]; rfl
  · rw [fderiv_zero_of_not_differentiableAt hDiffY]; rfl

/-- Open-neighborhood invariant-subspace lemma: if `S : Set (Fin dV)` has identically zero
smooth-to-rough partials and zero smooth-to-smooth partials outside `S` on an open set `Zset`, then
every iterated Lie bracket vanishes in all `S`-coordinates on `Zset`. -/
theorem iteratedBracketSet_smooth_eq_zero_of_closed
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    {t : ℝ} {Zset : Set (EuclideanSpace ℝ (Fin dV ⊕ Fin dU))} (hOpen : IsOpen Zset)
    (hDiff : DifferentiableOn ℝ (fun x ↦ splitDrift g h x t) Zset) {S : Set (Fin dV)}
    (hU : ∀ p ∈ S, ∀ j : Fin dU, ∀ z ∈ Zset, smoothPartialU g p j z t = 0)
    (hV : ∀ p ∈ S, ∀ q : Fin dV, q ∉ S → ∀ z ∈ Zset, smoothPartialV g p q z t = 0) :
    ∀ (k : ℕ) (W : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)),
      W ∈ ProbabilityTheory.iteratedBracketSet
        (fun x ↦ splitDrift g h x t) (fun j x ↦ splitDiffusionCol B j x t) k →
      ∀ p ∈ S, ∀ z ∈ Zset, (W z).ofLp (Sum.inl p) = 0 := by
  intro k; induction k with
  | zero => rintro _ ⟨_, rfl⟩ _ _ _ _; rfl
  | succ r ih =>
    rintro W (hW | ⟨Y, hY, ⟨j, rfl⟩ | rfl⟩) p hp z hz
    · exact ih W hW p hp z hz
    · rw [VectorField.lieBracket, PiLp.sub_apply,
        fderiv_inl_eq_zero_of_eqOn_zero hOpen hz (fun x hx ↦ ih Y hY p hp x hx),
        fderiv_inl_eq_zero_of_eqOn_zero isOpen_univ (mem_univ z) (fun _ _ ↦ rfl), sub_zero]
    · rw [VectorField.lieBracket, PiLp.sub_apply,
        fderiv_inl_eq_zero_of_eqOn_zero hOpen hz (fun x hx ↦ ih Y hY p hp x hx)]
      have hDiffAt := (hDiff z hz).differentiableAt (hOpen.mem_nhds hz)
      rw [fderiv_euclidean_ofLp hDiffAt (Sum.inl p) (Y z),
        fderiv_splitDrift_inl_apply hDiffAt p (Y z)]
      have hsumV : ∑ q : Fin dV, smoothPartialV g p q z t * (Y z).ofLp (Sum.inl q) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by
          by_cases hqS : q ∈ S <;> [rw [ih Y hY q hqS z hz, mul_zero];
            rw [hV p hp q hqS z hz, zero_mul]]
      have hsumU : ∑ j : Fin dU, smoothPartialU g p j z t * (Y z).ofLp (Sum.inr j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hU p hp j z hz, zero_mul]
      rw [hsumV, hsumU, add_zero, sub_zero]

private lemma list_not_nodup_decomp {α : Type*} : ∀ {q : List α}, ¬ q.Nodup →
      ∃ (xs : List α) (a : α) (ys zs : List α), q = xs ++ a :: ys ++ a :: zs
  | [], h => False.elim (h List.nodup_nil)
  | a :: qs, h => by
    rw [List.nodup_cons] at h; by_cases ha : a ∈ qs
    · obtain ⟨ys, zs, rfl⟩ := List.append_of_mem ha; exact ⟨[], a, ys, zs, rfl⟩
    · obtain ⟨xs, b, ys, zs, rfl⟩ := list_not_nodup_decomp (fun hnd ↦ h ⟨ha, hnd⟩)
      exact ⟨a :: xs, b, ys, zs, by simp [List.cons_append]⟩

/-- Continuous-time connexity theorem on an open Jacobian-dichotomy region: if `Zset` is an open
neighborhood of `z₀` on which `splitDrift g h · t` is differentiable and `HasJacobianDichotomyOn`
holds, and if `(splitDrift g h, B)` satisfies `SatisfiesWeakHormanderAt` at `(z₀, t)`, then every
smooth index `l : Fin dV` admits a duplicate-free chain `q : List (Fin dV)` with `l ∉ q`,
`q.length < dV` (hence `q.length ≤ dV`), and `connexityProd g l q j z₀ t ≠ 0`. -/
theorem exists_connexityProd_ne_zero_of_weakHormander
    {Zset : Set (EuclideanSpace ℝ (Fin dV ⊕ Fin dU))}
    {z₀ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} {t : ℝ}
    (hOpen : IsOpen Zset) (hz₀ : z₀ ∈ Zset)
    (hDiff : DifferentiableOn ℝ (fun x ↦ splitDrift g h x t) Zset)
    (hDich : HasJacobianDichotomyOn g t Zset)
    (hHorm : SatisfiesWeakHormanderAt (splitDrift g h) B z₀ t) (l : Fin dV) :
    ∃ (q : List (Fin dV)) (j : Fin dU),
      q.Nodup ∧ l ∉ q ∧ q.length < dV ∧ q.length ≤ dV ∧ connexityProd g l q j z₀ t ≠ 0 := by
  classical
  let S := {p : Fin dV | ∀ (q : List (Fin dV)) (j : Fin dU), connexityProd g p q j z₀ t = 0}
  have hl_not_S : l ∉ S := by
    intro hlS
    have hU : ∀ p ∈ S, ∀ j : Fin dU, ∀ z ∈ Zset, smoothPartialU g p j z t = 0 := fun p hp j ↦
      (hDich.2 p j).resolve_right fun hne ↦ hne z₀ hz₀ (hp [] j)
    have hV : ∀ p ∈ S, ∀ q : Fin dV, q ∉ S → ∀ z ∈ Zset, smoothPartialV g p q z t = 0 := by
      intro p hp q hq
      have hq_ex : ∃ (qs : List (Fin dV)) (j : Fin dU), connexityProd g q qs j z₀ t ≠ 0 := by
        by_contra h_all; push Not at h_all; exact hq h_all
      obtain ⟨qs, j, hqs⟩ := hq_ex
      exact (hDich.1 p q).resolve_right fun hne ↦
        hne z₀ hz₀ ((mul_eq_zero.mp (hp (q :: qs) j)).resolve_right hqs)
    obtain ⟨k, hk⟩ := hHorm
    let proj_l : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ (Sum.inl l)
    have hle : ProbabilityTheory.iteratedBracketSpanAt
        (fun x ↦ splitDrift g h x t) (fun j x ↦ splitDiffusionCol B j x t) k z₀ ≤
        LinearMap.ker proj_l := by
      rw [ProbabilityTheory.iteratedBracketSpanAt_apply, Submodule.span_le]
      rintro _ ⟨W, hW, rfl⟩
      exact iteratedBracketSet_smooth_eq_zero_of_closed B hOpen hDiff hU hV k W hW l hlS z₀ hz₀
    have he : (EuclideanSpace.single (Sum.inl l : Fin dV ⊕ Fin dU) (1 : ℝ)) ∈
        LinearMap.ker proj_l := by apply hle; rw [hk]; trivial
    change (EuclideanSpace.single (Sum.inl l : Fin dV ⊕ Fin dU) (1 : ℝ)) (Sum.inl l) = 0 at he
    simp at he
  have hex_len : ∃ n : ℕ, ∃ (q : List (Fin dV)) (j : Fin dU),
      q.length = n ∧ connexityProd g l q j z₀ t ≠ 0 := by
    have hex : ∃ (q : List (Fin dV)) (j : Fin dU), connexityProd g l q j z₀ t ≠ 0 := by
      by_contra h_all; push Not at h_all; exact hl_not_S h_all
    obtain ⟨q, j, hqj⟩ := hex; exact ⟨q.length, q, j, rfl, hqj⟩
  let m := Nat.find hex_len
  obtain ⟨q, j, hq_len, hqj⟩ := Nat.find_spec hex_len
  have hmin : ∀ (q' : List (Fin dV)) (j' : Fin dU),
      connexityProd g l q' j' z₀ t ≠ 0 → m ≤ q'.length := fun q' j' hne ↦
    Nat.find_min' hex_len ⟨q', j', rfl, hne⟩
  have hnodup : q.Nodup := by
    by_contra hnd; obtain ⟨xs, a, ys, zs, rfl⟩ := list_not_nodup_decomp hnd
    have hne : connexityProd g l (xs ++ a :: zs) j z₀ t ≠ 0 := by
      have h1 := hqj
      rw [List.append_assoc, List.cons_append, connexityProd_append_cons,
        connexityProd_append_cons] at h1
      rw [connexityProd_append_cons]
      exact mul_ne_zero (left_ne_zero_of_mul h1) (right_ne_zero_of_mul (right_ne_zero_of_mul h1))
    have hle := hmin (xs ++ a :: zs) j hne
    simp only [List.length_append, List.length_cons] at hq_len hle; omega
  have hl_notin : l ∉ q := by
    intro hlq; obtain ⟨xs, zs, rfl⟩ := List.append_of_mem hlq
    have hne : connexityProd g l zs j z₀ t ≠ 0 := by
      rw [connexityProd_append_cons] at hqj; exact right_ne_zero_of_mul hqj
    have hle := hmin zs j hne
    simp only [List.length_append, List.length_cons] at hq_len hle; omega
  have hcard : (l :: q).length ≤ dV := by
    simpa [Fintype.card_fin] using (List.nodup_cons.mpr ⟨hl_notin, hnodup⟩).length_le_card
  have hlt : q.length < dV := by simp only [List.length_cons] at hcard; omega
  exact ⟨q, j, hnodup, hl_notin, hlt, hlt.le, hqj⟩

end ConnexityProofs

/-- Quadratic-in-rough smooth drift $g(V, U, t) = U_0^2 / 2$ on `EuclideanSpace ℝ (Fin 1)`
witnessing the necessity of `HasJacobianDichotomyOn`. -/
noncomputable def dichotomyCounterexampleG (_ u : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (u.ofLp 0) ^ 2 / 2
/-- Zero rough drift $h(V, U, t) = 0$ for the quadratic-shear counterexample. -/
noncomputable def dichotomyCounterexampleH (_ _ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 1) := 0
/-- Unit $1 \times 1$ rough diffusion matrix $B(Z, t) = I_1$ for the quadratic-shear
counterexample. -/
def dichotomyCounterexampleB (_ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (_ : ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Compiling counterexample when `HasJacobianDichotomyOn` is omitted: for $d_V = d_U = 1$,
$g(V, U) = U^2 / 2$, $h = 0$, and $B = 1$, the split drift and diffusion column are $C^\infty$,
`IsHypoellipticSplitSDE` holds everywhere (spanning at bracket depth $k = 2$), yet at $z_0 = 0$
every connexity product `connexityProd dichotomyCounterexampleG 0 q j 0 0` vanishes. -/
theorem dichotomyCounterexample_weakHormander_and_connexityProd_zero :
    ContDiff ℝ ∞ (fun z ↦ splitDrift dichotomyCounterexampleG dichotomyCounterexampleH z 0) ∧
    ContDiff ℝ ∞ (fun z ↦ splitDiffusionCol dichotomyCounterexampleB 0 z 0) ∧
    (∀ z, IsHypoellipticSplitSDE
      (splitDrift dichotomyCounterexampleG dichotomyCounterexampleH)
      dichotomyCounterexampleB z 0) ∧
    ProbabilityTheory.iteratedBracketSpanAt
      (fun z ↦ splitDrift dichotomyCounterexampleG dichotomyCounterexampleH z 0)
      (fun j z ↦ splitDiffusionCol dichotomyCounterexampleB j z 0) 2 0 = ⊤ ∧
    ∀ (q : List (Fin 1)) (j : Fin 1),
      connexityProd dichotomyCounterexampleG 0 q j 0 0 = 0 := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)
  let pU : E →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr 0)
  let eV : E := EuclideanSpace.single (Sum.inl 0) 1
  let eU : E := EuclideanSpace.single (Sum.inr 0) 1
  let F : E → E := fun z ↦ splitDrift dichotomyCounterexampleG dichotomyCounterexampleH z 0
  let Γ₀ : E → E := fun z ↦ splitDiffusionCol dichotomyCounterexampleB 0 z 0
  have hpUeU : pU eU = 1 := by
    change (EuclideanSpace.single (Sum.inr 0 : Fin 1 ⊕ Fin 1) (1 : ℝ)) (Sum.inr 0) = 1; simp
  have hF_eq : F = fun z : E ↦ ((1 / 2 : ℝ) * (pU z * pU z)) • eV := by
    ext z (l | r)
    · rw [Fin.eq_zero l]
      change (z (Sum.inr 0)) ^ 2 / 2 =
        ((1 / 2 : ℝ) * (z (Sum.inr 0) * z (Sum.inr 0))) * (eV (Sum.inl 0))
      have heV0 : eV (Sum.inl 0) = 1 := by simp [eV]
      rw [heV0]; ring
    · rw [Fin.eq_zero r]
      change (0 : ℝ) = ((1 / 2 : ℝ) * (z (Sum.inr 0) * z (Sum.inr 0))) * (eV (Sum.inr 0))
      have heV1 : eV (Sum.inr 0) = 0 := by simp [eV]
      rw [heV1, mul_zero]
  have hΓ_eq : Γ₀ = fun _ : E ↦ eU := by
    ext z (l | r) <;> [rw [Fin.eq_zero l]; rw [Fin.eq_zero r]]
    · change (0 : ℝ) = eU (Sum.inl 0); simp [eU]
    · change (1 : ℝ) = eU (Sum.inr 0); simp [eU]
  have hF_smooth : ContDiff ℝ ∞ F := by
    rw [hF_eq]; exact (contDiff_const.mul (pU.contDiff.mul pU.contDiff)).smul contDiff_const
  have hΓ_smooth : ContDiff ℝ ∞ Γ₀ := by rw [hΓ_eq]; exact contDiff_const
  have hdΓ : ∀ z : E, HasFDerivAt Γ₀ (0 : E →L[ℝ] E) z := fun z ↦ by
    rw [hΓ_eq]; exact hasFDerivAt_const eU z
  have hΓz : ∀ z : E, Γ₀ z = eU := fun _ ↦ by rw [hΓ_eq]
  have hL1 : VectorField.lieBracket ℝ F Γ₀ = fun z : E ↦ (-pU z) • eV := by
    ext z k
    have hdF : HasFDerivAt F (((pU z) • pU).smulRight eV) z := by
      rw [hF_eq]
      have hmul : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * (pU x * pU x)) ((pU z) • pU) z := by
        convert (pU.hasFDerivAt.mul pU.hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
        ext w; simp only [smul_apply, add_apply, smul_eq_mul]; ring
      exact hmul.smul_const eV
    rw [VectorField.lieBracket, (hdΓ z).fderiv, hdF.fderiv, hΓz z]
    simp [ContinuousLinearMap.smulRight_apply, hpUeU]
  have hL2 : ∀ z : E, VectorField.lieBracket ℝ Γ₀ (VectorField.lieBracket ℝ F Γ₀) z = -eV := by
    intro z
    have hdL1 : HasFDerivAt (VectorField.lieBracket ℝ F Γ₀) ((-pU).smulRight eV) z := by
      rw [hL1]; exact (-pU).hasFDerivAt.smul_const eV
    rw [VectorField.lieBracket, hdL1.fderiv, (hdΓ z).fderiv, hΓz z]
    simp [ContinuousLinearMap.smulRight_apply, hpUeU]
  have hSpan2 : ∀ z : E, ProbabilityTheory.iteratedBracketSpanAt
      F (fun j x ↦ splitDiffusionCol dichotomyCounterexampleB j x 0) 2 z = ⊤ := by
    intro z; rw [eq_top_iff]; intro w _
    have h0_mem : Γ₀ ∈ ProbabilityTheory.iteratedBracketSet
        F (fun j x ↦ splitDiffusionCol dichotomyCounterexampleB j x 0) 0 := ⟨0, rfl⟩
    have h1_mem : VectorField.lieBracket ℝ F Γ₀ ∈ ProbabilityTheory.iteratedBracketSet
        F (fun j x ↦ splitDiffusionCol dichotomyCounterexampleB j x 0) 1 :=
      Or.inr ⟨Γ₀, h0_mem, Or.inr rfl⟩
    have h2_mem : VectorField.lieBracket ℝ Γ₀ (VectorField.lieBracket ℝ F Γ₀) ∈
        ProbabilityTheory.iteratedBracketSet
          F (fun j x ↦ splitDiffusionCol dichotomyCounterexampleB j x 0) 2 :=
      Or.inr ⟨VectorField.lieBracket ℝ F Γ₀, h1_mem, Or.inl ⟨0, rfl⟩⟩
    have heU_in : eU ∈ ProbabilityTheory.iteratedBracketSpanAt
        F (fun j x ↦ splitDiffusionCol dichotomyCounterexampleB j x 0) 2 z := by
      rw [← hΓz z]; exact Submodule.subset_span ⟨Γ₀, ProbabilityTheory.iteratedBracketSet_mono
        F (fun j x ↦ splitDiffusionCol dichotomyCounterexampleB j x 0) (Nat.zero_le 2) h0_mem, rfl⟩
    have hneV_in : -eV ∈ ProbabilityTheory.iteratedBracketSpanAt
        F (fun j x ↦ splitDiffusionCol dichotomyCounterexampleB j x 0) 2 z := by
      rw [← hL2 z]; exact Submodule.subset_span ⟨_, h2_mem, rfl⟩
    have hw_eq : w = (-w.ofLp (Sum.inl 0)) • (-eV) + w.ofLp (Sum.inr 0) • eU := by
      rw [neg_smul_neg]; simpa [Fintype.sum_sum_type, eV, eU] using euclidean_eq_sum_single w
    rw [hw_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hneV_in) (Submodule.smul_mem _ _ heU_in)
  refine ⟨hF_smooth, hΓ_smooth, fun z ↦ ⟨Nat.zero_lt_one, isUnit_one, 2, hSpan2 z⟩, hSpan2 0, ?_⟩
  intro q j; rw [Fin.eq_zero j]
  cases q with
  | nil =>
    rw [connexityProd_nil, smoothPartialU_apply, roughPart_zero]
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hfun : (fun u : EuclideanSpace ℝ (Fin 1) ↦
        (dichotomyCounterexampleG (smoothPart (0 : E)) u 0).ofLp 0) =
        fun u ↦ (1 / 2 : ℝ) * (p0 u * p0 u) := by
      ext u; change (u 0) ^ 2 / 2 = (1 / 2 : ℝ) * (u 0 * u 0); ring
    have hdf0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (p0 u * p0 u))
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
      convert (p0.hasFDerivAt.mul p0.hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
      have hp00 : p0 0 = 0 := map_zero p0; ext w; simp [hp00]
    rw [hfun, hdf0.fderiv]; rfl
  | cons q₁ qs =>
    rw [connexityProd_cons]
    have h0 : smoothPartialV dichotomyCounterexampleG 0 q₁ 0 0 = 0 := by
      rw [smoothPartialV_apply]
      have hconst : (fun v : EuclideanSpace ℝ (Fin 1) ↦
          (dichotomyCounterexampleG v (roughPart (0 : E)) 0).ofLp 0) = fun _ ↦ (0 : ℝ) := by
        ext v; change ((0 : ℝ) ^ 2) / 2 = 0; norm_num
      rw [hconst, (hasFDerivAt_const (0 : ℝ) (smoothPart (0 : E))).fderiv]; rfl
    rw [h0, zero_mul]

end ConnexityProperty

/-! ### Section 2.2 (Part 2): Dissipativity and Quadratic Lyapunov Generator Bound -/

section LyapunovDissipativity
/-- Inner-product dissipativity condition $\langle f(z), z \rangle \le \alpha - \delta \|z\|^2$
with strictly positive constants $\alpha > 0$ and $\delta > 0$. -/
@[expose] def IsDissipativeDrift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → E) (α δ : ℝ) : Prop :=
  0 < α ∧ 0 < δ ∧ ∀ z : E, ⟪f z, z⟫ ≤ α - δ * ‖z‖ ^ 2
/-- Definitional characterization of `IsDissipativeDrift`. -/
@[simp, grind =] lemma isDissipativeDrift_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → E) (α δ : ℝ) :
    IsDissipativeDrift f α δ ↔ 0 < α ∧ 0 < δ ∧ ∀ z : E, ⟪f z, z⟫ ≤ α - δ * ‖z‖ ^ 2 := Iff.rfl
/-- Quadratic Lyapunov function $L(z) = 1 + \|z\|^2$ on any normed group `E`. -/
@[expose] noncomputable def lyapunovQuad {E : Type*} [NormedAddCommGroup E] (z : E) : ℝ :=
  1 + ‖z‖ ^ 2
/-- Function-level definitional equation for `lyapunovQuad`. -/
lemma lyapunovQuad_def {E : Type*} [NormedAddCommGroup E] :
    lyapunovQuad (E := E) = fun z ↦ 1 + ‖z‖ ^ 2 := rfl
/-- Pointwise evaluation of `lyapunovQuad`. -/
@[simp, grind =] lemma lyapunovQuad_apply {E : Type*} [NormedAddCommGroup E] (z : E) :
    lyapunovQuad z = 1 + ‖z‖ ^ 2 := rfl
/-- Lower bound `1 ≤ lyapunovQuad z`. -/
theorem one_le_lyapunovQuad {E : Type*} [NormedAddCommGroup E] (z : E) : 1 ≤ lyapunovQuad z :=
  le_add_of_nonneg_right (sq_nonneg ‖z‖)
/-- `lyapunovQuad` is $C^\infty$ smooth on any real inner product space. -/
theorem contDiff_lyapunovQuad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ ∞ (lyapunovQuad (E := E)) := contDiff_const.add (contDiff_norm_sq ℝ)
/-- Strict Fréchet derivative of `lyapunovQuad` at `z` equals `2 • innerSL ℝ z`. -/
theorem hasStrictFDerivAt_lyapunovQuad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : E) : HasStrictFDerivAt lyapunovQuad (2 • innerSL ℝ z) z := by
  simpa [lyapunovQuad_def] using (hasStrictFDerivAt_norm_sq z).const_add 1
/-- Fréchet derivative of `lyapunovQuad` at `z` equals `2 • innerSL ℝ z`. -/
@[simp] theorem fderiv_lyapunovQuad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : E) : fderiv ℝ lyapunovQuad z = 2 • innerSL ℝ z :=
  (hasStrictFDerivAt_lyapunovQuad z).hasFDerivAt.fderiv
/-- Second-order Itô diffusion generator
$(\mathcal{A} \varphi)(z) = D\varphi(z)(f(z)) + \frac{1}{2} \sum_k D^2\varphi(z)(\Gamma_k(z),
\Gamma_k(z))$ on `EuclideanSpace ℝ ι`. -/
noncomputable def itoDiffusionOp {ι κ : Type*} [Fintype κ]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Γ : EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (φ : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ φ z (f z) + (1 / 2 : ℝ) * ∑ k : κ,
    fderiv ℝ (fun x ↦ fderiv ℝ φ x (WithLp.toLp 2 fun i ↦ Γ z i k)) z
      (WithLp.toLp 2 fun i ↦ Γ z i k)
/-- Exact evaluation of `itoDiffusionOp f Γ` on `lyapunovQuad`:
$(\mathcal{A} L)(z) = 2 \langle f(z), z \rangle + \sum_{i, k} \Gamma_{i, k}(z)^2$. -/
theorem itoDiffusionOp_lyapunovQuad {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Γ : EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (z : EuclideanSpace ℝ ι) :
    itoDiffusionOp f Γ lyapunovQuad z = 2 * ⟪f z, z⟫ + ∑ i : ι, ∑ k : κ, (Γ z i k) ^ 2 := by
  unfold itoDiffusionOp
  have h1 : fderiv ℝ lyapunovQuad z (f z) = 2 * ⟪f z, z⟫ := by
    rw [fderiv_lyapunovQuad, smul_apply, innerSL_apply_apply, real_inner_comm, two_smul]; ring
  have h2 : ∀ k : κ, fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦
        fderiv ℝ lyapunovQuad x (WithLp.toLp 2 fun i ↦ Γ z i k)) z
          (WithLp.toLp 2 fun i ↦ Γ z i k) = 2 * ∑ i : ι, (Γ z i k) ^ 2 := fun k ↦ by
    let vk : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Γ z i k
    have hlin : (fun x : EuclideanSpace ℝ ι ↦ fderiv ℝ lyapunovQuad x vk) = ⇑(2 • innerSL ℝ vk) :=
      by ext x; simp [fderiv_lyapunovQuad, real_inner_comm]
    rw [hlin, (2 • innerSL ℝ vk).fderiv]
    simp [vk, EuclideanSpace.real_norm_sq_eq, two_smul, ← two_mul]
  rw [h1]; simp_rw [h2, ← Finset.mul_sum]
  rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, Finset.sum_comm]
/-- Foster--Lyapunov generator bound: under `IsDissipativeDrift f α δ` and Frobenius-norm bound
$\sum_{i, k} \Gamma_{i, k}(z)^2 \le M$, `itoDiffusionOp f Γ lyapunovQuad z ≤ (2α + 2δ + M) -
2δ L(z)`. -/
theorem itoDiffusionOp_lyapunovQuad_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Γ : EuclideanSpace ℝ ι → Matrix ι κ ℝ}
    {α δ M : ℝ} (hDiss : IsDissipativeDrift f α δ)
    (hΓ : ∀ z : EuclideanSpace ℝ ι, ∑ i : ι, ∑ k : κ, (Γ z i k) ^ 2 ≤ M)
    (z : EuclideanSpace ℝ ι) :
    itoDiffusionOp f Γ lyapunovQuad z ≤ (2 * α + 2 * δ + M) - 2 * δ * lyapunovQuad z := by
  rw [itoDiffusionOp_lyapunovQuad, lyapunovQuad_apply]; linarith [hDiss.2.2 z, hΓ z]
/-- Direct algebraic Foster--Lyapunov inequality on `EuclideanSpace ℝ ι`. -/
theorem lyapunovQuad_dissipative_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Γ : EuclideanSpace ℝ ι → Matrix ι κ ℝ}
    {α δ M : ℝ} (hf : ∀ z : EuclideanSpace ℝ ι, ⟪f z, z⟫ ≤ α - δ * ‖z‖ ^ 2)
    (hΓ : ∀ z : EuclideanSpace ℝ ι, ∑ i : ι, ∑ k : κ, (Γ z i k) ^ 2 ≤ M)
    (z : EuclideanSpace ℝ ι) :
    2 * ⟪f z, z⟫ + ∑ i : ι, ∑ k : κ, (Γ z i k) ^ 2 ≤
      (2 * α + 2 * δ + M) - 2 * δ * lyapunovQuad z := by
  rw [lyapunovQuad_apply]; linarith [hf z, hΓ z]
end LyapunovDissipativity

/-! ### Section 2.3: Euler--Maruyama Discretization and Proposition 2 -/

section EulerMaruyamaDelay
variable {dV dU : ℕ}
/-- Single Euler--Maruyama step
$\tilde Z_{i+1} = \tilde Z_i + \Delta f_\theta(\tilde Z_i, t_i) +
\sqrt{\Delta} \Gamma_\sigma(\tilde Z_i, t_i) u_i$. -/
@[expose] noncomputable def eulerMaruyamaStep (Δ : ℝ)
    (f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (u : EuclideanSpace ℝ (Fin dU)) :
    EuclideanSpace ℝ (Fin dV ⊕ Fin dU) :=
  z + Δ • f z t + Real.sqrt Δ • (splitDiffusionMat B z t).toEuclideanLin u
/-- Multi-step Euler--Maruyama rollout starting from step index `i` and state `z_i` over `k`
discrete steps with time grid `t` and normalized increments `u`. -/
@[expose] noncomputable def eulerMaruyamaRolloutFrom (Δ : ℝ)
    (f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (t : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin dU))
    (i : ℕ) (z_i : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) : ℕ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)
  | 0 => z_i
  | k + 1 =>
    eulerMaruyamaStep Δ f B (t (i + k)) (eulerMaruyamaRolloutFrom Δ f B t u i z_i k) (u (i + k))
/-- Global Euler--Maruyama rollout $(\tilde Z_k)_{k \in \mathbb{N}}$ starting from `z₀` at `0`. -/
@[expose] noncomputable def eulerMaruyamaRollout (Δ : ℝ)
    (f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (t : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin dU))
    (z₀ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (k : ℕ) : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) :=
  eulerMaruyamaRolloutFrom Δ f B t u 0 z₀ k
/-- Sensitivity partial derivative $\partial \tilde V_{l, i+k} / \partial \tilde U_{j, i}$ of the
$l$-th smooth component after `k` Euler--Maruyama steps with respect to the $j$-th initial rough
coordinate at step `i`. -/
noncomputable def emSmoothPartialRough (Δ : ℝ)
    (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
    (h : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dU))
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (t : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin dU)) (i k : ℕ) (l : Fin dV) (j : Fin dU)
    (z_i : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) : ℝ :=
  fderiv ℝ (fun uInit : EuclideanSpace ℝ (Fin dU) ↦
    (smoothPart (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i
      (joinState (smoothPart z_i) uInit) k)).ofLp l) (roughPart z_i) (EuclideanSpace.single j 1)
/-- Time-stepped connexity product along `q : List (Fin dV)` starting at step `i` and ending at
rough index `j : Fin dU`. -/
@[expose] noncomputable def steppedConnexityProd
    (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
    (t : ℕ → ℝ) (zr : ℕ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (i : ℕ)
    (l : Fin dV) : List (Fin dV) → Fin dU → ℝ
  | [], j => smoothPartialU g l j (zr 0) (t i)
  | q₁ :: qs, j => smoothPartialV g l q₁ (zr (qs.length + 1)) (t (i + (qs.length + 1))) *
      steppedConnexityProd g t zr i q₁ qs j
/-- Step-wise Jacobian zero/nonzero invariance across steps `0 ≤ s ≤ m` along `zr`. -/
@[expose] def HasStepJacobianDichotomy
    (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
    (t : ℕ → ℝ) (zr : ℕ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (i m : ℕ) : Prop :=
  (∀ s ≤ m, ∀ a b : Fin dV,
    smoothPartialV g a b (zr s) (t (i + s)) = 0 ↔ smoothPartialV g a b (zr 0) (t i) = 0) ∧
  (∀ s ≤ m, ∀ (a : Fin dV) (j : Fin dU),
    smoothPartialU g a j (zr s) (t (i + s)) = 0 ↔ smoothPartialU g a j (zr 0) (t i) = 0)
/-- Predicate asserting that `q : List (Fin dV)` is the unique minimal-length connexity chain for
smooth index `l : Fin dV` at `(z, t)`. -/
@[expose] def IsUniqueMinimalConnexitySeq
    (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (t : ℝ) (l : Fin dV) (q : List (Fin dV)) : Prop :=
  (∃ j : Fin dU, connexityProd g l q j z t ≠ 0) ∧
  (∀ (q' : List (Fin dV)) (j' : Fin dU),
    q'.length ≤ q.length → connexityProd g l q' j' z t ≠ 0 → q' = q)
/-- Maximal minimal-path length $m_B = \max_{l \in \mathrm{Fin}\,d_V} m_l$ ($0$ when $d_V = 0$). -/
@[expose] def maxConnexityDelay (m : Fin dV → ℕ) : ℕ := Finset.univ.sup m
/-- For elliptic models (`dV = 0`), `maxConnexityDelay m = 0`. -/
@[simp, grind =] lemma maxConnexityDelay_zero (m : Fin 0 → ℕ) : maxConnexityDelay m = 0 := rfl
/-- Each smooth index delay `m l` is bounded above by `maxConnexityDelay m`. -/
theorem le_maxConnexityDelay (m : Fin dV → ℕ) (l : Fin dV) : m l ≤ maxConnexityDelay m :=
  Finset.le_sup (Finset.mem_univ l)

section EulerMaruyamaAPI
variable (Δ : ℝ)
  (f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
  (g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV))
  (h : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dU))
  (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
  (t : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin dU))
/-- Function-level definitional equation for `eulerMaruyamaStep`. -/
lemma eulerMaruyamaStep_def : eulerMaruyamaStep Δ f B = fun τ z u ↦
    z + Δ • f z τ + Real.sqrt Δ • (splitDiffusionMat B z τ).toEuclideanLin u := rfl
/-- Pointwise evaluation of `eulerMaruyamaStep`. -/
@[simp, grind =] lemma eulerMaruyamaStep_apply (τ : ℝ) (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (u₀ : EuclideanSpace ℝ (Fin dU)) : eulerMaruyamaStep Δ f B τ z u₀ =
      z + Δ • f z τ + Real.sqrt Δ • (splitDiffusionMat B z τ).toEuclideanLin u₀ := rfl
/-- Smooth block of `eulerMaruyamaStep` for `splitDrift g h`. -/
lemma smoothPart_eulerMaruyamaStep_splitDrift (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (u₀ : EuclideanSpace ℝ (Fin dU)) :
    smoothPart (eulerMaruyamaStep Δ (splitDrift g h) B τ z u₀) =
      smoothPart z + Δ • g (smoothPart z) (roughPart z) τ := by simp [eulerMaruyamaStep_apply]
/-- Rough block of `eulerMaruyamaStep` for `splitDrift g h`. -/
lemma roughPart_eulerMaruyamaStep_splitDrift (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (u₀ : EuclideanSpace ℝ (Fin dU)) :
    roughPart (eulerMaruyamaStep Δ (splitDrift g h) B τ z u₀) =
      roughPart z + Δ • h (smoothPart z) (roughPart z) τ +
        Real.sqrt Δ • (B z τ).toEuclideanLin u₀ := by simp [eulerMaruyamaStep_apply]
/-- Zero-step evaluation of `eulerMaruyamaRolloutFrom`. -/
@[simp, grind =] lemma eulerMaruyamaRolloutFrom_zero (i : ℕ)
    (z_i : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) :
    eulerMaruyamaRolloutFrom Δ f B t u i z_i 0 = z_i := rfl
/-- One-step recursion for `eulerMaruyamaRolloutFrom`. -/
@[simp, grind =] lemma eulerMaruyamaRolloutFrom_succ (i : ℕ)
    (z_i : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (k : ℕ) :
    eulerMaruyamaRolloutFrom Δ f B t u i z_i (k + 1) = eulerMaruyamaStep Δ f B (t (i + k))
      (eulerMaruyamaRolloutFrom Δ f B t u i z_i k) (u (i + k)) := rfl
/-- Initial-state evaluation of `eulerMaruyamaRollout`. -/
@[simp, grind =] lemma eulerMaruyamaRollout_zero (z₀ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) :
    eulerMaruyamaRollout Δ f B t u z₀ 0 = z₀ := rfl
/-- One-step recursion for `eulerMaruyamaRollout`. -/
@[simp, grind =] lemma eulerMaruyamaRollout_succ (z₀ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (k : ℕ) : eulerMaruyamaRollout Δ f B t u z₀ (k + 1) =
      eulerMaruyamaStep Δ f B (t k) (eulerMaruyamaRollout Δ f B t u z₀ k) (u k) := by
  simp [eulerMaruyamaRollout]
/-- Flow-composition identity relating `eulerMaruyamaRollout` at step `i + k` to
`eulerMaruyamaRolloutFrom` started from `(i, eulerMaruyamaRollout ... i)`. -/
theorem eulerMaruyamaRollout_add (z₀ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (i k : ℕ) :
    eulerMaruyamaRollout Δ f B t u z₀ (i + k) =
      eulerMaruyamaRolloutFrom Δ f B t u i (eulerMaruyamaRollout Δ f B t u z₀ i) k := by
  induction k with
  | zero => rfl
  | succ r ih => rw [← Nat.add_assoc, eulerMaruyamaRollout_succ, eulerMaruyamaRolloutFrom_succ, ih]
/-- At `k = 0`, `emSmoothPartialRough` vanishes identically. -/
@[simp, grind =] lemma emSmoothPartialRough_zero (i : ℕ) (l : Fin dV) (j : Fin dU)
    (z_i : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) :
    emSmoothPartialRough Δ g h B t u i 0 l j z_i = 0 := by simp [emSmoothPartialRough]
/-- Base case of `steppedConnexityProd` on the empty chain. -/
@[simp, grind =] lemma steppedConnexityProd_nil (zr : ℕ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (i : ℕ) (l : Fin dV) (j : Fin dU) :
    steppedConnexityProd g t zr i l [] j = smoothPartialU g l j (zr 0) (t i) := rfl
/-- Recursive cons equation for `steppedConnexityProd`. -/
@[simp, grind =] lemma steppedConnexityProd_cons (zr : ℕ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (i : ℕ) (l q₁ : Fin dV) (qs : List (Fin dV)) (j : Fin dU) :
    steppedConnexityProd g t zr i l (q₁ :: qs) j =
      smoothPartialV g l q₁ (zr (qs.length + 1)) (t (i + (qs.length + 1))) *
        steppedConnexityProd g t zr i q₁ qs j := rfl
/-- Definitional characterization of `HasStepJacobianDichotomy`. -/
@[simp, grind =] lemma hasStepJacobianDichotomy_iff (zr : ℕ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (i m : ℕ) : HasStepJacobianDichotomy g t zr i m ↔
      (∀ s ≤ m, ∀ a b : Fin dV,
        smoothPartialV g a b (zr s) (t (i + s)) = 0 ↔ smoothPartialV g a b (zr 0) (t i) = 0) ∧
      (∀ s ≤ m, ∀ (a : Fin dV) (j : Fin dU),
        smoothPartialU g a j (zr s) (t (i + s)) = 0 ↔
          smoothPartialU g a j (zr 0) (t i) = 0) := Iff.rfl
/-- Definitional characterization of `IsUniqueMinimalConnexitySeq`. -/
@[simp, grind =] lemma isUniqueMinimalConnexitySeq_iff (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU))
    (τ : ℝ) (l : Fin dV) (q : List (Fin dV)) : IsUniqueMinimalConnexitySeq g z τ l q ↔
      (∃ j : Fin dU, connexityProd g l q j z τ ≠ 0) ∧
      (∀ (q' : List (Fin dV)) (j' : Fin dU),
        q'.length ≤ q.length → connexityProd g l q' j' z τ ≠ 0 → q' = q) := Iff.rfl
end EulerMaruyamaAPI

/-- For autonomous smooth drift (`g v u τ = g v u (t i)`), `HasJacobianDichotomyOn` on `Zset` with
`∀ s ≤ m, zr s ∈ Zset` implies `HasStepJacobianDichotomy`. -/
theorem hasStepJacobianDichotomy_of_autonomous
    {g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV)}
    {t : ℕ → ℝ} {zr : ℕ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} {i m : ℕ}
    {Zset : Set (EuclideanSpace ℝ (Fin dV ⊕ Fin dU))}
    (hAut : ∀ v u τ, g v u τ = g v u (t i))
    (hDich : HasJacobianDichotomyOn g (t i) Zset) (hMem : ∀ s ≤ m, zr s ∈ Zset) :
    HasStepJacobianDichotomy g t zr i m := by
  have hV_aut : ∀ z τ a b, smoothPartialV g a b z τ = smoothPartialV g a b z (t i) := fun _ _ _ _ ↦
    by simp only [smoothPartialV_apply, hAut]
  have hU_aut : ∀ z τ a j, smoothPartialU g a j z τ = smoothPartialU g a j z (t i) := fun _ _ _ _ ↦
    by simp only [smoothPartialU_apply, hAut]
  refine ⟨fun s hs a b ↦ ?_, fun s hs a j ↦ ?_⟩
  · rw [hV_aut]; rcases hDich.1 a b with h0 | hne <;>
      [simp [h0 (zr s) (hMem s hs), h0 (zr 0) (hMem 0 (Nat.zero_le m))];
       simp [hne (zr s) (hMem s hs), hne (zr 0) (hMem 0 (Nat.zero_le m))]]
  · rw [hU_aut]; rcases hDich.2 a j with h0 | hne <;>
      [simp [h0 (zr s) (hMem s hs), h0 (zr 0) (hMem 0 (Nat.zero_le m))];
       simp [hne (zr s) (hMem s hs), hne (zr 0) (hMem 0 (Nat.zero_le m))]]

section RolloutSensitivityProofs

variable {Δ : ℝ}
  {g : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV)}
  {h : EuclideanSpace ℝ (Fin dV) → EuclideanSpace ℝ (Fin dU) → ℝ → EuclideanSpace ℝ (Fin dU)}
  {B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ}
  {t : ℕ → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin dU)} {i : ℕ}
  {z_i : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)}

private noncomputable def emRoughPartialRough (k : ℕ) (r j : Fin dU) : ℝ :=
  fderiv ℝ (fun uInit : EuclideanSpace ℝ (Fin dU) ↦
    (roughPart (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i
      (joinState (smoothPart z_i) uInit) k)).ofLp r) (roughPart z_i) (EuclideanSpace.single j 1)

private lemma emRoughPartialRough_zero (r j : Fin dU) :
    emRoughPartialRough (Δ := Δ) (g := g) (h := h) (B := B) (t := t) (u := u) (i := i) (z_i := z_i)
      0 r j = if r = j then 1 else 0 := by
  unfold emRoughPartialRough; simp only [eulerMaruyamaRolloutFrom_zero, roughPart_joinState]
  let pr : EuclideanSpace ℝ (Fin dU) →L[ℝ] ℝ := EuclideanSpace.proj r
  change fderiv ℝ (⇑pr) (roughPart z_i) (EuclideanSpace.single j 1) = _
  rw [pr.fderiv]; change (EuclideanSpace.single j (1 : ℝ)) r = _; simp [PiLp.single_apply]

private lemma differentiableAt_eulerMaruyamaStep
    {f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)}
    {τ : ℝ} {z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)}
    (hf : DifferentiableAt ℝ (fun x ↦ f x τ) z) (hB : DifferentiableAt ℝ (fun x ↦ B x τ) z)
    (u₀ : EuclideanSpace ℝ (Fin dU)) :
    DifferentiableAt ℝ (fun x ↦ eulerMaruyamaStep Δ f B τ x u₀) z := by
  have hDiffMat : DifferentiableAt ℝ (fun x ↦ (splitDiffusionMat B x τ).toEuclideanLin u₀) z := by
    rw [differentiableAt_euclidean]; rintro (l | r)
    · have hc : (fun x ↦ ((splitDiffusionMat B x τ).toEuclideanLin u₀) (Sum.inl l)) =
          fun _ ↦ (0 : ℝ) := by ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hc]; exact differentiableAt_const (0 : ℝ)
    · have hc : (fun x ↦ ((splitDiffusionMat B x τ).toEuclideanLin u₀) (Sum.inr r)) =
          ∑ s ∈ Finset.univ, fun x ↦ B x τ r s * u₀.ofLp s := by
        ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hc]; exact DifferentiableAt.sum fun s _ ↦
        (differentiableAt_pi.mp (differentiableAt_pi.mp hB r) s).mul_const (u₀.ofLp s)
  exact (differentiableAt_id.add (hf.const_smul Δ)).add (hDiffMat.const_smul (Real.sqrt Δ))

private def RolloutDiffUpTo (m : ℕ) : Prop :=
  ∀ s ≤ m,
    DifferentiableAt ℝ (fun x ↦ splitDrift g h x (t (i + s)))
      (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i s) ∧
    DifferentiableAt ℝ (fun x ↦ B x (t (i + s)))
      (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i s)

private lemma differentiableAt_rollout_uInit : ∀ k : ℕ,
    (∀ r < k,
      DifferentiableAt ℝ (fun x ↦ splitDrift g h x (t (i + r)))
        (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i r) ∧
      DifferentiableAt ℝ (fun x ↦ B x (t (i + r)))
        (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i r)) →
    DifferentiableAt ℝ (fun uInit : EuclideanSpace ℝ (Fin dU) ↦
      eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i
        (joinState (smoothPart z_i) uInit) k) (roughPart z_i)
  | 0, _ => differentiableAt_joinState_comp (differentiableAt_const (smoothPart z_i))
      differentiableAt_id
  | k + 1, hReg => by
    have ih := differentiableAt_rollout_uInit k fun r hr ↦ hReg r (Nat.lt_succ_of_lt hr)
    obtain ⟨hf, hB⟩ := hReg k (Nat.lt_succ_self k)
    have hstep : DifferentiableAt ℝ
        (fun x ↦ eulerMaruyamaStep Δ (splitDrift g h) B (t (i + k)) x (u (i + k)))
        (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i
          (joinState (smoothPart z_i) (roughPart z_i)) k) := by
      simpa only [joinState_smoothPart_roughPart] using
        differentiableAt_eulerMaruyamaStep (Δ := Δ) hf hB (u (i + k))
    change DifferentiableAt ℝ
      ((fun x ↦ eulerMaruyamaStep Δ (splitDrift g h) B (t (i + k)) x (u (i + k))) ∘
        fun uInit ↦ eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i
          (joinState (smoothPart z_i) uInit) k) (roughPart z_i)
    exact hstep.comp (roughPart z_i) ih

private lemma emSmoothPartialRough_succ {r : ℕ}
    (hReg : RolloutDiffUpTo (Δ := Δ) (g := g) (h := h) (B := B) (t := t) (u := u) (i := i)
      (z_i := z_i) r) (l : Fin dV) (j : Fin dU) :
    emSmoothPartialRough Δ g h B t u i (r + 1) l j z_i =
      emSmoothPartialRough Δ g h B t u i r l j z_i +
        Δ * ((∑ p : Fin dV, smoothPartialV g l p
              (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i r) (t (i + r)) *
              emSmoothPartialRough Δ g h B t u i r p j z_i) +
          ∑ pU : Fin dU, smoothPartialU g l pU
              (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i r) (t (i + r)) *
              emRoughPartialRough (Δ := Δ) (g := g) (h := h) (B := B) (t := t) (u := u)
                (i := i) (z_i := z_i) r pU j) := by
  let φ := fun uInit : EuclideanSpace ℝ (Fin dU) ↦
    eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i (joinState (smoothPart z_i) uInit) r
  let zr := eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i r
  let ej : EuclideanSpace ℝ (Fin dU) := EuclideanSpace.single j 1
  let gl : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ :=
    fun x ↦ (splitDrift g h x (t (i + r))).ofLp (Sum.inl l)
  have hφ_diff : DifferentiableAt ℝ φ (roughPart z_i) :=
    differentiableAt_rollout_uInit r fun s hs ↦ hReg s hs.le
  have hf_diff := (hReg r le_rfl).1
  have hgl_fderiv : HasFDerivAt gl (fderiv ℝ gl zr) (φ (roughPart z_i)) := by
    have hpt : φ (roughPart z_i) = zr := by dsimp [φ, zr]; rw [joinState_smoothPart_roughPart]
    simpa only [hpt] using (differentiableAt_euclidean.mp hf_diff (Sum.inl l)).hasFDerivAt
  have hφ_inl_diff : DifferentiableAt ℝ (fun uInit ↦ (smoothPart (φ uInit)).ofLp l)
      (roughPart z_i) := differentiableAt_euclidean.mp hφ_diff (Sum.inl l)
  have hfun : (fun uInit : EuclideanSpace ℝ (Fin dU) ↦
      (smoothPart (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i
        (joinState (smoothPart z_i) uInit) (r + 1))).ofLp l) =
      fun uInit ↦ (smoothPart (φ uInit)).ofLp l + Δ * gl (φ uInit) := by
    ext uInit; simp [φ, gl, eulerMaruyamaRolloutFrom_succ]
  have htot : HasFDerivAt (fun uInit ↦ (smoothPart (φ uInit)).ofLp l + Δ * gl (φ uInit))
      (fderiv ℝ (fun uInit ↦ (smoothPart (φ uInit)).ofLp l) (roughPart z_i) +
        Δ • ((fderiv ℝ gl zr).comp (fderiv ℝ φ (roughPart z_i)))) (roughPart z_i) :=
    hφ_inl_diff.hasFDerivAt.add ((hgl_fderiv.comp (roughPart z_i) hφ_diff.hasFDerivAt).const_mul Δ)
  unfold emSmoothPartialRough; rw [hfun, htot.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  congr 1; congr 1
  rw [fderiv_splitDrift_inl_apply hf_diff l (fderiv ℝ φ (roughPart z_i) ej)]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun p _ ↦ by rw [fderiv_euclidean_ofLp hφ_diff (Sum.inl p) ej]; rfl)
    (Finset.sum_congr rfl fun pU _ ↦ by rw [fderiv_euclidean_ofLp hφ_diff (Sum.inr pU) ej]; rfl)

private lemma steppedConnexityProd_eq_zero_iff {zr : ℕ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)}
    {m : ℕ} (hDich : HasStepJacobianDichotomy g t zr i m)
    {l : Fin dV} {q : List (Fin dV)} (hq : q.length ≤ m) (j : Fin dU) :
    steppedConnexityProd g t zr i l q j = 0 ↔ connexityProd g l q j (zr 0) (t i) = 0 := by
  induction q generalizing l with
  | nil => rfl
  | cons q₁ qs ih =>
    simp only [List.length_cons] at hq
    rw [steppedConnexityProd_cons, connexityProd_cons, mul_eq_zero, mul_eq_zero,
      hDich.1 (qs.length + 1) hq l q₁, ih (Nat.le_of_succ_le hq)]

/-- Universal vanishing of `emSmoothPartialRough` below minimal connexity length. -/
theorem emSmoothPartialRough_eq_zero_of_forall_lt {m : ℕ}
    (hReg : ∀ s ≤ m,
      DifferentiableAt ℝ (fun x ↦ splitDrift g h x (t (i + s)))
        (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i s) ∧
      DifferentiableAt ℝ (fun x ↦ B x (t (i + s)))
        (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i s))
    (hDich : HasStepJacobianDichotomy g t
      (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i) i m) :
    ∀ {k : ℕ}, k ≤ m + 1 → ∀ (a : Fin dV) (j : Fin dU),
      (∀ (q : List (Fin dV)) (pU : Fin dU), q.length < k →
        connexityProd g a q pU z_i (t i) = 0) →
      emSmoothPartialRough Δ g h B t u i k a j z_i = 0 := by
  let zr := eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i
  intro k; induction k with
  | zero => intro _ a j _; exact emSmoothPartialRough_zero Δ g h B t u i a j z_i
  | succ r ih =>
    intro hr a j hZero
    have hrm : r ≤ m := Nat.le_of_succ_le_succ hr
    rw [emSmoothPartialRough_succ (fun s hs ↦ hReg s (hs.trans hrm)) a j]
    have h1 : emSmoothPartialRough Δ g h B t u i r a j z_i = 0 :=
      ih (Nat.le_of_succ_le hr) a j fun q pU hq ↦ hZero q pU (Nat.lt_succ_of_lt hq)
    have h2 : ∑ p : Fin dV, smoothPartialV g a p (zr r) (t (i + r)) *
        emSmoothPartialRough Δ g h B t u i r p j z_i = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        by_cases hp0 : smoothPartialV g a p (zr r) (t (i + r)) = 0
        · rw [hp0, zero_mul]
        · have hp0' : smoothPartialV g a p z_i (t i) ≠ 0 :=
            fun h0 ↦ hp0 ((hDich.1 r hrm a p).mpr h0)
          rw [ih (Nat.le_of_succ_le hr) p j fun qs pU hqs ↦
            (mul_eq_zero.mp (hZero (p :: qs) pU (Nat.succ_lt_succ hqs))).resolve_left hp0',
            mul_zero]
    have h3 : ∑ pU : Fin dU, smoothPartialU g a pU (zr r) (t (i + r)) *
        emRoughPartialRough (Δ := Δ) (g := g) (h := h) (B := B) (t := t) (u := u)
          (i := i) (z_i := z_i) r pU j = 0 :=
      Finset.sum_eq_zero fun pU _ ↦ by
        rw [(hDich.2 r hrm a pU).mpr (hZero [] pU (Nat.zero_lt_succ r)), zero_mul]
    rw [h1, h2, h3]; ring

private lemma emSmoothPartialRough_eq_sum_chains {m : ℕ}
    (hReg : RolloutDiffUpTo (Δ := Δ) (g := g) (h := h) (B := B) (t := t) (u := u) (i := i)
      (z_i := z_i) m)
    (hDich : HasStepJacobianDichotomy g t
      (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i) i m) :
    ∀ {d : ℕ}, d ≤ m → ∀ (a : Fin dV) (j : Fin dU),
      (∀ (q : List (Fin dV)) (pU : Fin dU), q.length < d →
        connexityProd g a q pU z_i (t i) = 0) →
      emSmoothPartialRough Δ g h B t u i (d + 1) a j z_i =
        Δ ^ (d + 1) * ∑ q : Fin d → Fin dV, steppedConnexityProd g t
          (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i) i a (List.ofFn q) j := by
  let zr := eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i
  intro d; induction d with
  | zero =>
    intro _ a j _
    rw [emSmoothPartialRough_succ (fun s hs ↦ hReg s (hs.trans (Nat.zero_le m))) a j]
    simp only [emSmoothPartialRough_zero, mul_zero, Finset.sum_const_zero, zero_add,
      emRoughPartialRough_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, pow_one, Nat.add_zero, eulerMaruyamaRolloutFrom_zero]
    have huniq : (Finset.univ : Finset (Fin 0 → Fin dV)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext x; exact Fin.elim0 x
    rw [huniq, Finset.sum_singleton, List.ofFn_zero, steppedConnexityProd_nil,
      eulerMaruyamaRolloutFrom_zero]
  | succ d ih =>
    intro hdm a j hZero
    rw [emSmoothPartialRough_succ (fun s hs ↦ hReg s (hs.trans hdm)) a j]
    have h1 : emSmoothPartialRough Δ g h B t u i (d + 1) a j z_i = 0 :=
      emSmoothPartialRough_eq_zero_of_forall_lt hReg hDich (Nat.le_succ_of_le hdm) a j hZero
    have h3 : ∑ pU : Fin dU, smoothPartialU g a pU (zr (d + 1)) (t (i + (d + 1))) *
        emRoughPartialRough (Δ := Δ) (g := g) (h := h) (B := B) (t := t) (u := u)
          (i := i) (z_i := z_i) (d + 1) pU j = 0 :=
      Finset.sum_eq_zero fun pU _ ↦ by
        rw [(hDich.2 (d + 1) hdm a pU).mpr (hZero [] pU (Nat.zero_lt_succ d)), zero_mul]
    have h2 : ∀ p : Fin dV,
        smoothPartialV g a p (zr (d + 1)) (t (i + (d + 1))) *
          emSmoothPartialRough Δ g h B t u i (d + 1) p j z_i =
        Δ ^ (d + 1) * ∑ qs : Fin d → Fin dV,
          steppedConnexityProd g t zr i a (p :: List.ofFn qs) j := fun p ↦ by
      by_cases hp0 : smoothPartialV g a p (zr (d + 1)) (t (i + (d + 1))) = 0
      · rw [hp0, zero_mul]; symm
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun qs _ ↦ ?_)
        rw [steppedConnexityProd_cons, List.length_ofFn, hp0, zero_mul]
      · have hp0' : smoothPartialV g a p z_i (t i) ≠ 0 :=
          fun h0 ↦ hp0 ((hDich.1 (d + 1) hdm a p).mpr h0)
        have hp_ih := ih (Nat.le_of_succ_le hdm) p j fun qs pU hqs ↦
          (mul_eq_zero.mp (hZero (p :: qs) pU (Nat.succ_lt_succ hqs))).resolve_left hp0'
        rw [hp_ih, ← mul_assoc, mul_comm _ (Δ ^ (d + 1)), mul_assoc, Finset.mul_sum]
        exact congrArg (Δ ^ (d + 1) * ·)
          (Finset.sum_congr rfl fun qs _ ↦ by rw [steppedConnexityProd_cons, List.length_ofFn])
    rw [h1, h3, zero_add, add_zero, Finset.sum_congr rfl fun p _ ↦ h2 p, ← Finset.mul_sum,
      ← mul_assoc, ← pow_succ']; congr 1
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin dV)
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    have he : e pq = Fin.cons pq.1 pq.2 := rfl
    rw [he, List.ofFn_succ]; rfl

/-- Exact closed-form formula for the $(m_l + 1)$-step Euler--Maruyama sensitivity
$\partial \tilde V_{l, i+m_l+1} / \partial \tilde U_{j, i}$ when `q` is the unique minimal-length
connexity chain for `l`. -/
theorem emSmoothPartialRough_eq_pow_mul_steppedConnexityProd {l : Fin dV} {q : List (Fin dV)}
    (hUniq : IsUniqueMinimalConnexitySeq g z_i (t i) l q)
    (hReg : ∀ s ≤ q.length,
      DifferentiableAt ℝ (fun x ↦ splitDrift g h x (t (i + s)))
        (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i s) ∧
      DifferentiableAt ℝ (fun x ↦ B x (t (i + s)))
        (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i s))
    (hDich : HasStepJacobianDichotomy g t
      (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i) i q.length) (j : Fin dU) :
    emSmoothPartialRough Δ g h B t u i (q.length + 1) l j z_i =
      Δ ^ (q.length + 1) * steppedConnexityProd g t
        (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i) i l q j := by
  have hlt_zero : ∀ (q' : List (Fin dV)) (pU : Fin dU),
      q'.length < q.length → connexityProd g l q' pU z_i (t i) = 0 := by
    intro q' pU hlt; by_contra hne
    have heq := hUniq.2 q' pU hlt.le hne; subst heq; exact lt_irrefl _ hlt
  rw [emSmoothPartialRough_eq_sum_chains hReg hDich le_rfl l j hlt_zero]; congr 1
  let f₀ : Fin q.length → Fin dV := q.get
  have hf₀ : List.ofFn f₀ = q := List.ofFn_get q
  rw [Finset.sum_eq_single f₀]
  · rw [hf₀]
  · intro f _ hne
    rw [steppedConnexityProd_eq_zero_iff hDich (by rw [List.length_ofFn])]
    by_contra hprod_ne
    exact hne (List.ofFn_injective ((hUniq.2 (List.ofFn f) j (by rw [List.length_ofFn])
      hprod_ne).trans hf₀.symm))
  · intro habs; exact False.elim (habs (Finset.mem_univ f₀))

/-- Discrete noise-propagation delay theorem for the Euler--Maruyama scheme: if `q` is the unique
minimal-length connexity chain for smooth index `l : Fin dV` at `(z_i, t i)`, `Δ > 0`, and the
rollout steps `0 ≤ s ≤ q.length` satisfy differentiability and `HasStepJacobianDichotomy`, then
there exists `j : Fin dU` such that `emSmoothPartialRough Δ g h B t u i k l j z_i = 0` for all
`k ≤ q.length` and `emSmoothPartialRough Δ g h B t u i (q.length + 1) l j z_i ≠ 0`. -/
theorem emSmoothPartialRough_eq_zero_and_ne_zero (hΔ : 0 < Δ) {l : Fin dV} {q : List (Fin dV)}
    (hUniq : IsUniqueMinimalConnexitySeq g z_i (t i) l q)
    (hReg : ∀ s ≤ q.length,
      DifferentiableAt ℝ (fun x ↦ splitDrift g h x (t (i + s)))
        (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i s) ∧
      DifferentiableAt ℝ (fun x ↦ B x (t (i + s)))
        (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i s))
    (hDich : HasStepJacobianDichotomy g t
      (eulerMaruyamaRolloutFrom Δ (splitDrift g h) B t u i z_i) i q.length) :
    ∃ j : Fin dU,
      (∀ k ≤ q.length, emSmoothPartialRough Δ g h B t u i k l j z_i = 0) ∧
      emSmoothPartialRough Δ g h B t u i (q.length + 1) l j z_i ≠ 0 := by
  obtain ⟨j, hj⟩ := hUniq.1
  refine ⟨j, fun k hk ↦ emSmoothPartialRough_eq_zero_of_forall_lt hReg hDich
      (Nat.le_succ_of_le hk) l j fun q' pU hq' ↦ ?_, ?_⟩
  · have hlt : q'.length < q.length := lt_of_lt_of_le hq' hk
    by_contra hne; have heq := hUniq.2 q' pU hlt.le hne; subst heq; exact lt_irrefl _ hlt
  · rw [emSmoothPartialRough_eq_pow_mul_steppedConnexityProd hUniq hReg hDich j]
    exact mul_ne_zero (pow_ne_zero _ hΔ.ne') fun hstep0 ↦
      hj ((steppedConnexityProd_eq_zero_iff hDich le_rfl j).mp hstep0)

end RolloutSensitivityProofs

end EulerMaruyamaDelay

/-! ### Section 2.4: Lagged Pseudo-Linear Formulation and Proposition 3 -/

section LaggedPseudoLinear
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Pseudo-linear drift decomposition $A_\theta(z, t) z + r_\theta(t) = f_\theta(z, t)$ on
`EuclideanSpace ℝ ι`. -/
@[expose] def IsPseudoLinearDecomp (f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) : Prop :=
  ∀ z t, (A z t).toEuclideanLin z + r t = f z t
/-- Definitional characterization of `IsPseudoLinearDecomp`. -/
@[simp, grind =] lemma isPseudoLinearDecomp_iff (f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) :
    IsPseudoLinearDecomp f A r ↔ ∀ z t, (A z t).toEuclideanLin z + r t = f z t := Iff.rfl
/-- One-step Euler--Maruyama state-transition matrix $\mathbf{A} = I + \Delta M$. -/
@[expose] def discreteTransMat {κ : Type*} [DecidableEq κ] (Δ : ℝ) (M : Matrix κ κ ℝ) :
    Matrix κ κ ℝ :=
  1 + Δ • M
/-- Pointwise evaluation of `discreteTransMat`. -/
@[simp, grind =] lemma discreteTransMat_apply {κ : Type*} [DecidableEq κ] (Δ : ℝ)
    (M : Matrix κ κ ℝ) : discreteTransMat Δ M = 1 + Δ • M := rfl
/-- Action of `discreteTransMat Δ M` on a Euclidean vector `z`. -/
theorem toEuclideanLin_discreteTransMat (Δ : ℝ) (M : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    (discreteTransMat Δ M).toEuclideanLin z = z + Δ • M.toEuclideanLin z := by
  simp [discreteTransMat_apply, map_add, map_smul]
/-- Sequential left matrix product $\prod_{r=0}^{k-1} M_{\mathrm{start}+r} =
M_{\mathrm{start}+k-1} \cdots M_{\mathrm{start}}$ over `k` consecutive steps starting at `start`. -/
@[expose] def seqLeftProd (M : ℕ → Matrix ι ι ℝ) (start : ℕ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | k + 1 => M (start + k) * seqLeftProd M start k
/-- Zero-factor base case `seqLeftProd M start 0 = 1`. -/
@[simp, grind =] lemma seqLeftProd_zero (M : ℕ → Matrix ι ι ℝ) (start : ℕ) :
    seqLeftProd M start 0 = 1 := rfl
/-- Left-multiplying step recursion for `seqLeftProd`. -/
@[simp, grind =] lemma seqLeftProd_succ (M : ℕ → Matrix ι ι ℝ) (start k : ℕ) :
    seqLeftProd M start (k + 1) = M (start + k) * seqLeftProd M start k := rfl
/-- Single-factor evaluation `seqLeftProd M start 1 = M start`. -/
lemma seqLeftProd_one (M : ℕ → Matrix ι ι ℝ) (start : ℕ) :
    seqLeftProd M start 1 = M start := by simp [seqLeftProd]
/-- Interval-indexed sequential left matrix product $\prod_{j=a}^{b} M_j = M_b M_{b-1} \cdots M_a$,
with empty-product convention $\prod_{j=b+1}^{b} M_j = I$ whenever $a > b$. -/
def seqLeftProdIcc (M : ℕ → Matrix ι ι ℝ) (a b : ℕ) : Matrix ι ι ℝ :=
  if a ≤ b then seqLeftProd M a (b + 1 - a) else 1
/-- When `a ≤ b`, `seqLeftProdIcc M a b = seqLeftProd M a (b + 1 - a)`. -/
theorem seqLeftProdIcc_of_le (M : ℕ → Matrix ι ι ℝ) {a b : ℕ} (hab : a ≤ b) :
    seqLeftProdIcc M a b = seqLeftProd M a (b + 1 - a) := by unfold seqLeftProdIcc; split_ifs; rfl
/-- Empty-interval convention $\prod_{j=b+1}^{b} M_j = I$. -/
@[simp, grind =] theorem seqLeftProdIcc_succ_left (M : ℕ → Matrix ι ι ℝ) (b : ℕ) :
    seqLeftProdIcc M (b + 1) b = 1 := by unfold seqLeftProdIcc; split_ifs with h <;> [omega; rfl]
/-- Singleton-interval evaluation $\prod_{j=a}^{a} M_j = M_a$. -/
@[simp, grind =] theorem seqLeftProdIcc_self (M : ℕ → Matrix ι ι ℝ) (a : ℕ) :
    seqLeftProdIcc M a a = M a := by
  rw [seqLeftProdIcc_of_le M le_rfl, Nat.add_sub_cancel_left, seqLeftProd_one]
/-- Expresses `seqLeftProd M i (mB + 1)` via `seqLeftProdIcc M i (i + mB)`. -/
theorem seqLeftProd_eq_seqLeftProdIcc (M : ℕ → Matrix ι ι ℝ) (i mB : ℕ) :
    seqLeftProd M i (mB + 1) = seqLeftProdIcc M i (i + mB) := by
  rw [seqLeftProdIcc_of_le M (Nat.le_add_right i mB)]; congr 1; omega
/-- Expresses `seqLeftProd M (i + r + 1) (mB - r)` for `r ≤ mB` via `seqLeftProdIcc`. -/
theorem seqLeftProd_tail_eq_seqLeftProdIcc (M : ℕ → Matrix ι ι ℝ) {i mB r : ℕ} (hr : r ≤ mB) :
    seqLeftProd M (i + r + 1) (mB - r) = seqLeftProdIcc M (i + r + 1) (i + mB) := by
  unfold seqLeftProdIcc; split_ifs with h
  · congr 1; omega
  · have hrm : r = mB := by omega
    subst hrm; simp
/-- Under `IsPseudoLinearDecomp f A r`, a single `eulerMaruyamaStep` coincides with the
pseudo-linear state-transition step. -/
theorem eulerMaruyamaStep_eq_pseudoLinear {dV dU : ℕ} (Δ : ℝ)
    {f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)}
    {A : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ →
      Matrix (Fin dV ⊕ Fin dU) (Fin dV ⊕ Fin dU) ℝ}
    {r : ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} (hDecomp : IsPseudoLinearDecomp f A r)
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (u : EuclideanSpace ℝ (Fin dU)) :
    eulerMaruyamaStep Δ f B t z u =
      (discreteTransMat Δ (A z t)).toEuclideanLin z + Δ • r t +
        Real.sqrt Δ • (splitDiffusionMat B z t).toEuclideanLin u := by
  rw [eulerMaruyamaStep_apply, ← hDecomp z t, smul_add, toEuclideanLin_discreteTransMat]; abel
/-- Equivalence of the global `eulerMaruyamaRollout` recursion with the pseudo-linear optimal
control state recursion under `IsPseudoLinearDecomp f A r`. -/
theorem eulerMaruyamaRollout_succ_eq_pseudoLinear {dV dU : ℕ} (Δ : ℝ)
    {f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)}
    {A : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ →
      Matrix (Fin dV ⊕ Fin dU) (Fin dV ⊕ Fin dU) ℝ}
    {r : ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} (hDecomp : IsPseudoLinearDecomp f A r)
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (t : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin dU))
    (z₀ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (k : ℕ) :
    eulerMaruyamaRollout Δ f B t u z₀ (k + 1) =
      (discreteTransMat Δ (A (eulerMaruyamaRollout Δ f B t u z₀ k) (t k))).toEuclideanLin
        (eulerMaruyamaRollout Δ f B t u z₀ k) + Δ • r (t k) +
      Real.sqrt Δ • (splitDiffusionMat B (eulerMaruyamaRollout Δ f B t u z₀ k)
        (t k)).toEuclideanLin (u k) := by
  rw [eulerMaruyamaRollout_succ, eulerMaruyamaStep_eq_pseudoLinear Δ hDecomp]
private lemma toEuclideanLin_mul_apply (M N : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by simp
/-- Lagged $(m_B + 1)$-step pseudo-linear expansion: any state sequence `Z : ℕ → EuclideanSpace ℝ ι`
evolving via $Z_{k+1} = \mathbf{A}_k Z_k + \Delta r_k + \sqrt{\Delta} \Gamma_k u_k$ satisfies the
explicit $(m_B + 1)$-step representation in terms of `seqLeftProd`. -/
theorem lagged_pseudoLinear_expansion {κ : Type*} [Fintype κ] [DecidableEq κ] {Δ : ℝ}
    {A_disc : ℕ → Matrix ι ι ℝ} {r_vec : ℕ → EuclideanSpace ℝ ι}
    {Γ_mat : ℕ → Matrix ι κ ℝ} {u : ℕ → EuclideanSpace ℝ κ} {Z : ℕ → EuclideanSpace ℝ ι}
    (hStep : ∀ k : ℕ, Z (k + 1) =
      (A_disc k).toEuclideanLin (Z k) + Δ • r_vec k +
        Real.sqrt Δ • (Γ_mat k).toEuclideanLin (u k)) (i mB : ℕ) :
    Z (i + mB + 1) =
      (seqLeftProd A_disc i (mB + 1)).toEuclideanLin (Z i) +
        (∑ r ∈ Finset.range (mB + 1),
          (seqLeftProd A_disc (i + r + 1) (mB - r)).toEuclideanLin (Δ • r_vec (i + r))) +
        ∑ r ∈ Finset.range (mB + 1),
          (seqLeftProd A_disc (i + r + 1) (mB - r)).toEuclideanLin
            (Real.sqrt Δ • (Γ_mat (i + r)).toEuclideanLin (u (i + r))) := by
  induction mB with
  | zero => simp [hStep i]
  | succ m ih =>
    have hstep_m := hStep (i + m + 1)
    rw [show i + (m + 1) + 1 = (i + m + 1) + 1 by omega, hstep_m, ih]
    simp only [map_add, map_sum]
    have hhead : (A_disc (i + m + 1)).toEuclideanLin
        ((seqLeftProd A_disc i (m + 1)).toEuclideanLin (Z i)) =
        (seqLeftProd A_disc i (m + 2)).toEuclideanLin (Z i) := by
      rw [← toEuclideanLin_mul_apply, show i + m + 1 = i + (m + 1) by omega, ← seqLeftProd_succ]
    have hsum_step (v : ℕ → EuclideanSpace ℝ ι) :
        (∑ r ∈ Finset.range (m + 1),
          (A_disc (i + m + 1)).toEuclideanLin
            ((seqLeftProd A_disc (i + r + 1) (m - r)).toEuclideanLin (v (i + r)))) +
          v (i + m + 1) =
        ∑ r ∈ Finset.range (m + 2),
          (seqLeftProd A_disc (i + r + 1) (m + 1 - r)).toEuclideanLin (v (i + r)) := by
      conv_rhs => rw [Finset.sum_range_succ]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r hr ↦ ?_) (by simp [Nat.add_assoc])
      rw [Finset.mem_range] at hr
      rw [← toEuclideanLin_mul_apply, show i + m + 1 = (i + r + 1) + (m - r) by omega,
        ← seqLeftProd_succ, show m - r + 1 = m + 1 - r by omega]
    rw [hhead, ← hsum_step (fun k ↦ Δ • r_vec k),
      ← hsum_step (fun k ↦ Real.sqrt Δ • (Γ_mat k).toEuclideanLin (u k))]; abel
/-- Specialization of `lagged_pseudoLinear_expansion` directly to `eulerMaruyamaRollout` on
`EuclideanSpace ℝ (Fin dV ⊕ Fin dU)` under `IsPseudoLinearDecomp f A r`. -/
theorem eulerMaruyamaRollout_lagged_pseudoLinear {dV dU : ℕ} (Δ : ℝ)
    {f : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)}
    {A : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ →
      Matrix (Fin dV ⊕ Fin dU) (Fin dV ⊕ Fin dU) ℝ}
    {r : ℝ → EuclideanSpace ℝ (Fin dV ⊕ Fin dU)} (hDecomp : IsPseudoLinearDecomp f A r)
    (B : EuclideanSpace ℝ (Fin dV ⊕ Fin dU) → ℝ → Matrix (Fin dU) (Fin dU) ℝ)
    (t : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin dU))
    (z₀ : EuclideanSpace ℝ (Fin dV ⊕ Fin dU)) (i mB : ℕ) :
    let Z := eulerMaruyamaRollout Δ f B t u z₀
    let A_disc := fun k ↦ discreteTransMat Δ (A (Z k) (t k))
    Z (i + mB + 1) =
      (seqLeftProd A_disc i (mB + 1)).toEuclideanLin (Z i) +
        (∑ s ∈ Finset.range (mB + 1),
          (seqLeftProd A_disc (i + s + 1) (mB - s)).toEuclideanLin (Δ • r (t (i + s)))) +
        ∑ s ∈ Finset.range (mB + 1),
          (seqLeftProd A_disc (i + s + 1) (mB - s)).toEuclideanLin
            (Real.sqrt Δ • (splitDiffusionMat B (Z (i + s)) (t (i + s))).toEuclideanLin
              (u (i + s))) :=
  lagged_pseudoLinear_expansion (eulerMaruyamaRollout_succ_eq_pseudoLinear Δ hDecomp B t u z₀) i mB
end LaggedPseudoLinear

end Papers.arxiv_2108_05775

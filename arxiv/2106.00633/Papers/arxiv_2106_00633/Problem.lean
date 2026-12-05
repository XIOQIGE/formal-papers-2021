module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philip Trautmann and Daniel Walter,
"A fast Primal-Dual-Active-Jump method for minimization in $\mathrm{BV}((0,T);\mathbb{R}^d)$",
arXiv:2106.00633 (arXiv:2106.00633v1), https://arxiv.org/abs/2106.00633.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.BoundedVariation.VectorInterval.Basic
public import PaperLib.Analysis.BoundedVariation.VectorInterval.Compactness
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Deriv

/-!
# Variational BV Optimization Problem, Existence, and Sparse Reformulation

Formalizes the infinite-dimensional bounded-variation optimization problem
$$
\min_{u \in \mathrm{BV}((0,T);\mathbb{R}^d)}
  \bigl[ F(K u) + \beta \lVert u' \rVert_{\mathcal{M}} \bigr]
$$
over a real Hilbert observation space $Y$, together with its equivalent sparse measure-and-offset
reformulation over $\mathcal{M}_{\mathrm{bv}}((0,T);\mathbb{R}^d) \times \mathbb{R}^d$ via the
reconstruction isomorphism $B$.

## Main declarations

- `Papers.«arxiv-2106.00633».BVSpace`, `Papers.«arxiv-2106.00633».BVMeas`: ambient spaces
  $\mathrm{BV}((0,T);\mathbb{R}^d)$ and $\mathcal{M}_{\mathrm{bv}}((0,T);\mathbb{R}^d)$.
- `Papers.«arxiv-2106.00633».obsOp`, `Papers.«arxiv-2106.00633».calK`,
  `Papers.«arxiv-2106.00633».calKMeas`: observation operator $K$ restricted to $\mathrm{BV}$ and
  composed observation $\mathcal{K} = K \circ B$.
- `Papers.«arxiv-2106.00633».bvObjective`, `Papers.«arxiv-2106.00633».sparseObjective`,
  `Papers.«arxiv-2106.00633».bvMinVal`, `Papers.«arxiv-2106.00633».IsBVMinimizer`:
  primal and sparse objective functionals, optimal value, and minimizer predicate.
- `Papers.«arxiv-2106.00633».IsRadiallyUnbounded`, `Papers.«arxiv-2106.00633».gradF`,
  `Papers.«arxiv-2106.00633».gradF_sub_le`, `Papers.«arxiv-2106.00633».gradF_sub_lt`:
  radial unboundedness and Hilbert-space Riesz gradient of $F$ with first-order convexity bounds.
- `Papers.«arxiv-2106.00633».bddBelow_range_bvObjective`,
  `Papers.«arxiv-2106.00633».exists_bvMinimizer`:
  existence of a primal BV minimizer via weak-$*$ sequential compactness and $L^2$ continuity.
- `Papers.«arxiv-2106.00633».bvReconstructionIso`,
  `Papers.«arxiv-2106.00633».bvObjective_operatorB`,
  `Papers.«arxiv-2106.00633».isBVMinimizer_iff_sparseMinimizer`:
  isomorphism $B$ and equivalence between the primal BV and sparse measure-and-offset problems.

## Source correspondence

Reference: `arXiv:2106.00633v1` (`SuperfastBV.tex`, Sections 2–3 up to `prop:equivalence`):

- `\label{def:bvprob}` — `BVSpace`, `obsOp`, `bvObjective`, `bvMinVal`, `IsBVMinimizer`.
- `\label{ass:problem}` — `IsRadiallyUnbounded`, `gradF`.
- `\label{prop:existence}` — `bddBelow_range_bvObjective`, `exists_bvMinimizer`.
- `\label{def:Boperator}`, `\label{prop:equivalence}`, `\label{def:sparsebvprop}` —
  `BVMeas`, `calK`, `calKMeas`, `sparseObjective`, `bvReconstructionIso`,
  `bvObjective_operatorB`, `isBVMinimizer_iff_sparseMinimizer`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology InnerProductSpace MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

/-! ### 1. Spaces, observation operators, and objective functionals -/

/-- Ambient Banach space $\mathrm{BV}((0, T); \mathbb{R}^d)$ of $\mathbb{R}^d$-valued functions of
bounded distributional variation on $(0, T)$. -/
abbrev BVSpace (T : ℝ) (d : ℕ) : Type :=
  VectorIntervalBV 0 T (EuclideanSpace ℝ (Fin d))

/-- Banach space $\mathcal{M}_{\mathrm{bv}}((0, T); \mathbb{R}^d)$ of $\mathbb{R}^d$-valued
regular Borel vector measures of bounded total variation on $(0, T)$. -/
abbrev BVMeas (T : ℝ) (d : ℕ) : Type :=
  VectorMeasure.boundedVariationSubmodule (Ioo (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))

section OperatorsAndObjectives

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Observation operator $K$ restricted from $L^2((0, T); \mathbb{R}^d)$ to
$\mathrm{BV}((0, T); \mathbb{R}^d)$ via the continuous embedding `VectorIntervalBV.toLp2`. -/
def obsOp (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y) :
    BVSpace T d →L[ℝ] Y :=
  K.comp (VectorIntervalBV.toLp2 hT)

theorem obsOp_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y) :
    obsOp hT K = K.comp (VectorIntervalBV.toLp2 hT) := by rfl

@[simp]
theorem obsOp_apply (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (u : BVSpace T d) :
    obsOp hT K u = K (VectorIntervalBV.toLp2 hT u) := by rfl

/-- Composed observation operator $\mathcal{K} = K \circ B$ on
$\mathcal{M}_{\mathrm{bv}}((0, T); \mathbb{R}^d) \times \mathbb{R}^d$. -/
def calK (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y) :
    BVMeas T d × EuclideanSpace ℝ (Fin d) →L[ℝ] Y :=
  (obsOp hT K).comp (VectorIntervalBV.operatorB hT)

theorem calK_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y) :
    calK hT K = (obsOp hT K).comp (VectorIntervalBV.operatorB hT) := by rfl

@[simp]
theorem calK_apply (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (p : BVMeas T d × EuclideanSpace ℝ (Fin d)) :
    calK hT K p = obsOp hT K (VectorIntervalBV.operatorB hT p) := by rfl

/-- Measure-only slice $q \mapsto \mathcal{K}(q, 0)$ of the composed observation operator. -/
def calKMeas (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y) :
    BVMeas T d →L[ℝ] Y where
  toFun q := calK hT K (q, 0)
  map_add' q₁ q₂ := by
    rw [← map_add]
    exact congrArg (calK hT K) (Prod.ext rfl (add_zero 0).symm)
  map_smul' r q := by
    rw [← map_smul]
    exact congrArg (calK hT K) (Prod.ext rfl (smul_zero r).symm)
  cont := (calK hT K).continuous.comp (continuous_id.prodMk continuous_const)

theorem calKMeas_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y) :
    (calKMeas hT K : BVMeas T d → Y) = fun q ↦ calK hT K (q, 0) := by rfl

@[simp]
theorem calKMeas_apply (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (q : BVMeas T d) :
    calKMeas hT K q = calK hT K (q, 0) := by rfl

/-- Additive decomposition `calK hT K (q, c) = calKMeas hT K q + calK hT K (0, c)`. -/
theorem calK_eq_add (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (q : BVMeas T d) (c : EuclideanSpace ℝ (Fin d)) :
    calK hT K (q, c) = calKMeas hT K q + calK hT K (0, c) := by
  have hp : (q, c) = (q, (0 : EuclideanSpace ℝ (Fin d))) + (0, c) := by ext <;> simp
  rw [hp, map_add, calKMeas_apply]

/-- Primal BV objective functional $j(u) = F(Ku) + \beta \lVert u' \rVert_{\mathcal{M}}$. -/
def bvObjective (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (u : BVSpace T d) : ℝ :=
  F (obsOp hT K u) + β * ‖u.derivMeasure‖

theorem bvObjective_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (u : BVSpace T d) :
    bvObjective hT K F β u = F (obsOp hT K u) + β * ‖u.derivMeasure‖ := by rfl

/-- Equivalent sparse measure-and-offset objective $(q, c) \mapsto F(\mathcal{K}(q, c)) +
\beta \lVert q \rVert_{\mathcal{M}}$. -/
def sparseObjective (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (p : BVMeas T d × EuclideanSpace ℝ (Fin d)) : ℝ :=
  F (calK hT K p) + β * ‖p.1‖

theorem sparseObjective_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (p : BVMeas T d × EuclideanSpace ℝ (Fin d)) :
    sparseObjective hT K F β p = F (calK hT K p) + β * ‖p.1‖ := by rfl

/-- Evaluating `bvObjective` on `VectorIntervalBV.operatorB hT p` yields `sparseObjective`. -/
theorem bvObjective_operatorB (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (p : BVMeas T d × EuclideanSpace ℝ (Fin d)) :
    bvObjective hT K F β (VectorIntervalBV.operatorB hT p) = sparseObjective hT K F β p := by
  rw [bvObjective_def, sparseObjective_def, calK_apply, VectorIntervalBV.derivMeasure_operatorB]

/-- Expressing `bvObjective` in terms of `sparseObjective` at `(u.derivMeasure, u.meanValue)`. -/
theorem bvObjective_eq_sparseObjective (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (u : BVSpace T d) :
    bvObjective hT K F β u = sparseObjective hT K F β (u.derivMeasure, u.meanValue) := by
  rw [← bvObjective_operatorB hT K F β (u.derivMeasure, u.meanValue),
    VectorIntervalBV.operatorB_derivMeasure_meanValue]

/-- Infimum value of `bvObjective hT K F β` over `BVSpace T d`. -/
def bvMinVal (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) : ℝ :=
  sInf (Set.range (bvObjective hT K F β))

theorem bvMinVal_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) :
    bvMinVal hT K F β = sInf (Set.range (bvObjective hT K F β)) := by rfl

/-- Predicate asserting that `uOpt : BVSpace T d` is a global minimizer of
`bvObjective hT K F β`. -/
def IsBVMinimizer (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uOpt : BVSpace T d) : Prop :=
  ∀ u : BVSpace T d, bvObjective hT K F β uOpt ≤ bvObjective hT K F β u

theorem isBVMinimizer_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uOpt : BVSpace T d) :
    IsBVMinimizer hT K F β uOpt =
      ∀ u : BVSpace T d, bvObjective hT K F β uOpt ≤ bvObjective hT K F β u := by rfl

@[simp, grind =]
theorem isBVMinimizer_iff (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uOpt : BVSpace T d) :
    IsBVMinimizer hT K F β uOpt ↔
      ∀ u : BVSpace T d, bvObjective hT K F β uOpt ≤ bvObjective hT K F β u := by rfl

/-- Lower bound `bvMinVal hT K F β ≤ bvObjective hT K F β u` when the range is bounded below. -/
theorem bvMinVal_le (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} {β : ℝ} (hbdd : BddBelow (Set.range (bvObjective hT K F β)))
    (u : BVSpace T d) :
    bvMinVal hT K F β ≤ bvObjective hT K F β u :=
  csInf_le hbdd (Set.mem_range_self u)

/-- Any global minimizer attains `bvMinVal`. -/
theorem bvObjective_eq_bvMinVal_of_isBVMinimizer (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} {β : ℝ} {uOpt : BVSpace T d} (huOpt : IsBVMinimizer hT K F β uOpt) :
    bvObjective hT K F β uOpt = bvMinVal hT K F β := by
  have hbdd : BddBelow (Set.range (bvObjective hT K F β)) :=
    ⟨bvObjective hT K F β uOpt, by rintro _ ⟨u, rfl⟩; exact huOpt u⟩
  refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) (bvMinVal_le hT K hbdd uOpt)
  rintro _ ⟨u, rfl⟩
  exact huOpt u

end OperatorsAndObjectives

/-! ### 2. Radial unboundedness and Hilbert-space gradient of `F` -/

section RadialUnboundedness

variable {X : Type*} [NormedAddCommGroup X]

/-- Radial unboundedness (norm coercivity) of a real-valued functional `f : X → ℝ`: for every
threshold `M : ℝ`, there exists `R : ℝ` such that `R ≤ ‖x‖ → M ≤ f x`. -/
def IsRadiallyUnbounded (f : X → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : X, R ≤ ‖x‖ → M ≤ f x

theorem isRadiallyUnbounded_def (f : X → ℝ) :
    IsRadiallyUnbounded f = ∀ M : ℝ, ∃ R : ℝ, ∀ x : X, R ≤ ‖x‖ → M ≤ f x := by rfl

@[simp, grind =]
theorem isRadiallyUnbounded_iff (f : X → ℝ) :
    IsRadiallyUnbounded f ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : X, R ≤ ‖x‖ → M ≤ f x := by rfl

/-- Sequential characterization of radial unboundedness:
`‖x k‖ → +∞` implies `f (x k) → +∞`. -/
theorem isRadiallyUnbounded_iff_tendsto (f : X → ℝ) :
    IsRadiallyUnbounded f ↔
      ∀ x : ℕ → X, Tendsto (fun k ↦ ‖x k‖) atTop atTop →
        Tendsto (fun k ↦ f (x k)) atTop atTop := by
  refine ⟨fun hf x hx ↦ ?_, fun hseq M ↦ ?_⟩
  · rw [tendsto_atTop_atTop] at hx ⊢
    intro M
    obtain ⟨R, hR⟩ := hf M
    obtain ⟨N, hN⟩ := hx R
    exact ⟨N, fun k hk ↦ hR (x k) (hN k hk)⟩
  · by_contra hnot
    push Not at hnot
    choose x hx_norm hx_lt using hnot
    have h_norm : Tendsto (fun k : ℕ ↦ ‖x (k : ℝ)‖) atTop atTop :=
      tendsto_atTop_mono (fun k : ℕ ↦ hx_norm (k : ℝ)) tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (hseq (fun k : ℕ ↦ x (k : ℝ)) h_norm) M
    exact absurd (hN N le_rfl) (not_le.mpr (hx_lt (N : ℝ)))

/-- Any sublevel set `{x : X | f x ≤ C}` of a radially unbounded functional is norm-bounded. -/
theorem exists_norm_le_of_le_of_isRadiallyUnbounded {f : X → ℝ}
    (hf : IsRadiallyUnbounded f) (C : ℝ) :
    ∃ R : ℝ, ∀ x : X, f x ≤ C → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := hf (C + 1)
  refine ⟨R, fun x hx ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  linarith [hR x hlt.le]

end RadialUnboundedness

section Gradient

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Hilbert-space gradient $\nabla F(y) \in Y$ identified as the Riesz representative of the
Fréchet derivative `fderiv ℝ F y`. -/
def gradF (F : Y → ℝ) (y : Y) : Y :=
  (InnerProductSpace.toDual ℝ Y).symm (fderiv ℝ F y)

theorem gradF_def (F : Y → ℝ) (y : Y) :
    gradF F y = (InnerProductSpace.toDual ℝ Y).symm (fderiv ℝ F y) := by rfl

@[simp]
theorem inner_gradF_eq_fderiv (F : Y → ℝ) (y z : Y) :
    ⟪gradF F y, z⟫_ℝ = fderiv ℝ F y z := by
  rw [gradF_def, InnerProductSpace.toDual_symm_apply]

/-- Continuity of `gradF F` when `F` is $C^1$. -/
theorem continuous_gradF {F : Y → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (gradF F) :=
  (InnerProductSpace.toDual ℝ Y).symm.continuous.comp (contDiff_one_iff_fderiv.mp hF).2

/-- First-order supporting hyperplane inequality for convex differentiable `F`:
`⟪gradF F y, z - y⟫_ℝ ≤ F z - F y`. -/
theorem gradF_sub_le {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_diff : Differentiable ℝ F) (y z : Y) :
    ⟪gradF F y, z - y⟫_ℝ ≤ F z - F y := by
  let φ : ℝ → ℝ := fun t ↦ F (y + t • (z - y))
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ := ⟨convex_Icc 0 1, fun s _ t _ a b ha hb hab ↦ by
    change F (y + (a * s + b * t) • (z - y)) ≤
      a • F (y + s • (z - y)) + b • F (y + t • (z - y))
    have hpt : y + (a * s + b * t) • (z - y) =
        a • (y + s • (z - y)) + b • (y + t • (z - y)) := by
      calc y + (a * s + b * t) • (z - y)
          = (a + b) • y + (a * s + b * t) • (z - y) := by rw [hab, one_smul]
        _ = a • (y + s • (z - y)) + b • (y + t • (z - y)) := by module
    rw [hpt]
    exact hF_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • (z - y)) (z - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
  have hf0 : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • (z - y)) := by
    simpa using (hF_diff y).hasFDerivAt
  have hderiv : HasDerivAt φ (fderiv ℝ F y (z - y)) 0 := hf0.comp_hasDerivAt (0 : ℝ) hγ
  have hslope := hconv.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv
  rw [slope_def_field, sub_zero, div_one] at hslope
  have hφ0 : φ 0 = F y := by simp [φ]
  have hφ1 : φ 1 = F z := by simp [φ]
  rw [inner_gradF_eq_fderiv]
  linarith

/-- Strict supporting hyperplane inequality for strictly convex differentiable `F`:
`⟪gradF F y, z - y⟫_ℝ < F z - F y` whenever `y ≠ z`. -/
theorem gradF_sub_lt {F : Y → ℝ} (hF_strict : StrictConvexOn ℝ Set.univ F)
    (hF_diff : Differentiable ℝ F) {y z : Y} (hyz : y ≠ z) :
    ⟪gradF F y, z - y⟫_ℝ < F z - F y := by
  let φ : ℝ → ℝ := fun t ↦ F (y + t • (z - y))
  have hstrict : StrictConvexOn ℝ (Icc (0 : ℝ) 1) φ :=
    ⟨convex_Icc 0 1, fun s _ t _ hst a b ha hb hab ↦ by
      change F (y + (a * s + b * t) • (z - y)) <
        a • F (y + s • (z - y)) + b • F (y + t • (z - y))
      have hne : y + s • (z - y) ≠ y + t • (z - y) := fun h ↦ by
        have hsm : (s - t) • (z - y) = 0 := by
          rw [sub_smul]
          exact sub_eq_zero.mpr (add_left_cancel h)
        rcases smul_eq_zero.mp hsm with h0 | h0
        · exact hst (sub_eq_zero.mp h0)
        · exact hyz (sub_eq_zero.mp h0).symm
      have hpt : y + (a * s + b * t) • (z - y) =
          a • (y + s • (z - y)) + b • (y + t • (z - y)) := by
        calc y + (a * s + b * t) • (z - y)
            = (a + b) • y + (a * s + b * t) • (z - y) := by rw [hab, one_smul]
          _ = a • (y + s • (z - y)) + b • (y + t • (z - y)) := by module
      rw [hpt]
      exact hF_strict.2 (mem_univ _) (mem_univ _) hne ha hb hab⟩
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • (z - y)) (z - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
  have hf0 : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • (z - y)) := by
    simpa using (hF_diff y).hasFDerivAt
  have hderiv : HasDerivAt φ (fderiv ℝ F y (z - y)) 0 := hf0.comp_hasDerivAt (0 : ℝ) hγ
  have hslope := hstrict.lt_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv
  rw [slope_def_field, sub_zero, div_one] at hslope
  have hφ0 : φ 0 = F y := by simp [φ]
  have hφ1 : φ 1 = F z := by simp [φ]
  rw [inner_gradF_eq_fderiv]
  linarith

end Gradient

/-! ### 3. Existence of BV minimizers and equivalence with the sparse problem -/

section ExistenceAndEquivalence

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma affine_lower_bound_of_convexOn {F : Y → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F) (y : Y) :
    F 0 - ‖fderiv ℝ F 0‖ * ‖y‖ ≤ F y := by
  let φ : ℝ → ℝ := fun t ↦ F (t • y)
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ := ⟨convex_Icc 0 1, fun s _ t _ a b ha hb hab ↦ by
    change F ((a * s + b * t) • y) ≤ a • F (s • y) + b • F (t • y)
    have hpt : (a * s + b * t) • y = a • (s • y) + b • (t • y) := by module
    rw [hpt]
    exact hF_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hγ : HasDerivAt (fun t : ℝ ↦ t • y) y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
  have hF1 := (contDiff_one_iff_fderiv.mp hF_diff).1 0
  have hf0 : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • y) := by simpa using hF1.hasFDerivAt
  have hderiv : HasDerivAt φ (fderiv ℝ F 0 y) 0 := hf0.comp_hasDerivAt (0 : ℝ) hγ
  have hslope := hconv.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv
  rw [slope_def_field, sub_zero, div_one] at hslope
  have hφ0 : φ 0 = F 0 := by simp [φ]
  have hφ1 : φ 1 = F y := by simp [φ]
  have hle : -(‖fderiv ℝ F 0‖ * ‖y‖) ≤ fderiv ℝ F 0 y := by
    have hop := (fderiv ℝ F 0).le_opNorm y
    rw [Real.norm_eq_abs, abs_le] at hop
    exact hop.1
  linarith

/-- Under convexity, $C^1$ smoothness, and radial unboundedness, `bvObjective` is bounded below. -/
theorem bddBelow_range_bvObjective (hT : 0 < T) {β : ℝ} (hβ : 0 ≤ β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β)) :
    BddBelow (Set.range (bvObjective hT K F β)) := by
  obtain ⟨R, hR⟩ := h_unbdd 0
  let R₀ : ℝ := max R 0
  let C₀ : ℝ := min 0 (F 0 - ‖fderiv ℝ F 0‖ * (‖obsOp hT K‖ * R₀))
  refine ⟨C₀, ?_⟩
  rintro _ ⟨u, rfl⟩
  rcases le_or_gt R ‖u‖ with hu | hu
  · exact (min_le_left _ _).trans (hR u hu)
  · have huR₀ : ‖u‖ ≤ R₀ := hu.le.trans (le_max_left R 0)
    have hKu : ‖obsOp hT K u‖ ≤ ‖obsOp hT K‖ * R₀ :=
      ((obsOp hT K).le_opNorm u).trans (mul_le_mul_of_nonneg_left huR₀ (norm_nonneg _))
    have hF_low : F 0 - ‖fderiv ℝ F 0‖ * (‖obsOp hT K‖ * R₀) ≤ F (obsOp hT K u) :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hKu (norm_nonneg _)) _).trans
        (affine_lower_bound_of_convexOn hF_conv hF_diff (obsOp hT K u))
    have hpen : 0 ≤ β * ‖u.derivMeasure‖ := mul_nonneg hβ (norm_nonneg _)
    rw [bvObjective_def]
    exact (min_le_right _ _).trans (by linarith)

/-- Existence of a global minimizer `uOpt : BVSpace T d` for `bvObjective hT K F β` under
convexity, $C^1$ regularity, radial unboundedness, and `0 < β`. -/
theorem exists_bvMinimizer (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β)) :
    ∃ uOpt : BVSpace T d, IsBVMinimizer hT K F β uOpt := by
  have hbdd : BddBelow (Set.range (bvObjective hT K F β)) :=
    bddBelow_range_bvObjective hT hβ.le K hF_conv hF_diff h_unbdd
  obtain ⟨y_seq, _, hy_lim, hy_mem⟩ :=
    exists_seq_tendsto_sInf (Set.range_nonempty (bvObjective hT K F β)) hbdd
  simp only [Set.mem_range] at hy_mem
  choose u hu_eq using hy_mem
  have hj_lim : Tendsto (fun k ↦ bvObjective hT K F β (u k)) atTop (𝓝 (bvMinVal hT K F β)) := by
    simpa only [hu_eq, bvMinVal_def] using hy_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hj_lim 1 zero_lt_one
  let C₁ : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun k ↦ bvObjective hT K F β (u k))
  let C : ℝ := max C₁ (bvMinVal hT K F β + 1)
  have hj_bdd : ∀ k : ℕ, bvObjective hT K F β (u k) ≤ C := fun k ↦ by
    rcases lt_or_ge k (N + 1) with hk | hk
    · exact (Finset.le_sup' (fun j ↦ bvObjective hT K F β (u j))
        (Finset.mem_range.mpr hk)).trans (le_max_left _ _)
    · have hkN := hN k (Nat.le_of_succ_le hk)
      rw [Real.dist_eq, abs_lt] at hkN
      exact (by linarith : bvObjective hT K F β (u k) ≤ bvMinVal hT K F β + 1).trans
        (le_max_right _ _)
  obtain ⟨R, hR⟩ := exists_norm_le_of_le_of_isRadiallyUnbounded h_unbdd C
  have hu_bdd : ∀ k : ℕ, ‖u k‖ ≤ R := fun k ↦ hR (u k) (hj_bdd k)
  obtain ⟨uOpt, φ, hφ_mono, _, h_ws, h_l2⟩ :=
    VectorIntervalBV.exists_subseq_tendstoWeakStarBV_of_bounded hT u hu_bdd
  refine ⟨uOpt, (isBVMinimizer_iff hT K F β uOpt).mpr fun v ↦ ?_⟩
  have hF_cont : Continuous F := hF_diff.continuous
  have h_obs_lim : Tendsto (fun k ↦ obsOp hT K (u (φ k))) atTop (𝓝 (obsOp hT K uOpt)) := by
    simp_rw [obsOp_apply]
    exact (K.continuous.tendsto _).comp h_l2
  have hF_lim : Tendsto (fun k ↦ F (obsOp hT K (u (φ k)))) atTop (𝓝 (F (obsOp hT K uOpt))) :=
    (hF_cont.tendsto _).comp h_obs_lim
  have h_deriv_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖(u (φ k)).derivMeasure‖) :=
    isBoundedUnder_of ⟨R, fun k ↦ (VectorIntervalBV.norm_derivMeasure_le _).trans (hu_bdd _)⟩
  have h_lsc := VectorIntervalBV.norm_derivMeasure_le_liminf_of_tendstoWeakStarBV h_ws h_deriv_bdd
  have hj_sub : Tendsto (fun k ↦ bvObjective hT K F β (u (φ k))) atTop (𝓝 (bvMinVal hT K F β)) :=
    hj_lim.comp hφ_mono.tendsto_atTop
  have huOpt_le : bvObjective hT K F β uOpt ≤ bvMinVal hT K F β := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 : ∀ᶠ k in atTop, F (obsOp hT K uOpt) - ε / 3 < F (obsOp hT K (u (φ k))) := by
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hF_lim (ε / 3) (by positivity)
      exact eventually_atTop.mpr ⟨M₁, fun k hk ↦ by
        have hk1 := hM₁ k hk
        rw [Real.dist_eq, abs_lt] at hk1
        linarith⟩
    have h2 : ∀ᶠ k in atTop, bvObjective hT K F β (u (φ k)) < bvMinVal hT K F β + ε / 3 := by
      obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hj_sub (ε / 3) (by positivity)
      exact eventually_atTop.mpr ⟨M₂, fun k hk ↦ by
        have hk2 := hM₂ k hk
        rw [Real.dist_eq, abs_lt] at hk2
        linarith⟩
    have h3 : ∀ᶠ k in atTop, ‖uOpt.derivMeasure‖ - ε / (3 * β) < ‖(u (φ k)).derivMeasure‖ := by
      dsimp only [Function.comp_apply] at h_lsc
      exact eventually_lt_of_lt_liminf (by linarith [div_pos hε (by positivity : 0 < 3 * β)])
        (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
    obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
    have hk3' : β * ‖uOpt.derivMeasure‖ - ε / 3 < β * ‖(u (φ k)).derivMeasure‖ := by
      have hmul := mul_lt_mul_of_pos_left hk3 hβ
      have heq : β * (‖uOpt.derivMeasure‖ - ε / (3 * β)) = β * ‖uOpt.derivMeasure‖ - ε / 3 := by
        field_simp [hβ.ne']
      linarith
    rw [bvObjective_def] at hk2 ⊢
    linarith
  exact huOpt_le.trans (bvMinVal_le hT K hbdd v)

/-- Continuous linear reconstruction isomorphism
$B : \mathcal{M}_{\mathrm{bv}}((0, T); \mathbb{R}^d) \times \mathbb{R}^d \xrightarrow{\sim}
\mathrm{BV}((0, T); \mathbb{R}^d)$ packaged from `VectorIntervalBV.bvEquivMeasureProd`. -/
def bvReconstructionIso {T : ℝ} {d : ℕ} (hT : 0 < T) :
    BVSpace T d ≃L[ℝ] BVMeas T d × EuclideanSpace ℝ (Fin d) :=
  VectorIntervalBV.bvEquivMeasureProd hT

theorem bvReconstructionIso_def {T : ℝ} {d : ℕ} (hT : 0 < T) :
    bvReconstructionIso (T := T) (d := d) hT = VectorIntervalBV.bvEquivMeasureProd hT := by rfl

@[simp]
theorem bvReconstructionIso_apply {T : ℝ} {d : ℕ} (hT : 0 < T) (u : BVSpace T d) :
    bvReconstructionIso hT u = (u.derivMeasure, u.meanValue) := by
  rw [bvReconstructionIso_def, VectorIntervalBV.bvEquivMeasureProd_apply]

@[simp]
theorem bvReconstructionIso_symm_apply {T : ℝ} {d : ℕ} (hT : 0 < T)
    (p : BVMeas T d × EuclideanSpace ℝ (Fin d)) :
    (bvReconstructionIso hT).symm p = VectorIntervalBV.operatorB hT p := by
  rw [bvReconstructionIso_def, VectorIntervalBV.bvEquivMeasureProd_symm_apply]

/-- Equivalence between primal BV minimizers and sparse measure-and-offset minimizers. -/
theorem isBVMinimizer_iff_sparseMinimizer (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (uOpt : BVSpace T d) :
    IsBVMinimizer hT K F β uOpt ↔
      ∀ p : BVMeas T d × EuclideanSpace ℝ (Fin d),
        sparseObjective hT K F β (uOpt.derivMeasure, uOpt.meanValue) ≤
          sparseObjective hT K F β p := by
  rw [isBVMinimizer_iff]
  refine ⟨fun h p ↦ ?_, fun h u ↦ ?_⟩
  · rw [← bvObjective_eq_sparseObjective hT K F β uOpt, ← bvObjective_operatorB hT K F β p]
    exact h (VectorIntervalBV.operatorB hT p)
  · rw [bvObjective_eq_sparseObjective hT K F β uOpt, bvObjective_eq_sparseObjective hT K F β u]
    exact h (u.derivMeasure, u.meanValue)

end ExistenceAndEquivalence

end Papers.arxiv_2106_00633

end

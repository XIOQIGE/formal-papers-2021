module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, He Wang, Jie Lu, "Distributed
   Optimization with Coupling Constraints", arXiv:2102.12989, https://arxiv.org/abs/2102.12989.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12989.Convergence

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.LowerUpperTopology

/-!
# Numerical Benchmark Models `(41)`–`(42)` and Joint Non-Vacuity Witness

Formalizes Sections 5.1–5.2 (`sec:numericalexample`, `ssec:smooth` `(41)`, `ssec:nonsmooth` `(42)`)
of Wu, Wang, and Lu (`arXiv:2102.12989`), proving `LowerSemicontinuous`, epigraph convexity, and
`SeparatedProblem.ProbAssm` for both the smooth quadratic model `(41)` and the nonsmooth `ℓ₁`
model `(42)`, together with a joint non-vacuity witness inhabiting all hypotheses of Theorem 1
(`theo:funcval`) and Corollary 1 (`cor:originalprobconv`).

## Main declarations

- `Papers.«arxiv-2102.12989».NumericalModelData`: data specification for `(41)` and `(42)`.
- `Papers.«arxiv-2102.12989».NumericalModelData.toSmoothProblem`,
  `Papers.«arxiv-2102.12989».NumericalModelData.toNonsmoothProblem`: benchmark models `(41)`
  and `(42)`.
- `Papers.«arxiv-2102.12989».NumericalModelData.toSmoothProblem_probAssm`,
  `Papers.«arxiv-2102.12989».NumericalModelData.toNonsmoothProblem_probAssm`: verification of
  `asm:prob`, compactness, and Slater's condition at `x̃ = 0`.
- `Papers.«arxiv-2102.12989».nonvacuous_convergence_witness`: nontrivial 2-node nonsmooth `ℓ₁`
  instance jointly inhabiting `WeightMatrixAssm`, `ProbAssm`, `IsGeometricMultiplier`,
  `IsDistIpluxSeq`, and `convergence_rate_dist`.

## Source correspondence

- `ssec:smooth` / `eq:simuprob` (`nonseparable_JL08_arxiv.tex:760-768`): `NumericalModelData`,
  `toSmoothProblem`, `toSmoothProblem_probAssm`.
- `ssec:nonsmooth` / `eq:simuprobnonsmooth` (`nonseparable_JL08_arxiv.tex:794-799`):
  `toNonsmoothProblem`, `toNonsmoothProblem_probAssm`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2102_12989

/-! ### 1. Numerical Benchmark Data `(41)`–`(42)` (`sec:numericalexample`) -/

section BenchmarkModels

/-- Problem data for the smooth `(41)` and nonsmooth `(42)` numerical models of Section 5
(`nonseparable_JL08_arxiv.tex:761-768,795-799`). -/
structure NumericalModelData (V : Type*) [Fintype V] [DecidableEq V] (d mTilde mS : ℕ) where
  /-- Positive semidefinite quadratic matrix `P_i ∈ ℝ^{d × d}` at node `i`. -/
  P : V → Matrix (Fin d) (Fin d) ℝ
  P_psd : ∀ i : V, (P i).PosSemidef
  /-- Linear objective vector `Q_i ∈ ℝ^d` at node `i`. -/
  Q : V → EuclideanSpace ℝ (Fin d)
  /-- Center `a_i ∈ ℝ^d` of the local ball domain `X_i`. -/
  a : V → EuclideanSpace ℝ (Fin d)
  /-- Squared radius bound `c_i > ‖a_i‖²` of the local ball domain `X_i`. -/
  c : V → ℝ
  norm_a_sq_lt : ∀ i : V, ‖a i‖ ^ 2 < c i
  /-- Center `a'_i ∈ ℝ^d` of the dense quadratic inequality constraint. -/
  a' : V → EuclideanSpace ℝ (Fin d)
  /-- Constant shift `c'_i` in the dense quadratic inequality constraint. -/
  c' : V → ℝ
  sum_norm_a'_sq_lt : ∑ i : V, ‖a' i‖ ^ 2 < ∑ i : V, c' i
  /-- Dense linear equality matrix `A_i ∈ ℝ^{\tilde{m} × d}` at node `i`. -/
  A : V → Matrix (Fin mTilde) (Fin d) ℝ
  /-- Index subset `V_{\mathrm{in}}` of sparse inequality constraints. -/
  V_in : Finset V
  /-- Support subset `S_{\mathrm{in}}^i` for sparse inequality `i ∈ V_{\mathrm{in}}`. -/
  S_in : V → Finset V
  sIn_clear : ∀ i ∉ V_in, S_in i = ∅
  V_in_nonempty : V_in.Nonempty
  S_in_nonempty : ∀ i ∈ V_in, (S_in i).Nonempty
  /-- Center `a''_{ij} ∈ ℝ^d` in the sparse quadratic inequality constraint. -/
  a'' : V → V → EuclideanSpace ℝ (Fin d)
  /-- Constant shift `c''_{ij}` in the sparse quadratic inequality constraint. -/
  c'' : V → V → ℝ
  sum_norm_a''_sq_lt : ∀ i ∈ V_in, ∑ j ∈ S_in i, ‖a'' i j‖ ^ 2 < ∑ j ∈ S_in i, c'' i j
  /-- Index subset `V_{\mathrm{eq}}` of sparse equality constraints. -/
  V_eq : Finset V
  /-- Support subset `S_{\mathrm{eq}}^i` for sparse equality `i ∈ V_{\mathrm{eq}}`. -/
  S_eq : V → Finset V
  sEq_clear : ∀ i ∉ V_eq, S_eq i = ∅
  V_eq_nonempty : V_eq.Nonempty
  S_eq_nonempty : ∀ i ∈ V_eq, (S_eq i).Nonempty
  /-- Sparse linear equality matrix `A_{ij}^s ∈ ℝ^{m_s × d}`. -/
  AS : V → V → Matrix (Fin mS) (Fin d) ℝ

variable {V : Type*} [Fintype V] [DecidableEq V] {d mTilde mS : ℕ}
  (M : NumericalModelData V d mTilde mS)

/-- Compact ball constraint set `X_i = {x | ‖x - a_i‖² ≤ c_i}` (`line 768`). -/
def NumericalModelData.domSet (i : V) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ‖x - M.a i‖ ^ 2 ≤ M.c i}

theorem NumericalModelData.domSet_eq_closedBall (i : V) :
    M.domSet i = Metric.closedBall (M.a i) (Real.sqrt (M.c i)) := by
  ext x
  have hc : 0 ≤ M.c i := (sq_nonneg ‖M.a i‖).trans (M.norm_a_sq_lt i).le
  simp only [NumericalModelData.domSet, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro hx
    exact Real.le_sqrt_of_sq_le hx
  · intro hx
    calc ‖x - M.a i‖ ^ 2 ≤ Real.sqrt (M.c i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = M.c i := Real.sq_sqrt hc

/-- Shared constructor for `(41)` (`useL1 = false`) and `(42)` (`useL1 = true`). -/
noncomputable def NumericalModelData.toSeparatedProblem (useL1 : Bool) :
    SeparatedProblem V (fun _ ↦ d) 1 mTilde (fun _ ↦ 1) (fun _ ↦ mS) where
  f i x := ⟪x, Matrix.toEuclideanLin (M.P i) x⟫_ℝ + ⟪M.Q i, x⟫_ℝ
  h i x := by
    classical
    exact if x ∈ M.domSet i then
      if useL1 then ((∑ ℓ : Fin d, |x.ofLp ℓ| : ℝ) : EReal) else (0 : EReal)
    else ⊤
  g i x := WithLp.toLp 2 fun _ : Fin 1 ↦ ‖x - M.a' i‖ ^ 2 - M.c' i
  A i := M.A i
  b _ := 0
  V_in := M.V_in
  S_in := M.S_in
  sIn_clear := M.sIn_clear
  gS i j x := WithLp.toLp 2 fun _ : Fin 1 ↦ ‖x - M.a'' i j‖ ^ 2 - M.c'' i j
  V_eq := M.V_eq
  S_eq := M.S_eq
  sEq_clear := M.sEq_clear
  AS := M.AS
  bS _ := 0

/-- Smooth benchmark problem `(41)` (`eq:simuprob`, `ssec:smooth`). -/
noncomputable def NumericalModelData.toSmoothProblem :
    SeparatedProblem V (fun _ ↦ d) 1 mTilde (fun _ ↦ 1) (fun _ ↦ mS) :=
  M.toSeparatedProblem false

/-- Nonsmooth `ℓ₁` benchmark problem `(42)` (`eq:simuprobnonsmooth`, `ssec:nonsmooth`). -/
noncomputable def NumericalModelData.toNonsmoothProblem :
    SeparatedProblem V (fun _ ↦ d) 1 mTilde (fun _ ↦ 1) (fun _ ↦ mS) :=
  M.toSeparatedProblem true

theorem NumericalModelData.toSmoothProblem_def :
    M.toSmoothProblem = M.toSeparatedProblem false := by
  rw [NumericalModelData.toSmoothProblem]

theorem NumericalModelData.toNonsmoothProblem_def :
    M.toNonsmoothProblem = M.toSeparatedProblem true := by
  rw [NumericalModelData.toNonsmoothProblem]

end BenchmarkModels

/-! ### 2. Lower Semicontinuity, Epigraph Convexity, and `ProbAssm` Verification -/

section BenchmarkVerification

private noncomputable def toEuclideanCLM {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := Matrix.toEuclideanLin P
  map_add' := map_add _
  map_smul' := map_smul _
  cont := LinearMap.continuous_of_finiteDimensional _

private lemma toEuclideanCLM_apply {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    toEuclideanCLM P x = Matrix.toEuclideanLin P x := rfl

private lemma toEuclideanLin_inner_symm {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, Matrix.toEuclideanLin P y⟫_ℝ = ⟪Matrix.toEuclideanLin P x, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : P j i = P i j := by
    simpa [Matrix.IsHermitian] using congrFun (congrFun hP i) j
  rw [hij]
  ring

private lemma quadLin_convexOn {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (Q : EuclideanSpace ℝ (Fin d)) (s : Set (EuclideanSpace ℝ (Fin d))) (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun x ↦ ⟪x, Matrix.toEuclideanLin P x⟫_ℝ + ⟪Q, x⟫_ℝ) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let T := Matrix.toEuclideanLin P
  have hsym : ⟪y, T x⟫_ℝ = ⟪x, T y⟫_ℝ := by
    rw [real_inner_comm]
    exact (toEuclideanLin_inner_symm hP.isHermitian x y).symm
  have hnn : 0 ≤ ⟪x - y, T (x - y)⟫_ℝ := by
    simpa [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
      real_inner_eq_re_inner, Matrix.mulVec, dotProduct, mul_comm] using
      hP.dotProduct_mulVec_nonneg (x - y).ofLp
  have hexp : a * (⟪x, T x⟫_ℝ + ⟪Q, x⟫_ℝ) + b * (⟪y, T y⟫_ℝ + ⟪Q, y⟫_ℝ) -
      (⟪a • x + b • y, T (a • x + b • y)⟫_ℝ + ⟪Q, a • x + b • y⟫_ℝ) =
      a * b * ⟪x - y, T (x - y)⟫_ℝ := by
    simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsym]
    rw [show b = 1 - a by linarith only [hab]]
    ring
  have hab_nn : 0 ≤ a * b * ⟪x - y, T (x - y)⟫_ℝ := mul_nonneg (mul_nonneg ha hb) hnn
  simp only [smul_eq_mul]
  linarith only [hexp, hab_nn]

private lemma quadLin_hasGradientAt {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) (Q x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z ↦ ⟪z, Matrix.toEuclideanLin P z⟫_ℝ + ⟪Q, z⟫_ℝ)
      (2 • Matrix.toEuclideanLin P x + Q) x := by
  let T := toEuclideanCLM P
  have hf := (hasFDerivAt_id x).inner ℝ T.hasFDerivAt
  have hg : HasFDerivAt (fun z ↦ ⟪Q, z⟫_ℝ) (innerSL ℝ Q) x := (innerSL ℝ Q).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.add hg).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, inner_add_left, two_smul]
  have h1 : ⟪x, T v⟫_ℝ = ⟪T x, v⟫_ℝ := toEuclideanLin_inner_symm hP x v
  have h2 : ⟪v, T x⟫_ℝ = ⟪T x, v⟫_ℝ := real_inner_comm _ _
  rw [h1, h2]
  simp only [T, toEuclideanCLM_apply]

private lemma closedBall_lipschitz_sq_sub {d : ℕ} (a0 a1 : EuclideanSpace ℝ (Fin d))
    (c0 : ℝ) {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x - a0‖ ^ 2 ≤ c0)
    (hy : ‖y - a0‖ ^ 2 ≤ c0) :
    |‖x - a1‖ ^ 2 - ‖y - a1‖ ^ 2| ≤ 2 * (Real.sqrt c0 + ‖a0 - a1‖) * ‖x - y‖ := by
  have hc0 : 0 ≤ c0 := (sq_nonneg _).trans hx
  have hx0 : ‖x - a0‖ ≤ Real.sqrt c0 := Real.le_sqrt_of_sq_le hx
  have hy0 : ‖y - a0‖ ≤ Real.sqrt c0 := Real.le_sqrt_of_sq_le hy
  have hx1 : ‖x - a1‖ ≤ Real.sqrt c0 + ‖a0 - a1‖ := by
    calc ‖x - a1‖ = ‖(x - a0) + (a0 - a1)‖ := by congr 1; abel
      _ ≤ ‖x - a0‖ + ‖a0 - a1‖ := norm_add_le _ _
      _ ≤ Real.sqrt c0 + ‖a0 - a1‖ := by gcongr
  have hy1 : ‖y - a1‖ ≤ Real.sqrt c0 + ‖a0 - a1‖ := by
    calc ‖y - a1‖ = ‖(y - a0) + (a0 - a1)‖ := by congr 1; abel
      _ ≤ ‖y - a0‖ + ‖a0 - a1‖ := norm_add_le _ _
      _ ≤ Real.sqrt c0 + ‖a0 - a1‖ := by gcongr
  have hid : ‖x - a1‖ ^ 2 - ‖y - a1‖ ^ 2 =
      ⟪(x - a1) - (y - a1), (x - a1) + (y - a1)⟫_ℝ := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (y - a1) (x - a1)]
    ring
  have hsub : (x - a1) - (y - a1) = x - y := by abel
  rw [hid, hsub]
  have hcs := abs_real_inner_le_norm (x - y) ((x - a1) + (y - a1))
  have hnorm : ‖(x - a1) + (y - a1)‖ ≤ 2 * (Real.sqrt c0 + ‖a0 - a1‖) := by
    calc ‖(x - a1) + (y - a1)‖ ≤ ‖x - a1‖ + ‖y - a1‖ := norm_add_le _ _
      _ ≤ 2 * (Real.sqrt c0 + ‖a0 - a1‖) := by linarith
  exact hcs.trans (by rw [mul_comm]; gcongr)

private lemma norm_sub_sq_sub_convexOn {d : ℕ} (a0 : EuclideanSpace ℝ (Fin d)) (c0 : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun x ↦ ‖x - a0‖ ^ 2 - c0) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let u := x - a0
  let v := y - a0
  have hmid : a • x + b • y - a0 = a • u + b • v := by
    dsimp only [u, v]
    calc a • x + b • y - a0 = a • x + b • y - (a + b) • a0 := by rw [hab, one_smul]
      _ = a • (x - a0) + b • (y - a0) := by module
  have hxy : x - y = u - v := by dsimp only [u, v]; abel
  have hexp : a * (‖x - a0‖ ^ 2 - c0) + b * (‖y - a0‖ ^ 2 - c0) -
      (‖a • x + b • y - a0‖ ^ 2 - c0) = a * b * ‖x - y‖ ^ 2 := by
    change a * (‖u‖ ^ 2 - c0) + b * (‖v‖ ^ 2 - c0) - (‖a • x + b • y - a0‖ ^ 2 - c0) =
      a * b * ‖x - y‖ ^ 2
    rw [hmid, hxy, ← real_inner_self_eq_norm_sq (a • u + b • v),
      ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v,
      ← real_inner_self_eq_norm_sq (u - v)]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm v u]
    rw [show b = 1 - a by linarith only [hab]]
    ring
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  simp only [smul_eq_mul]
  linarith only [hexp, hnn]

variable {V : Type*} [Fintype V] [DecidableEq V] {d mTilde mS : ℕ}
  (M : NumericalModelData V d mTilde mS)

theorem NumericalModelData.toSeparatedProblem_h_lsc (useL1 : Bool) (i : V) :
    LowerSemicontinuous ((M.toSeparatedProblem useL1).h i) := by
  intro x b hb
  have hclosed : IsClosed (M.domSet i) := by
    rw [M.domSet_eq_closedBall]
    exact Metric.isClosed_closedBall
  have hl1_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ ℓ : Fin d, |z.ofLp ℓ|) := by
    fun_prop
  by_cases hx : x ∈ M.domSet i
  · change b < (M.toSeparatedProblem useL1).h i x at hb
    simp only [NumericalModelData.toSeparatedProblem, hx, ↓reduceIte] at hb
    cases useL1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      refine Filter.Eventually.of_forall fun y ↦ ?_
      change b < (M.toSeparatedProblem false).h i y
      by_cases hy : y ∈ M.domSet i
      · simpa [NumericalModelData.toSeparatedProblem, hy] using hb
      · simp only [NumericalModelData.toSeparatedProblem, hy, ↓reduceIte]
        exact lt_of_lt_of_le hb le_top
    | true =>
      simp only [↓reduceIte] at hb
      have hev := (EReal.continuous_coe_iff.2 hl1_cont).lowerSemicontinuous x b hb
      filter_upwards [hev] with y hy
      change b < (M.toSeparatedProblem true).h i y
      by_cases hyD : y ∈ M.domSet i
      · simpa [NumericalModelData.toSeparatedProblem, hyD] using hy
      · simp only [NumericalModelData.toSeparatedProblem, hyD, ↓reduceIte]
        exact lt_of_lt_of_le hb le_top
  · have hopen : (M.domSet i)ᶜ ∈ 𝓝 x := hclosed.isOpen_compl.mem_nhds hx
    filter_upwards [hopen] with y hy
    change b < (M.toSeparatedProblem useL1).h i y
    have hnot : y ∉ M.domSet i := hy
    simp only [NumericalModelData.toSeparatedProblem, hnot, ↓reduceIte]
    change b < (M.toSeparatedProblem useL1).h i x at hb
    simp only [NumericalModelData.toSeparatedProblem, hx, ↓reduceIte] at hb
    exact hb

theorem NumericalModelData.toSeparatedProblem_h_epi_convex (useL1 : Bool) (i : V) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      (M.toSeparatedProblem useL1).h i p.1 ≤ (p.2 : EReal)} := by
  have hdom : Convex ℝ (M.domSet i) := by
    rw [M.domSet_eq_closedBall]
    exact convex_closedBall _ _
  rintro ⟨x₁, r₁⟩ hp₁ ⟨x₂, r₂⟩ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, NumericalModelData.toSeparatedProblem, Prod.fst_add,
    Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at hp₁ hp₂ ⊢
  have hx₁ : x₁ ∈ M.domSet i := by
    by_contra h
    simp [h] at hp₁
  have hx₂ : x₂ ∈ M.domSet i := by
    by_contra h
    simp [h] at hp₂
  have hx : a • x₁ + b • x₂ ∈ M.domSet i := hdom hx₁ hx₂ ha hb hab
  simp only [hx₁, ↓reduceIte] at hp₁
  simp only [hx₂, ↓reduceIte] at hp₂
  simp only [hx, ↓reduceIte]
  cases useL1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, EReal.coe_nonneg] at hp₁ hp₂ ⊢
    exact add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂)
  | true =>
    simp only [↓reduceIte, EReal.coe_le_coe_iff, smul_eq_mul] at hp₁ hp₂ ⊢
    have hl1_conv : ConvexOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ ℓ : Fin d, |z.ofLp ℓ|) := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ s t hs ht _ ↦ ?_⟩
      simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      calc |s * z₁.ofLp ℓ + t * z₂.ofLp ℓ|
          ≤ |s * z₁.ofLp ℓ| + |t * z₂.ofLp ℓ| := abs_add_le _ _
        _ = s * |z₁.ofLp ℓ| + t * |z₂.ofLp ℓ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    have hcv := hl1_conv.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hcv
    nlinarith

private lemma NumericalModelData.numericalModel_dom_eq (useL1 : Bool) (i : V) :
    {x | (M.toSeparatedProblem useL1).h i x ≠ ⊤} = M.domSet i := by
  ext x
  simp only [Set.mem_ofPred_eq, NumericalModelData.toSeparatedProblem]
  by_cases hx : x ∈ M.domSet i
  · simp only [hx, ↓reduceIte]
    cases useL1 <;> simp
  · simp [hx]

/-- Verification of Assumption 2 (`asm:prob`) for both `(41)` (`useL1 = false`) and `(42)`
(`useL1 = true`), including optimal solution existence by compactness and Slater's condition at
`x̃ = 0`. -/
noncomputable def NumericalModelData.toSeparatedProblem_probAssm [Nonempty V] (useL1 : Bool) :
    (M.toSeparatedProblem useL1).ProbAssm := by
  let P := M.toSeparatedProblem useL1
  have hbot : ∀ i x, P.h i x ≠ ⊥ := fun i x ↦ by
    dsimp only [P, NumericalModelData.toSeparatedProblem]
    by_cases hx : x ∈ M.domSet i
    · cases useL1 <;> simp [hx]
    · simp [hx]
  have hdom : ∀ i, Convex ℝ {x | P.h i x ≠ ⊤} := fun i ↦ by
    rw [M.numericalModel_dom_eq useL1 i, M.domSet_eq_closedBall]
    exact convex_closedBall _ _
  have hh : ∀ i, ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.h i x).toReal) := fun i ↦ by
    rw [M.numericalModel_dom_eq useL1 i]
    refine ⟨(M.domSet_eq_closedBall i) ▸ convex_closedBall _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : a • x + b • y ∈ M.domSet i :=
      ((M.domSet_eq_closedBall i) ▸ convex_closedBall _ _) hx hy ha hb hab
    simp only [P, NumericalModelData.toSeparatedProblem, hx, hy, hxy, ↓reduceIte]
    cases useL1
    · simp
    · simp only [↓reduceIte, EReal.toReal_coe, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      calc |a * x.ofLp ℓ + b * y.ofLp ℓ|
          ≤ |a * x.ofLp ℓ| + |b * y.ofLp ℓ| := abs_add_le _ _
        _ = a * |x.ofLp ℓ| + b * |y.ofLp ℓ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  let Lf : ℝ := 1 + 2 * Finset.univ.sup' Finset.univ_nonempty
    fun i : V ↦ ‖toEuclideanCLM (M.P i)‖
  have hLf_pos : 0 < Lf := by
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun i : V ↦ ‖toEuclideanCLM (M.P i)‖ :=
      (norm_nonneg _).trans
        (Finset.le_sup' (fun i : V ↦ ‖toEuclideanCLM (M.P i)‖)
          (Finset.mem_univ (Classical.arbitrary V)))
    linarith only [hsup_nn]
  have hf_grad : ∀ i x, HasGradientAt (P.f i)
      (2 • Matrix.toEuclideanLin (M.P i) x + M.Q i) x := fun i x ↦
    quadLin_hasGradientAt (M.P_psd i).isHermitian (M.Q i) x
  have hf_diff : ∀ i x, P.h i x ≠ ⊤ → DifferentiableAt ℝ (P.f i) x := fun i x _ ↦
    (hf_grad i x).differentiableAt
  have hf_lip : ∀ i x, P.h i x ≠ ⊤ → ∀ y, P.h i y ≠ ⊤ →
      ‖∇ (P.f i) x - ∇ (P.f i) y‖ ≤ Lf * ‖x - y‖ := fun i x _ y _ ↦ by
    rw [(hf_grad i x).gradient, (hf_grad i y).gradient]
    have hdiff : 2 • Matrix.toEuclideanLin (M.P i) x + M.Q i -
        (2 • Matrix.toEuclideanLin (M.P i) y + M.Q i) =
        (2 : ℝ) • toEuclideanCLM (M.P i) (x - y) := by
      rw [toEuclideanCLM_apply, map_sub, smul_sub]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsup : ‖toEuclideanCLM (M.P i)‖ ≤
        Finset.univ.sup' Finset.univ_nonempty fun j : V ↦ ‖toEuclideanCLM (M.P j)‖ :=
      Finset.le_sup' (fun j : V ↦ ‖toEuclideanCLM (M.P j)‖) (Finset.mem_univ i)
    calc 2 * ‖toEuclideanCLM (M.P i) (x - y)‖
        ≤ 2 * (‖toEuclideanCLM (M.P i)‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left ((toEuclideanCLM (M.P i)).le_opNorm _) (by positivity)
      _ ≤ Lf * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  let Lg : ℝ := 1 + 2 * Finset.univ.sup' Finset.univ_nonempty
    fun i : V ↦ Real.sqrt (M.c i) + ‖M.a i - M.a' i‖
  have hLg_pos : 0 < Lg := by
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun i : V ↦ Real.sqrt (M.c i) + ‖M.a i - M.a' i‖ :=
      (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans
        (Finset.le_sup' (fun i : V ↦ Real.sqrt (M.c i) + ‖M.a i - M.a' i‖)
          (Finset.mem_univ (Classical.arbitrary V)))
    linarith only [hsup_nn]
  have hg_lip : ∀ i x, P.h i x ≠ ⊤ → ∀ y, P.h i y ≠ ⊤ →
      ‖P.g i x - P.g i y‖ ≤ Lg * ‖x - y‖ := fun i x hx y hy ↦ by
    change x ∈ {z | P.h i z ≠ ⊤} at hx
    change y ∈ {z | P.h i z ≠ ⊤} at hy
    rw [M.numericalModel_dom_eq useL1 i] at hx hy
    have hbd := closedBall_lipschitz_sq_sub (M.a i) (M.a' i) (M.c i) hx hy
    have hnorm : ‖P.g i x - P.g i y‖ = |‖x - M.a' i‖ ^ 2 - ‖y - M.a' i‖ ^ 2| := by
      rw [PiLp.norm_eq_of_L2]
      dsimp only [P, NumericalModelData.toSeparatedProblem]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hsup : Real.sqrt (M.c i) + ‖M.a i - M.a' i‖ ≤
        Finset.univ.sup' Finset.univ_nonempty fun j : V ↦ Real.sqrt (M.c j) + ‖M.a j - M.a' j‖ :=
      Finset.le_sup' (fun j : V ↦ Real.sqrt (M.c j) + ‖M.a j - M.a' j‖) (Finset.mem_univ i)
    rw [hnorm]
    exact hbd.trans (by nlinarith [norm_nonneg (x - y)])
  let Lgs : ℝ := 1 + 2 * Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
    Real.sqrt (M.c p.2) + ‖M.a p.2 - M.a'' p.1 p.2‖
  have hLgs_pos : 0 < Lgs := by
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
        Real.sqrt (M.c p.2) + ‖M.a p.2 - M.a'' p.1 p.2‖ :=
      (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans
        (Finset.le_sup' (fun p : V × V ↦ Real.sqrt (M.c p.2) + ‖M.a p.2 - M.a'' p.1 p.2‖)
          (Finset.mem_univ (Classical.arbitrary V, Classical.arbitrary V)))
    linarith only [hsup_nn]
  have hgS_lip : ∀ i ∈ P.V_in, ∀ j ∈ P.S_in i, ∀ x, P.h j x ≠ ⊤ → ∀ y, P.h j y ≠ ⊤ →
      ‖P.gS i j x - P.gS i j y‖ ≤ Lgs * ‖x - y‖ := fun i _ j _ x hx y hy ↦ by
    change x ∈ {z | P.h j z ≠ ⊤} at hx
    change y ∈ {z | P.h j z ≠ ⊤} at hy
    rw [M.numericalModel_dom_eq useL1 j] at hx hy
    have hbd := closedBall_lipschitz_sq_sub (M.a j) (M.a'' i j) (M.c j) hx hy
    have hnorm : ‖P.gS i j x - P.gS i j y‖ = |‖x - M.a'' i j‖ ^ 2 - ‖y - M.a'' i j‖ ^ 2| := by
      rw [PiLp.norm_eq_of_L2]
      dsimp only [P, NumericalModelData.toSeparatedProblem]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hsup : Real.sqrt (M.c j) + ‖M.a j - M.a'' i j‖ ≤
        Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
          Real.sqrt (M.c p.2) + ‖M.a p.2 - M.a'' p.1 p.2‖ :=
      Finset.le_sup' (fun p : V × V ↦ Real.sqrt (M.c p.2) + ‖M.a p.2 - M.a'' p.1 p.2‖)
        (Finset.mem_univ (i, j))
    rw [hnorm]
    exact hbd.trans (by nlinarith [norm_nonneg (x - y)])
  have hx0_ball : ∀ i : V, (0 : EuclideanSpace ℝ (Fin d)) ∈
      Metric.ball (M.a i) (Real.sqrt (M.c i)) := fun i ↦ by
    simp only [Metric.mem_ball, dist_eq_norm, zero_sub, norm_neg]
    exact Real.lt_sqrt_of_sq_lt (M.norm_a_sq_lt i)
  have hx0_relint : ∀ i : V,
      (0 : EuclideanSpace ℝ (Fin d)) ∈ intrinsicInterior ℝ {x | P.h i x ≠ ⊤} := fun i ↦ by
    rw [M.numericalModel_dom_eq useL1 i, M.domSet_eq_closedBall]
    exact interior_subset_intrinsicInterior
      (mem_interior.2 ⟨Metric.ball (M.a i) (Real.sqrt (M.c i)),
        Metric.ball_subset_closedBall, Metric.isOpen_ball, hx0_ball i⟩)
  have hx0_feas : P.IsFeasible 0 := by
    refine P.isFeasible_iff.2 ⟨P.inDom_iff.2 fun i ↦ intrinsicInterior_subset (hx0_relint i),
      coordLE_iff.2 fun ℓ ↦ ?_, ?_, fun i hi ↦ coordLE_iff.2 fun ℓ ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [P, NumericalModelData.toSeparatedProblem, PiLp.zero_apply, WithLp.ofLp_sum,
        Finset.sum_apply, zero_sub, norm_neg, Finset.sum_sub_distrib]
      linarith only [M.sum_norm_a'_sq_lt]
    · simp [P, NumericalModelData.toSeparatedProblem]
    · simp only [P, NumericalModelData.toSeparatedProblem, PiLp.zero_apply, WithLp.ofLp_sum,
        Finset.sum_apply, zero_sub, norm_neg, Finset.sum_sub_distrib]
      linarith only [M.sum_norm_a''_sq_lt i hi]
    · simp [P, NumericalModelData.toSeparatedProblem]
  let K_pi : Set (∀ _ : V, EuclideanSpace ℝ (Fin d)) :=
    Set.pi Set.univ fun i ↦ Metric.closedBall (M.a i) (Real.sqrt (M.c i))
  have hK_compact : IsCompact ((WithLp.toLp 2 : (∀ _ : V, EuclideanSpace ℝ (Fin d)) →
      XSpace V (fun _ ↦ d)) '' K_pi) :=
    (isCompact_univ_pi fun i ↦ isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _)
  have hfeas_sub : {x : XSpace V (fun _ ↦ d) | P.IsFeasible x} ⊆
      (WithLp.toLp 2) '' K_pi := fun x hx ↦ by
    refine ⟨x.ofLp, fun i _ ↦ ?_, rfl⟩
    have hx_dom := (P.isFeasible_iff.1 hx).1
    have hi := P.inDom_iff.1 hx_dom i
    change x i ∈ {z | P.h i z ≠ ⊤} at hi
    rwa [M.numericalModel_dom_eq useL1 i, M.domSet_eq_closedBall] at hi
  have hfeas_closed : IsClosed {x : XSpace V (fun _ ↦ d) | P.IsFeasible x} := by
    have h1 : IsClosed {x : XSpace V (fun _ ↦ d) | P.InDom x} := by
      have heq : {x : XSpace V (fun _ ↦ d) | P.InDom x} =
          ⋂ i : V, (fun x : XSpace V (fun _ ↦ d) ↦ x i) ⁻¹'
            Metric.closedBall (M.a i) (Real.sqrt (M.c i)) := by
        ext x
        simp only [Set.mem_ofPred_eq, SeparatedProblem.inDom_iff, Set.mem_iInter, Set.mem_preimage]
        refine forall_congr' fun i ↦ ?_
        change x i ∈ {z | P.h i z ≠ ⊤} ↔ _
        rw [M.numericalModel_dom_eq useL1 i, M.domSet_eq_closedBall]
      rw [heq]
      exact isClosed_iInter fun i ↦
        Metric.isClosed_closedBall.preimage (PiLp.continuous_apply 2 _ i)
    have h2 : IsClosed {x : XSpace V (fun _ ↦ d) | coordLE (∑ i : V, P.g i (x i)) 0} := by
      have heq : {x : XSpace V (fun _ ↦ d) | coordLE (∑ i : V, P.g i (x i)) 0} =
          ⋂ ℓ : Fin 1, (fun x : XSpace V (fun _ ↦ d) ↦ (∑ i : V, P.g i (x i)).ofLp ℓ) ⁻¹'
            Set.Iic 0 := by
        ext x; simp [coordLE_iff]
      rw [heq]
      refine isClosed_iInter fun ℓ ↦ isClosed_Iic.preimage ?_
      have hg_c : ∀ i : V, Continuous (fun x : XSpace V (fun _ ↦ d) ↦ P.g i (x i)) := fun i ↦ by
        have hgi : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ P.g i z) := by
          dsimp only [P, NumericalModelData.toSeparatedProblem]
          exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop)
        exact hgi.comp (PiLp.continuous_apply 2 _ i)
      have hc : Continuous (fun x : XSpace V (fun _ ↦ d) ↦ ∑ i : V, P.g i (x i)) := by
        fun_prop
      exact (PiLp.continuous_apply 2 _ ℓ).comp hc
    have h3 : IsClosed {x : XSpace V (fun _ ↦ d) |
        (∑ i : V, Matrix.toEuclideanLin (P.A i) (x i)) = ∑ i : V, P.b i} := by
      refine isClosed_eq ?_ continuous_const
      have hA_c : ∀ i : V, Continuous
          (fun x : XSpace V (fun _ ↦ d) ↦ Matrix.toEuclideanLin (P.A i) (x i)) := fun i ↦
        (Matrix.toEuclideanLin (P.A i)).continuous_of_finiteDimensional.comp
          (PiLp.continuous_apply 2 _ i)
      fun_prop
    have h4 : IsClosed {x : XSpace V (fun _ ↦ d) |
        ∀ i ∈ P.V_in, coordLE (∑ j ∈ P.S_in i, P.gS i j (x j)) 0} := by
      have heq : {x : XSpace V (fun _ ↦ d) |
          ∀ i ∈ P.V_in, coordLE (∑ j ∈ P.S_in i, P.gS i j (x j)) 0} =
          ⋂ i ∈ P.V_in, ⋂ ℓ : Fin 1, (fun x : XSpace V (fun _ ↦ d) ↦
            (∑ j ∈ P.S_in i, P.gS i j (x j)).ofLp ℓ) ⁻¹' Set.Iic 0 := by
        ext x; simp [coordLE_iff]
      rw [heq]
      refine isClosed_biInter fun i _ ↦ isClosed_iInter fun ℓ ↦ isClosed_Iic.preimage ?_
      have hgS_c : ∀ j : V, Continuous (fun x : XSpace V (fun _ ↦ d) ↦ P.gS i j (x j)) :=
        fun j ↦ by
          have hgs : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ P.gS i j z) := by
            dsimp only [P, NumericalModelData.toSeparatedProblem]
            exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop)
          exact hgs.comp (PiLp.continuous_apply 2 _ j)
      have hc : Continuous (fun x : XSpace V (fun _ ↦ d) ↦ ∑ j ∈ P.S_in i, P.gS i j (x j)) := by
        fun_prop
      exact (PiLp.continuous_apply 2 _ ℓ).comp hc
    have h5 : IsClosed {x : XSpace V (fun _ ↦ d) |
        ∀ i ∈ P.V_eq, (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (x j)) = P.bS i} := by
      have heq : {x : XSpace V (fun _ ↦ d) |
          ∀ i ∈ P.V_eq, (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (x j)) = P.bS i} =
          ⋂ i ∈ P.V_eq,
            {x | (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (x j)) = P.bS i} := by
        ext x; simp
      rw [heq]
      refine isClosed_biInter fun i _ ↦ isClosed_eq ?_ continuous_const
      have hAS_c : ∀ j : V, Continuous
          (fun x : XSpace V (fun _ ↦ d) ↦ Matrix.toEuclideanLin (P.AS i j) (x j)) := fun j ↦
        (Matrix.toEuclideanLin (P.AS i j)).continuous_of_finiteDimensional.comp
          (PiLp.continuous_apply 2 _ j)
      fun_prop
    have htot : {x : XSpace V (fun _ ↦ d) | P.IsFeasible x} =
        {x | P.InDom x} ∩ {x | coordLE (∑ i : V, P.g i (x i)) 0} ∩
        {x | (∑ i : V, Matrix.toEuclideanLin (P.A i) (x i)) = ∑ i : V, P.b i} ∩
        {x | ∀ i ∈ P.V_in, coordLE (∑ j ∈ P.S_in i, P.gS i j (x j)) 0} ∩
        {x | ∀ i ∈ P.V_eq,
          (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (x j)) = P.bS i} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SeparatedProblem.isFeasible_iff]
      tauto
    rw [htot]
    exact (((h1.inter h2).inter h3).inter h4).inter h5
  have hfeas_compact : IsCompact {x : XSpace V (fun _ ↦ d) | P.IsFeasible x} :=
    hK_compact.of_isClosed_subset hfeas_closed hfeas_sub
  have hobj_cont : ContinuousOn P.objReal {x : XSpace V (fun _ ↦ d) | P.IsFeasible x} := by
    have heq : Set.EqOn P.objReal (fun x : XSpace V (fun _ ↦ d) ↦ ∑ i : V,
        (P.f i (x i) + if useL1 then ∑ ℓ : Fin d, |(x i).ofLp ℓ| else 0))
        {x | P.IsFeasible x} := fun x hx ↦ by
      rw [P.objReal_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := P.inDom_iff.1 (P.isFeasible_iff.1 hx).1 i
      change x i ∈ {z | P.h i z ≠ ⊤} at hi
      rw [M.numericalModel_dom_eq useL1 i] at hi
      simp only [P, NumericalModelData.toSeparatedProblem, hi, ↓reduceIte]
      cases useL1 <;> simp
    refine ContinuousOn.congr ?_ heq
    refine Continuous.continuousOn ?_
    have hterm_c : ∀ i : V, Continuous (fun x : XSpace V (fun _ ↦ d) ↦
        P.f i (x i) + if useL1 then ∑ ℓ : Fin d, |(x i).ofLp ℓ| else 0) := fun i ↦ by
      have hf_c : Continuous (fun x : XSpace V (fun _ ↦ d) ↦ P.f i (x i)) := by
        have hloc : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ P.f i z) := by
          dsimp only [P, NumericalModelData.toSeparatedProblem]
          exact (continuous_id.inner (toEuclideanCLM (M.P i)).continuous).add
            (continuous_const.inner continuous_id)
        exact hloc.comp (PiLp.continuous_apply 2 _ i)
      have hh_c : Continuous (fun x : XSpace V (fun _ ↦ d) ↦
          if useL1 then ∑ ℓ : Fin d, |(x i).ofLp ℓ| else (0 : ℝ)) := by
        cases useL1
        · simpa using continuous_const
        · simp only [↓reduceIte]
          have hloc : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ ℓ : Fin d, |z.ofLp ℓ|) := by
            fun_prop
          exact hloc.comp (PiLp.continuous_apply 2 _ i)
      exact hf_c.add hh_c
    fun_prop
  let hEx := hfeas_compact.exists_isMinOn ⟨0, hx0_feas⟩ hobj_cont
  let xStar := Classical.choose hEx
  have hxStar_spec := Classical.choose_spec hEx
  refine
    { h_ne_bot := hbot
      dom_convex := hdom
      f_convex := fun i ↦ quadLin_convexOn (M.P_psd i) (M.Q i) _ (hdom i)
      h_convex := hh
      Lf := Lf
      Lf_pos := hLf_pos
      f_diff := hf_diff
      f_grad_lipschitz := hf_lip
      Lg := Lg
      Lg_pos := hLg_pos
      g_convex := fun i _ ↦ by
        dsimp only [P, NumericalModelData.toSeparatedProblem]
        exact norm_sub_sq_sub_convexOn (M.a' i) (M.c' i) _ (hdom i)
      g_lipschitz := hg_lip
      Lgs := Lgs
      Lgs_pos := hLgs_pos
      gS_convex := fun i _ j _ _ ↦ by
        dsimp only [P, NumericalModelData.toSeparatedProblem]
        exact norm_sub_sq_sub_convexOn (M.a'' i j) (M.c'' i j) _ (hdom j)
      gS_lipschitz := hgS_lip
      xStar := xStar
      xStar_feasible := hxStar_spec.1
      xStar_min := hxStar_spec.2
      xTilde := 0
      xTilde_relint := hx0_relint
      xTilde_g := coordLT_iff.2 fun ℓ ↦ by
        simp only [NumericalModelData.toSeparatedProblem, PiLp.zero_apply, WithLp.ofLp_sum,
          Finset.sum_apply, zero_sub, norm_neg, Finset.sum_sub_distrib]
        linarith only [M.sum_norm_a'_sq_lt]
      xTilde_A := by simp [NumericalModelData.toSeparatedProblem]
      xTilde_gS := fun i hi ↦ coordLT_iff.2 fun ℓ ↦ by
        simp only [NumericalModelData.toSeparatedProblem, PiLp.zero_apply, WithLp.ofLp_sum,
          Finset.sum_apply, zero_sub, norm_neg, Finset.sum_sub_distrib]
        linarith only [M.sum_norm_a''_sq_lt i hi]
      xTilde_AS := fun i _ ↦ by simp [NumericalModelData.toSeparatedProblem] }

/-- Verification of Assumption 2 (`asm:prob`) for smooth benchmark model `(41)`. -/
noncomputable def NumericalModelData.toSmoothProblem_probAssm [Nonempty V] :
    M.toSmoothProblem.ProbAssm :=
  M.toSeparatedProblem_probAssm false

/-- Verification of Assumption 2 (`asm:prob`) for nonsmooth `ℓ₁` benchmark model `(42)`. -/
noncomputable def NumericalModelData.toNonsmoothProblem_probAssm [Nonempty V] :
    M.toNonsmoothProblem.ProbAssm :=
  M.toSeparatedProblem_probAssm true

end BenchmarkVerification

/-! ### 3. Joint Non-Vacuity Witness for Theorem 1 and Corollary 1 -/

section NonVacuityWitness

/-- Explicit nontrivial 2-node nonsmooth `ℓ₁` model `(42)` jointly inhabiting `WeightMatrixAssm`,
`ProbAssm`, `IsGeometricMultiplier`, `IsDistIpluxSeq`, and Corollary 1 (`cor:originalprobconv`). -/
theorem nonvacuous_convergence_witness :
    let M : NumericalModelData (Fin 2) 1 1 1 :=
      { P := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
        P_psd := fun _ ↦ ⟨Matrix.isHermitian_one, fun x ↦ by
          rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
          simp only [Fin.sum_univ_one]
          rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
          simp only [Fin.sum_univ_one, Matrix.one_apply_eq, mul_one]
          exact mul_self_nonneg (x 0)⟩
        Q := fun _ ↦ WithLp.toLp 2 ![1]
        a := fun _ ↦ 0
        c := fun _ ↦ 4
        norm_a_sq_lt := fun _ ↦ by norm_num
        a' := fun _ ↦ 0
        c' := fun _ ↦ 2
        sum_norm_a'_sq_lt := by simp
        A := fun
          | 0 => !![1]
          | 1 => !![-1]
        V_in := Finset.univ
        S_in := fun _ ↦ Finset.univ
        sIn_clear := fun _ h ↦ (h (Finset.mem_univ _)).elim
        V_in_nonempty := ⟨0, Finset.mem_univ 0⟩
        S_in_nonempty := fun _ _ ↦ ⟨0, Finset.mem_univ 0⟩
        a'' := fun _ _ ↦ 0
        c'' := fun _ _ ↦ 2
        sum_norm_a''_sq_lt := fun _ _ ↦ by simp
        V_eq := {0}
        S_eq := fun i ↦ if i = 0 then Finset.univ else ∅
        sEq_clear := fun i hi ↦ by simp [Finset.mem_singleton.not.1 hi]
        V_eq_nonempty := ⟨0, Finset.mem_singleton_self 0⟩
        S_eq_nonempty := fun i hi ↦ by simp only [Finset.mem_singleton] at hi; subst hi; simp
        AS := fun
          | 0, 0 => !![1]
          | 0, 1 => !![-1]
          | _, _ => 0 }
    let P := M.toNonsmoothProblem
    let PA := M.toNonsmoothProblem_probAssm
    ∃ (G : SimpleGraph (Fin 2)) (WA : WeightMatrixAssm (Fin 2) G) (params : IpluxParams)
      (qStar : QSpace (Fin 2) P.V_in 1 (fun _ ↦ 1)) (uStar : LocalU 1 1)
      (vTildeStar : VSeqSpace (Fin 2) P.V_eq (fun _ ↦ 1))
      (x : ℕ → XSpace (Fin 2) (fun _ ↦ 1)) (t : ℕ → TSpace (Fin 2) 1)
      (vx : ℕ → XSpace (Fin 2) (fun _ ↦ 1)) (u z : ℕ → USpace (Fin 2) 1 1)
      (q s : ℕ → QSpace (Fin 2) P.V_in 1 (fun _ ↦ 1)) (r : ℕ → XSpace (Fin 2) (fun _ ↦ 1)),
      P.IsValidInteractionGraph G ∧
      PA.Lf + (P.liftGLipConst PA) ^ 2 ≤ params.alpha ∧
      ‖P.sparseB‖ ≤ params.lam ∧
      P.IsGeometricMultiplier (P.yStar PA) qStar uStar vTildeStar ∧
      P.IsDistIpluxSeq WA params x t vx u z q s r ∧
      ∀ k : ℕ, 1 ≤ k →
        let y := fun ℓ ↦ mkY (x ℓ, t ℓ);
        let v := fun ℓ ↦ mkY (vx ℓ, 0);
        let Vq := P.convVq WA params (P.yStar PA) qStar uStar vTildeStar y v u z q;
        let Vu := P.convVu WA params (P.yStar PA) qStar uStar vTildeStar y v u z q;
        let Vv := P.convVv WA params (P.yStar PA) qStar uStar vTildeStar y v u z q;
        let RPhi := P.convRPhi WA params (P.yStar PA) qStar uStar vTildeStar y v u z q;
        let RPhi' := P.convRPhi' WA params (P.yStar PA) y v u z q;
        let xb := xBar x k;
        coordLE (∑ i : Fin 2, P.g i (xb i))
          ((((Fintype.card (Fin 2) : ℝ) * Vq + params.rho * Vu) / (k : ℝ)) • onesVec 1) ∧
        (∀ i ∈ P.V_in, coordLE (∑ j ∈ P.S_in i, P.gS i j (xb j))
          ((Vq / (k : ℝ)) • onesVec 1)) ∧
        ‖∑ i : Fin 2, (Matrix.toEuclideanLin (P.A i) (xb i) - P.b i)‖ ≤ params.rho * Vu / (k : ℝ) ∧
        (∀ i ∈ P.V_eq, ‖(∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (xb j)) - P.bS i‖ ≤
          Vv / (params.gamma * (k : ℝ))) ∧
        -(RPhi / (k : ℝ)) ≤ P.objReal xb - P.objReal PA.xStar ∧
        P.objReal xb - P.objReal PA.xStar ≤ RPhi' / (k : ℝ) := by
  intro M P PA
  obtain ⟨G, hG⟩ := P.exists_validInteractionGraph
  have hG_conn : G.Connected := P.isValidInteractionGraph_connected_of_dense hG (by simp)
  obtain ⟨WA⟩ := exists_weightMatrixAssm_of_connected hG_conn
  let α1 := (PA.Lf + (P.liftGLipConst PA) ^ 2 + 1) / 3
  let params : IpluxParams :=
    { gamma := 1
      lam := ‖P.sparseB‖ + 1
      rho := 1
      alpha1 := α1
      alpha2 := α1
      alpha3 := α1
      gamma_pos := zero_lt_one
      lam_pos := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
      rho_pos := zero_lt_one
      alpha1_pos := by dsimp [α1]; have hL := PA.Lf_pos; positivity
      alpha2_pos := by dsimp [α1]; have hL := PA.Lf_pos; positivity
      alpha3_pos := by dsimp [α1]; have hL := PA.Lf_pos; positivity }
  have hα : PA.Lf + (P.liftGLipConst PA) ^ 2 ≤ params.alpha := by
    rw [params.alpha_def]
    dsimp [params, α1]
    linarith
  have hlam : ‖P.sparseB‖ ≤ params.lam := by dsimp [params]; linarith
  obtain ⟨qStar, uStar, vTildeStar, hgm⟩ := P.exists_isGeometricMultiplier PA
  have hG_lip : ∃ LG ≥ 0, ∀ y ∈ P.liftDom, ∀ y' ∈ P.liftDom,
      ‖P.liftG y - P.liftG y'‖ ≤ LG * ‖y - y'‖ :=
    ⟨P.liftGLipConst PA, (P.liftGLipConst_pos PA).le, fun y hy y' hy' ↦
      P.liftG_lipschitz PA hy hy'⟩
  have hx0 : ∀ i : Fin 2, P.h i ((0 : XSpace (Fin 2) (fun _ ↦ 1)) i) ≠ ⊤ := fun i ↦
    intrinsicInterior_subset (PA.xTilde_relint i)
  obtain ⟨x, t, vx, u, z, q, s, r, -, -, -, hdist⟩ := P.exists_isDistIpluxSeq WA PA.h_ne_bot
    (fun i ↦ M.toSeparatedProblem_h_epi_convex true i)
    (fun i ↦ M.toSeparatedProblem_h_lsc true i)
    PA.g_convex PA.gS_convex hG_lip params hx0 0 0
  refine ⟨G, WA, params, qStar, uStar, vTildeStar, x, t, vx, u, z, q, s, r,
    hG, hα, hlam, hgm, hdist, fun k hk ↦ ?_⟩
  exact P.convergence_rate_dist PA hα hlam hgm hdist hk

end NonVacuityWitness

end Papers.arxiv_2102_12989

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

public import Papers.arxiv_2102_12989.AlgorithmSequence

/-!
# Distributed Implementation of IPLUX (`ssec:distributed`, Algorithm 1)

Formalizes Section 3.5 (`ssec:distributed`, Table I, `(23)`–`(27)`, and Algorithm 1 `alg:IPLUX`)
of Wu, Wang, and Lu (`arXiv:2102.12989`):

1. **Auxiliary decentralized vectors (`eq:ri`, `eq:si`, Table I)**: `distRTilde`, `distR`, `distS`,
   neighborhood locality over any valid interaction graph `G`, and `(25)` (`eq:BByc=r0r0`).
2. **Separable subproblems (`eq:updateofxi`, `eq:timinimization`, `eq:updateofti`)**:
   `localXObjReal`, `localTObj`, `localTClosedForm`, quadratic identity characterizing `(27)`, and
   exact decomposition of `ipluxObjReal`.
3. **Distributed Algorithm 1 (`alg:IPLUX`)**: `IsDistIpluxSeq`, `v_t = 0` invariance (`(26)`),
   exact equivalence with centralized `IsIpluxSeq`, and existence `exists_isDistIpluxSeq`.

## Main declarations

- `Papers.«arxiv-2102.12989».SeparatedProblem.distRTilde`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.distR`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.distS`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.sparseB_adjoint_sub_sparseC_eq`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.localXObjReal`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.localTObj`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.localTClosedForm`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.isMinOn_localTObj_iff_eq`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.ipluxObjReal_eq_sum_localObj`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.isMinOn_ipluxObjReal_iff_local`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.IsDistIpluxSeq`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.IsDistIpluxSeq.toIsIpluxSeq`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.IsIpluxSeq.toIsDistIpluxSeq`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.exists_isDistIpluxSeq`.

## Source correspondence

- `eq:ri`, `eq:si`, Table I (`nonseparable_JL08_arxiv.tex:501-533`): `distRTilde`, `distR`, `distS`.
- `eq:BByc=r0r0`, `eq:vit=0` (`nonseparable_JL08_arxiv.tex:539-543`):
  `sparseB_adjoint_sub_sparseC_eq`, `IsDistIpluxSeq.toIsIpluxSeq`.
- `eq:updateofxi`–`eq:updateofti` (`nonseparable_JL08_arxiv.tex:558-572`): `localXObjReal`,
  `localTObj`, `localTClosedForm`, `isMinOn_ipluxObjReal_iff_local`.
- `alg:IPLUX` (`nonseparable_JL08_arxiv.tex:580-601`): `IsDistIpluxSeq`, `exists_isDistIpluxSeq`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2102_12989

/-! ### 1. Auxiliary Distributed Vectors `r_i(k), s_i(k)` and `(25)` -/

section AuxiliaryVectors

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

/-- Table I Step `(r2)` intermediate residual `\tilde{r}_j` at `j ∈ V_eq` (`line 521`). -/
noncomputable def SeparatedProblem.distRTilde (x : XSpace V d) (j : V) :
    EuclideanSpace ℝ (Fin (mS j)) :=
  (∑ ℓ ∈ P.S_eq j, Matrix.toEuclideanLin (P.AS j ℓ) (x ℓ)) - P.bS j

/-- Local auxiliary vector `r_i(k)` (`eq:ri` `(23)`, Table I `(r3)`, lines 502, 522). -/
noncomputable def SeparatedProblem.distR (x : XSpace V d) (i : V) :
    EuclideanSpace ℝ (Fin (d i)) :=
  ∑ j ∈ P.V_eq.filter (fun j ↦ i ∈ P.S_eq j),
    (Matrix.toEuclideanLin (P.AS j i)).adjoint (P.distRTilde x j)

/-- Local auxiliary vector `s_i(k) = G_i(y(k))` (`eq:si` `(24)`, Table I `(s1)-(s3)`). -/
noncomputable def SeparatedProblem.distS (x : XSpace V d) (t : TSpace V pTilde) (i : V) :
    LocalQ P.V_in pTilde pS i :=
  P.liftGi i (mkY (x, t))

omit [Fintype V] in
theorem SeparatedProblem.distRTilde_def (x : XSpace V d) (j : V) :
    P.distRTilde x j = (∑ ℓ ∈ P.S_eq j, Matrix.toEuclideanLin (P.AS j ℓ) (x ℓ)) - P.bS j := by
  rw [SeparatedProblem.distRTilde]

omit [Fintype V] in
theorem SeparatedProblem.distR_def (x : XSpace V d) (i : V) :
    P.distR x i = ∑ j ∈ P.V_eq.filter (fun j ↦ i ∈ P.S_eq j),
      (Matrix.toEuclideanLin (P.AS j i)).adjoint (P.distRTilde x j) := by
  rw [SeparatedProblem.distR]

omit [Fintype V] in
@[simp, grind =]
theorem SeparatedProblem.distS_eq_liftG (y : YSpace V d pTilde) (i : V) :
    P.distS (yToX y) (yToT y) i = P.liftG y i := by
  rw [SeparatedProblem.distS, mkY_yToX_yToT, P.liftG_apply]

omit [Fintype V] in
theorem SeparatedProblem.distS_fst (x : XSpace V d) (t : TSpace V pTilde) (i : V) :
    (P.distS x t i).fst = P.g i (x i) - t i := by
  rw [SeparatedProblem.distS, P.liftGi_fst, yToX_mkY, yToT_mkY]

omit [Fintype V] in
theorem SeparatedProblem.distS_snd_of_mem (x : XSpace V d) (t : TSpace V pTilde)
    {i : V} (hi : i ∈ P.V_in) (ℓ : Fin (qExtraDim P.V_in pS i)) :
    (P.distS x t i).snd.ofLp ℓ =
      (∑ j ∈ P.S_in i, P.gS i j (x j)).ofLp (Fin.cast (qExtraDim_of_mem hi) ℓ) := by
  rw [SeparatedProblem.distS, P.liftGi_snd_of_mem hi, yToX_mkY]

omit [Fintype V] in
theorem SeparatedProblem.distS_snd_of_notMem (x : XSpace V d) (t : TSpace V pTilde)
    {i : V} (hi : i ∉ P.V_in) : (P.distS x t i).snd = 0 := by
  rw [SeparatedProblem.distS, P.liftGi_snd_of_notMem hi]

/-- Neighborhood locality of Table I (`ssec:graph`, `IsValidInteractionGraph`): every remote node
entering `distRTilde` or `distR` or `distS` is a neighbor of `i` in `G`. -/
theorem SeparatedProblem.dist_neighbor_locality {G : SimpleGraph V}
    (hG : P.IsValidInteractionGraph G) :
    (∀ i ∈ P.V_eq, ∀ j ∈ P.S_eq i, j ≠ i → G.Adj i j) ∧
    (∀ i : V, ∀ j ∈ P.V_eq.filter (fun j ↦ i ∈ P.S_eq j), j ≠ i → G.Adj i j) ∧
    (∀ i ∈ P.V_in, ∀ j ∈ P.S_in i, j ≠ i → G.Adj i j) := by
  have hsub := P.isValidInteractionGraph_sparseGraph_subset hG
  refine ⟨fun i _ j hj hne ↦ hsub ?_, fun i j hj hne ↦ hsub ?_,
    fun i _ j hj hne ↦ hsub ?_⟩
  · exact (P.sparseGraph_adj i j).2
      (P.mem_sparseNeighbors_iff.2 ⟨hne, Or.inl (Finset.mem_union_right _ hj)⟩)
  · rw [Finset.mem_filter] at hj
    exact (P.sparseGraph_adj i j).2
      (P.mem_sparseNeighbors_iff.2 ⟨hne, Or.inr (Finset.mem_union_right _ hj.2)⟩)
  · exact (P.sparseGraph_adj i j).2
      (P.mem_sparseNeighbors_iff.2 ⟨hne, Or.inl (Finset.mem_union_left _ hj)⟩)

/-- Identity `(25)` (`eq:BByc=r0r0`, line 539):
`(B^s)^T (B^s y - c^s)` equals `mkY (i ↦ r_i, 0)`. -/
theorem SeparatedProblem.sparseB_adjoint_sub_sparseC_eq (y : YSpace V d pTilde) :
    P.sparseB.adjoint (P.sparseB y - P.sparseC) =
      mkY (WithLp.toLp 2 (fun i : V ↦ P.distR (yToX y) i), (0 : TSpace V pTilde)) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ySpace_inner_eq, yToX_mkY, yToT_mkY,
    inner_zero_left, add_zero, PiLp.inner_apply, PiLp.inner_apply]
  have hterm_lhs : ∀ j : V,
      ⟪(P.sparseB y - P.sparseC) j, P.sparseB w j⟫_ℝ =
        if hj : j ∈ P.V_eq then
          ∑ i ∈ P.S_eq j, ⟪(Matrix.toEuclideanLin (P.AS j i)).adjoint
            (P.distRTilde (yToX y) j), yToX w i⟫_ℝ
        else 0 := fun j ↦ by
    by_cases hj : j ∈ P.V_eq
    · simp only [hj, ↓reduceDIte, PiLp.sub_apply, PiLp.inner_apply]
      let e : Fin (sparseEqDim P.V_eq mS j) ≃ Fin (mS j) :=
        (Fin.castOrderIso (sparseEqDim_of_mem hj)).toEquiv
      have hsum : (∑ ℓ : Fin (sparseEqDim P.V_eq mS j),
          ⟪((P.sparseB y j).ofLp ℓ - (P.sparseC j).ofLp ℓ), (P.sparseB w j).ofLp ℓ⟫_ℝ) =
          ∑ k : Fin (mS j), ⟪(P.distRTilde (yToX y) j).ofLp k,
            (∑ i ∈ P.S_eq j, Matrix.toEuclideanLin (P.AS j i) (yToX w i)).ofLp k⟫_ℝ := by
        refine Fintype.sum_equiv e _ _ fun ℓ ↦ ?_
        rw [P.sparseB_apply_of_mem y hj ℓ, P.sparseC_apply_of_mem hj ℓ,
          P.sparseB_apply_of_mem w hj ℓ, P.distRTilde_def]
        rfl
      rw [hsum]
      have hinner : (∑ k : Fin (mS j), ⟪(P.distRTilde (yToX y) j).ofLp k,
          (∑ i ∈ P.S_eq j, Matrix.toEuclideanLin (P.AS j i) (yToX w i)).ofLp k⟫_ℝ) =
          ⟪P.distRTilde (yToX y) j,
            ∑ i ∈ P.S_eq j, Matrix.toEuclideanLin (P.AS j i) (yToX w i)⟫_ℝ := by
        rw [PiLp.inner_apply]
      rw [hinner, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← LinearMap.adjoint_inner_left, PiLp.inner_apply]
    · simp [hj, P.sparseB_apply_of_notMem y hj, P.sparseC_apply_of_notMem hj,
        P.sparseB_apply_of_notMem w hj]
  calc ∑ j : V, ⟪(P.sparseB y - P.sparseC) j, P.sparseB w j⟫_ℝ
      = ∑ j ∈ P.V_eq, ∑ i ∈ P.S_eq j,
          ⟪(Matrix.toEuclideanLin (P.AS j i)).adjoint (P.distRTilde (yToX y) j),
            yToX w i⟫_ℝ := by
        simp only [hterm_lhs, dite_eq_ite, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ j ∈ P.V_eq, ∑ i : V,
          if i ∈ P.S_eq j then
            ⟪(Matrix.toEuclideanLin (P.AS j i)).adjoint (P.distRTilde (yToX y) j),
              yToX w i⟫_ℝ
          else 0 := Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_filter, Finset.filter_univ_mem]
    _ = ∑ i : V, ∑ j ∈ P.V_eq.filter (fun j ↦ i ∈ P.S_eq j),
          ⟪(Matrix.toEuclideanLin (P.AS j i)).adjoint (P.distRTilde (yToX y) j),
            yToX w i⟫_ℝ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]
    _ = ∑ i : V, ⟪WithLp.toLp 2 (fun i : V ↦ P.distR (yToX y) i) i, yToX w i⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.toLp_apply]; dsimp only; rw [P.distR_def, sum_inner]

end AuxiliaryVectors

/-! ### 2. Decomposition of `\mathcal{L}^k` and Closed Form `(27)` -/

section SubproblemDecomposition

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

/-- Local sparse-inequality vector `g_{ji}^s(x_i)` projected to `Fin (qExtraDim j)`. -/
noncomputable def SeparatedProblem.localGSProj (j i : V)
    (xi : EuclideanSpace ℝ (Fin (d i))) :
    EuclideanSpace ℝ (Fin (qExtraDim P.V_in pS j)) :=
  if hj : j ∈ P.V_in then
    WithLp.toLp 2 fun ℓ ↦ (P.gS j i xi).ofLp (Fin.cast (qExtraDim_of_mem hj) ℓ)
  else 0

theorem SeparatedProblem.localGSProj_of_mem {j : V} (hj : j ∈ P.V_in) (i : V)
    (xi : EuclideanSpace ℝ (Fin (d i))) (ℓ : Fin (qExtraDim P.V_in pS j)) :
    (P.localGSProj j i xi).ofLp ℓ =
      (P.gS j i xi).ofLp (Fin.cast (qExtraDim_of_mem hj) ℓ) := by
  rw [SeparatedProblem.localGSProj]
  simp [hj]

section
variable [Fintype V]

/-- Real local primal objective `\mathcal{L}_i^k(x_i)` on `dom(h_i)` (`line 561`). -/
noncomputable def SeparatedProblem.localXObjReal {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams) (xk vxk : XSpace V d)
    (uk zk : USpace V mTilde pTilde) (qk sk : QSpace V P.V_in pTilde pS)
    (i : V) (xi : EuclideanSpace ℝ (Fin (d i))) : ℝ :=
  ⟪∇ (P.f i) (xk i), xi - xk i⟫_ℝ + (P.h i xi).toReal + ⟪vxk i, xi⟫_ℝ +
    ((params.gamma * params.lam ^ 2) / 2) *
      ‖xi - xk i + (params.lam ^ 2)⁻¹ • P.distR xk i‖ ^ 2 +
    (2 * params.rho)⁻¹ * ‖Matrix.toEuclideanLin (P.A i) xi - P.b i‖ ^ 2 +
    ⟪(WA.WMat mTilde pTilde uk i).fst - params.rho⁻¹ • (zk i).fst,
      Matrix.toEuclideanLin (P.A i) xi - P.b i⟫_ℝ +
    ⟪(qk i).fst + (sk i).fst, P.g i xi⟫_ℝ +
    (∑ j ∈ P.V_in.filter (fun j ↦ i ∈ P.S_in j),
      ⟪(qk j).snd + (sk j).snd, P.localGSProj j i xi⟫_ℝ) +
    (params.alpha / 2) * ‖xi - xk i‖ ^ 2

/-- Local auxiliary-variable objective `\tilde{\mathcal{L}}_i^k(t_i)` (`line 561`). -/
noncomputable def SeparatedProblem.localTObj {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams) (tk : TSpace V pTilde)
    (uk zk : USpace V mTilde pTilde) (qk sk : QSpace V P.V_in pTilde pS)
    (i : V) (ti : EuclideanSpace ℝ (Fin pTilde)) : ℝ :=
  ((params.gamma * params.lam ^ 2 + params.alpha) / 2) * ‖ti - tk i‖ ^ 2 +
    (2 * params.rho)⁻¹ * ‖ti‖ ^ 2 +
    ⟪(WA.WMat mTilde pTilde uk i).snd - params.rho⁻¹ • (zk i).snd, ti⟫_ℝ -
    ⟪(qk i).fst + (sk i).fst, ti⟫_ℝ

/-- Closed-form update for `t_i(k+1)` (`eq:updateofti` `(27)`, lines 570–571). -/
noncomputable def SeparatedProblem.localTClosedForm {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams) (tk : TSpace V pTilde)
    (uk zk : USpace V mTilde pTilde) (qk sk : QSpace V P.V_in pTilde pS)
    (i : V) : EuclideanSpace ℝ (Fin pTilde) :=
  (params.rho⁻¹ + params.gamma * params.lam ^ 2 + params.alpha)⁻¹ •
    ((params.gamma * params.lam ^ 2 + params.alpha) • tk i -
      (WA.WMat mTilde pTilde uk i).snd + params.rho⁻¹ • (zk i).snd +
      (qk i).fst + (sk i).fst)

private lemma localTObj_eq_add_sq {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (tk : TSpace V pTilde) (uk zk : USpace V mTilde pTilde)
    (qk sk : QSpace V P.V_in pTilde pS) (i : V) (ti : EuclideanSpace ℝ (Fin pTilde)) :
    let tStar := P.localTClosedForm WA params tk uk zk qk sk i
    let c := params.rho⁻¹ + params.gamma * params.lam ^ 2 + params.alpha
    P.localTObj WA params tk uk zk qk sk i ti =
      P.localTObj WA params tk uk zk qk sk i tStar + (c / 2) * ‖ti - tStar‖ ^ 2 := by
  intro tStar c
  let a := params.gamma * params.lam ^ 2 + params.alpha
  let b := params.rho⁻¹
  let w := (WA.WMat mTilde pTilde uk i).snd - params.rho⁻¹ • (zk i).snd -
    ((qk i).fst + (sk i).fst)
  let r := a • tk i - w
  have hc_pos : 0 < c := by
    have ha := mul_pos params.gamma_pos (sq_pos_of_pos params.lam_pos)
    have hb := inv_pos.2 params.rho_pos
    linarith [params.alpha_pos]
  have htStar_eq : tStar = c⁻¹ • r := by
    simp only [tStar, SeparatedProblem.localTClosedForm, c, a, r, w]
    congr 1; abel
  have hc_tStar : c • tStar = r := by
    rw [htStar_eq, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  have h1 : ‖ti - tk i‖ ^ 2 - ‖tStar - tk i‖ ^ 2 =
      ‖ti - tStar‖ ^ 2 + 2 * ⟪tStar - tk i, ti - tStar⟫_ℝ := by
    have hsplit : ti - tk i = (tStar - tk i) + (ti - tStar) := by abel
    rw [hsplit, norm_add_sq_real]; ring
  have h2 : ‖ti‖ ^ 2 - ‖tStar‖ ^ 2 =
      ‖ti - tStar‖ ^ 2 + 2 * ⟪tStar, ti - tStar⟫_ℝ := by
    have hsplit : ti = tStar + (ti - tStar) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real]; ring
  have hdiff : P.localTObj WA params tk uk zk qk sk i ti -
      P.localTObj WA params tk uk zk qk sk i tStar =
      (a / 2) * (‖ti - tk i‖ ^ 2 - ‖tStar - tk i‖ ^ 2) +
        (b / 2) * (‖ti‖ ^ 2 - ‖tStar‖ ^ 2) + ⟪w, ti - tStar⟫_ℝ := by
    simp only [SeparatedProblem.localTObj, a, b, w, inner_sub_left, inner_sub_right,
      mul_inv_rev, mul_comm params.rho⁻¹ 2⁻¹]
    ring
  have hlin : a * ⟪tStar - tk i, ti - tStar⟫_ℝ + b * ⟪tStar, ti - tStar⟫_ℝ +
      ⟪w, ti - tStar⟫_ℝ = 0 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← inner_add_left]
    have hcoef : a • (tStar - tk i) + b • tStar + w = 0 := by
      have hca : c = a + b := by dsimp only [c, a, b]; ring
      calc a • (tStar - tk i) + b • tStar + w
          = (a + b) • tStar - (a • tk i - w) := by
            rw [smul_sub]; simp only [add_smul]; abel
        _ = c • tStar - r := by rw [← hca]
        _ = 0 := by rw [hc_tStar, sub_self]
    rw [hcoef, inner_zero_left]
  have hca : c = a + b := by dsimp only [c, a, b]; ring
  have htot : P.localTObj WA params tk uk zk qk sk i ti -
      P.localTObj WA params tk uk zk qk sk i tStar = (c / 2) * ‖ti - tStar‖ ^ 2 := by
    rw [hdiff, h1, h2]
    linarith [hca, hlin]
  linarith [htot]

/-- Closed-form equivalence `(26)`–`(27)` (`eq:timinimization` ↔ `eq:updateofti`). -/
theorem SeparatedProblem.isMinOn_localTObj_iff_eq {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams) (tk : TSpace V pTilde)
    (uk zk : USpace V mTilde pTilde) (qk sk : QSpace V P.V_in pTilde pS)
    (i : V) (tNew : EuclideanSpace ℝ (Fin pTilde)) :
    IsMinOn (P.localTObj WA params tk uk zk qk sk i) Set.univ tNew ↔
      tNew = P.localTClosedForm WA params tk uk zk qk sk i := by
  let c := params.rho⁻¹ + params.gamma * params.lam ^ 2 + params.alpha
  have hc_pos : 0 < c := by
    have ha := mul_pos params.gamma_pos (sq_pos_of_pos params.lam_pos)
    have hb := inv_pos.2 params.rho_pos
    linarith [params.alpha_pos]
  constructor
  · intro hmin
    have hle : P.localTObj WA params tk uk zk qk sk i tNew ≤
        P.localTObj WA params tk uk zk qk sk i (P.localTClosedForm WA params tk uk zk qk sk i) :=
      hmin (Set.mem_univ _)
    rw [localTObj_eq_add_sq P WA params tk uk zk qk sk i tNew] at hle
    have hsq0 : (c / 2) * ‖tNew - P.localTClosedForm WA params tk uk zk qk sk i‖ ^ 2 ≤ 0 := by
      linarith
    have hnorm0 : ‖tNew - P.localTClosedForm WA params tk uk zk qk sk i‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq0 (by positivity)) (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0))
  · rintro rfl t _
    change P.localTObj WA params tk uk zk qk sk i _ ≤ P.localTObj WA params tk uk zk qk sk i t
    rw [localTObj_eq_add_sq P WA params tk uk zk qk sk i t]
    have hnn : 0 ≤ (c / 2) * ‖t - P.localTClosedForm WA params tk uk zk qk sk i‖ ^ 2 := by
      positivity
    linarith

/-- Separable decomposition `\mathcal{L}^k(y) = ∑_i (\mathcal{L}_i^k(x_i) +
\tilde{\mathcal{L}}_i^k(t_i))` (`lines 558-561`) whenever `v_i^t(k) = 0` and `s_k = G(y_k)`. -/
theorem SeparatedProblem.ipluxObjReal_eq_sum_localObj {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (hbot : ∀ i x, P.h i x ≠ ⊥) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) (hvt : yToT vk = 0)
    {y : YSpace V d pTilde} (hy : y ∈ P.liftDom) :
    P.ipluxObjReal WA params yk vk uk zk qk y =
      ∑ i : V, (P.localXObjReal WA params (yToX yk) (yToX vk) uk zk qk
          (WithLp.toLp 2 (P.distS (yToX yk) (yToT yk))) i (yToX y i) +
        P.localTObj WA params (yToT yk) uk zk qk
          (WithLp.toLp 2 (P.distS (yToX yk) (yToT yk))) i (yToT y i)) := by
  let sk : QSpace V P.V_in pTilde pS := WithLp.toLp 2 (P.distS (yToX yk) (yToT yk))
  have hsk_eq : sk = P.liftG yk := by
    ext i; simp [sk, P.distS_eq_liftG]
  have hv_inner : ⟪vk, y⟫_ℝ = ∑ i : V, ⟪yToX vk i, yToX y i⟫_ℝ := by
    rw [ySpace_inner_eq, hvt, inner_zero_left, add_zero, PiLp.inner_apply]
  have hD1_norm : ‖y - yk + (params.lam ^ 2)⁻¹ • P.sparseB.adjoint (P.sparseB yk - P.sparseC)‖ ^ 2 =
      ∑ i : V, ‖yToX y i - yToX yk i + (params.lam ^ 2)⁻¹ • P.distR (yToX yk) i‖ ^ 2 +
        ∑ i : V, ‖yToT y i - yToT yk i‖ ^ 2 := by
    rw [P.sparseB_adjoint_sub_sparseC_eq, ySpace_norm_sq]
    simp only [map_add, map_smul, map_sub, yToX_mkY, yToT_mkY, smul_zero, add_zero,
      PiLp.norm_sq_eq_of_L2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  have hB_norm : ‖P.denseB y - P.denseC‖ ^ 2 =
      ∑ i : V, (‖Matrix.toEuclideanLin (P.A i) (yToX y i) - P.b i‖ ^ 2 + ‖yToT y i‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : (P.denseB y - P.denseC) i =
        WithLp.toLp 2 (Matrix.toEuclideanLin (P.A i) (yToX y i) - P.b i, yToT y i) := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp
    rw [hsub]
    simpa using WithLp.prod_norm_sq_eq_of_L2
      (WithLp.toLp 2 (Matrix.toEuclideanLin (P.A i) (yToX y i) - P.b i, yToT y i))
  have hB_inner : ⟪WA.WMat mTilde pTilde uk - params.rho⁻¹ • zk, P.denseB y - P.denseC⟫_ℝ =
      ∑ i : V, (⟪(WA.WMat mTilde pTilde uk i).fst - params.rho⁻¹ • (zk i).fst,
          Matrix.toEuclideanLin (P.A i) (yToX y i) - P.b i⟫_ℝ +
        ⟪(WA.WMat mTilde pTilde uk i).snd - params.rho⁻¹ • (zk i).snd, yToT y i⟫_ℝ) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.ofLp_snd]
    simp
  have hG_inner : ⟪qk + P.liftG yk, P.liftG y⟫_ℝ =
      (∑ i : V, (⟪(qk i).fst + (sk i).fst, P.g i (yToX y i)⟫_ℝ -
          ⟪(qk i).fst + (sk i).fst, yToT y i⟫_ℝ)) +
        ∑ i : V, ∑ j ∈ P.V_in.filter (fun j ↦ i ∈ P.S_in j),
          ⟪(qk j).snd + (sk j).snd, P.localGSProj j i (yToX y i)⟫_ℝ := by
    rw [← hsk_eq, PiLp.inner_apply]
    have hsplit_i : ∀ i : V, ⟪(qk + sk) i, P.liftG y i⟫_ℝ =
        (⟪(qk i).fst + (sk i).fst, P.g i (yToX y i)⟫_ℝ -
          ⟪(qk i).fst + (sk i).fst, yToT y i⟫_ℝ) +
        (if hi : i ∈ P.V_in then
          ∑ j ∈ P.S_in i, ⟪(qk i).snd + (sk i).snd, P.localGSProj i j (yToX y j)⟫_ℝ
        else 0) := fun i ↦ by
      rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd,
        WithLp.ofLp_snd, P.liftG_apply, P.liftGi_fst, ← inner_sub_right]
      simp only [PiLp.add_apply]
      congr 1
      by_cases hi : i ∈ P.V_in
      · simp only [hi, ↓reduceDIte]
        rw [PiLp.inner_apply]
        calc ∑ ℓ : Fin (qExtraDim P.V_in pS i),
              ⟪((qk i).snd + (sk i).snd).ofLp ℓ, (P.liftGi i y).snd.ofLp ℓ⟫_ℝ
            = ∑ ℓ : Fin (qExtraDim P.V_in pS i), ∑ j ∈ P.S_in i,
                ⟪((qk i).snd + (sk i).snd).ofLp ℓ,
                  (P.localGSProj i j (yToX y j)).ofLp ℓ⟫_ℝ := by
              refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              rw [P.liftGi_snd_of_mem hi y ℓ]
              simp only [WithLp.ofLp_sum, Finset.sum_apply, inner_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [P.localGSProj_of_mem hi j (yToX y j) ℓ]
          _ = ∑ j ∈ P.S_in i, ∑ ℓ : Fin (qExtraDim P.V_in pS i),
                ⟪((qk i).snd + (sk i).snd).ofLp ℓ, (P.localGSProj i j (yToX y j)).ofLp ℓ⟫_ℝ :=
              Finset.sum_comm
          _ = ∑ j ∈ P.S_in i, ⟪(qk i).snd + (sk i).snd, P.localGSProj i j (yToX y j)⟫_ℝ := by
              refine Finset.sum_congr rfl fun j _ ↦ (PiLp.inner_apply _ _).symm
      · simp only [hi, ↓reduceDIte, P.liftGi_snd_of_notMem hi, inner_zero_right]
    simp_rw [hsplit_i, Finset.sum_add_distrib]
    congr 1
    calc ∑ j : V, (if hj : j ∈ P.V_in then
            ∑ i ∈ P.S_in j, ⟪(qk j).snd + (sk j).snd, P.localGSProj j i (yToX y i)⟫_ℝ else 0)
        = ∑ j ∈ P.V_in, ∑ i : V, if i ∈ P.S_in j then
            ⟪(qk j).snd + (sk j).snd, P.localGSProj j i (yToX y i)⟫_ℝ else 0 := by
          simp only [dite_eq_ite, Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : V, ∑ j ∈ P.V_in.filter (fun j ↦ i ∈ P.S_in j),
            ⟪(qk j).snd + (sk j).snd, P.localGSProj j i (yToX y i)⟫_ℝ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
  have hY_norm : ‖y - yk‖ ^ 2 = ∑ i : V, ‖yToX y i - yToX yk i‖ ^ 2 +
      ∑ i : V, ‖yToT y i - yToT yk i‖ ^ 2 := by
    rw [ySpace_norm_sq, map_sub, map_sub, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply]
  rw [P.ipluxObjReal_def, P.ipluxSmoothPart_eq_tildeDelta, P.delta1_def, P.tildeDelta2_def,
    P.tildeDelta3_def, P.liftH_toReal_eq_sum hbot hy, hv_inner, hD1_norm, hB_norm, hB_inner,
    hG_inner, hY_norm]
  simp only [SeparatedProblem.localXObjReal, SeparatedProblem.localTObj, sk,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hα := params.alpha_def
  ring

/-- Equivalence `(22) ↔ (26') + (27)` when `v_i^t(k) = 0` (`ssec:distributed`, lines 563–572). -/
theorem SeparatedProblem.isMinOn_ipluxObjReal_iff_local {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (hbot : ∀ i x, P.h i x ≠ ⊥) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) (hvt : yToT vk = 0)
    {yNew : YSpace V d pTilde} (hyNew : yNew ∈ P.liftDom) :
    IsMinOn (P.ipluxObjReal WA params yk vk uk zk qk) P.liftDom yNew ↔
      (∀ i : V, IsMinOn (P.localXObjReal WA params (yToX yk) (yToX vk) uk zk qk
          (WithLp.toLp 2 (P.distS (yToX yk) (yToT yk))) i)
        {xi | P.h i xi ≠ ⊤} (yToX yNew i)) ∧
      (∀ i : V, yToT yNew i = P.localTClosedForm WA params (yToT yk) uk zk qk
        (WithLp.toLp 2 (P.distS (yToX yk) (yToT yk))) i) := by
  let sk : QSpace V P.V_in pTilde pS := WithLp.toLp 2 (P.distS (yToX yk) (yToT yk))
  let FX : ∀ i : V, EuclideanSpace ℝ (Fin (d i)) → ℝ :=
    fun i ↦ P.localXObjReal WA params (yToX yk) (yToX vk) uk zk qk sk i
  let FT : ∀ i : V, EuclideanSpace ℝ (Fin pTilde) → ℝ :=
    fun i ↦ P.localTObj WA params (yToT yk) uk zk qk sk i
  constructor
  · intro hmin
    refine ⟨fun i xi hxi ↦ ?_, fun i ↦ ?_⟩
    · let x' : XSpace V d := WithLp.toLp 2 (Function.update (fun j ↦ yToX yNew j) i xi)
      let y' : YSpace V d pTilde := mkY (x', yToT yNew)
      have hy' : y' ∈ P.liftDom := P.mem_liftDom_iff.2 fun j ↦ by
        simp only [y', x', yToX_mkY, PiLp.toLp_apply]
        by_cases hj : j = i
        · subst hj; simpa using hxi
        · simpa [Function.update_of_ne hj] using P.mem_liftDom_iff.1 hyNew j
      have hle := hmin hy'
      change P.ipluxObjReal WA params yk vk uk zk qk yNew ≤
        P.ipluxObjReal WA params yk vk uk zk qk y' at hle
      rw [P.ipluxObjReal_eq_sum_localObj WA hbot params yk vk uk zk qk hvt hyNew,
        P.ipluxObjReal_eq_sum_localObj WA hbot params yk vk uk zk qk hvt hy'] at hle
      change ∑ j : V, (FX j (yToX yNew j) + FT j (yToT yNew j)) ≤
        ∑ j : V, (FX j (yToX y' j) + FT j (yToT y' j)) at hle
      have hFT_eq : ∀ j : V, FT j (yToT y' j) = FT j (yToT yNew j) := fun j ↦ by
        simp [y']
      have hFX_ne : ∀ j ∈ Finset.univ.erase i, FX j (yToX y' j) = FX j (yToX yNew j) :=
        fun j hj ↦ by simp [y', x', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hsum_er : ∑ j ∈ Finset.univ.erase i, (FX j (yToX y' j) + FT j (yToT y' j)) =
          ∑ j ∈ Finset.univ.erase i, (FX j (yToX yNew j) + FT j (yToT yNew j)) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hFX_ne j hj, hFT_eq j]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ FX j (yToX y' j) + FT j (yToT y' j))
          (Finset.mem_univ i), hsum_er, hFT_eq i] at hle
      have hxi_eq : yToX y' i = xi := by simp [y', x']
      rw [hxi_eq] at hle
      change FX i (yToX yNew i) ≤ FX i xi
      linarith
    · rw [← P.isMinOn_localTObj_iff_eq WA params (yToT yk) uk zk qk sk i (yToT yNew i)]
      intro ti _
      let t' : TSpace V pTilde := WithLp.toLp 2 (Function.update (fun j ↦ yToT yNew j) i ti)
      let y' : YSpace V d pTilde := mkY (yToX yNew, t')
      have hy' : y' ∈ P.liftDom := P.mem_liftDom_iff.2 fun j ↦ by
        simpa [y'] using P.mem_liftDom_iff.1 hyNew j
      have hle := hmin hy'
      change P.ipluxObjReal WA params yk vk uk zk qk yNew ≤
        P.ipluxObjReal WA params yk vk uk zk qk y' at hle
      rw [P.ipluxObjReal_eq_sum_localObj WA hbot params yk vk uk zk qk hvt hyNew,
        P.ipluxObjReal_eq_sum_localObj WA hbot params yk vk uk zk qk hvt hy'] at hle
      change ∑ j : V, (FX j (yToX yNew j) + FT j (yToT yNew j)) ≤
        ∑ j : V, (FX j (yToX y' j) + FT j (yToT y' j)) at hle
      have hFX_eq : ∀ j : V, FX j (yToX y' j) = FX j (yToX yNew j) := fun j ↦ by simp [y']
      have hFT_ne : ∀ j ∈ Finset.univ.erase i, FT j (yToT y' j) = FT j (yToT yNew j) :=
        fun j hj ↦ by simp [y', t', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hsum_er : ∑ j ∈ Finset.univ.erase i, (FX j (yToX y' j) + FT j (yToT y' j)) =
          ∑ j ∈ Finset.univ.erase i, (FX j (yToX yNew j) + FT j (yToT yNew j)) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hFX_eq j, hFT_ne j hj]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ FX j (yToX y' j) + FT j (yToT y' j))
          (Finset.mem_univ i), hsum_er, hFX_eq i] at hle
      have hti_eq : yToT y' i = ti := by simp [y', t']
      rw [hti_eq] at hle
      change FT i (yToT yNew i) ≤ FT i ti
      linarith
  · rintro ⟨hx, ht⟩ y hy
    change P.ipluxObjReal WA params yk vk uk zk qk yNew ≤ P.ipluxObjReal WA params yk vk uk zk qk y
    rw [P.ipluxObjReal_eq_sum_localObj WA hbot params yk vk uk zk qk hvt hyNew,
      P.ipluxObjReal_eq_sum_localObj WA hbot params yk vk uk zk qk hvt hy]
    refine Finset.sum_le_sum fun i _ ↦ add_le_add (hx i (P.mem_liftDom_iff.1 hy i)) ?_
    exact ((P.isMinOn_localTObj_iff_eq WA params (yToT yk) uk zk qk sk i
      (yToT yNew i)).2 (ht i)) (Set.mem_univ _)

end

end SubproblemDecomposition

/-! ### 3. Distributed IPLUX Algorithm 1 (`alg:IPLUX`) and Equivalence -/

section DistributedIPLUX

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

/-- Distributed IPLUX trajectory (`alg:IPLUX`, `nonseparable_JL08_arxiv.tex:580-601`). -/
structure SeparatedProblem.IsDistIpluxSeq {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (x : ℕ → XSpace V d) (t : ℕ → TSpace V pTilde)
    (vx : ℕ → XSpace V d) (u z : ℕ → USpace V mTilde pTilde)
    (q s : ℕ → QSpace V P.V_in pTilde pS) (r : ℕ → XSpace V d) : Prop where
  x0_dom : ∀ i : V, P.h i (x 0 i) ≠ ⊤
  vx0_eq : vx 0 = 0
  z0_eq : ∀ i : V, z 0 i = params.rho • (WA.HMat mTilde pTilde (u 0) i)
  r_eq : ∀ k : ℕ, ∀ i : V, r k i = P.distR (x k) i
  s_eq : ∀ k : ℕ, ∀ i : V, s k i = P.distS (x k) (t k) i
  q0_eq : q 0 = QSpace.max (-(s 0)) 0
  x_step : ∀ k : ℕ, ∀ i : V, P.h i (x (k + 1) i) ≠ ⊤ ∧
    IsMinOn (P.localXObjReal WA params (x k) (vx k) (u k) (z k) (q k) (s k) i)
      {xi | P.h i xi ≠ ⊤} (x (k + 1) i)
  t_step : ∀ k : ℕ, ∀ i : V,
    t (k + 1) i = P.localTClosedForm WA params (t k) (u k) (z k) (q k) (s k) i
  vx_step : ∀ k : ℕ, ∀ i : V, vx (k + 1) i = vx k i + params.gamma • r (k + 1) i
  u_step : ∀ k : ℕ, ∀ i : V,
    u (k + 1) i = WA.WMat mTilde pTilde (u k) i +
      params.rho⁻¹ • (P.denseBi i (WithLp.toLp 2 (x (k + 1) i, t (k + 1) i)) - P.denseC i - z k i)
  q_step : ∀ k : ℕ, q (k + 1) = QSpace.max (-(s (k + 1))) (q k + s (k + 1))
  z_step : ∀ k : ℕ, ∀ i : V, z (k + 1) i = z k i + params.rho • WA.HMat mTilde pTilde (u (k + 1)) i

/-- Every distributed Algorithm 1 trajectory yields a centralized `IsIpluxSeq` with `v(0) = 0`
and `v_i^t(k) = 0` (`(26)` `eq:vit=0`). -/
theorem SeparatedProblem.IsDistIpluxSeq.toIsIpluxSeq {G : SimpleGraph V}
    {WA : WeightMatrixAssm V G} (hbot : ∀ i x, P.h i x ≠ ⊥) {params : IpluxParams}
    {x : ℕ → XSpace V d} {t : ℕ → TSpace V pTilde} {vx : ℕ → XSpace V d}
    {u z : ℕ → USpace V mTilde pTilde} {q s : ℕ → QSpace V P.V_in pTilde pS}
    {r : ℕ → XSpace V d} (hdist : P.IsDistIpluxSeq WA params x t vx u z q s r) :
    P.IsIpluxSeq WA params (fun k ↦ mkY (x k, t k)) (fun k ↦ mkY (vx k, 0)) u z q := by
  have hs_lift : ∀ k : ℕ, s k = P.liftG (mkY (x k, t k)) := fun k ↦ by
    ext i
    rw [hdist.s_eq k i, SeparatedProblem.distS, P.liftG_apply]
  have hs_eq2 : ∀ k : ℕ, WithLp.toLp 2 (P.distS (x k) (t k)) = s k := fun k ↦ by
    ext i; simp [hdist.s_eq k i]
  refine ⟨P.mem_liftDom_mkY_iff.2 (P.inDom_iff.2 hdist.x0_dom), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdist.vx0_eq, show mkY ((0 : XSpace V d), (0 : TSpace V pTilde)) = 0 from map_zero mkY]
    exact Submodule.zero_mem _
  · ext i; simp [hdist.z0_eq i]
  · rw [hdist.q0_eq, hs_lift 0]
  · intro k
    have hy1 : mkY (x (k + 1), t (k + 1)) ∈ P.liftDom :=
      P.mem_liftDom_mkY_iff.2 (P.inDom_iff.2 fun i ↦ (hdist.x_step k i).1)
    refine ⟨hy1, ?_⟩
    have hvt : yToT (mkY (vx k, (0 : TSpace V pTilde))) = 0 := yToT_mkY _ _
    rw [P.isMinOn_ipluxObjReal_iff_local WA hbot params (mkY (x k, t k))
      (mkY (vx k, 0)) (u k) (z k) (q k) hvt hy1]
    simp only [yToX_mkY, yToT_mkY, hs_eq2 k]
    exact ⟨fun i ↦ (hdist.x_step k i).2, fun i ↦ hdist.t_step k i⟩
  · intro k
    rw [P.sparseB_adjoint_sub_sparseC_eq, yToX_mkY]
    ext i
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp [hdist.vx_step k i, hdist.r_eq (k + 1) i]
    · simp
  · intro k
    ext i
    simp [hdist.u_step k i, P.denseB_apply]
  · intro k
    ext i
    simp [hdist.z_step k i]
  · intro k
    rw [hdist.q_step k, hs_lift (k + 1)]

/-- Conversely, any centralized `IsIpluxSeq` initialized at `v(0) = 0` satisfies Algorithm 1
(`alg:IPLUX`), with `(26)` `yToT (v k) = 0`. -/
theorem SeparatedProblem.IsIpluxSeq.toIsDistIpluxSeq {G : SimpleGraph V}
    {WA : WeightMatrixAssm V G} (hbot : ∀ i x, P.h i x ≠ ⊥) {params : IpluxParams}
    {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q)
    (hv0 : v 0 = 0) :
    (∀ k : ℕ, yToT (v k) = 0) ∧
      P.IsDistIpluxSeq WA params (fun k ↦ yToX (y k)) (fun k ↦ yToT (y k))
        (fun k ↦ yToX (v k)) u z q (fun k ↦ P.liftG (y k))
        (fun k ↦ WithLp.toLp 2 (P.distR (yToX (y k)))) := by
  have hvt : ∀ k : ℕ, yToT (v k) = 0 := fun k ↦ by
    induction k with
    | zero => rw [hv0, map_zero]
    | succ k ih =>
      rw [hseq.v_step k, map_add, map_smul, ih, P.sparseB_adjoint_sub_sparseC_eq, yToT_mkY,
        smul_zero, add_zero]
  refine ⟨hvt, ⟨P.mem_liftDom_iff.1 hseq.y0_dom, by rw [hv0, map_zero],
    fun i ↦ by rw [hseq.z0_eq]; rfl, fun k i ↦ rfl,
    fun k i ↦ by rw [P.distS_eq_liftG], hseq.q0_eq, fun k i ↦ ?_, fun k i ↦ ?_, fun k i ↦ ?_,
    fun k i ↦ ?_, hseq.q_step, fun k i ↦ ?_⟩⟩
  · have hloc := (P.isMinOn_ipluxObjReal_iff_local WA hbot params (y k) (v k) (u k) (z k) (q k)
      (hvt k) (hseq.y_step k).1).1 (hseq.y_step k).2
    have hs : WithLp.toLp 2 (P.distS (yToX (y k)) (yToT (y k))) = P.liftG (y k) := by
      ext j; simp [P.distS_eq_liftG]
    rw [hs] at hloc
    exact ⟨P.mem_liftDom_iff.1 (hseq.y_step k).1 i, hloc.1 i⟩
  · have hloc := (P.isMinOn_ipluxObjReal_iff_local WA hbot params (y k) (v k) (u k) (z k) (q k)
      (hvt k) (hseq.y_step k).1).1 (hseq.y_step k).2
    have hs : WithLp.toLp 2 (P.distS (yToX (y k)) (yToT (y k))) = P.liftG (y k) := by
      ext j; simp [P.distS_eq_liftG]
    rw [hs] at hloc
    exact hloc.2 i
  · rw [hseq.v_step k, map_add, map_smul, P.sparseB_adjoint_sub_sparseC_eq, yToX_mkY]
    simp
  · rw [hseq.u_step k]
    simp [P.denseB_apply]
  · rw [hseq.z_step k]
    simp

/-- Existence of a distributed Algorithm 1 trajectory from any admissible local initialization. -/
theorem SeparatedProblem.exists_isDistIpluxSeq {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (hbot : ∀ i x, P.h i x ≠ ⊥)
    (hepi : ∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin (d i)) × ℝ | P.h i p.1 ≤ (p.2 : EReal)})
    (hlsc : ∀ i, LowerSemicontinuous (P.h i))
    (hg_conv : ∀ i (ℓ : Fin pTilde), ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.g i x).ofLp ℓ))
    (hgS_conv : ∀ i ∈ P.V_in, ∀ j ∈ P.S_in i, ∀ ℓ : Fin (pS i),
      ConvexOn ℝ {x | P.h j x ≠ ⊤} (fun x ↦ (P.gS i j x).ofLp ℓ))
    (hG_lip : ∃ LG ≥ 0, ∀ y ∈ P.liftDom, ∀ y' ∈ P.liftDom,
      ‖P.liftG y - P.liftG y'‖ ≤ LG * ‖y - y'‖)
    (params : IpluxParams) {x0 : XSpace V d} (hx0 : ∀ i : V, P.h i (x0 i) ≠ ⊤)
    (t0 : TSpace V pTilde) (u0 : USpace V mTilde pTilde) :
    ∃ (x : ℕ → XSpace V d) (t : ℕ → TSpace V pTilde) (vx : ℕ → XSpace V d)
      (u z : ℕ → USpace V mTilde pTilde) (q s : ℕ → QSpace V P.V_in pTilde pS)
      (r : ℕ → XSpace V d),
      x 0 = x0 ∧ t 0 = t0 ∧ u 0 = u0 ∧ P.IsDistIpluxSeq WA params x t vx u z q s r := by
  have hy0 : mkY (x0, t0) ∈ P.liftDom := P.mem_liftDom_mkY_iff.2 (P.inDom_iff.2 hx0)
  obtain ⟨y, v, u, z, q, hy0_eq, hv0_eq, hu0_eq, hseq⟩ :=
    P.exists_isIpluxSeq WA hbot hepi hlsc hg_conv hgS_conv hG_lip params hy0
      (Submodule.zero_mem _) u0
  refine ⟨fun k ↦ yToX (y k), fun k ↦ yToT (y k), fun k ↦ yToX (v k), u, z, q,
    fun k ↦ P.liftG (y k), fun k ↦ WithLp.toLp 2 (P.distR (yToX (y k))), ?_, ?_, hu0_eq,
    (SeparatedProblem.IsIpluxSeq.toIsDistIpluxSeq P hbot hseq hv0_eq).2⟩
  · simp [hy0_eq]
  · simp [hy0_eq]

end DistributedIPLUX

end Papers.arxiv_2102_12989

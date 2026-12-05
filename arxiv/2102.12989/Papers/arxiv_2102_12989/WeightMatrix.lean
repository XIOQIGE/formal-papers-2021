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

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Papers.arxiv_2102_12989.LiftedProblem

/-!
# Communication Weight Matrices (`asm:weightmatrix`) and Kronecker Properties `(12)`–`(16)`

Formalizes Assumption 1 (`asm:weightmatrix`, `nonseparable_JL08_arxiv.tex:373-390`), the lifted
operators `W = P^W ⊗ I_{\tilde{m}+\tilde{p}}` and `H = P^H ⊗ I_{\tilde{m}+\tilde{p}}`, their
spectral/range/projection identities `(12)`–`(16)` (`eq:WHsymmetricity`–`eq:WHsumsmallerthanid`),
the consensus lower bound `W ≽ (1/n)(1_n ⊗ I)(1_n ⊗ I)^T`, and an explicit construction
`exists_weightMatrixAssm_of_connected` on any connected undirected graph.

## Main declarations

- `Papers.«arxiv-2102.12989».WeightMatrixAssm`: `asm:weightmatrix` `(a)`–`(d)`.
- `Papers.«arxiv-2102.12989».WeightMatrixAssm.WMat`,
  `Papers.«arxiv-2102.12989».WeightMatrixAssm.HMat`: Kronecker lifts `W, H : USpace →L[ℝ] USpace`.
- `Papers.«arxiv-2102.12989».WeightMatrixAssm.WMat_adjoint`,
  `Papers.«arxiv-2102.12989».WeightMatrixAssm.HMat_adjoint`,
  `Papers.«arxiv-2102.12989».WeightMatrixAssm.inner_WMat_nonneg`,
  `Papers.«arxiv-2102.12989».WeightMatrixAssm.inner_HMat_nonneg`,
  `Papers.«arxiv-2102.12989».WeightMatrixAssm.WMat_kronOnes`,
  `Papers.«arxiv-2102.12989».WeightMatrixAssm.HMat_kronOnes`,
  `Papers.«arxiv-2102.12989».WeightMatrixAssm.mem_range_HMat_iff`,
  `Papers.«arxiv-2102.12989».WeightMatrixAssm.WMat_add_HMat_le`: identities `(12)`–`(16)`.
- `Papers.«arxiv-2102.12989».WeightMatrixAssm.norm_kronOnesT_sq_le_card_mul_inner_WMat`:
  consensus projection bound `P^W ≽ (1/n) 1_n 1_n^T`.
- `Papers.«arxiv-2102.12989».exists_weightMatrixAssm_of_connected`: explicit construction of
  `(P^W, P^H)` on any connected graph.

## Source correspondence

- `asm:weightmatrix` (`nonseparable_JL08_arxiv.tex:373-381`): `WeightMatrixAssm`.
- Weight construction (`nonseparable_JL08_arxiv.tex:383`): `exists_weightMatrixAssm_of_connected`.
- `(12)`–`(16)` (`nonseparable_JL08_arxiv.tex:384-390`): `WMat_adjoint`, `HMat_adjoint`,
  `WMat_kronOnes`, `HMat_kronOnes`, `mem_range_HMat_iff`, `WMat_add_HMat_le`.
- Consensus bound (`nonseparable_JL08_arxiv.tex:1078`):
  `norm_kronOnesT_sq_le_card_mul_inner_WMat`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2102_12989

/-! ### 1. Assumption 1 (`asm:weightmatrix`) and Kronecker Operators `W, H` -/

section WeightMatrices

/-- Graph-adapted weight matrix assumptions `(a)`–`(d)` of `asm:weightmatrix`
(`nonseparable_JL08_arxiv.tex:373-381`). -/
structure WeightMatrixAssm (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  /-- Primal-averaging mixing matrix `P^W ∈ ℝ^{n × n}`. -/
  PW : Matrix V V ℝ
  /-- Dual-graph Laplacian-type matrix `P^H ∈ ℝ^{n × n}`. -/
  PH : Matrix V V ℝ
  pw_support : ∀ i j : V, j ≠ i → ¬ G.Adj i j → PW i j = 0
  ph_support : ∀ i j : V, j ≠ i → ¬ G.Adj i j → PH i j = 0
  pw_posSemidef : PW.PosSemidef
  ph_posSemidef : PH.PosSemidef
  pw_row_sum : PW *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1
  ph_ker_eq_span : ∀ x : V → ℝ, PH *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c
  sum_le_one : (1 - (PW + PH)).PosSemidef

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (WA : WeightMatrixAssm V G)

theorem WeightMatrixAssm.pw_symm : WA.PWᵀ = WA.PW :=
  WA.pw_posSemidef.isHermitian

theorem WeightMatrixAssm.ph_symm : WA.PHᵀ = WA.PH :=
  WA.ph_posSemidef.isHermitian

theorem WeightMatrixAssm.ph_row_sum : WA.PH *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
  (WA.ph_ker_eq_span _).2 ⟨1, rfl⟩

/-- Kronecker operator `W = P^W ⊗ I_{\tilde{m}+\tilde{p}} : USpace →L[ℝ] USpace`. -/
noncomputable def WeightMatrixAssm.WMat (mTilde pTilde : ℕ) :
    USpace V mTilde pTilde →L[ℝ] USpace V mTilde pTilde :=
  Matrix.kronIdCLM WA.PW

/-- Kronecker operator `H = P^H ⊗ I_{\tilde{m}+\tilde{p}} : USpace →L[ℝ] USpace`. -/
noncomputable def WeightMatrixAssm.HMat (mTilde pTilde : ℕ) :
    USpace V mTilde pTilde →L[ℝ] USpace V mTilde pTilde :=
  Matrix.kronIdCLM WA.PH

theorem WeightMatrixAssm.WMat_apply {mTilde pTilde : ℕ} (u : USpace V mTilde pTilde) (i : V) :
    WA.WMat mTilde pTilde u i = ∑ j : V, WA.PW i j • u j := by
  rw [WeightMatrixAssm.WMat, Matrix.kronIdCLM_apply, Matrix.kronIdMap_apply]

theorem WeightMatrixAssm.HMat_apply {mTilde pTilde : ℕ} (u : USpace V mTilde pTilde) (i : V) :
    WA.HMat mTilde pTilde u i = ∑ j : V, WA.PH i j • u j := by
  rw [WeightMatrixAssm.HMat, Matrix.kronIdCLM_apply, Matrix.kronIdMap_apply]

theorem WeightMatrixAssm.WMat_apply_neighbor {mTilde pTilde : ℕ}
    [∀ i, DecidablePred (G.Adj i)] (u : USpace V mTilde pTilde) (i : V) :
    WA.WMat mTilde pTilde u i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j ∨ j = i), WA.PW i j • u j := by
  rw [WA.WMat_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
  rw [WA.pw_support i j hj.2 hj.1, zero_smul]

theorem WeightMatrixAssm.HMat_apply_neighbor {mTilde pTilde : ℕ}
    [∀ i, DecidablePred (G.Adj i)] (u : USpace V mTilde pTilde) (i : V) :
    WA.HMat mTilde pTilde u i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j ∨ j = i), WA.PH i j • u j := by
  rw [WA.HMat_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
  rw [WA.ph_support i j hj.2 hj.1, zero_smul]

/-- Symmetry `(12)` for `W`: `W = W^T`. -/
@[simp]
theorem WeightMatrixAssm.WMat_adjoint (mTilde pTilde : ℕ) :
    (WA.WMat mTilde pTilde).adjoint = WA.WMat mTilde pTilde := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WeightMatrixAssm.WMat, Matrix.kronIdCLM_apply,
    Matrix.kronIdCLM_apply, Matrix.inner_kronIdMap_right, WA.pw_symm]

/-- Symmetry `(12)` for `H`: `H = H^T`. -/
@[simp]
theorem WeightMatrixAssm.HMat_adjoint (mTilde pTilde : ℕ) :
    (WA.HMat mTilde pTilde).adjoint = WA.HMat mTilde pTilde := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WeightMatrixAssm.HMat, Matrix.kronIdCLM_apply,
    Matrix.kronIdCLM_apply, Matrix.inner_kronIdMap_right, WA.ph_symm]

/-- Positive semidefiniteness `(12)` for `W`: `0 ≤ ⟪u, W u⟫_ℝ`. -/
theorem WeightMatrixAssm.inner_WMat_nonneg {mTilde pTilde : ℕ} (u : USpace V mTilde pTilde) :
    0 ≤ ⟪u, WA.WMat mTilde pTilde u⟫_ℝ := by
  rw [WeightMatrixAssm.WMat, Matrix.kronIdCLM_apply]
  exact WA.pw_posSemidef.inner_kronIdMap_nonneg u

/-- Positive semidefiniteness `(12)` for `H`: `0 ≤ ⟪u, H u⟫_ℝ`. -/
theorem WeightMatrixAssm.inner_HMat_nonneg {mTilde pTilde : ℕ} (u : USpace V mTilde pTilde) :
    0 ≤ ⟪u, WA.HMat mTilde pTilde u⟫_ℝ := by
  rw [WeightMatrixAssm.HMat, Matrix.kronIdCLM_apply]
  exact WA.ph_posSemidef.inner_kronIdMap_nonneg u

/-- Property `(13)` (`eq:W1is1`): `W (1_n ⊗ I_{\tilde{m}+\tilde{p}}) u = (1_n ⊗ I) u`. -/
@[simp]
theorem WeightMatrixAssm.WMat_kronOnes {mTilde pTilde : ℕ} (u : LocalU mTilde pTilde) :
    WA.WMat mTilde pTilde ((kronOnesT V mTilde pTilde).adjoint u) =
      (kronOnesT V mTilde pTilde).adjoint u := by
  ext i
  rw [WA.WMat_apply, kronOnesT_adjoint_apply]
  simp only [← Finset.sum_smul]
  have hsum : ∑ j : V, WA.PW i j = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrArg (fun x : V → ℝ ↦ x i) WA.pw_row_sum
  rw [hsum, one_smul]

/-- Transposed property `(13)`: `(1_n ⊗ I)^T W w = (1_n ⊗ I)^T w`. -/
theorem WeightMatrixAssm.kronOnesT_WMat {mTilde pTilde : ℕ} (w : USpace V mTilde pTilde) :
    kronOnesT V mTilde pTilde (WA.WMat mTilde pTilde w) = kronOnesT V mTilde pTilde w := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, ← WA.WMat_adjoint mTilde pTilde,
    ContinuousLinearMap.adjoint_inner_right, WA.WMat_kronOnes,
    ContinuousLinearMap.adjoint_inner_left]

/-- Property `(14)` (`eq:H1=0`): `H (1_n ⊗ I_{\tilde{m}+\tilde{p}}) u = 0`. -/
@[simp]
theorem WeightMatrixAssm.HMat_kronOnes {mTilde pTilde : ℕ} (u : LocalU mTilde pTilde) :
    WA.HMat mTilde pTilde ((kronOnesT V mTilde pTilde).adjoint u) = 0 := by
  ext i
  rw [WA.HMat_apply, kronOnesT_adjoint_apply]
  simp only [← Finset.sum_smul, PiLp.zero_apply]
  have hsum : ∑ j : V, WA.PH i j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrArg (fun x : V → ℝ ↦ x i) WA.ph_row_sum
  rw [hsum, zero_smul]

/-- Transposed property `(14)`: `(1_n ⊗ I)^T H w = 0`. -/
theorem WeightMatrixAssm.kronOnesT_HMat {mTilde pTilde : ℕ} (w : USpace V mTilde pTilde) :
    kronOnesT V mTilde pTilde (WA.HMat mTilde pTilde w) = 0 := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, ← WA.HMat_adjoint mTilde pTilde,
    ContinuousLinearMap.adjoint_inner_right, WA.HMat_kronOnes, inner_zero_left, inner_zero_right]

private lemma ker_HMat_subset_range_kronOnesAdjoint {mTilde pTilde : ℕ}
    {w : USpace V mTilde pTilde} (hw : WA.HMat mTilde pTilde w = 0) :
    ∃ u : LocalU mTilde pTilde, w = (kronOnesT V mTilde pTilde).adjoint u := by
  have h1 : ∀ k : Fin mTilde, ∃ c : ℝ, ∀ i : V, (w i).fst.ofLp k = c := fun k ↦ by
    obtain ⟨c, hc⟩ := (WA.ph_ker_eq_span fun j ↦ (w j).fst.ofLp k).1 <| by
      ext i
      have hi := congrArg (fun z : USpace V mTilde pTilde ↦ (z i).fst.ofLp k) hw
      rw [WA.HMat_apply] at hi
      simp only [← WithLp.ofLp_fst, WithLp.ofLp_sum, Prod.fst_sum] at hi
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, WithLp.ofLp_fst] using hi
    exact ⟨c, fun i ↦ congrFun hc i⟩
  have h2 : ∀ k : Fin pTilde, ∃ c : ℝ, ∀ i : V, (w i).snd.ofLp k = c := fun k ↦ by
    obtain ⟨c, hc⟩ := (WA.ph_ker_eq_span fun j ↦ (w j).snd.ofLp k).1 <| by
      ext i
      have hi := congrArg (fun z : USpace V mTilde pTilde ↦ (z i).snd.ofLp k) hw
      rw [WA.HMat_apply] at hi
      simp only [← WithLp.ofLp_snd, WithLp.ofLp_sum, Prod.snd_sum] at hi
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, WithLp.ofLp_snd] using hi
    exact ⟨c, fun i ↦ congrFun hc i⟩
  choose c1 hc1 using h1
  choose c2 hc2 using h2
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 c1, WithLp.toLp 2 c2), ?_⟩
  ext i
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · ext k; rw [kronOnesT_adjoint_apply]; simpa using hc1 k i
  · ext k; rw [kronOnesT_adjoint_apply]; simpa using hc2 k i

/-- Property `(15)` (`eq:rangeH`): `Range(H) = {z | (1_n ⊗ I)^T z = 0}`. -/
theorem WeightMatrixAssm.mem_range_HMat_iff {mTilde pTilde : ℕ} (z : USpace V mTilde pTilde) :
    z ∈ (WA.HMat mTilde pTilde).range ↔ kronOnesT V mTilde pTilde z = 0 := by
  let R : Submodule ℝ (USpace V mTilde pTilde) := (WA.HMat mTilde pTilde).range
  let K : Submodule ℝ (USpace V mTilde pTilde) := (kronOnesT V mTilde pTilde).ker
  change z ∈ R ↔ z ∈ K
  have hRK : R ≤ K := by
    rintro _ ⟨w, rfl⟩
    exact WA.kronOnesT_HMat w
  have hKR : K ≤ R := by
    have hOrth : Rᗮ ≤ Kᗮ := by
      intro w hw z' hz'
      have hHw : WA.HMat mTilde pTilde w = 0 := by
        refine ext_inner_left ℝ fun v ↦ ?_
        rw [← WA.HMat_adjoint mTilde pTilde, ContinuousLinearMap.adjoint_inner_right,
          inner_zero_right]
        simpa using hw _ ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := ker_HMat_subset_range_kronOnesAdjoint WA hHw
      have hz0 : kronOnesT V mTilde pTilde z' = 0 := LinearMap.mem_ker.1 hz'
      rw [ContinuousLinearMap.adjoint_inner_right, hz0, inner_zero_left]
    have hK_le := Submodule.orthogonal_le hOrth
    rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at hK_le
  exact ⟨fun hz ↦ hRK hz, fun hz ↦ hKR hz⟩

/-- Property `(16)` (`eq:WHsumsmallerthanid`): `W + H ≼ I`, i.e.,
`⟪u, (W + H) u⟫_ℝ ≤ ‖u‖ ^ 2`. -/
theorem WeightMatrixAssm.WMat_add_HMat_le {mTilde pTilde : ℕ} (u : USpace V mTilde pTilde) :
    ⟪u, WA.WMat mTilde pTilde u + WA.HMat mTilde pTilde u⟫_ℝ ≤ ‖u‖ ^ 2 := by
  have hnn : 0 ≤ ⟪u, Matrix.kronIdMap (1 - (WA.PW + WA.PH)) u⟫_ℝ :=
    WA.sum_le_one.inner_kronIdMap_nonneg u
  rw [Matrix.kronIdMap_sub, Matrix.kronIdMap_add, Matrix.kronIdMap_id,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, inner_sub_right,
    real_inner_self_eq_norm_sq, sub_nonneg] at hnn
  simpa [WeightMatrixAssm.WMat, WeightMatrixAssm.HMat, Matrix.kronIdCLM_apply] using hnn

/-- Consensus lower bound (`nonseparable_JL08_arxiv.tex:1078`):
`‖(1_n ⊗ I)^T u‖ ^ 2 ≤ n * ⟪u, W u⟫_ℝ`. -/
theorem WeightMatrixAssm.norm_kronOnesT_sq_le_card_mul_inner_WMat [Nonempty V] {mTilde pTilde : ℕ}
    (u : USpace V mTilde pTilde) :
    ‖kronOnesT V mTilde pTilde u‖ ^ 2 ≤ (Fintype.card V : ℝ) * ⟪u, WA.WMat mTilde pTilde u⟫_ℝ := by
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  let uMean : LocalU mTilde pTilde := (Fintype.card V : ℝ)⁻¹ • kronOnesT V mTilde pTilde u
  let uBar : USpace V mTilde pTilde := (kronOnesT V mTilde pTilde).adjoint uMean
  let uPerp : USpace V mTilde pTilde := u - uBar
  have hu : u = uBar + uPerp := by simp [uPerp]
  have hPerp0 : kronOnesT V mTilde pTilde uPerp = 0 := by
    simp only [uPerp, uBar, uMean, map_sub, kronOnesT_apply, kronOnesT_adjoint_apply,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hcard_pos.ne', one_smul, sub_self]
  have hBarW : WA.WMat mTilde pTilde uBar = uBar := WA.WMat_kronOnes uMean
  have horth1 : ⟪uBar, uPerp⟫_ℝ = 0 := by
    dsimp only [uBar]
    rw [ContinuousLinearMap.adjoint_inner_left, hPerp0, inner_zero_right]
  have horth2 : ⟪uBar, WA.WMat mTilde pTilde uPerp⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, WA.WMat_adjoint, hBarW, horth1]
  have horth3 : ⟪uPerp, WA.WMat mTilde pTilde uBar⟫_ℝ = 0 := by
    rw [hBarW, real_inner_comm, horth1]
  have hW_split : ⟪u, WA.WMat mTilde pTilde u⟫_ℝ =
      ⟪uBar, uBar⟫_ℝ + ⟪uPerp, WA.WMat mTilde pTilde uPerp⟫_ℝ := by
    calc ⟪u, WA.WMat mTilde pTilde u⟫_ℝ
        = ⟪uBar + uPerp, WA.WMat mTilde pTilde uBar + WA.WMat mTilde pTilde uPerp⟫_ℝ := by
            rw [← map_add, ← hu]
      _ = ⟪uBar, WA.WMat mTilde pTilde uBar⟫_ℝ + ⟪uBar, WA.WMat mTilde pTilde uPerp⟫_ℝ +
            (⟪uPerp, WA.WMat mTilde pTilde uBar⟫_ℝ + ⟪uPerp, WA.WMat mTilde pTilde uPerp⟫_ℝ) := by
            rw [inner_add_left, inner_add_right, inner_add_right]
      _ = ⟪uBar, uBar⟫_ℝ + ⟪uPerp, WA.WMat mTilde pTilde uPerp⟫_ℝ := by
            rw [horth2, horth3, hBarW, add_zero, zero_add]
  have hBar_norm : (Fintype.card V : ℝ) * ⟪uBar, uBar⟫_ℝ = ‖kronOnesT V mTilde pTilde u‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2 (x := uBar)]
    have hterm : ∀ j : V, ‖uBar j‖ ^ 2 =
        ((Fintype.card V : ℝ)⁻¹) ^ 2 * ‖kronOnesT V mTilde pTilde u‖ ^ 2 := fun j ↦ by
      dsimp only [uBar]
      rw [kronOnesT_adjoint_apply, PiLp.toLp_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 hcard_pos.le), mul_pow]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  have hge := WA.inner_WMat_nonneg uPerp
  nlinarith

end WeightMatrices

/-! ### 2. Explicit Weight Matrix Construction on Any Connected Graph -/

section WeightMatrixConstruction

/-- Explicit graph-adapted weight matrices `P^W = (I + P') / 2`, `P^H = (I - P') / 2` from
`nonseparable_JL08_arxiv.tex:383` on any connected undirected graph `G`. -/
theorem exists_weightMatrixAssm_of_connected {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) : Nonempty (WeightMatrixAssm V G) := by
  classical
  let w : ℝ := (Fintype.card V + 1 : ℝ)⁻¹
  have hw_pos : 0 < w := by positivity
  let P' : Matrix V V ℝ := Matrix.of fun i j ↦
    if i = j then 1 - (Finset.univ.filter (G.Adj i)).card * w
    else if G.Adj i j then w else 0
  have hP'_symm : P'ᵀ = P' := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, P']
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, ↓reduceIte, hji, G.adj_comm i j]
  have hP'_symm_apply : ∀ i j : V, P' j i = P' i j := fun i j ↦
    congrArg (fun M : Matrix V V ℝ ↦ M i j) hP'_symm
  have hP'_row : P' *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.of_apply, P']
    have hsplit : (∑ j : V, if i = j then 1 - (Finset.univ.filter (G.Adj i)).card * w
        else if G.Adj i j then w else 0) =
        (1 - (Finset.univ.filter (G.Adj i)).card * w) +
          ∑ j ∈ Finset.univ.erase i, (if G.Adj i j then w else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right]
      intro heq
      exact (Finset.ne_of_mem_erase hj heq.symm).elim
    have herase : ∑ j ∈ Finset.univ.erase i, (if G.Adj i j then w else 0) =
        (Finset.univ.filter (G.Adj i)).card * w := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.erase i).filter (fun j ↦ G.Adj i j) =
          Finset.univ.filter (G.Adj i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, herase]
    ring
  have hP'_diag_pos : ∀ i : V, 0 < P' i i := fun i ↦ by
    simp only [Matrix.of_apply, ↓reduceIte, P', sub_pos]
    have hcard : (Finset.univ.filter (G.Adj i)).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    have hlt : ((Finset.univ.filter (G.Adj i)).card : ℝ) < (Fintype.card V : ℝ) + 1 := by
      exact_mod_cast Nat.lt_succ_of_le hcard
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact hlt
  have hP'_nonneg : ∀ i j : V, 0 ≤ P' i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact (hP'_diag_pos i).le
    · simp only [Matrix.of_apply, hij, ↓reduceIte, P']
      split_ifs <;> positivity
  let PW : Matrix V V ℝ := (2 : ℝ)⁻¹ • (1 + P')
  let PH : Matrix V V ℝ := (2 : ℝ)⁻¹ • (1 - P')
  have hPW_symm : PW.IsHermitian := by
    ext i j
    simp [PW, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, eq_comm, hP'_symm_apply]
  have hPH_symm : PH.IsHermitian := by
    ext i j
    simp [PH, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, eq_comm, hP'_symm_apply]
  have hquad_I_add : ∀ x : V → ℝ,
      x ⬝ᵥ ((1 + P') *ᵥ x) =
        2 * ∑ i : V, P' i i * x i ^ 2 +
          (2 : ℝ)⁻¹ * ∑ i : V, ∑ j ∈ Finset.univ.erase i, P' i j * (x i + x j) ^ 2 := by
    intro x
    have hsym_sum : ∑ i : V, ∑ j ∈ Finset.univ.erase i, P' i j * x j ^ 2 =
        ∑ i : V, ∑ j ∈ Finset.univ.erase i, P' i j * x i ^ 2 := by
      have hpad : ∀ i : V, ∑ j ∈ Finset.univ.erase i, P' i j * x j ^ 2 =
          (∑ j : V, P' i j * x j ^ 2) - P' i i * x i ^ 2 := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        ring
      have hpad2 : ∀ i : V, ∑ j ∈ Finset.univ.erase i, P' i j * x i ^ 2 =
          (∑ j : V, P' i j * x i ^ 2) - P' i i * x i ^ 2 := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        ring
      simp_rw [hpad, hpad2, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hP'_symm_apply i j]
    have hrow_eq : ∀ i : V, ∑ j : V, P' i j = 1 := fun i ↦ by
      have hi := congrArg (fun y : V → ℝ ↦ y i) hP'_row
      simpa [Matrix.mulVec, dotProduct] using hi
    have hsum_er : ∑ i : V, ∑ j ∈ Finset.univ.erase i, P' i j * x i ^ 2 =
        (∑ i : V, x i ^ 2) - ∑ i : V, P' i i * x i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ i), hrow_eq i]
      ring
    have hsum_cross : ∑ i : V, ∑ j ∈ Finset.univ.erase i, P' i j * (x i * x j) =
        (∑ i : V, ∑ j : V, P' i j * (x i * x j)) - ∑ i : V, P' i i * x i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      ring
    have hlhs : x ⬝ᵥ ((1 + P') *ᵥ x) =
        ∑ i : V, x i ^ 2 + ∑ i : V, ∑ j : V, P' i j * (x i * x j) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec]
      calc x ⬝ᵥ (x + P' *ᵥ x)
          = ∑ i : V, x i * (x i + ∑ j : V, P' i j * x j) := rfl
        _ = ∑ i : V, x i ^ 2 + ∑ i : V, ∑ j : V, P' i j * (x i * x j) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, sq]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hrhs_expand : ∀ i : V, ∑ j ∈ Finset.univ.erase i, P' i j * (x i + x j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, P' i j * x i ^ 2 +
          ∑ j ∈ Finset.univ.erase i, P' i j * x j ^ 2 +
          2 * ∑ j ∈ Finset.univ.erase i, P' i j * (x i * x j) := fun i ↦ by
      have hterm : ∀ j : V, P' i j * (x i + x j) ^ 2 =
          P' i j * x i ^ 2 + P' i j * x j ^ 2 + 2 * (P' i j * (x i * x j)) := fun j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hrhs_expand, Finset.sum_add_distrib, ← Finset.mul_sum, hsym_sum, hsum_er, hsum_cross]
    rw [hlhs]
    ring
  have hquad_I_sub : ∀ x : V → ℝ,
      x ⬝ᵥ ((1 - P') *ᵥ x) =
        (2 : ℝ)⁻¹ * ∑ i : V, ∑ j : V, P' i j * (x i - x j) ^ 2 := by
    intro x
    have hrow_eq : ∀ i : V, ∑ j : V, P' i j = 1 := fun i ↦ by
      have hi := congrArg (fun y : V → ℝ ↦ y i) hP'_row
      simpa [Matrix.mulVec, dotProduct] using hi
    have hsym_sq : ∑ i : V, ∑ j : V, P' i j * x j ^ 2 = ∑ i : V, x i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcol : ∑ i : V, P' i j = 1 := by
        calc ∑ i : V, P' i j = ∑ i : V, P' j i :=
              Finset.sum_congr rfl fun i _ ↦ hP'_symm_apply j i
          _ = 1 := hrow_eq j
      rw [← Finset.sum_mul, hcol, one_mul]
    have hsym_sq_i : ∑ i : V, ∑ j : V, P' i j * x i ^ 2 = ∑ i : V, x i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, hrow_eq i, one_mul]
    have hsum_exp : ∑ i : V, ∑ j : V, P' i j * (x i - x j) ^ 2 =
        2 * ∑ i : V, x i ^ 2 - 2 * ∑ i : V, ∑ j : V, P' i j * (x i * x j) := by
      have hexp : ∀ i j : V, P' i j * (x i - x j) ^ 2 =
          P' i j * x i ^ 2 + P' i j * x j ^ 2 - 2 * (P' i j * (x i * x j)) := fun i j ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsym_sq_i, hsym_sq]
      ring
    have hlhs : x ⬝ᵥ ((1 - P') *ᵥ x) =
        ∑ i : V, x i ^ 2 - ∑ i : V, ∑ j : V, P' i j * (x i * x j) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      calc x ⬝ᵥ (x - P' *ᵥ x)
          = ∑ i : V, x i * (x i - ∑ j : V, P' i j * x j) := rfl
        _ = ∑ i : V, x i ^ 2 - ∑ i : V, ∑ j : V, P' i j * (x i * x j) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, sq]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_exp, hlhs]
    ring
  refine ⟨⟨PW, PH, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij hadj
    simp [PW, P', hij.symm, hadj]
  · intro i j hij hadj
    simp [PH, P', hij.symm, hadj]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hPW_symm fun x ↦ ?_
    simp only [PW, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
    rw [hquad_I_add x]
    refine mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hP'_nonneg i i) (sq_nonneg _)))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hP'_nonneg i j) (sq_nonneg _))))
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hPH_symm fun x ↦ ?_
    simp only [PH, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
    rw [hquad_I_sub x]
    exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hP'_nonneg i j) (sq_nonneg _)))
  · ext i
    have hi := congrArg (fun y : V → ℝ ↦ y i) hP'_row
    simp [PW, Matrix.smul_mulVec, Matrix.add_mulVec, hi]
    norm_num
  · intro x
    constructor
    · intro hx
      have hdot : x ⬝ᵥ (PH *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
      simp only [PH, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_I_sub x] at hdot
      have hsum0 : ∑ i : V, ∑ j : V, P' i j * (x i - x j) ^ 2 = 0 := by linarith
      have hadj_eq : ∀ i j : V, G.Adj i j → x i = x j := fun i j hadj ↦ by
        have hterm0 : P' i j * (x i - x j) ^ 2 = 0 := by
          have hi0 : ∑ k : V, P' i k * (x i - x k) ^ 2 = 0 :=
            Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
              Finset.sum_nonneg fun b _ ↦ mul_nonneg (hP'_nonneg a b) (sq_nonneg _)) |>.1
              hsum0 i (Finset.mem_univ i)
          exact Finset.sum_eq_zero_iff_of_nonneg
            (fun b _ ↦ mul_nonneg (hP'_nonneg i b) (sq_nonneg _)) |>.1 hi0 j (Finset.mem_univ j)
        have hPij : P' i j = w := by
          simp [P', (G.ne_of_adj hadj), hadj]
        rw [hPij] at hterm0
        have hsq0 : (x i - x j) ^ 2 = 0 := (mul_eq_zero.1 hterm0).resolve_left hw_pos.ne'
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
      obtain ⟨i₀⟩ := ‹Nonempty V›
      refine ⟨x i₀, funext fun v ↦ ?_⟩
      obtain ⟨p⟩ := hG v i₀
      induction p with
      | nil => rfl
      | @cons a b c hadj _ ih => exact (hadj_eq a b hadj).trans ih
    · rintro ⟨c, rfl⟩
      ext i
      have hi := congrArg (fun y : V → ℝ ↦ y i) hP'_row
      simp only [PH, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        Pi.sub_apply, Pi.zero_apply]
      have hP'c : (P' *ᵥ fun _ ↦ c) i = c := by
        calc (P' *ᵥ fun _ ↦ c) i = ∑ j : V, P' i j * c := rfl
          _ = (∑ j : V, P' i j) * c := by rw [← Finset.sum_mul]
          _ = 1 * c := by simpa [Matrix.mulVec, dotProduct] using congrArg (· * c) hi
          _ = c := one_mul c
      rw [hP'c, sub_self, smul_zero]
  · have hsum_one : 1 - (PW + PH) = 0 := by
      ext i j
      simp only [PW, PH, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply]
      ring
    rw [hsum_one]
    exact Matrix.PosSemidef.zero

end WeightMatrixConstruction

end Papers.arxiv_2102_12989

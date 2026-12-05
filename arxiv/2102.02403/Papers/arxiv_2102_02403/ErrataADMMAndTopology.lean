module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty, "Optimal
   Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical Systems",
   arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2102_02403.ChannelReduction
public import Papers.arxiv_2102_02403.CounterexamplePlants
public import Papers.arxiv_2102_02403.OuterAlgorithm

import Mathlib.Tactic

/-!
# ADMM Vectorization and Topology-Redesign Counterexamples (`arXiv:2102.02403v1`)

This module constructs concrete cyber-physical system counterexamples disproving the fourth and
fifth statement discrepancies in `MAIN.tex`:

4. `erratum_eq36_disproof`: disproves the inner-ADMM vectorization `(40)` (referred to as `(36)` at
   `MAIN.tex:971`), where swapped cross blocks `\mathcal{T}_{od}`/`\mathcal{T}_{do}` insert the
   transposed cross-blocks `N_o^T L N_d \ne N_d^T L N_o` into the linear system so its unique
   solution `\bar{K}` fails the stationarity equation `(39)` on a nonsymmetric `2`-CN plant.
5. `erratum_prop2_disproof`: disproves the unguarded claims in Proposition 2 (``):
   `(a)` `N_m = 2` admitting no `2 \le N < N_m`, `(b)` `n_{cc}|_{N_m} = 0` precluding strict delay
   decrease, `(c)` `S_{CN}` strictly increasing when CN rent jumps are small, and `(d)` sharpness
   of `n \le m(m - 1)/2` at `n = 4, m = 3`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder Kronecker

/-! ### 1. Erratum 4: Vectorized ADMM System `(40)` / `(36)` (``) -/

section ErratumEq36

/-- Rank-1 mask broadcasting matrix `1^T \otimes v`. -/
def maskBroadcastMat {α : Type*} (v : α → ℝ) : Matrix α α ℝ :=
  Matrix.of fun p _ ↦ v p

/-- Unrepaired vectorized linear-system matrix combining `(Nd, No)` cross blocks with swapped
off-diagonal broadcasting. -/
noncomputable def eq36RawMatrix {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (K : Matrix (Fin m) (Fin n) ℝ)
    (tauO c rho : ℝ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  let L := lyapunovL (N := N) plant T K tauO c
  let Nd := ndMat N n c
  let No := noMat N n
  let vd := (interLayerMask T).vec
  let vo := (intraLayerMask T).vec
  let hatVd := maskBroadcastMat vd
  let hatVo := maskBroadcastMat vo
  let Tdd := (2 : ℝ) • ((Ndᵀ * L * Nd) ⊗ₖ wts.R)
  let Tod := (2 : ℝ) • ((Noᵀ * L * Nd) ⊗ₖ wts.R)
  let Too := (2 : ℝ) • ((Noᵀ * L * No) ⊗ₖ wts.R)
  let Tdo := (2 : ℝ) • ((Ndᵀ * L * No) ⊗ₖ wts.R)
  let Td := Tdd ⊙ hatVdᵀ + Tod ⊙ hatVoᵀ
  let To := Too ⊙ hatVoᵀ + Tdo ⊙ hatVdᵀ
  hatVd ⊙ Td + hatVo ⊙ To + rho • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)

/-- Right-hand side vector `\mu` of the vectorized inner-ADMM linear system. -/
noncomputable def eq36RhsVec {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (K : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (tauO c rho : ℝ) : Fin n × Fin m → ℝ :=
  let P := lyapunovP (N := N) wts T K tauO c
  let L := lyapunovL (N := N) plant T K tauO c
  let Nd := ndMat N n c
  let No := noMat N n
  let Bscript := scriptB N plant.B
  (((2 : ℝ) • (Bscriptᵀ * P * L * Nd)) ⊙ interLayerMask T +
    ((2 : ℝ) • (Bscriptᵀ * P * L * No)) ⊙ intraLayerMask T + rho • U).vec

/-- Exact matrix-valued gradient optimality residual `((G L N_d) \circ I_d + (G L N_o) \circ I_o)
+ (\rho / 2)(K_{cand} - U)`. -/
noncomputable def kMinGradResidual {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (K_ref : Matrix (Fin m) (Fin n) ℝ)
    (K_cand U : Matrix (Fin m) (Fin n) ℝ) (tauO c rho : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  let P := lyapunovP (N := N) wts T K_ref tauO c
  let L := lyapunovL (N := N) plant T K_ref tauO c
  let Nd := ndMat N n c
  let No := noMat N n
  let G := wts.R * tildeC (N := N) T K_cand c - (scriptB N plant.B)ᵀ * P
  (G * L * Nd) ⊙ interLayerMask T + (G * L * No) ⊙ intraLayerMask T + (rho / 2) • (K_cand - U)

/-- Hurwitz stability of the nonsymmetric upper-triangular `2 × 2` matrix with diagonal `(-1, -2)`
and `(0, 1)` entry `1`. -/
theorem upperTriTwo_isHurwitzStable :
    (Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => (-1 : ℝ) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -2).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmul
  have h1 : -(2 : ℂ) * v 1 = z * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hmul 1
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun hz0 ↦ hv (by ext i; fin_cases i <;> assumption)
    have h0 : -v 0 = z * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1] using congrFun hmul 0
    have hz : z = -1 := mul_right_cancel₀ hv0 (by linear_combination -h0)
    rw [hz]
    simp only [Complex.neg_re, Complex.one_re]
    norm_num
  · have hz : z = -2 := mul_right_cancel₀ hv1 (by linear_combination -h1)
    rw [hz]
    simp only [Complex.neg_re, Complex.re_ofNat]
    norm_num

/-- Nonsymmetric Hurwitz plant `A = [[-1, 1], [0, -2]]`, `B = B_w = I_2`. -/
def upperTriTwoPlant : CpsPlant 2 2 2 :=
  { A := Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => (-1 : ℝ) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -2
    B := 1, Bw := 1
    stabilizable := upperTriTwo_isHurwitzStable.isContinuousStabilizable _ }

/-- Identity LQR weights `(Q = I_2, R = I_2)` on `upperTriTwoPlant`. -/
def upperTriTwoWeights : LqrWeights upperTriTwoPlant :=
  { Q := 1, R := 1, Q_posSemidef := Matrix.PosSemidef.one, R_posDef := Matrix.PosDef.one
    detectable := upperTriTwo_isHurwitzStable.isContinuousDetectable _ }

/-- Counterexample on `upperTriTwoPlant` showing that `eq36RawMatrix` is invertible and yields a
solution `\bar{K}` that fails `kMinGradResidual = 0`. -/
theorem erratum_eq36_disproof :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ,
      let M36 := eq36RawMatrix (N := 2) upperTriTwoPlant upperTriTwoWeights
        twoNodeIdTopology 0 1 0 1
      let Kbar : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
      InStabilitySet (N := 2) upperTriTwoPlant twoNodeIdTopology (0, 1, 0) ∧
      IsUnit M36 ∧
      M36⁻¹ *ᵥ eq36RhsVec (N := 2) upperTriTwoPlant upperTriTwoWeights
        twoNodeIdTopology 0 U 1 0 1 = Kbar.vec ∧
      kMinGradResidual (N := 2) upperTriTwoPlant upperTriTwoWeights
        twoNodeIdTopology 0 Kbar U 1 0 1 ≠ 0 := by
  have hAcl_eq : closedLoopMat (N := 2) upperTriTwoPlant twoNodeIdTopology 0 1 0 =
      Matrix.of fun p q : DiscIdx 2 2 ↦
        if p.1 = 0 ∧ q.1 = 0 then -(if p.2 = q.2 then (1 : ℝ) else 0)
        else if p.1 = 0 ∧ q.1 = 1 then (if p.2 = q.2 then (1 : ℝ) else 0)
        else if p.1 = 1 ∧ q.1 = 1 then upperTriTwoPlant.A p.2 q.2
        else 0 := by
    rw [closedLoopMat_eq_lemma1 (by decide) upperTriTwoPlant twoNodeIdTopology 0 one_ne_zero 0]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [tildeC_def, gainInter_def, gainIntra_def, Matrix.zero_hadamard, Matrix.zero_mul,
      add_zero, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      lambdaMat_apply, lambdaScalarMat_two, barA_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> by_cases hab : a = b <;> simp [hab]
  have hAcl_hurw :
      (closedLoopMat (N := 2) upperTriTwoPlant twoNodeIdTopology 0 1 0).IsHurwitzStable := by
    rw [hAcl_eq, Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro z v hv hmul
    by_cases h1 : ∃ a : Fin 2, v (1, a) ≠ 0
    · have hv10 : (fun a : Fin 2 ↦ v (1, a)) ≠ 0 := fun h ↦ by
        rcases h1 with ⟨a, ha⟩
        exact ha (congrFun h a)
      have hmulA : (upperTriTwoPlant.A.map (algebraMap ℝ ℂ)) *ᵥ (fun a ↦ v (1, a)) =
          z • (fun a ↦ v (1, a)) := by
        ext a
        have hr := congrFun hmul (1, a)
        fin_cases a <;> simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two, upperTriTwoPlant] using hr
      have hAh := upperTriTwo_isHurwitzStable
      rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hAh
      exact hAh z (fun a ↦ v (1, a)) hv10 hmulA
    · push Not at h1
      have h0 : ∃ a : Fin 2, v (0, a) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hv
        ext ⟨i, a⟩
        fin_cases i <;> [exact hcon a; exact h1 a]
      rcases h0 with ⟨a, ha⟩
      have ha0 := h1 0
      have ha1 := h1 1
      have hr' : -v (0, a) = z * v (0, a) := by
        have hr := congrFun hmul (0, a)
        fin_cases a <;> simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two, ha0, ha1] using hr
      have hz : z = -1 := mul_right_cancel₀ ha (by linear_combination -hr')
      rw [hz]
      simp only [Complex.neg_re, Complex.one_re]
      norm_num
  let L00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 11 / 36 | 0, 1 => 1 / 18 | 1, 0 => 1 / 18 | 1, 1 => 1 / 12
  let L01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 11 / 36 | 0, 1 => 1 / 36 | 1, 0 => 1 / 12 | 1, 1 => 1 / 12
  let L10 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 11 / 36 | 0, 1 => 1 / 12 | 1, 0 => 1 / 36 | 1, 1 => 1 / 12
  let L11 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 7 / 12 | 0, 1 => 1 / 12 | 1, 0 => 1 / 12 | 1, 1 => 1 / 4
  let L_cand : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ :=
    Matrix.of fun p q ↦ match p.1, q.1 with
      | 0, 0 => L00 p.2 q.2
      | 0, 1 => L01 p.2 q.2
      | 1, 0 => L10 p.2 q.2
      | 1, 1 => L11 p.2 q.2
  have hL_eq : lyapunovL (N := 2) upperTriTwoPlant twoNodeIdTopology 0 1 0 = L_cand := by
    symm
    refine (lyapunovL_spec (N := 2) upperTriTwoPlant twoNodeIdTopology hAcl_hurw).2.2.2 L_cand ?_
    rw [hAcl_eq, scriptBw_def, liftM_def, upperTriTwoPlant, Matrix.mul_one]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
      vecKronId_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [L_cand, L00, L01, L10, L11]
  let P11 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 / 2 | 0, 1 => 1 / 6 | 1, 0 => 1 / 6 | 1, 1 => 1 / 3
  let P_cand : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ :=
    Matrix.of fun p q ↦ if p.1 = 1 ∧ q.1 = 1 then P11 p.2 q.2 else 0
  have hP_eq : lyapunovP (N := 2) upperTriTwoWeights twoNodeIdTopology 0 1 0 = P_cand := by
    symm
    refine (lyapunovP_spec (N := 2) upperTriTwoWeights twoNodeIdTopology
      hAcl_hurw).2.2.2 P_cand ?_
    have hCt0 : tildeC (N := 2) twoNodeIdTopology 0 0 = 0 := by
      simp [tildeC_def, gainInter_def, gainIntra_def]
    rw [hAcl_eq, closedLoopOutputGram_def, tildeQ_def, liftM_def, upperTriTwoWeights,
      Matrix.mul_one, hCt0]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.transpose_zero, Matrix.zero_mul, add_zero, vecKronId_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [upperTriTwoPlant, P_cand, P11]
  let M36 := eq36RawMatrix (N := 2) upperTriTwoPlant upperTriTwoWeights twoNodeIdTopology 0 1 0 1
  let Kbar : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  let Bscript := scriptB 2 upperTriTwoPlant.B
  let Nd := ndMat 2 2 0
  let No := noMat 2 2
  let baseMat : Matrix (Fin 2) (Fin 2) ℝ :=
    ((2 : ℝ) • (Bscriptᵀ * P_cand * L_cand * Nd)) ⊙ interLayerMask twoNodeIdTopology +
      ((2 : ℝ) • (Bscriptᵀ * P_cand * L_cand * No)) ⊙ intraLayerMask twoNodeIdTopology
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    (Matrix.vecLinearEquiv ℝ (Fin 2) (Fin 2)).symm (M36 *ᵥ Kbar.vec - baseMat.vec)
  have hNd_block : Ndᵀ * L_cand * Nd = L11 := by
    dsimp only [Nd]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ndMat_two_zero, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> norm_num [L_cand, L11]
  have hNo_block : Noᵀ * L_cand * No = L00 := by
    dsimp only [No]
    ext a b
    rw [Matrix.mul_apply]
    simp only [noMat_def, Matrix.mul_apply, Matrix.transpose_apply, vecKronId_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> norm_num [L_cand, L00]
  have hNoNd_block : Noᵀ * L_cand * Nd = L01 := by
    dsimp only [Nd, No]
    ext a b
    rw [Matrix.mul_apply]
    simp only [noMat_def, Matrix.mul_apply, Matrix.transpose_apply, vecKronId_apply,
      ndMat_two_zero, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> norm_num [L_cand, L01]
  have hNdNo_block : Ndᵀ * L_cand * No = L10 := by
    dsimp only [Nd, No]
    ext a b
    rw [Matrix.mul_apply]
    simp only [noMat_def, Matrix.mul_apply, Matrix.transpose_apply, vecKronId_apply,
      ndMat_two_zero, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> norm_num [L_cand, L10]
  have hM36_mul : ∀ w : Fin 2 × Fin 2 → ℝ,
      (M36 *ᵥ w) = fun p ↦ match p with
        | (0, 0) => 13 / 6 * w (0, 0) + 1 / 18 * w (1, 0)
        | (0, 1) => 29 / 18 * w (0, 1) + 1 / 6 * w (1, 1)
        | (1, 0) => 1 / 18 * w (0, 0) + 7 / 6 * w (1, 0)
        | (1, 1) => 1 / 6 * w (0, 1) + 3 / 2 * w (1, 1) := by
    intro w
    set hatVd := maskBroadcastMat (interLayerMask twoNodeIdTopology).vec
    set hatVo := maskBroadcastMat (intraLayerMask twoNodeIdTopology).vec
    set R := upperTriTwoWeights.R
    have heval : M36 =
        hatVd ⊙ (((2 : ℝ) • (L11 ⊗ₖ R)) ⊙ hatVdᵀ + ((2 : ℝ) • (L01 ⊗ₖ R)) ⊙ hatVoᵀ) +
        hatVo ⊙ (((2 : ℝ) • (L00 ⊗ₖ R)) ⊙ hatVoᵀ + ((2 : ℝ) • (L10 ⊗ₖ R)) ⊙ hatVdᵀ) +
        (1 : ℝ) • 1 := by
      dsimp only [M36, eq36RawMatrix]
      rw [hL_eq]
      change hatVd ⊙ (((2 : ℝ) • ((Ndᵀ * L_cand * Nd) ⊗ₖ R)) ⊙ hatVdᵀ +
          ((2 : ℝ) • ((Noᵀ * L_cand * Nd) ⊗ₖ R)) ⊙ hatVoᵀ) +
        hatVo ⊙ (((2 : ℝ) • ((Noᵀ * L_cand * No) ⊗ₖ R)) ⊙ hatVoᵀ +
          ((2 : ℝ) • ((Ndᵀ * L_cand * No) ⊗ₖ R)) ⊙ hatVdᵀ) + (1 : ℝ) • 1 = _
      rw [hNd_block, hNo_block, hNoNd_block, hNdNo_block]
    rw [heval]
    ext ⟨j, i⟩
    fin_cases j <;> fin_cases i <;>
      (simp only [hatVd, hatVo, R, twoNodeIdTopology_interLayerMask,
        twoNodeIdTopology_intraLayerMask, maskBroadcastMat, Matrix.mulVec, dotProduct,
        Matrix.add_apply, Matrix.hadamard_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.vec, smul_eq_mul,
        one_mul, Fintype.sum_prod_type, Fin.sum_univ_two];
       norm_num [L00, L01, L10, L11, upperTriTwoWeights])
  have hM36_unit : IsUnit M36 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [hM36_mul] at hMv
    have h00 := congrFun hMv (0, 0)
    have h01 := congrFun hMv (0, 1)
    have h10 := congrFun hMv (1, 0)
    have h11 := congrFun hMv (1, 1)
    simp only [Pi.zero_apply] at h00 h01 h10 h11
    apply hv0
    ext ⟨j, i⟩
    fin_cases j <;> fin_cases i <;> simp <;> linarith
  refine ⟨U, ?_, hM36_unit, ?_, ?_⟩
  · rw [inStabilitySet_iff]
    exact ⟨one_pos, hAcl_hurw, le_rfl, zero_le_one⟩
  · have hvec_add : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, (X + Y).vec = X.vec + Y.vec :=
      fun _ _ ↦ rfl
    have hrhs : eq36RhsVec (N := 2) upperTriTwoPlant upperTriTwoWeights
        twoNodeIdTopology 0 U 1 0 1 = M36 *ᵥ Kbar.vec := by
      rw [eq36RhsVec, hP_eq, hL_eq]
      change (baseMat + (1 : ℝ) • U).vec = M36 *ᵥ Kbar.vec
      rw [one_smul, hvec_add]
      ext ⟨j, i⟩
      simp [U, Matrix.vecLinearEquiv_symm_apply]
    rw [hrhs, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M36).mp hM36_unit),
      Matrix.one_mulVec]
  · intro hzero
    have h00 : kMinGradResidual (N := 2) upperTriTwoPlant upperTriTwoWeights
        twoNodeIdTopology 0 Kbar U 1 0 1 0 0 = 0 := congrFun (congrFun hzero 0) 0
    have hKbar_inter : gainInter twoNodeIdTopology Kbar = 0 := by
      rw [gainInter_def, twoNodeIdTopology_interLayerMask]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Kbar, Matrix.hadamard_apply]
    have hKbar_intra : gainIntra twoNodeIdTopology Kbar = Kbar := by
      rw [gainIntra_def, twoNodeIdTopology_intraLayerMask]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Kbar, Matrix.hadamard_apply]
    have htc_Kbar : tildeC (N := 2) twoNodeIdTopology Kbar 0 = Kbar * Noᵀ := by
      rw [tildeC_def, hKbar_inter, hKbar_intra, Matrix.zero_mul, zero_add]
    have hB00 : baseMat 0 0 = 11 / 18 := by
      dsimp only [baseMat, Bscript, Nd, No]
      rw [scriptB_def, liftM_def, upperTriTwoPlant, Matrix.mul_one, noMat_def,
        twoNodeIdTopology_interLayerMask, twoNodeIdTopology_intraLayerMask]
      simp only [Matrix.add_apply, Matrix.hadamard_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, vecKronId_apply, ndMat_two_zero, Fintype.sum_prod_type,
        Fin.sum_univ_two, smul_eq_mul]
      norm_num [P_cand, P11, L_cand, L00, L01, L10, L11]
    have hU00 : U 0 0 = -5 / 9 := by
      have hM00 : (M36 *ᵥ Kbar.vec) (0, 0) = 1 / 18 := by
        rw [hM36_mul]
        simp [Kbar, Matrix.vec]
      rw [show U 0 0 = (M36 *ᵥ Kbar.vec) (0, 0) - baseMat 0 0 by
        simp [U, Matrix.vecLinearEquiv_symm_apply], hM00, hB00]
      norm_num
    rw [kMinGradResidual, hP_eq, hL_eq, htc_Kbar] at h00
    dsimp only [No] at h00
    simp only [upperTriTwoPlant] at h00
    rw [scriptB_def, liftM_def, Matrix.mul_one, noMat_def,
      twoNodeIdTopology_interLayerMask, twoNodeIdTopology_intraLayerMask] at h00
    simp only [Matrix.add_apply, Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, vecKronId_apply, ndMat_two_zero,
      Fintype.sum_prod_type, Fin.sum_univ_two, smul_eq_mul] at h00
    norm_num [upperTriTwoWeights, Kbar, P_cand, P11, L_cand, L00, L01, L10, L11, hU00] at h00

end ErratumEq36

/-! ### 2. Erratum 5: Proposition 2 (``, (5a)–(5d)) -/

section ErratumProp2

/-- Uniform `3`-CN topology on `n = 3, m = 3`. -/
def diagTopology3 : CyberTopology 3 3 3 :=
  { two_le_ncn := by decide, statePerm := Equiv.refl _, inputPerm := Equiv.refl _
    nVec := ![1, 1, 1], mVec := ![1, 1, 1], sum_nVec := by decide, sum_mVec := by decide
    nVec_pos := fun i ↦ by fin_cases i <;> decide
    mVec_pos := fun i ↦ by fin_cases i <;> decide }

/-- `2`-CN topology on `n = 3, m = 3` with block sizes `[1, 2]`. -/
def twoCnSplit12Topology3 : CyberTopology 3 3 2 :=
  { two_le_ncn := le_rfl, statePerm := Equiv.refl _, inputPerm := Equiv.refl _
    nVec := ![1, 2], mVec := ![1, 2], sum_nVec := by decide, sum_mVec := by decide
    nVec_pos := fun i ↦ by fin_cases i <;> decide
    mVec_pos := fun i ↦ by fin_cases i <;> decide }

/-- `2`-CN topology on `n = 3, m = 3` with block sizes `[2, 1]`. -/
def twoCnSplit21Topology3 : CyberTopology 3 3 2 :=
  { two_le_ncn := le_rfl, statePerm := Equiv.refl _, inputPerm := Equiv.refl _
    nVec := ![2, 1], mVec := ![2, 1], sum_nVec := by decide, sum_mVec := by decide
    nVec_pos := fun i ↦ by fin_cases i <;> decide
    mVec_pos := fun i ↦ by fin_cases i <;> decide }

/-- `3`-CN topology on `n = 4, m = 3` with `nVec = [1, 1, 2], mVec = [1, 1, 1]`. -/
def topology433 : CyberTopology 4 3 3 :=
  { two_le_ncn := by decide, statePerm := Equiv.refl _, inputPerm := Equiv.refl _
    nVec := ![1, 1, 2], mVec := ![1, 1, 1], sum_nVec := by decide, sum_mVec := by decide
    nVec_pos := fun i ↦ by fin_cases i <;> decide
    mVec_pos := fun i ↦ by fin_cases i <;> decide }

/-- `2`-CN topology on `n = 4, m = 3` with `nVec = [3, 1], mVec = [1, 2]`. -/
def topology432 : CyberTopology 4 3 2 :=
  { two_le_ncn := le_rfl, statePerm := Equiv.refl _, inputPerm := Equiv.refl _
    nVec := ![3, 1], mVec := ![1, 2], sum_nVec := by decide, sum_mVec := by decide
    nVec_pos := fun i ↦ by fin_cases i <;> decide
    mVec_pos := fun i ↦ by fin_cases i <;> decide }

/-- Evaluates `diagTopology3.nVec`. -/
@[simp] theorem diagTopology3_nVec : diagTopology3.nVec = ![1, 1, 1] := rfl

/-- Evaluates `diagTopology3.mVec`. -/
@[simp] theorem diagTopology3_mVec : diagTopology3.mVec = ![1, 1, 1] := rfl

/-- Evaluates `twoCnSplit21Topology3.nVec`. -/
@[simp] theorem twoCnSplit21Topology3_nVec : twoCnSplit21Topology3.nVec = ![2, 1] := rfl

/-- Evaluates `twoCnSplit21Topology3.mVec`. -/
@[simp] theorem twoCnSplit21Topology3_mVec : twoCnSplit21Topology3.mVec = ![2, 1] := rfl

/-- Evaluates `diagTopology3.inputMem`. -/
@[simp] theorem diagTopology3_inputMem (p i : Fin 3) : diagTopology3.inputMem p i ↔ p = i := by
  rw [CyberTopology.inputMem_def, groupPrefix_def]
  fin_cases p <;> fin_cases i <;> decide

/-- Evaluates `diagTopology3.stateMem`. -/
@[simp] theorem diagTopology3_stateMem (q j : Fin 3) : diagTopology3.stateMem q j ↔ q = j := by
  rw [CyberTopology.stateMem_def, groupPrefix_def]
  fin_cases q <;> fin_cases j <;> decide

private lemma twoCnSplit12_inputMem (p : Fin 2) (i : Fin 3) :
    twoCnSplit12Topology3.inputMem p i ↔ p = (if i = 0 then 0 else 1) := by
  rw [CyberTopology.inputMem_def, groupPrefix_def]
  fin_cases p <;> fin_cases i <;> decide

private lemma twoCnSplit12_stateMem (q : Fin 2) (j : Fin 3) :
    twoCnSplit12Topology3.stateMem q j ↔ q = (if j = 0 then 0 else 1) := by
  rw [CyberTopology.stateMem_def, groupPrefix_def]
  fin_cases q <;> fin_cases j <;> decide

/-- Evaluates `twoCnSplit21Topology3.inputMem`. -/
@[simp] theorem twoCnSplit21_inputMem (p : Fin 2) (i : Fin 3) :
    twoCnSplit21Topology3.inputMem p i ↔ p = (if i = 2 then 1 else 0) := by
  rw [CyberTopology.inputMem_def, groupPrefix_def]
  fin_cases p <;> fin_cases i <;> decide

/-- Evaluates `twoCnSplit21Topology3.stateMem`. -/
@[simp] theorem twoCnSplit21_stateMem (q : Fin 2) (j : Fin 3) :
    twoCnSplit21Topology3.stateMem q j ↔ q = (if j = 2 then 1 else 0) := by
  rw [CyberTopology.stateMem_def, groupPrefix_def]
  fin_cases q <;> fin_cases j <;> decide

private lemma topology433_inputMem (p i : Fin 3) : topology433.inputMem p i ↔ p = i := by
  rw [CyberTopology.inputMem_def, groupPrefix_def]
  fin_cases p <;> fin_cases i <;> decide

private lemma topology433_stateMem (q : Fin 3) (j : Fin 4) :
    topology433.stateMem q j ↔ q = (if j = 0 then 0 else if j = 1 then 1 else 2) := by
  rw [CyberTopology.stateMem_def, groupPrefix_def]
  fin_cases q <;> fin_cases j <;> decide

private lemma topology432_inputMem (p : Fin 2) (i : Fin 3) :
    topology432.inputMem p i ↔ p = (if i = 0 then 0 else 1) := by
  rw [CyberTopology.inputMem_def, groupPrefix_def]
  fin_cases p <;> fin_cases i <;> decide

private lemma topology432_stateMem (q : Fin 2) (j : Fin 4) :
    topology432.stateMem q j ↔ q = (if j = 3 then 1 else 0) := by
  rw [CyberTopology.stateMem_def, groupPrefix_def]
  fin_cases q <;> fin_cases j <;> decide

private lemma outgoingIntraLinks_eq_zero_iff {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (q : Fin ncn) :
    outgoingIntraLinks T K q = 0 ↔ ∀ p : Fin ncn, p ≠ q → ¬ blockNonzero T K p q := by
  rw [outgoingIntraLinks_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [@Finset.mem_filter, Finset.mem_univ, true_and, not_and]

private lemma outgoingIntraLinks_eq_card_filter {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (q : Fin ncn) (S : Finset (Fin ncn))
    (hS : ∀ p : Fin ncn, p ∈ S ↔ p ≠ q ∧ blockNonzero T K p q) :
    outgoingIntraLinks T K q = S.card := by
  rw [outgoingIntraLinks_def]
  congr 1
  ext p
  simp only [@Finset.mem_filter, Finset.mem_univ, true_and, hS p]

/-- Strictly increasing CN rent sample vector `(i + 1) / 100`. -/
noncomputable def prop2Samples : Fin (CyberTopology.maxNcn 3 3) → ℝ :=
  fun i ↦ ((i.val + 1 : ℕ) : ℝ) / 100

/-- Four concrete CPS counterexamples exhibiting the unguarded edge cases in channel-reduction
claims: empty `2 ≤ N < N_m` at `n = m = 2`, `n_{cc}|_{N_m} = 0` precluding strict delay
decrease, strictly increasing `S_{CN}` under small rent spreads, and non-decrease of `n_{cc}` when
`n > m(m - 1)/2` (`m = 3, n = 4`). -/
theorem erratum_prop2_disproof :
    let bp : BandwidthParams :=
      { kappa := 1, tauCpr := 1, tauDpr := 1, mCc := 1, mCp := 1
        kappa_pos := one_pos, tauCpr_pos := one_pos, tauDpr_pos := one_pos
        mCc_pos := one_pos, mCp_pos := one_pos }
    (¬ ∃ N : ℕ, (∃ _T : CyberTopology 2 2 N, True) ∧ N < CyberTopology.maxNcn 2 2) ∧
    (offDiagDensityLe twoCnSplit12Topology3 diagTopology3 (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      ∀ (N : ℕ) (T : CyberTopology 3 3 N),
        ¬ (intraTransDelay T bp (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 <
          intraTransDelay diagTopology3 bp (1 : Matrix (Fin 3) (Fin 3) ℝ) 1)) ∧
    (let K5c : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
     Function.Injective prop2Samples ∧
     offDiagDensityLe twoCnSplit21Topology3 diagTopology3 K5c ∧
     intraTransDelay twoCnSplit21Topology3 bp K5c 1 <
       intraTransDelay diagTopology3 bp K5c 1 ∧
     ∀ (N : ℕ) (T : CyberTopology 3 3 N), N < CyberTopology.maxNcn 3 3 →
       cnTotalCost diagTopology3 prop2Samples < cnTotalCost T prop2Samples) ∧
    (let K5d : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
        if i = 1 ∧ j = 0 ∨ i = 2 ∧ (j = 0 ∨ j = 1) then (1 : ℝ) else 0
     offDiagDensityLe topology432 topology433 K5d ∧
     0 < intraChannelCount topology433 K5d ∧
     ¬ (intraTransDelay topology432 bp K5d 1 < intraTransDelay topology433 bp K5d 1)) := by
  let bp : BandwidthParams :=
    { kappa := 1, tauCpr := 1, tauDpr := 1, mCc := 1, mCp := 1
      kappa_pos := one_pos, tauCpr_pos := one_pos, tauDpr_pos := one_pos
      mCc_pos := one_pos, mCp_pos := one_pos }
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨N, ⟨T, _⟩, hlt⟩
    have h2 := T.two_le_ncn
    rw [CyberTopology.maxNcn_def] at hlt
    omega
  · have hdiag_zero : ∀ {N : ℕ} (T : CyberTopology 3 3 N),
        (∀ q i, T.inputMem q i → ∀ p, T.stateMem p i → q = p) →
        totalOffDiagBlocks T (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
      intro N T hm
      rw [totalOffDiagBlocks_def]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [outgoingIntraLinks_eq_zero_iff]
      rintro p hpq ⟨i, j, hi, hj, hK⟩
      have hij : i = j := by_contra fun hne ↦ hK (Matrix.one_apply_ne hne)
      subst hij
      exact hpq (hm p i hi q hj)
    have hzero3 : totalOffDiagBlocks diagTopology3 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 :=
      hdiag_zero diagTopology3 fun p i hi q hj ↦
        (diagTopology3_inputMem p i).mp hi |>.trans ((diagTopology3_stateMem q i).mp hj).symm
    have hzero2 :
        totalOffDiagBlocks twoCnSplit12Topology3 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 :=
      hdiag_zero twoCnSplit12Topology3 fun p i hi q hj ↦
        (twoCnSplit12_inputMem p i).mp hi |>.trans ((twoCnSplit12_stateMem q i).mp hj).symm
    have hncc0 : intraChannelCount diagTopology3 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 :=
      intraChannelCount_eq_zero_of_totalOffDiagBlocks_eq_zero _ _ hzero3
    refine ⟨?_, fun N T hlt ↦ ?_⟩
    · rw [offDiagDensityLe_iff_mul, hzero2, hzero3]
    · rw [intraTransDelay_def, intraTransDelay_def, hncc0] at hlt
      have hnn : 0 ≤ bp.kappa * ((intraChannelCount T (1 : Matrix (Fin 3) (Fin 3) ℝ) : ℝ) / 1) :=
        mul_nonneg bp.kappa_pos.le (div_nonneg (Nat.cast_nonneg _) zero_le_one)
      simp only [Nat.cast_zero, zero_div, mul_zero] at hlt
      linarith
  · let K5c : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
    have hinj : Function.Injective prop2Samples := fun i j hij ↦ Fin.ext <|
      Nat.succ_injective <| by
        exact_mod_cast (show ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) by
          dsimp [prop2Samples] at hij
          linarith)
    have hsamples_mono : Monotone prop2Samples := fun i j hij ↦
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.add_le_add_right (Fin.val_le_of_le hij) 1)) (by norm_num)
    have htot2 : totalOffDiagBlocks twoCnSplit21Topology3 K5c = 0 := by
      rw [totalOffDiagBlocks_def]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [outgoingIntraLinks_eq_zero_iff]
      rintro p hpq ⟨i, j, hi, hj, hK⟩
      have hij : i = 0 ∧ j = 1 := by
        fin_cases i <;> fin_cases j <;> simp [K5c] at hK ⊢
      rcases hij with ⟨rfl, rfl⟩
      rw [twoCnSplit21_inputMem] at hi
      rw [twoCnSplit21_stateMem] at hj
      simp only [Fin.reduceEq, ↓reduceIte] at hi hj
      exact hpq (hi.trans hj.symm)
    have hblk3 : ∀ p q : Fin 3, blockNonzero diagTopology3 K5c p q ↔ p = 0 ∧ q = 1 := by
      intro p q
      rw [blockNonzero_def]
      simp only [diagTopology3_inputMem, diagTopology3_stateMem]
      constructor
      · rintro ⟨i, j, hi, hj, hK⟩
        fin_cases i <;> fin_cases j <;> simp [K5c] at hK
        simp_all
      · rintro ⟨rfl, rfl⟩
        exact ⟨0, 1, rfl, rfl, by simp [K5c]⟩
    have hout3 :
        ∀ q : Fin 3, outgoingIntraLinks diagTopology3 K5c q = if q = 1 then 1 else 0 := by
      intro q
      by_cases hq : q = 1
      · subst hq
        rw [outgoingIntraLinks_eq_card_filter diagTopology3 K5c 1 {0}]
        · simp
        · intro p
          rw [Finset.mem_singleton, hblk3]
          fin_cases p <;> decide
      · rw [outgoingIntraLinks_eq_card_filter diagTopology3 K5c q ∅]
        · simp [hq]
        · intro p
          simp [hblk3, hq]
    have htot3 : totalOffDiagBlocks diagTopology3 K5c = 1 := by
      rw [totalOffDiagBlocks_def, Fin.sum_univ_three, hout3 0, hout3 1, hout3 2]
      norm_num
    have hncc2 : intraChannelCount twoCnSplit21Topology3 K5c = 0 :=
      intraChannelCount_eq_zero_of_totalOffDiagBlocks_eq_zero _ _ htot2
    have hncc3 : intraChannelCount diagTopology3 K5c = 1 := by
      rw [intraChannelCount_def, Fin.sum_univ_three, hout3 0, hout3 1, hout3 2]
      simp [diagTopology3]
    have hsort_id : prop2Samples ∘ Tuple.sort prop2Samples = prop2Samples :=
      Tuple.unique_monotone (Tuple.monotone_sort prop2Samples)
        (show Monotone (prop2Samples ∘ Equiv.refl _) from hsamples_mono)
    have hcost3_eq : cnTotalCost diagTopology3 prop2Samples = 20 * (3 / 100) + 12 := by
      rw [cnTotalCost_def, cnTopologyRentCost_def, cnRentCost_def, cnComputeCostMax_def,
        cnComputeCost_def, Fin.sum_univ_three]
      change (((3 + 3 - 2) ^ 2 + 4 : ℕ) : ℝ) *
          TauCeti.orderStatistic ⟨2, by decide⟩ prop2Samples + _ = _
      rw [TauCeti.orderStatistic_def,
        show prop2Samples (Tuple.sort prop2Samples ⟨2, by decide⟩) = 3 / 100 by
          simpa [prop2Samples] using congrFun hsort_id ⟨2, by decide⟩]
      norm_num [diagTopology3]
    refine ⟨hinj, ?_, ?_, fun N T hlt ↦ ?_⟩
    · rw [offDiagDensityLe_iff_mul, htot2, htot3]
      norm_num
    · rw [intraTransDelay_def, intraTransDelay_def, hncc2, hncc3]
      norm_num [bp]
    · have hN2 : N = 2 := by
        have h2 := T.two_le_ncn
        rw [CyberTopology.maxNcn_def] at hlt
        omega
      subst hN2
      have hcomp_ge : 18 ≤ cnComputeCost T := by
        rw [cnComputeCost_def, Fin.sum_univ_two]
        have hsn : T.nVec 0 + T.nVec 1 = 3 := by simpa [Fin.sum_univ_two] using T.sum_nVec
        have hsm : T.mVec 0 + T.mVec 1 = 3 := by simpa [Fin.sum_univ_two] using T.sum_mVec
        nlinarith [T.nVec_pos 0, T.nVec_pos 1, T.mVec_pos 0, T.mVec_pos 1,
          sq_nonneg ((T.nVec 0 + T.mVec 0 : ℤ) - (T.nVec 1 + T.mVec 1 : ℤ))]
      have hcostT_eq : cnTotalCost T prop2Samples = 20 * (2 / 100) + (cnComputeCost T : ℝ) := by
        rw [cnTotalCost_def, cnTopologyRentCost_def, cnRentCost_def, cnComputeCostMax_def]
        change (((3 + 3 - 2) ^ 2 + 4 : ℕ) : ℝ) *
            TauCeti.orderStatistic ⟨1, by decide⟩ prop2Samples + (cnComputeCost T : ℝ) = _
        rw [TauCeti.orderStatistic_def,
          show prop2Samples (Tuple.sort prop2Samples ⟨1, by decide⟩) = 2 / 100 by
            simpa [prop2Samples] using congrFun hsort_id ⟨1, by decide⟩]
        norm_num
      rw [hcost3_eq, hcostT_eq]
      have hcomp_R : (18 : ℝ) ≤ (cnComputeCost T : ℝ) := by exact_mod_cast hcomp_ge
      linarith
  · let K5d : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
        if i = 1 ∧ j = 0 ∨ i = 2 ∧ (j = 0 ∨ j = 1) then (1 : ℝ) else 0
    have hblk433 : ∀ p q : Fin 3, blockNonzero topology433 K5d p q ↔
        (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 0) ∨ (p = 2 ∧ q = 1) := by
      intro p q
      rw [blockNonzero_def]
      simp only [topology433_inputMem, topology433_stateMem]
      constructor
      · rintro ⟨i, j, hi, hj, hK⟩
        fin_cases i <;> fin_cases j <;> simp [K5d] at hK <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          [exact ⟨1, 0, rfl, rfl, by simp [K5d]⟩; exact ⟨2, 0, rfl, rfl, by simp [K5d]⟩;
           exact ⟨2, 1, rfl, rfl, by simp [K5d]⟩]
    have hout433 : ∀ q : Fin 3, outgoingIntraLinks topology433 K5d q = ![2, 1, 0] q := fun q ↦ by
      fin_cases q <;> dsimp
      · rw [outgoingIntraLinks_eq_card_filter topology433 K5d 0 {1, 2}] <;>
          [decide; (intro p; rw [hblk433]; fin_cases p <;> decide)]
      · rw [outgoingIntraLinks_eq_card_filter topology433 K5d 1 {2}] <;>
          [decide; (intro p; rw [hblk433]; fin_cases p <;> decide)]
      · rw [outgoingIntraLinks_eq_card_filter topology433 K5d 2 ∅] <;>
          [decide; (intro p; rw [hblk433]; fin_cases p <;> decide)]
    have hblk432 : ∀ p q : Fin 2, blockNonzero topology432 K5d p q ↔ p = 1 ∧ q = 0 := by
      intro p q
      rw [blockNonzero_def]
      simp only [topology432_inputMem, topology432_stateMem]
      constructor
      · rintro ⟨i, j, hi, hj, hK⟩
        fin_cases i <;> fin_cases j <;> simp [K5d] at hK <;> simp_all
      · rintro ⟨rfl, rfl⟩
        exact ⟨1, 0, rfl, rfl, by simp [K5d]⟩
    have hout432 : ∀ q : Fin 2, outgoingIntraLinks topology432 K5d q = ![1, 0] q := fun q ↦ by
      fin_cases q <;> dsimp
      · rw [outgoingIntraLinks_eq_card_filter topology432 K5d 0 {1}] <;>
          [decide; (intro p; rw [hblk432]; fin_cases p <;> decide)]
      · rw [outgoingIntraLinks_eq_card_filter topology432 K5d 1 ∅] <;>
          [decide; (intro p; rw [hblk432]; fin_cases p <;> decide)]
    have htot433 : totalOffDiagBlocks topology433 K5d = 3 := by
      rw [totalOffDiagBlocks_def, Fin.sum_univ_three, hout433 0, hout433 1, hout433 2]
      decide
    have htot432 : totalOffDiagBlocks topology432 K5d = 1 := by
      rw [totalOffDiagBlocks_def, Fin.sum_univ_two, hout432 0, hout432 1]
      decide
    have hncc433 : intraChannelCount topology433 K5d = 3 := by
      rw [intraChannelCount_def, Fin.sum_univ_three, hout433 0, hout433 1, hout433 2]
      decide
    have hncc432 : intraChannelCount topology432 K5d = 3 := by
      rw [intraChannelCount_def, Fin.sum_univ_two, hout432 0, hout432 1]
      decide
    refine ⟨?_, ?_, ?_⟩
    · rw [offDiagDensityLe_iff_mul, htot432, htot433]
    · rw [hncc433]
      decide
    · rw [intraTransDelay_def, intraTransDelay_def, hncc432, hncc433]
      exact lt_irrefl _

end ErratumProp2

end Papers.arxiv_2102_02403

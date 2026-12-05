module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty,
   "Optimal Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical
   Systems", arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2102_02403.InnerADMM
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Tactic

/-!
# Inner ADMM `K`-min and `F`-min Steps, Vectorized System, and Armijo Descent

This module formalizes the first-order stationarity equation `(39)`, the repaired vectorized
`(mn) × (mn)` linear system `(40)` (referred to as `(36)` in Appendix F,
``), Armijo line-search descent, and the soft-thresholding `F`-min
closed form `(41)` from Section IV-A (``–``) of Nandini Negi and
Aranya Chakrabortty, *Optimal Co-Designs of Communication and Control in Bandwidth-Constrained
Cyber-Physical Systems* (`arXiv:2102.02403v1`).

## Main declarations

- `Papers.arxiv_2102_02403.frobeniusNormSq_eq_vec_dot`: vectorization bridge
  `\|A\|_F^2 = \mathrm{vec}(A) \cdot \mathrm{vec}(A)`.
- `Papers.arxiv_2102_02403.kMin_stationarity_iff_eq_zero`,
  `Papers.arxiv_2102_02403.kMin_halfGrad_eq_zero_iff`,
  `Papers.arxiv_2102_02403.kMinStep_armijo_exists`: first-order stationarity `(39)` and Armijo
  line-search descent step existence in `\mathbb{K}_{open}`.
- `Papers.arxiv_2102_02403.repairedKMinSystem`, `Papers.arxiv_2102_02403.kMinRhsMu`,
  `Papers.arxiv_2102_02403.kMinLinOp`,
  `Papers.arxiv_2102_02403.repairedKMinSystem_mulVec_eq_mu_iff`,
  `Papers.arxiv_2102_02403.isSymm_repairedKMinSystem`,
  `Papers.arxiv_2102_02403.dotProduct_repairedKMinSystem_mulVec`,
  `Papers.arxiv_2102_02403.posDef_repairedKMinSystem`,
  `Papers.arxiv_2102_02403.existsUnique_repairedKMin_sol`,
  `Papers.arxiv_2102_02403.kMinDescent_inner_neg`,
  `Papers.arxiv_2102_02403.kMinDescent_armijo_exists`: repaired vectorized system `(40)`, unique
  solvability, positive definiteness, and Armijo descent along `\bar{K} - K`.
- `Papers.arxiv_2102_02403.fMinStep`, `Papers.arxiv_2102_02403.fMinStep_eq_piecewise`,
  `Papers.arxiv_2102_02403.fMinObj_le_forall_iff_eq_fMinStep`,
  `Papers.arxiv_2102_02403.isMinOn_fMinObj_fMinStep`: soft-thresholding closed form `(41)` and
  unique global optimality for `F`-min.

## Source correspondence

- ``–`` (eqs. `(39)`–`(40)`), Appendix F
  (``, which refers to `(40)` as `(36)`).
- `` (eq. `(41)`).
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder Kronecker Topology

/-! ### 1. Vectorization Bridge and `K`-min Optimality -/

section KMinOptimality

theorem frobeniusNormSq_eq_vec_dot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq A = A.vec ⬝ᵥ A.vec := by
  rw [Matrix.vec_dotProduct_vec, frobeniusNormSq_eq_trace]

/-- `K` is a stationary point of `\Phi_1` if and only if `\nabla \Phi_1(K) = 0`. -/
theorem kMin_stationarity_iff_eq_zero {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable)
    (rho : ℝ) (U : Matrix (Fin m) (Fin n) ℝ) :
    (∀ dK : Matrix (Fin m) (Fin n) ℝ,
        HasDerivAt (fun t : ℝ ↦ kMinObj (N := N) wts T tauO c rho U (K + t • dK)) 0 0) ↔
      admmGradPhi1 (N := N) wts T K tauO c rho U = 0 := by
  constructor
  · intro hstat
    have h0 := (hasDerivAt_kMinObj_dir wts T hAcl rho U
      (admmGradPhi1 (N := N) wts T K tauO c rho U)).unique
      (hstat (admmGradPhi1 (N := N) wts T K tauO c rho U))
    rw [← frobeniusNormSq_eq_trace] at h0
    exact (frobeniusNormSq_eq_zero_iff _).mp h0
  · intro hzero dK
    have hd := hasDerivAt_kMinObj_dir wts T hAcl rho U dK
    simpa [hzero] using hd

/-- Vanishing of the half-gradient `admmHalfGradPhi1` is equivalent to `\nabla \Phi_1(K) = 0`. -/
theorem kMin_halfGrad_eq_zero_iff {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c rho : ℝ) (U : Matrix (Fin m) (Fin n) ℝ) :
    admmHalfGradPhi1 (N := N) wts T K tauO c rho U = 0 ↔
      admmGradPhi1 (N := N) wts T K tauO c rho U = 0 := by
  rw [admmGradPhi1_eq_two_smul_half, smul_eq_zero]
  simp

/-- Armijo line-search step existence: whenever `dK` has negative trace inner product with
`\nabla \Phi_1(K)` at an interior stabilizing tuple, small positive steps remain inside the open
stability set and strictly decrease `kMinObj`. -/
theorem kMinStep_armijo_exists {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hstar : InStabilitySetOpen (N := N) plant T (K, tauO, c))
    (rho : ℝ) (U dK : Matrix (Fin m) (Fin n) ℝ)
    (hneg : (dKᵀ * admmGradPhi1 (N := N) wts T K tauO c rho U).trace < 0) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s ∈ Set.Ioo 0 s0,
      InStabilitySetOpen (N := N) plant T (K + s • dK, tauO, c) ∧
        kMinObj (N := N) wts T tauO c rho U (K + s • dK) <
          kMinObj (N := N) wts T tauO c rho U K := by
  have hderiv := hasDerivAt_kMinObj_dir wts T hstar.2 rho U dK
  have hslope := hderiv.tendsto_slope_zero_right
  have hopen : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      InStabilitySetOpen (N := N) plant T (K + s • dK, tauO, c) :=
    nhdsWithin_le_nhds (eventually_inStabilitySetOpen_add_smul hN plant T hstar dK)
  have hdec : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      s⁻¹ * (kMinObj (N := N) wts T tauO c rho U (K + s • dK) -
        kMinObj (N := N) wts T tauO c rho U K) < 0 := by
    filter_upwards [hslope (Iio_mem_nhds hneg)] with s hs
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, Set.mem_preimage,
      Set.mem_Iio] using hs
  obtain ⟨s0, hs0, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hopen.and hdec)
  refine ⟨s0, hs0, fun s hs ↦ ?_⟩
  obtain ⟨hstab, hratio⟩ := hmem hs
  refine ⟨hstab, ?_⟩
  have hsub : kMinObj (N := N) wts T tauO c rho U (K + s • dK) -
      kMinObj (N := N) wts T tauO c rho U K < 0 := by
    have hspos : 0 < s := hs.1
    nlinarith [mul_lt_mul_of_pos_left hratio hspos, mul_inv_cancel₀ hspos.ne']
  linarith

end KMinOptimality

/-! ### 2. Repaired Vectorized `K`-min Linear System and Positive Definiteness -/

section KMinVectorization

/-- Vectorized inter-layer binary mask `v_d = \mathrm{vec}(\mathcal{I}_d)`. -/
noncomputable def kMinMaskVecInter {m n ncn : ℕ} (T : CyberTopology n m ncn) :
    Fin n × Fin m → ℝ :=
  (interLayerMask T).vec

theorem kMinMaskVecInter_def {m n ncn : ℕ} (T : CyberTopology n m ncn) :
    kMinMaskVecInter T = (interLayerMask T).vec := rfl

/-- Vectorized intra-layer binary mask `v_o = \mathrm{vec}(\mathcal{I}_o)`. -/
noncomputable def kMinMaskVecIntra {m n ncn : ℕ} (T : CyberTopology n m ncn) :
    Fin n × Fin m → ℝ :=
  (intraLayerMask T).vec

theorem kMinMaskVecIntra_def {m n ncn : ℕ} (T : CyberTopology n m ncn) :
    kMinMaskVecIntra T = (intraLayerMask T).vec := rfl

/-- Column-replicated mask matrix `\hat{V}` with `(p, q)` entry `v(p)`. -/
def kMinMaskRep {ι : Type*} (v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun p _ ↦ v p

theorem kMinMaskRep_def {ι : Type*} (v : ι → ℝ) :
    kMinMaskRep v = Matrix.of fun p _ ↦ v p := rfl

@[simp]
theorem kMinMaskRep_apply {ι : Type*} (v : ι → ℝ) (p q : ι) :
    kMinMaskRep v p q = v p := rfl

/-- Kronecker block `2 (N_d^T L N_d \otimes R)`. -/
def kMinTdd {N n m : ℕ} (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Nd : Matrix (DiscIdx N n) (Fin n) ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  (2 : ℝ) • ((Ndᵀ * L * Nd) ⊗ₖ R)

theorem kMinTdd_def {N n m : ℕ} (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Nd : Matrix (DiscIdx N n) (Fin n) ℝ) :
    kMinTdd L R Nd = (2 : ℝ) • ((Ndᵀ * L * Nd) ⊗ₖ R) := rfl

/-- Kronecker block `2 (N_d^T L N_o \otimes R)`. -/
def kMinTdo {N n m : ℕ} (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  (2 : ℝ) • ((Ndᵀ * L * No) ⊗ₖ R)

theorem kMinTdo_def {N n m : ℕ} (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) :
    kMinTdo L R Nd No = (2 : ℝ) • ((Ndᵀ * L * No) ⊗ₖ R) := rfl

/-- Kronecker block `2 (N_o^T L N_d \otimes R)`. -/
def kMinTod {N n m : ℕ} (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  (2 : ℝ) • ((Noᵀ * L * Nd) ⊗ₖ R)

theorem kMinTod_def {N n m : ℕ} (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) :
    kMinTod L R Nd No = (2 : ℝ) • ((Noᵀ * L * Nd) ⊗ₖ R) := rfl

/-- Kronecker block `2 (N_o^T L N_o \otimes R)`. -/
def kMinToo {N n m : ℕ} (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (No : Matrix (DiscIdx N n) (Fin n) ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  (2 : ℝ) • ((Noᵀ * L * No) ⊗ₖ R)

theorem kMinToo_def {N n m : ℕ} (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (No : Matrix (DiscIdx N n) (Fin n) ℝ) :
    kMinToo L R No = (2 : ℝ) • ((Noᵀ * L * No) ⊗ₖ R) := rfl

/-- Repaired symmetric `(mn) × (mn)` linear system matrix for the vectorized `K`-min update,
combining the corrected cross-block pairing `T_{do}` in `T_d` and `T_{od}` in `T_o`, columnwise
mask broadcasting, and the `(mn) × (mn)` identity shift `\rho I_{mn}`. -/
noncomputable def repairedKMinSystem {N n m ncn : ℕ}
    (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn) (rho : ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  let vd := kMinMaskVecInter T
  let vo := kMinMaskVecIntra T
  let Vhd := kMinMaskRep vd
  let Vho := kMinMaskRep vo
  let Td := kMinTdd L R Nd ⊙ Vhdᵀ + kMinTdo L R Nd No ⊙ Vhoᵀ
  let To := kMinToo L R No ⊙ Vhoᵀ + kMinTod L R Nd No ⊙ Vhdᵀ
  Vhd ⊙ Td + Vho ⊙ To + rho • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)

theorem repairedKMinSystem_def {N n m ncn : ℕ}
    (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn) (rho : ℝ) :
    repairedKMinSystem L R Nd No T rho =
      kMinMaskRep (kMinMaskVecInter T) ⊙
          (kMinTdd L R Nd ⊙ (kMinMaskRep (kMinMaskVecInter T))ᵀ +
            kMinTdo L R Nd No ⊙ (kMinMaskRep (kMinMaskVecIntra T))ᵀ) +
        kMinMaskRep (kMinMaskVecIntra T) ⊙
          (kMinToo L R No ⊙ (kMinMaskRep (kMinMaskVecIntra T))ᵀ +
            kMinTod L R Nd No ⊙ (kMinMaskRep (kMinMaskVecInter T))ᵀ) +
        rho • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) := rfl

/-- Right-hand side vector `\mu = \mathrm{vec}((2 \mathcal{B}^T P L N_d) \circ \mathcal{I}_d +
(2 \mathcal{B}^T P L N_o) \circ \mathcal{I}_o + \rho U)` for the `K`-min linear system. -/
noncomputable def kMinRhsMu {N n m ncn : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (P L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn) (rho : ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) : Fin n × Fin m → ℝ :=
  (((2 : ℝ) • ((scriptB N B)ᵀ * P * L * Nd)) ⊙ interLayerMask T +
    ((2 : ℝ) • ((scriptB N B)ᵀ * P * L * No)) ⊙ intraLayerMask T + rho • U).vec

theorem kMinRhsMu_def {N n m ncn : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (P L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn) (rho : ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) :
    kMinRhsMu B P L Nd No T rho U =
      (((2 : ℝ) • ((scriptB N B)ᵀ * P * L * Nd)) ⊙ interLayerMask T +
        ((2 : ℝ) • ((scriptB N B)ᵀ * P * L * No)) ⊙ intraLayerMask T + rho • U).vec := rfl

/-- Matrix-level linear operator matching the `K`-min gradient with fixed Gramians `(P, L)`. -/
noncomputable def kMinLinOp {N n m ncn : ℕ}
    (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn) (rho : ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  let CK := gainInter T K * Ndᵀ + gainIntra T K * Noᵀ
  (2 : ℝ) • (((R * CK * L * Nd) ⊙ interLayerMask T) +
    ((R * CK * L * No) ⊙ intraLayerMask T)) + rho • K

theorem kMinLinOp_def {N n m ncn : ℕ}
    (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn) (rho : ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    kMinLinOp L R Nd No T rho K =
      (2 : ℝ) •
          (((R * (gainInter T K * Ndᵀ + gainIntra T K * Noᵀ) * L * Nd) ⊙ interLayerMask T) +
            ((R * (gainInter T K * Ndᵀ + gainIntra T K * Noᵀ) * L * No) ⊙ intraLayerMask T)) +
        rho • K := rfl

theorem kMinLinOp_sub_rhs_eq_admmGradPhi1 {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c rho : ℝ) (U : Matrix (Fin m) (Fin n) ℝ) :
    let P := lyapunovP (N := N) wts T K tauO c
    let L := lyapunovL (N := N) plant T K tauO c
    (kMinLinOp L wts.R (ndMat N n c) (noMat N n) T rho K).vec -
        kMinRhsMu plant.B P L (ndMat N n c) (noMat N n) T rho U =
      (admmGradPhi1 (N := N) wts T K tauO c rho U).vec := by
  intro P L
  rw [kMinRhsMu_def, ← Matrix.vec_sub, Matrix.vec_inj]
  ext i j
  rw [admmGradPhi1_def, h2GradK_def, gradientG_def, tildeC_def, kMinLinOp_def]
  simp only [Matrix.sub_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply,
    Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

private theorem maskRep_hadamard_mulVec {ι : Type*} [Fintype ι] (v w : ι → ℝ)
    (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    (kMinMaskRep v ⊙ (M ⊙ (kMinMaskRep w)ᵀ)) *ᵥ x = v * (M *ᵥ (w * x)) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, kMinMaskRep,
    Matrix.transpose_apply, Matrix.of_apply, Pi.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

theorem repairedKMinSystem_eq_four_block {N n m ncn : ℕ}
    (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn) (rho : ℝ) :
    let vd := kMinMaskVecInter T
    let vo := kMinMaskVecIntra T
    let Vhd := kMinMaskRep vd
    let Vho := kMinMaskRep vo
    repairedKMinSystem L R Nd No T rho =
      Vhd ⊙ (kMinTdd L R Nd ⊙ Vhdᵀ) + Vhd ⊙ (kMinTdo L R Nd No ⊙ Vhoᵀ) +
        Vho ⊙ (kMinToo L R No ⊙ Vhoᵀ) + Vho ⊙ (kMinTod L R Nd No ⊙ Vhdᵀ) +
        rho • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) := by
  ext p q
  simp only [repairedKMinSystem, Matrix.add_apply, Matrix.hadamard_apply, Matrix.smul_apply,
    Matrix.one_apply]
  ring

theorem repairedKMinSystem_mulVec_eq_vec_kMinLinOp {N n m ncn : ℕ}
    {L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ} (hL : L.IsSymm)
    (R : Matrix (Fin m) (Fin m) ℝ) (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ)
    (T : CyberTopology n m ncn) (rho : ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    repairedKMinSystem L R Nd No T rho *ᵥ K.vec =
      (kMinLinOp L R Nd No T rho K).vec := by
  rw [repairedKMinSystem_eq_four_block]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, maskRep_hadamard_mulVec]
  have h1 : kMinTdd L R Nd *ᵥ (kMinMaskVecInter T * K.vec) =
      ((2 : ℝ) • (R * gainInter T K * (Ndᵀ * L * Nd))).vec := by
    have hT : (Ndᵀ * L * Nd)ᵀ = Ndᵀ * L * Nd := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hL.eq, Matrix.mul_assoc]
    calc kMinTdd L R Nd *ᵥ (kMinMaskVecInter T * K.vec)
        = (2 : ℝ) • (((Ndᵀ * L * Nd) ⊗ₖ R) *ᵥ (K ⊙ interLayerMask T).vec) := by
            rw [kMinTdd, Matrix.smul_mulVec, Matrix.vec_hadamard, mul_comm K.vec]
            rfl
      _ = (2 : ℝ) • (R * (K ⊙ interLayerMask T) * (Ndᵀ * L * Nd)ᵀ).vec := by
            rw [Matrix.kronecker_mulVec_vec]
      _ = ((2 : ℝ) • (R * gainInter T K * (Ndᵀ * L * Nd))).vec := by
            rw [hT, gainInter_def, Matrix.vec_smul]
  have h2 : kMinTdo L R Nd No *ᵥ (kMinMaskVecIntra T * K.vec) =
      ((2 : ℝ) • (R * gainIntra T K * (Noᵀ * L * Nd))).vec := by
    have hT : (Noᵀ * L * Nd)ᵀ = Ndᵀ * L * No := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hL.eq, Matrix.mul_assoc]
    calc kMinTdo L R Nd No *ᵥ (kMinMaskVecIntra T * K.vec)
        = (2 : ℝ) • (((Ndᵀ * L * No) ⊗ₖ R) *ᵥ (K ⊙ intraLayerMask T).vec) := by
            rw [kMinTdo, Matrix.smul_mulVec, Matrix.vec_hadamard, mul_comm K.vec]
            rfl
      _ = (2 : ℝ) • (R * (K ⊙ intraLayerMask T) * (Ndᵀ * L * No)ᵀ).vec := by
            rw [Matrix.kronecker_mulVec_vec]
      _ = ((2 : ℝ) • (R * gainIntra T K * (Noᵀ * L * Nd))).vec := by
            rw [← hT, Matrix.transpose_transpose, gainIntra_def, Matrix.vec_smul]
  have h3 : kMinToo L R No *ᵥ (kMinMaskVecIntra T * K.vec) =
      ((2 : ℝ) • (R * gainIntra T K * (Noᵀ * L * No))).vec := by
    have hT : (Noᵀ * L * No)ᵀ = Noᵀ * L * No := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hL.eq, Matrix.mul_assoc]
    calc kMinToo L R No *ᵥ (kMinMaskVecIntra T * K.vec)
        = (2 : ℝ) • (((Noᵀ * L * No) ⊗ₖ R) *ᵥ (K ⊙ intraLayerMask T).vec) := by
            rw [kMinToo, Matrix.smul_mulVec, Matrix.vec_hadamard, mul_comm K.vec]
            rfl
      _ = (2 : ℝ) • (R * (K ⊙ intraLayerMask T) * (Noᵀ * L * No)ᵀ).vec := by
            rw [Matrix.kronecker_mulVec_vec]
      _ = ((2 : ℝ) • (R * gainIntra T K * (Noᵀ * L * No))).vec := by
            rw [hT, gainIntra_def, Matrix.vec_smul]
  have h4 : kMinTod L R Nd No *ᵥ (kMinMaskVecInter T * K.vec) =
      ((2 : ℝ) • (R * gainInter T K * (Ndᵀ * L * No))).vec := by
    have hT : (Ndᵀ * L * No)ᵀ = Noᵀ * L * Nd := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hL.eq, Matrix.mul_assoc]
    calc kMinTod L R Nd No *ᵥ (kMinMaskVecInter T * K.vec)
        = (2 : ℝ) • (((Noᵀ * L * Nd) ⊗ₖ R) *ᵥ (K ⊙ interLayerMask T).vec) := by
            rw [kMinTod, Matrix.smul_mulVec, Matrix.vec_hadamard, mul_comm K.vec]
            rfl
      _ = (2 : ℝ) • (R * (K ⊙ interLayerMask T) * (Noᵀ * L * Nd)ᵀ).vec := by
            rw [Matrix.kronecker_mulVec_vec]
      _ = ((2 : ℝ) • (R * gainInter T K * (Ndᵀ * L * No))).vec := by
            rw [← hT, Matrix.transpose_transpose, gainInter_def, Matrix.vec_smul]
  rw [h1, h2, h3, h4]
  change (interLayerMask T).vec * ((2 : ℝ) • (R * gainInter T K * (Ndᵀ * L * Nd))).vec +
      (interLayerMask T).vec * ((2 : ℝ) • (R * gainIntra T K * (Noᵀ * L * Nd))).vec +
      (intraLayerMask T).vec * ((2 : ℝ) • (R * gainIntra T K * (Noᵀ * L * No))).vec +
      (intraLayerMask T).vec * ((2 : ℝ) • (R * gainInter T K * (Ndᵀ * L * No))).vec +
      (rho • K).vec =
    (kMinLinOp L R Nd No T rho K).vec
  simp only [← Matrix.vec_hadamard, ← Matrix.vec_add]
  congr 1
  ext i j
  simp only [kMinLinOp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    Matrix.add_apply, Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Equivalence between solving the vectorized `K`-min linear system and the matrix operator
equation for symmetric `L`. -/
theorem repairedKMinSystem_mulVec_eq_mu_iff {N n m ncn : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) {P L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    (hL : L.IsSymm) (R : Matrix (Fin m) (Fin m) ℝ)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn) (rho : ℝ)
    (U K : Matrix (Fin m) (Fin n) ℝ) :
    repairedKMinSystem L R Nd No T rho *ᵥ K.vec = kMinRhsMu B P L Nd No T rho U ↔
      kMinLinOp L R Nd No T rho K =
        ((2 : ℝ) • ((scriptB N B)ᵀ * P * L * Nd)) ⊙ interLayerMask T +
          ((2 : ℝ) • ((scriptB N B)ᵀ * P * L * No)) ⊙ intraLayerMask T + rho • U := by
  rw [repairedKMinSystem_mulVec_eq_vec_kMinLinOp hL R Nd No T rho K, kMinRhsMu_def]
  exact Matrix.vec_inj

/-- Symmetry of `repairedKMinSystem` whenever `L` and `R` are symmetric. -/
theorem isSymm_repairedKMinSystem {N n m ncn : ℕ}
    {L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ} (hL : L.IsSymm)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsSymm)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn) (rho : ℝ) :
    (repairedKMinSystem L R Nd No T rho).IsSymm := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  have hNdLNd : (Ndᵀ * L * Nd)ᵀ = Ndᵀ * L * Nd := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hL.eq, Matrix.mul_assoc]
  have hNoLNo : (Noᵀ * L * No)ᵀ = Noᵀ * L * No := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hL.eq, Matrix.mul_assoc]
  have hNdLNo : (Ndᵀ * L * No)ᵀ = Noᵀ * L * Nd := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hL.eq, Matrix.mul_assoc]
  have hNoLNd : (Noᵀ * L * Nd)ᵀ = Ndᵀ * L * No := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hL.eq, Matrix.mul_assoc]
  have hNdLNd_at : (Ndᵀ * L * Nd) j₂ j₁ = (Ndᵀ * L * Nd) j₁ j₂ := by
    rw [← Matrix.transpose_apply (Ndᵀ * L * Nd), hNdLNd]
  have hNoLNo_at : (Noᵀ * L * No) j₂ j₁ = (Noᵀ * L * No) j₁ j₂ := by
    rw [← Matrix.transpose_apply (Noᵀ * L * No), hNoLNo]
  have hNdLNo_at : (Ndᵀ * L * No) j₂ j₁ = (Noᵀ * L * Nd) j₁ j₂ := by
    rw [← Matrix.transpose_apply (Ndᵀ * L * No), hNdLNo]
  have hNoLNd_at : (Noᵀ * L * Nd) j₂ j₁ = (Ndᵀ * L * No) j₁ j₂ := by
    rw [← Matrix.transpose_apply (Noᵀ * L * Nd), hNoLNd]
  have hRs : R i₂ i₁ = R i₁ i₂ := by
    rw [← Matrix.transpose_apply R, hR.eq]
  have h1s : (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (j₂, i₂) (j₁, i₁) =
      (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (j₁, i₁) (j₂, i₂) := by
    simp [Matrix.one_apply, eq_comm]
  simp only [Matrix.transpose_apply, repairedKMinSystem, Matrix.add_apply, Matrix.hadamard_apply,
    Matrix.smul_apply, kMinMaskRep, Matrix.of_apply,
    kMinTdd, kMinTdo, kMinTod, kMinToo, Matrix.kroneckerMap_apply, smul_eq_mul]
  rw [hNdLNd_at, hNoLNo_at, hNdLNo_at, hNoLNd_at, hRs, h1s]
  ring

/-- Quadratic form identity for `repairedKMinSystem`:
`x^T M x = 2 \|R^{1/2} (X_d N_d^T + X_o N_o^T) L^{1/2}\|_F^2 + \rho \|x\|_2^2`. -/
theorem dotProduct_repairedKMinSystem_mulVec {N n m ncn : ℕ}
    {L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ} (hL : L.PosSemidef)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosSemidef)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn) (rho : ℝ)
    (x : Fin n × Fin m → ℝ) :
    let X : Matrix (Fin m) (Fin n) ℝ := (Matrix.vecLinearEquiv ℝ (Fin m) (Fin n)).symm x
    let Z := CFC.sqrt R * (gainInter T X * Ndᵀ + gainIntra T X * Noᵀ) * CFC.sqrt L
    x ⬝ᵥ (repairedKMinSystem L R Nd No T rho *ᵥ x) =
      2 * frobeniusNormSq Z + rho * (x ⬝ᵥ x) := by
  intro X Z
  have hXvec : X.vec = x := funext fun ⟨j, i⟩ ↦ Matrix.vecLinearEquiv_symm_apply x i j
  have hL_symm : L.IsSymm := hL.isHermitian.isSymm
  have hL_sq : CFC.sqrt L * (CFC.sqrt L)ᵀ = L := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hL
  have hLs_symm : (CFC.sqrt L)ᵀ = CFC.sqrt L :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg L)).isHermitian.isSymm
  have hL2 : CFC.sqrt L * CFC.sqrt L = L := by
    calc CFC.sqrt L * CFC.sqrt L = CFC.sqrt L * (CFC.sqrt L)ᵀ := by rw [hLs_symm]
      _ = L := hL_sq
  have hR_sq : CFC.sqrt R * (CFC.sqrt R)ᵀ = R := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hR
  have hRs_symm : (CFC.sqrt R)ᵀ = CFC.sqrt R :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R)).isHermitian.isSymm
  have hR2 : CFC.sqrt R * CFC.sqrt R = R := by
    calc CFC.sqrt R * CFC.sqrt R = CFC.sqrt R * (CFC.sqrt R)ᵀ := by rw [hRs_symm]
      _ = R := hR_sq
  set CK := gainInter T X * Ndᵀ + gainIntra T X * Noᵀ
  have hquad : (Xᵀ * ((2 : ℝ) • (((R * CK * L * Nd) ⊙ interLayerMask T) +
      ((R * CK * L * No) ⊙ intraLayerMask T)))).trace = 2 * frobeniusNormSq Z := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.trace_add]
    have htr1 : (Xᵀ * ((R * CK * L * Nd) ⊙ interLayerMask T)).trace =
        ((gainInter T X)ᵀ * (R * CK * L * Nd)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        gainInter_def, Matrix.hadamard_apply]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have htr2 : (Xᵀ * ((R * CK * L * No) ⊙ intraLayerMask T)).trace =
        ((gainIntra T X)ᵀ * (R * CK * L * No)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        gainIntra_def, Matrix.hadamard_apply]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [htr1, htr2]
    have hcyc1 : ((gainInter T X)ᵀ * (R * CK * L * Nd)).trace =
        ((R * CK * L) * (Nd * (gainInter T X)ᵀ)).trace := by
      rw [Matrix.trace_mul_comm (gainInter T X)ᵀ (R * CK * L * Nd),
        Matrix.mul_assoc (R * CK * L) Nd (gainInter T X)ᵀ]
    have hcyc2 : ((gainIntra T X)ᵀ * (R * CK * L * No)).trace =
        ((R * CK * L) * (No * (gainIntra T X)ᵀ)).trace := by
      rw [Matrix.trace_mul_comm (gainIntra T X)ᵀ (R * CK * L * No),
        Matrix.mul_assoc (R * CK * L) No (gainIntra T X)ᵀ]
    rw [hcyc1, hcyc2, ← Matrix.trace_add, ← Matrix.mul_add]
    have hCKT : Nd * (gainInter T X)ᵀ + No * (gainIntra T X)ᵀ = CKᵀ := by
      simp only [CK, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hCKT, frobeniusNormSq_eq_trace]
    have hZT : Zᵀ = CFC.sqrt L * CKᵀ * CFC.sqrt R := by
      change (CFC.sqrt R * CK * CFC.sqrt L)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hLs_symm, hRs_symm, Matrix.mul_assoc]
    rw [hZT]
    calc (R * CK * L * CKᵀ).trace
        = ((CFC.sqrt R * CFC.sqrt R) * CK * (CFC.sqrt L * CFC.sqrt L) * CKᵀ).trace := by
            rw [hR2, hL2]
      _ = (CFC.sqrt R * (CFC.sqrt R * CK * CFC.sqrt L * (CFC.sqrt L * CKᵀ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((CFC.sqrt R * CK * CFC.sqrt L * (CFC.sqrt L * CKᵀ)) * CFC.sqrt R).trace :=
            Matrix.trace_mul_comm (CFC.sqrt R) _
      _ = ((CFC.sqrt R * CK * CFC.sqrt L) * (CFC.sqrt L * CKᵀ * CFC.sqrt R)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((CFC.sqrt L * CKᵀ * CFC.sqrt R) * (CFC.sqrt R * CK * CFC.sqrt L)).trace :=
            Matrix.trace_mul_comm _ _
  calc x ⬝ᵥ (repairedKMinSystem L R Nd No T rho *ᵥ x)
      = X.vec ⬝ᵥ (repairedKMinSystem L R Nd No T rho *ᵥ X.vec) := by rw [hXvec]
    _ = X.vec ⬝ᵥ (kMinLinOp L R Nd No T rho X).vec := by
          rw [repairedKMinSystem_mulVec_eq_vec_kMinLinOp hL_symm]
    _ = (Xᵀ * kMinLinOp L R Nd No T rho X).trace := Matrix.vec_dotProduct_vec X _
    _ = (Xᵀ * ((2 : ℝ) • (((R * CK * L * Nd) ⊙ interLayerMask T) +
          ((R * CK * L * No) ⊙ intraLayerMask T)))).trace + rho * (Xᵀ * X).trace := by
          simp only [kMinLinOp, CK, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul,
            Matrix.trace_smul, smul_eq_mul]
    _ = 2 * frobeniusNormSq Z + rho * (x ⬝ᵥ x) := by
          rw [hquad, ← Matrix.vec_dotProduct_vec, hXvec]

/-- Positive definiteness of `repairedKMinSystem` whenever `L \succeq 0`, `R \succeq 0`, and
`\rho > 0`. -/
theorem posDef_repairedKMinSystem {N n m ncn : ℕ}
    {L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ} (hL : L.PosSemidef)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosSemidef)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn)
    {rho : ℝ} (hrho : 0 < rho) :
    (repairedKMinSystem L R Nd No T rho).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_repairedKMinSystem hL.isHermitian.isSymm hR.isHermitian.isSymm Nd No T rho,
    fun x hx ↦ ?_⟩
  rw [star_trivial, dotProduct_repairedKMinSystem_mulVec hL hR]
  have h1 : 0 ≤ 2 * frobeniusNormSq
      (CFC.sqrt R *
        (gainInter T ((Matrix.vecLinearEquiv ℝ (Fin m) (Fin n)).symm x) * Ndᵀ +
          gainIntra T ((Matrix.vecLinearEquiv ℝ (Fin m) (Fin n)).symm x) * Noᵀ) *
        CFC.sqrt L) :=
    mul_nonneg (by norm_num) (frobeniusNormSq_nonneg _)
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
  have hxdot : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun q _ ↦ mul_self_nonneg (x q))
    ⟨p, Finset.mem_univ p, mul_self_pos.mpr hp⟩
  have h2 : 0 < rho * (x ⬝ᵥ x) := mul_pos hrho hxdot
  linarith

/-- Invertibility of `repairedKMinSystem` whenever `L \succeq 0`, `R \succeq 0`, and
`\rho > 0`. -/
theorem isUnit_repairedKMinSystem {N n m ncn : ℕ}
    {L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ} (hL : L.PosSemidef)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosSemidef)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn)
    {rho : ℝ} (hrho : 0 < rho) :
    IsUnit (repairedKMinSystem L R Nd No T rho) := by
  set M := repairedKMinSystem L R Nd No T rho
  have hpd := posDef_repairedKMinSystem hL hR Nd No T hrho
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv0
  rw [star_trivial, hMv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Existence and uniqueness of the matrix solution `\bar{K}` to `repairedKMinSystem` for any
right-hand side `mu` when `L \succeq 0`, `R \succeq 0`, and `\rho > 0`. -/
theorem existsUnique_repairedKMin_vec_sol {N n m ncn : ℕ}
    {L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ} (hL : L.PosSemidef)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosSemidef)
    (Nd No : Matrix (DiscIdx N n) (Fin n) ℝ) (T : CyberTopology n m ncn)
    {rho : ℝ} (hrho : 0 < rho) (mu : Fin n × Fin m → ℝ) :
    ∃! Kbar : Matrix (Fin m) (Fin n) ℝ,
      repairedKMinSystem L R Nd No T rho *ᵥ Kbar.vec = mu := by
  set M := repairedKMinSystem L R Nd No T rho
  have hunit : IsUnit M := isUnit_repairedKMinSystem hL hR Nd No T hrho
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  let Kbar : Matrix (Fin m) (Fin n) ℝ := (Matrix.vecLinearEquiv ℝ (Fin m) (Fin n)).symm (M⁻¹ *ᵥ mu)
  have hKbar_vec : Kbar.vec = M⁻¹ *ᵥ mu := by
    ext ⟨j, i⟩
    exact Matrix.vecLinearEquiv_symm_apply (M⁻¹ *ᵥ mu) i j
  refine ⟨Kbar, ?_, fun K' hK' ↦ ?_⟩
  · dsimp only
    rw [hKbar_vec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · have hdiff : M *ᵥ (K' - Kbar).vec = 0 := by
      rw [Matrix.vec_sub, Matrix.mulVec_sub, hK', hKbar_vec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec, sub_self]
    have hvec_zero : (K' - Kbar).vec = 0 := by
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
        (posDef_repairedKMinSystem hL hR Nd No T hrho)).2 hne
      rw [star_trivial, hdiff, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [Matrix.vec_eq_zero_iff, sub_eq_zero] at hvec_zero
    exact hvec_zero

/-- Existence and uniqueness of the `K`-min update `\bar{K}` solving the repaired linear system at
any Hurwitz-stable iterate with `\rho > 0`. -/
theorem existsUnique_repairedKMin_sol {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c rho : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) (hrho : 0 < rho)
    (U : Matrix (Fin m) (Fin n) ℝ) :
    ∃! Kbar : Matrix (Fin m) (Fin n) ℝ,
      repairedKMinSystem (lyapunovL (N := N) plant T K tauO c) wts.R
          (ndMat N n c) (noMat N n) T rho *ᵥ Kbar.vec =
        kMinRhsMu plant.B (lyapunovP (N := N) wts T K tauO c)
          (lyapunovL (N := N) plant T K tauO c) (ndMat N n c) (noMat N n) T rho U :=
  existsUnique_repairedKMin_vec_sol (lyapunovL_spec plant T hAcl).2.2.1
    wts.R_posDef.posSemidef (ndMat N n c) (noMat N n) T hrho _

/-- Whenever `\bar{K}` solves the repaired linear system at a stabilizing iterate with nonzero
gradient, `\bar{K} - K` has strictly negative inner product with `\nabla \Phi_1(K)`. -/
theorem kMinDescent_inner_neg {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c rho : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) (hrho : 0 < rho)
    (U Kbar : Matrix (Fin m) (Fin n) ℝ)
    (hsolve : repairedKMinSystem (lyapunovL (N := N) plant T K tauO c) wts.R
        (ndMat N n c) (noMat N n) T rho *ᵥ Kbar.vec =
      kMinRhsMu plant.B (lyapunovP (N := N) wts T K tauO c)
        (lyapunovL (N := N) plant T K tauO c) (ndMat N n c) (noMat N n) T rho U)
    (hgrad : admmGradPhi1 (N := N) wts T K tauO c rho U ≠ 0) :
    ((Kbar - K)ᵀ * admmGradPhi1 (N := N) wts T K tauO c rho U).trace < 0 := by
  set L := lyapunovL (N := N) plant T K tauO c
  set P := lyapunovP (N := N) wts T K tauO c
  set M := repairedKMinSystem L wts.R (ndMat N n c) (noMat N n) T rho
  have hLspec := lyapunovL_spec plant T hAcl
  have hL_symm : L.IsSymm := hLspec.2.1
  have hL_psd : L.PosSemidef := hLspec.2.2.1
  have hM_diff :
      M *ᵥ (Kbar - K).vec = -(admmGradPhi1 (N := N) wts T K tauO c rho U).vec := by
    rw [Matrix.vec_sub, Matrix.mulVec_sub, hsolve,
      repairedKMinSystem_mulVec_eq_vec_kMinLinOp hL_symm]
    have hgrad_vec := kMinLinOp_sub_rhs_eq_admmGradPhi1 (N := N) wts T K tauO c rho U
    dsimp only at hgrad_vec
    change kMinRhsMu plant.B P L (ndMat N n c) (noMat N n) T rho U -
        (kMinLinOp L wts.R (ndMat N n c) (noMat N n) T rho K).vec =
      -(admmGradPhi1 (N := N) wts T K tauO c rho U).vec
    rw [← hgrad_vec, neg_sub]
  have hne : (Kbar - K).vec ≠ 0 := by
    intro h0
    rw [h0, Matrix.mulVec_zero, eq_comm, neg_eq_zero, Matrix.vec_eq_zero_iff] at hM_diff
    exact hgrad hM_diff
  have hpd := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (posDef_repairedKMinSystem hL_psd wts.R_posDef.posSemidef
      (ndMat N n c) (noMat N n) T hrho)).2 hne
  have htr : ((Kbar - K)ᵀ * admmGradPhi1 (N := N) wts T K tauO c rho U).trace =
      -((Kbar - K).vec ⬝ᵥ (M *ᵥ (Kbar - K).vec)) := by
    have hneg_grad : (admmGradPhi1 (N := N) wts T K tauO c rho U).vec =
        -(M *ᵥ (Kbar - K).vec) :=
      neg_eq_iff_eq_neg.mp hM_diff.symm
    rw [← Matrix.vec_dotProduct_vec, hneg_grad, dotProduct_neg]
  rw [htr]
  simpa only [star_trivial, neg_lt_zero] using hpd

/-- Combined Armijo step existence along `\bar{K} - K` for the solution `\bar{K}` of the
repaired `K`-min linear system. -/
theorem kMinDescent_armijo_exists {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c rho : ℝ}
    (hstar : InStabilitySetOpen (N := N) plant T (K, tauO, c)) (hrho : 0 < rho)
    (U Kbar : Matrix (Fin m) (Fin n) ℝ)
    (hsolve : repairedKMinSystem (lyapunovL (N := N) plant T K tauO c) wts.R
        (ndMat N n c) (noMat N n) T rho *ᵥ Kbar.vec =
      kMinRhsMu plant.B (lyapunovP (N := N) wts T K tauO c)
        (lyapunovL (N := N) plant T K tauO c) (ndMat N n c) (noMat N n) T rho U)
    (hgrad : admmGradPhi1 (N := N) wts T K tauO c rho U ≠ 0) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s ∈ Set.Ioo 0 s0,
      InStabilitySetOpen (N := N) plant T (K + s • (Kbar - K), tauO, c) ∧
        kMinObj (N := N) wts T tauO c rho U (K + s • (Kbar - K)) <
          kMinObj (N := N) wts T tauO c rho U K :=
  kMinStep_armijo_exists hN wts T hstar rho U (Kbar - K)
    (kMinDescent_inner_neg wts T hstar.2 hrho U Kbar hsolve hgrad)

end KMinVectorization

/-! ### 3. `F`-min Closed Form via Soft Thresholding -/

section FMinStep

/-- Closed-form `F`-min update via coordinatewise scalar soft thresholding
`S_{(\gamma/\rho) W_{ij}}(V_{ij})`. -/
noncomputable def fMinStep {m n : ℕ} (W V : Matrix (Fin m) (Fin n) ℝ) (gamma rho : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.softThreshold ((gamma / rho) * W i j) (V i j)

theorem fMinStep_def {m n : ℕ} (W V : Matrix (Fin m) (Fin n) ℝ) (gamma rho : ℝ) :
    fMinStep W V gamma rho =
      Matrix.of fun i j ↦ Real.softThreshold ((gamma / rho) * W i j) (V i j) := rfl

@[simp]
theorem fMinStep_apply {m n : ℕ} (W V : Matrix (Fin m) (Fin n) ℝ) (gamma rho : ℝ)
    (i : Fin m) (j : Fin n) :
    fMinStep W V gamma rho i j = Real.softThreshold ((gamma / rho) * W i j) (V i j) := rfl

/-- Exact entrywise piecewise formula for `fMinStep` when `0 \le \gamma`, `0 < \rho`, and `W` is
entrywise nonnegative. -/
theorem fMinStep_eq_piecewise {m n : ℕ} (W V : Matrix (Fin m) (Fin n) ℝ)
    {gamma rho : ℝ} (hgamma : 0 ≤ gamma) (hrho : 0 < rho)
    (hW : ∀ i j, 0 ≤ W i j) (i : Fin m) (j : Fin n) :
    fMinStep W V gamma rho i j =
      if (gamma / rho) * W i j < |V i j| then
        (1 - ((gamma / rho) * W i j) / |V i j|) * V i j
      else 0 := by
  set a := (gamma / rho) * W i j
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hgamma hrho.le) (hW i j)
  simp only [fMinStep, Matrix.of_apply]
  split_ifs with hgt
  · have hpos : 0 < |V i j| := lt_of_le_of_lt ha hgt
    rcases lt_abs.mp hgt with hv | hv
    · have hv_pos : 0 < V i j := lt_of_le_of_lt ha hv
      rw [Real.softThreshold_of_ge ha hv.le, abs_of_pos hv_pos]
      have hv0 : V i j ≠ 0 := hv_pos.ne'
      field_simp [hv0]
    · have hv_le : V i j ≤ -a := by linarith
      have hv_neg : V i j < 0 := by linarith
      rw [Real.softThreshold_of_le_neg ha hv_le, abs_of_neg hv_neg]
      have hv0 : V i j ≠ 0 := hv_neg.ne
      field_simp [hv0]
      ring
  · exact Real.softThreshold_of_abs_le (not_lt.mp hgt)

theorem fMinObj_eq_sum_proximal {m n : ℕ} (gamma : ℝ) {rho : ℝ} (hrho : rho ≠ 0)
    (W V F : Matrix (Fin m) (Fin n) ℝ) :
    fMinObj gamma rho W V F =
      ∑ i : Fin m, ∑ j : Fin n,
        rho * ((1 / 2) * (V i j - F i j) ^ 2 + ((gamma / rho) * W i j) * |F i j|) := by
  rw [fMinObj_def, weightedL1_def, frobeniusNormSq_def]
  simp only [Matrix.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : rho * ((gamma / rho) * W i j * |F i j|) = gamma * (W i j * |F i j|) := by
    field_simp [hrho]
  have h2 : rho * ((1 / 2) * (V i j - F i j) ^ 2) = (rho / 2) * (F i j - V i j) ^ 2 := by ring
  linarith

/-- Unique global optimality of `fMinStep` for `fMinObj` under `0 \le \gamma`, `0 < \rho`, and
entrywise nonnegative weights `W`. -/
theorem fMinObj_le_forall_iff_eq_fMinStep {m n : ℕ} (W V F : Matrix (Fin m) (Fin n) ℝ)
    {gamma rho : ℝ} (hgamma : 0 ≤ gamma) (hrho : 0 < rho)
    (hW : ∀ i j, 0 ≤ W i j) :
    (∀ F' : Matrix (Fin m) (Fin n) ℝ, fMinObj gamma rho W V F ≤ fMinObj gamma rho W V F') ↔
      F = fMinStep W V gamma rho := by
  constructor
  · intro hmin
    ext i j
    let F' : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun p q ↦ if p = i ∧ q = j then fMinStep W V gamma rho i j else F p q
    have hle := hmin F'
    rw [fMinObj_eq_sum_proximal gamma hrho.ne', fMinObj_eq_sum_proximal gamma hrho.ne'] at hle
    let term : Matrix (Fin m) (Fin n) ℝ → Fin m → Fin n → ℝ := fun M p q ↦
      rho * ((1 / 2) * (V p q - M p q) ^ 2 + ((gamma / rho) * W p q) * |M p q|)
    change (∑ p : Fin m, ∑ q : Fin n, term F p q) ≤ ∑ p : Fin m, ∑ q : Fin n, term F' p q at hle
    have hrest : ∀ p : Fin m, ∀ q : Fin n, (p, q) ≠ (i, j) → term F' p q = term F p q := by
      intro p q hpq
      have hnot : ¬ (p = i ∧ q = j) := fun ⟨hp, hq⟩ ↦ hpq (Prod.ext hp hq)
      simp only [term, F', Matrix.of_apply, hnot, ↓reduceIte]
    have hrow :
        ∀ p : Fin m, p ≠ i → (∑ q : Fin n, term F' p q) = ∑ q : Fin n, term F p q := by
      intro p hp
      refine Finset.sum_congr rfl fun q _ ↦ hrest p q (fun h ↦ hp (congrArg Prod.fst h))
    have hdiff_row :
        (∑ p : Fin m, ∑ q : Fin n, term F p q) - (∑ p : Fin m, ∑ q : Fin n, term F' p q) =
          term F i j - term F' i j := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i
        (fun p _ hp ↦ sub_eq_zero.mpr (hrow p hp).symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j
        (fun q _ hq ↦ sub_eq_zero.mpr (hrest i q (fun h ↦ hq (congrArg Prod.snd h))).symm)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    have hle_entry : term F i j ≤ term F' i j := by linarith
    have hF'ij : F' i j = Real.softThreshold ((gamma / rho) * W i j) (V i j) := by
      simp [F', fMinStep]
    have ha : 0 ≤ (gamma / rho) * W i j := mul_nonneg (div_nonneg hgamma hrho.le) (hW i j)
    have hdiv :
        (1 / 2) * (V i j - F i j) ^ 2 + ((gamma / rho) * W i j) * |F i j| ≤
          (1 / 2) * (V i j - Real.softThreshold ((gamma / rho) * W i j) (V i j)) ^ 2 +
            ((gamma / rho) * W i j) *
              |Real.softThreshold ((gamma / rho) * W i j) (V i j)| := by
      rw [← hF'ij]
      exact le_of_mul_le_mul_left hle_entry hrho
    exact (Real.proximal_le_iff_eq_softThreshold ha (V i j) (F i j)).mp hdiv
  · rintro rfl F'
    rw [fMinObj_eq_sum_proximal gamma hrho.ne', fMinObj_eq_sum_proximal gamma hrho.ne']
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have ha : 0 ≤ (gamma / rho) * W i j := mul_nonneg (div_nonneg hgamma hrho.le) (hW i j)
    have hpt := ((Real.proximal_le_forall_iff_eq_softThreshold ha (V i j)
      (Real.softThreshold ((gamma / rho) * W i j) (V i j))).mpr rfl) (F' i j)
    exact mul_le_mul_of_nonneg_left hpt hrho.le

/-- `fMinStep W V gamma rho` is a global minimizer of `fMinObj gamma rho W V` on `Set.univ`. -/
theorem isMinOn_fMinObj_fMinStep {m n : ℕ} (W V : Matrix (Fin m) (Fin n) ℝ)
    {gamma rho : ℝ} (hgamma : 0 ≤ gamma) (hrho : 0 < rho)
    (hW : ∀ i j, 0 ≤ W i j) :
    IsMinOn (fMinObj gamma rho W V) Set.univ (fMinStep W V gamma rho) :=
  isMinOn_univ_iff.mpr
    ((fMinObj_le_forall_iff_eq_fMinStep W V (fMinStep W V gamma rho) hgamma hrho hW).mpr rfl)

end FMinStep

end Papers.arxiv_2102_02403

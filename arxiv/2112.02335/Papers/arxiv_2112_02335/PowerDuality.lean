module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandan Kumar Sheemar, Symeon Chatzinotas,
   Dirk Slock, Eva Lagunas, Jorge Querol, "Parallel and Distributed Hybrid Beamforming for
   Multicell Millimeter Wave MIMO Full Duplex", arXiv:2112.02335 (v11),
   https://arxiv.org/abs/2112.02335. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02335.PowerWaterFilling
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Convex.QuasiconvexBisection.Bisection

/-!
# Stream Power Duality, Saddle-Point KKT, and Dual Bisection

Formalizes the power-parametrized minorized Lagrangian, minimax weak duality, saddle-point KKT
complementary slackness, positive-orthant dual convexity, unconditional finite-dimensional Slater
strong duality, and dual bisection root convergence of `arXiv:2112.02335v11` (Section IV-D
`\label{lag_min_max}` and Section IV-E eqs. (29)–(31) `\label{eqslackness}`, lines 869–885).
-/

public section

namespace Papers.arxiv_2112_02335

open Matrix BigOperators Filter Function Finset
open scoped ComplexOrder MatrixOrder

/-! ### 1. Power-parametrized Lagrangian, Slater strong duality, bisection, and KKT slackness -/

private lemma reTrace_coe_smul {n : Type*} [Fintype n] (c : ℝ) (M : Matrix n n ℂ) :
    reTrace ((c : ℂ) • M) = c * reTrace M := by
  rw [reTrace_def, reTrace_def, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private lemma inv_real_smul_posDef {d : Type*} [Fintype d] [DecidableEq d] {c : ℝ} (hc : 0 < c)
    {G : Matrix d d ℂ} (hG : G.PosDef) : ((c : ℂ) • G)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • G⁻¹ :=
  inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne',
      Complex.ofReal_one, one_smul, mul_nonsing_inv G (isUnit_iff_isUnit_det G |>.mp hG.isUnit)])

private lemma inv_le_smul_inv_of_le {d : Type*} [Fintype d] [DecidableEq d] {c : ℝ} (hc : 0 < c)
    {G R : Matrix d d ℂ} (hG : G.PosDef) (hle : (c : ℂ) • G ≤ R) :
    R⁻¹ ≤ ((c⁻¹ : ℝ) : ℂ) • G⁻¹ :=
  inv_real_smul_posDef hc hG ▸ (hG.smul (Complex.lt_def.mpr ⟨by simp [hc], by simp⟩)).inv_le_inv hle

/-- Family of uplink stream power matrices `P_{k_b} ∈ ℂ^{d_{k_b} × d_{k_b}}`. -/
abbrev ULPowerFamily (net : MulticellFDNetwork) : Type :=
  ∀ (b : Fin net.B) (k : Fin (net.U_b b)), Matrix (Fin (net.d_ul b k)) (Fin (net.d_ul b k)) ℂ

/-- Family of downlink stream power matrices `P_{j_b} ∈ ℂ^{d_{j_b} × d_{j_b}}`. -/
abbrev DLPowerFamily (net : MulticellFDNetwork) : Type :=
  ∀ (b : Fin net.B) (j : Fin (net.D_b b)), Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ

/-- Pair of uplink and downlink Lagrange multiplier families `(λ, ψ)`. -/
abbrev DualMultipliers (net : MulticellFDNetwork) : Type :=
  (∀ b : Fin net.B, Fin (net.U_b b) → ℝ) × (Fin net.B → ℝ)

/-- Joint positive-semidefiniteness of `(P_ul, P_dl)`. -/
def IsPSDPowerPair {net : MulticellFDNetwork} (P : ULPowerFamily net × DLPowerFamily net) : Prop :=
  (∀ b k, (P.1 b k).PosSemidef) ∧ (∀ b j, (P.2 b j).PosSemidef)

@[simp]
theorem isPSDPowerPair_iff {net : MulticellFDNetwork}
    (P : ULPowerFamily net × DLPowerFamily net) :
    IsPSDPowerPair P ↔ (∀ b k, (P.1 b k).PosSemidef) ∧ (∀ b j, (P.2 b j).PosSemidef) := by rfl

/-- Non-negativity of all Lagrange multipliers `(λ, ψ)`. -/
def IsNonnegDual {net : MulticellFDNetwork} (mu : DualMultipliers net) : Prop :=
  (∀ b k, 0 ≤ mu.1 b k) ∧ (∀ b, 0 ≤ mu.2 b)

@[simp]
theorem isNonnegDual_iff {net : MulticellFDNetwork} (mu : DualMultipliers net) :
    IsNonnegDual mu ↔ (∀ b k, 0 ≤ mu.1 b k) ∧ (∀ b, 0 ≤ mu.2 b) := by rfl

/-- Power-budget feasibility of stream power matrices `(P_ul, P_dl)` for fixed beamformers `bf`. -/
def IsPowerFeasiblePair {net : MulticellFDNetwork} (bf : HybridBeamformer net)
    (P : ULPowerFamily net × DLPowerFamily net) : Prop :=
  (∀ b k, reTrace (bf.U b k * P.1 b k * (bf.U b k)ᴴ) ≤ net.p_ul b k) ∧
    (∀ b, (∑ j, reTrace (bf.W b * bf.V b j * P.2 b j * (bf.V b j)ᴴ * (bf.W b)ᴴ)) ≤ net.p_bs b)

@[simp]
theorem isPowerFeasiblePair_iff {net : MulticellFDNetwork} (bf : HybridBeamformer net)
    (P : ULPowerFamily net × DLPowerFamily net) :
    IsPowerFeasiblePair bf P ↔
      (∀ b k, reTrace (bf.U b k * P.1 b k * (bf.U b k)ᴴ) ≤ net.p_ul b k) ∧
      (∀ b, (∑ j, reTrace (bf.W b * bf.V b j * P.2 b j * (bf.V b j)ᴴ * (bf.W b)ᴴ)) ≤
        net.p_bs b) := by rfl

private lemma powerAllocObj_pullback_add_smul_one {m d : Type*} [Fintype m] [DecidableEq m]
    [Fintype d] [DecidableEq d] (w : ℝ) (A0 G0 : Matrix m m ℂ) (L : Matrix m d ℂ)
    (P : Matrix d d ℂ) (c : ℝ) :
    powerAllocObj w (Lᴴ * A0 * L) (Lᴴ * (G0 + (c : ℂ) • 1) * L) P =
      powerAllocObj w (Lᴴ * A0 * L) (Lᴴ * G0 * L) P - c * reTrace (L * P * Lᴴ) := by
  rw [powerAllocObj_def, powerAllocObj_def, show reTrace ((Lᴴ * (G0 + (c : ℂ) • 1) * L) * P) =
    reTrace ((Lᴴ * G0 * L) * P) + c * reTrace (L * P * Lᴴ) by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, reTrace_add, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, reTrace_coe_smul,
        Matrix.mul_assoc Lᴴ L P, reTrace_mul_comm Lᴴ (L * P)]]; ring

private lemma reTrace_mul_nonneg {m : Type*} [Fintype m] {M Q : Matrix m m ℂ}
    (hM : M.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ reTrace (M * Q) := by
  classical
  have hsh : (CFC.sqrt Q)ᴴ = CFC.sqrt Q := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).1.eq
  rw [reTrace_def, ← hQ.trace_sqrt_mul_mul_sqrt M, ← reTrace_def]
  exact reTrace_nonneg_of_posSemidef (by nth_rw 1 [← hsh]; exact hM.conjTranspose_mul_mul_same _)

private lemma reTrace_mul_mono_left {m : Type*} [Fintype m] {M₁ M₂ Q : Matrix m m ℂ}
    (hle : M₁ ≤ M₂) (hQ : Q.PosSemidef) : reTrace (M₁ * Q) ≤ reTrace (M₂ * Q) := by
  have hnn := reTrace_mul_nonneg (Matrix.le_iff.mp hle) hQ
  rw [Matrix.sub_mul, reTrace_sub] at hnn; linarith

private lemma logReDet_mono_posDef {d : Type*} [Fintype d] [DecidableEq d] {M N : Matrix d d ℂ}
    (hM : M.PosDef) (hN : N.PosDef) (hle : M ≤ N) : logReDet M ≤ logReDet N := by
  have ht := logReDet_le_add_reTrace_inv_mul_sub' hM hN
  rw [show M - N = -(N - M) by abel, Matrix.mul_neg, reTrace_neg] at ht
  linarith [reTrace_mul_nonneg hN.inv.posSemidef (Matrix.le_iff.mp hle)]

private lemma powerAllocObj_pullback_bddAbove {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    {w : ℝ} (hw : 0 ≤ w) {A0 B0 : Matrix m m ℂ} (hA0 : A0.PosSemidef) (hB0 : B0.PosDef)
    (L : Matrix m d ℂ) : ∃ C : ℝ, ∀ P : Matrix d d ℂ, P.PosSemidef →
      powerAllocObj w (Lᴴ * A0 * L) (Lᴴ * B0 * L) P ≤ C := by
  classical
  rcases hw.eq_or_lt with rfl | hw_pos
  · exact ⟨0, fun P hP ↦ by
      rw [powerAllocObj_conj, powerAllocObj_def, zero_mul, zero_sub, neg_nonpos]
      exact reTrace_mul_nonneg hB0.posSemidef (hP.mul_mul_conjTranspose_same L)⟩
  · let A' : Matrix m m ℂ := A0 + ((w⁻¹ : ℝ) : ℂ) • B0
    have hBs := hB0.smul (Complex.lt_def.mpr ⟨by simp [hw_pos], by simp⟩ : (0 : ℂ) < (w⁻¹ : ℝ))
    have hA' : A'.PosDef := PosDef.posSemidef_add hA0 hBs
    have h_act : (activeMatrixWaterFilling w A' B0).PosSemidef := by
      simpa [activeMatrixWaterFilling_def, Matrix.le_iff, inv_inv] using inv_le_smul_inv_of_le
        (inv_pos.mpr hw_pos) hB0
        (by rw [Matrix.le_iff, show A' - _ = A0 by dsimp [A']; abel]; exact hA0)
    refine ⟨powerAllocObj w A' B0 (activeMatrixWaterFilling w A' B0), fun P hP ↦ ?_⟩
    rw [powerAllocObj_conj]; set Q := L * P * Lᴴ; have hQ := hP.mul_mul_conjTranspose_same L
    refine le_trans ?_ (powerAllocObj_le_activeMatrixWaterFilling hw_pos hA' hB0 h_act hQ)
    have hle : logReDet (1 + A0 * Q) ≤ logReDet (1 + A' * Q) := by
      rw [logReDet_def, logReDet_def, det_one_add_mul_comm A0 Q,
        det_one_add_mul_eq_det_one_add_sqrt_mul_sqrt hQ A0, det_one_add_mul_comm A' Q,
        det_one_add_mul_eq_det_one_add_sqrt_mul_sqrt hQ A', ← logReDet_def, ← logReDet_def]
      set SQ := CFC.sqrt Q
      have hSQh : SQᴴ = SQ := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).1.eq
      exact logReDet_mono_posDef
        (PosDef.one.add_posSemidef (by nth_rw 1 [← hSQh]; exact hA0.conjTranspose_mul_mul_same SQ))
        (PosDef.one.add_posSemidef
          (by nth_rw 1 [← hSQh]; exact hA'.posSemidef.conjTranspose_mul_mul_same SQ))
        (by rw [Matrix.le_iff, show (1 + SQ * A' * SQ) - (1 + SQ * A0 * SQ) =
              SQ * (((w⁻¹ : ℝ) : ℂ) • B0) * SQ by
                simp only [A', Matrix.mul_add, Matrix.add_mul]; abel]
            nth_rw 1 [← hSQh]; exact hBs.posSemidef.conjTranspose_mul_mul_same SQ)
    rw [powerAllocObj_def, powerAllocObj_def]; linarith [mul_le_mul_of_nonneg_left hle hw_pos.le]

section DualAndKKT

variable (net : MulticellFDNetwork) (Fh : CombinerFamily net) (Th : ULCovFamily net)
  (Qh : DLCovFamily net) (bf : HybridBeamformer net)

/-- Power-parametrized minorized Lagrangian `ℒ(λ, ψ, P_ul, P_dl)` for fixed `(U, V, W, F)`. -/
noncomputable def powerLagrangian (mu : DualMultipliers net) (P_ul : ULPowerFamily net)
    (P_dl : DLPowerFamily net) : ℝ :=
  ∑ b, ((∑ k,
    (powerAllocObj (net.w_ul b k) ((bf.U b k)ᴴ * sigmaUL1 net Fh Th Qh b k * bf.U b k)
      ((bf.U b k)ᴴ * sigmaUL2 net Fh Th Qh mu.1 b k * bf.U b k) (P_ul b k) +
      mu.1 b k * net.p_ul b k)) +
    (∑ j, powerAllocObj (net.w_dl b j)
      ((bf.W b * bf.V b j)ᴴ * sigmaDL1 net Th Qh b j * (bf.W b * bf.V b j))
      ((bf.W b * bf.V b j)ᴴ * sigmaDL2 net Fh Th Qh mu.2 b j * (bf.W b * bf.V b j)) (P_dl b j)) +
    mu.2 b * net.p_bs b)

theorem powerLagrangian_def (mu : DualMultipliers net) (P_ul : ULPowerFamily net)
    (P_dl : DLPowerFamily net) :
    powerLagrangian net Fh Th Qh bf mu P_ul P_dl =
      ∑ b, ((∑ k,
        (powerAllocObj (net.w_ul b k) ((bf.U b k)ᴴ * sigmaUL1 net Fh Th Qh b k * bf.U b k)
          ((bf.U b k)ᴴ * sigmaUL2 net Fh Th Qh mu.1 b k * bf.U b k) (P_ul b k) +
          mu.1 b k * net.p_ul b k)) +
        (∑ j, powerAllocObj (net.w_dl b j)
          ((bf.W b * bf.V b j)ᴴ * sigmaDL1 net Th Qh b j * (bf.W b * bf.V b j))
          ((bf.W b * bf.V b j)ᴴ * sigmaDL2 net Fh Th Qh mu.2 b j * (bf.W b * bf.V b j))
          (P_dl b j)) +
        mu.2 b * net.p_bs b) := by rfl

/-- Primal minorized stream-power objective `ℒ(0, 0, P_ul, P_dl)`. -/
noncomputable def powerPrimalObj (P_ul : ULPowerFamily net) (P_dl : DLPowerFamily net) : ℝ :=
  powerLagrangian net Fh Th Qh bf 0 P_ul P_dl

/-- Primal-plus-slack decomposition of `powerLagrangian`, exhibiting affinity in `(λ, ψ)`. -/
theorem powerLagrangian_eq_primal_add_slacks (mu : DualMultipliers net) (P_ul : ULPowerFamily net)
    (P_dl : DLPowerFamily net) :
    powerLagrangian net Fh Th Qh bf mu P_ul P_dl = powerPrimalObj net Fh Th Qh bf P_ul P_dl +
      (∑ b, ∑ k, mu.1 b k * (net.p_ul b k - reTrace (bf.U b k * P_ul b k * (bf.U b k)ᴴ))) +
      (∑ b, mu.2 b * (net.p_bs b - ∑ j,
        reTrace (bf.W b * bf.V b j * P_dl b j * (bf.V b j)ᴴ * (bf.W b)ᴴ))) := by
  have hs_ul : ∀ b k, sigmaUL2 net Fh Th Qh mu.1 b k =
      sigmaUL2 net Fh Th Qh 0 b k + (mu.1 b k : ℂ) • 1 := fun _ _ ↦ by simp [sigmaUL2_def]
  have hs_dl : ∀ b j, sigmaDL2 net Fh Th Qh mu.2 b j =
      sigmaDL2 net Fh Th Qh 0 b j + (mu.2 b : ℂ) • 1 := fun _ _ ↦ by simp [sigmaDL2_def]
  rw [powerPrimalObj, powerLagrangian, powerLagrangian]
  simp_rw [hs_ul, hs_dl, powerAllocObj_pullback_add_smul_one]
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, add_zero, conjTranspose_mul,
    Matrix.mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, mul_sub]; abel

/-- Affinity of `powerLagrangian` in the multiplier pair `mu` for fixed `(P_ul, P_dl)`. -/
theorem powerLagrangian_affine_combination (P_ul : ULPowerFamily net) (P_dl : DLPowerFamily net)
    (mu₁ mu₂ : DualMultipliers net) {a b : ℝ} (hab : a + b = 1) :
    powerLagrangian net Fh Th Qh bf (a • mu₁ + b • mu₂) P_ul P_dl =
      a * powerLagrangian net Fh Th Qh bf mu₁ P_ul P_dl +
        b * powerLagrangian net Fh Th Qh bf mu₂ P_ul P_dl := by
  simp_rw [powerLagrangian_eq_primal_add_slacks]
  have h1 : (a + b) * powerPrimalObj net Fh Th Qh bf P_ul P_dl =
      powerPrimalObj net Fh Th Qh bf P_ul P_dl := by rw [hab, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]; linarith

/-- Lagrange dual function `g(λ, ψ) = sup_{P_ul, P_dl ⪰ 0} ℒ(λ, ψ, P_ul, P_dl)`. -/
noncomputable def powerDualFn (mu : DualMultipliers net) : ℝ :=
  ⨆ P : {P : ULPowerFamily net × DLPowerFamily net // IsPSDPowerPair P},
    powerLagrangian net Fh Th Qh bf mu P.1.1 P.1.2

/-- Minimax weak duality in `EReal` for `powerLagrangian` over non-negative multipliers and PSD
stream power pairs. -/
theorem weak_duality_powerLagrangian :
    (⨆ P : {P : ULPowerFamily net × DLPowerFamily net // IsPSDPowerPair P},
      ⨅ mu : {mu : DualMultipliers net // IsNonnegDual mu},
        (powerLagrangian net Fh Th Qh bf mu.1 P.1.1 P.1.2 : EReal)) ≤
    (⨅ mu : {mu : DualMultipliers net // IsNonnegDual mu},
      ⨆ P : {P : ULPowerFamily net × DLPowerFamily net // IsPSDPowerPair P},
        (powerLagrangian net Fh Th Qh bf mu.1 P.1.1 P.1.2 : EReal)) :=
  iSup_le fun P ↦ le_iInf fun mu ↦ iInf_le_of_le mu (le_iSup_of_le P le_rfl)

/-- Saddle-point predicate for `(mu*, P*)` on `powerLagrangian`. -/
def IsPowerSaddlePoint (mu₀ : DualMultipliers net) (P₀ : ULPowerFamily net × DLPowerFamily net) :
    Prop :=
  IsNonnegDual mu₀ ∧ IsPSDPowerPair P₀ ∧
    (∀ P, IsPSDPowerPair P →
      powerLagrangian net Fh Th Qh bf mu₀ P.1 P.2 ≤
        powerLagrangian net Fh Th Qh bf mu₀ P₀.1 P₀.2) ∧
    (∀ mu, IsNonnegDual mu →
      powerLagrangian net Fh Th Qh bf mu₀ P₀.1 P₀.2 ≤
        powerLagrangian net Fh Th Qh bf mu P₀.1 P₀.2)

@[simp]
theorem isPowerSaddlePoint_iff (mu₀ : DualMultipliers net)
    (P₀ : ULPowerFamily net × DLPowerFamily net) :
    IsPowerSaddlePoint net Fh Th Qh bf mu₀ P₀ ↔
      IsNonnegDual mu₀ ∧ IsPSDPowerPair P₀ ∧
        (∀ P, IsPSDPowerPair P →
          powerLagrangian net Fh Th Qh bf mu₀ P.1 P.2 ≤
            powerLagrangian net Fh Th Qh bf mu₀ P₀.1 P₀.2) ∧
        (∀ mu, IsNonnegDual mu →
          powerLagrangian net Fh Th Qh bf mu₀ P₀.1 P₀.2 ≤
            powerLagrangian net Fh Th Qh bf mu P₀.1 P₀.2) := by rfl

/-- Saddle-point KKT characterization: feasibility, UL/DL complementary slackness, zero duality gap,
and global maximization of `powerPrimalObj` over power-feasible PSD pairs. -/
theorem saddlePoint_power_kkt_and_slackness {mu₀ : DualMultipliers net}
    {P₀ : ULPowerFamily net × DLPowerFamily net}
    (hsad : IsPowerSaddlePoint net Fh Th Qh bf mu₀ P₀) :
    IsPowerFeasiblePair bf P₀ ∧
      (∀ b, mu₀.2 b * (net.p_bs b - ∑ j,
        reTrace (bf.W b * bf.V b j * P₀.2 b j * (bf.V b j)ᴴ * (bf.W b)ᴴ)) = 0) ∧
      (∀ b k, mu₀.1 b k * (net.p_ul b k - reTrace (bf.U b k * P₀.1 b k * (bf.U b k)ᴴ)) = 0) ∧
      powerLagrangian net Fh Th Qh bf mu₀ P₀.1 P₀.2 = powerPrimalObj net Fh Th Qh bf P₀.1 P₀.2 ∧
      ∀ P, IsPSDPowerPair P → IsPowerFeasiblePair bf P →
        powerPrimalObj net Fh Th Qh bf P.1 P.2 ≤ powerPrimalObj net Fh Th Qh bf P₀.1 P₀.2 := by
  rcases hsad with ⟨⟨hlam_nn, hpsi_nn⟩, _, hmax_P, hmin_mu⟩
  let s_ul b k := net.p_ul b k - reTrace (bf.U b k * P₀.1 b k * (bf.U b k)ᴴ)
  let s_dl b := net.p_bs b - ∑ j, reTrace (bf.W b * bf.V b j * P₀.2 b j * (bf.V b j)ᴴ * (bf.W b)ᴴ)
  have hmin' : ∀ mu : DualMultipliers net, IsNonnegDual mu →
      (∑ b, ∑ k, mu₀.1 b k * s_ul b k) + (∑ b, mu₀.2 b * s_dl b) ≤
        (∑ b, ∑ k, mu.1 b k * s_ul b k) + (∑ b, mu.2 b * s_dl b) := fun mu hmu ↦ by
    have h := hmin_mu mu hmu
    rw [powerLagrangian_eq_primal_add_slacks, powerLagrangian_eq_primal_add_slacks] at h
    change _ + (∑ b, ∑ k, mu₀.1 b k * s_ul b k) + (∑ b, mu₀.2 b * s_dl b) ≤
      _ + (∑ b, ∑ k, mu.1 b k * s_ul b k) + (∑ b, mu.2 b * s_dl b) at h; linarith
  have hfeas_ul : ∀ b k, 0 ≤ s_ul b k := fun b₀ k₀ ↦ by
    let f b k := mu₀.1 b k + if h : b = b₀ then if h ▸ k = k₀ then 1 else 0 else 0
    have hle := hmin' (f, mu₀.2) (isNonnegDual_iff _ |>.mpr
      ⟨fun b k ↦ by dsimp [f]; split_ifs <;> linarith [hlam_nn b k], hpsi_nn⟩)
    have hd : (∑ b, ∑ k, f b k * s_ul b k) - (∑ b, ∑ k, mu₀.1 b k * s_ul b k) = s_ul b₀ k₀ := by
      rw [← sum_sub_distrib]; simp_rw [← sum_sub_distrib, ← sub_mul]
      rw [sum_eq_single b₀ (fun b _ hb ↦ sum_eq_zero fun k _ ↦ by simp [f, hb]) (by simp),
        sum_eq_single k₀ (fun k _ hk ↦ by simp [f, hk]) (by simp)]; simp [f]
    linarith
  have hfeas_dl : ∀ b, 0 ≤ s_dl b := fun b₀ ↦ by
    let g b := mu₀.2 b + if b = b₀ then 1 else 0
    have hle := hmin' (mu₀.1, g) (isNonnegDual_iff _ |>.mpr
      ⟨hlam_nn, fun b ↦ by dsimp [g]; split_ifs <;> linarith [hpsi_nn b]⟩)
    have hd : (∑ b, g b * s_dl b) - (∑ b, mu₀.2 b * s_dl b) = s_dl b₀ := by
      rw [← sum_sub_distrib]; simp_rw [← sub_mul]
      rw [sum_eq_single b₀ (fun b _ hb ↦ by simp [g, hb]) (by simp)]; simp [g]
    linarith
  have hle0 := hmin' 0 (isNonnegDual_iff _ |>.mpr ⟨fun _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩)
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, sum_const_zero,
    add_zero] at hle0
  have hul_nn := fun b k ↦ mul_nonneg (hlam_nn b k) (hfeas_ul b k)
  have hdl_nn := fun b ↦ mul_nonneg (hpsi_nn b) (hfeas_dl b)
  have hul_s0 : (∑ b, ∑ k, mu₀.1 b k * s_ul b k) = 0 := by
    linarith [sum_nonneg fun b (_ : b ∈ univ) ↦ sum_nonneg fun k (_ : k ∈ univ) ↦ hul_nn b k,
      sum_nonneg fun b (_ : b ∈ univ) ↦ hdl_nn b]
  have hdl_s0 : (∑ b, mu₀.2 b * s_dl b) = 0 := by
    linarith [sum_nonneg fun b (_ : b ∈ univ) ↦ hdl_nn b]
  have hval_eq : powerLagrangian net Fh Th Qh bf mu₀ P₀.1 P₀.2 =
      powerPrimalObj net Fh Th Qh bf P₀.1 P₀.2 := by
    rw [powerLagrangian_eq_primal_add_slacks]; change _ + (∑ b, ∑ k, mu₀.1 b k * s_ul b k) +
      (∑ b, mu₀.2 b * s_dl b) = _; rw [hul_s0, hdl_s0, add_zero, add_zero]
  refine ⟨isPowerFeasiblePair_iff _ _ |>.mpr ⟨fun b k ↦ sub_nonneg.mp (hfeas_ul b k),
    fun b ↦ sub_nonneg.mp (hfeas_dl b)⟩, fun b ↦ (sum_eq_zero_iff_of_nonneg fun c _ ↦
    hdl_nn c).mp hdl_s0 b (mem_univ b), fun b k ↦ (sum_eq_zero_iff_of_nonneg fun m _ ↦
    hul_nn b m).mp ((sum_eq_zero_iff_of_nonneg fun c _ ↦ sum_nonneg fun m _ ↦ hul_nn c m).mp
    hul_s0 b (mem_univ b)) k (mem_univ k), hval_eq, fun P hP_psd hP_feas ↦ ?_⟩
  obtain ⟨hPul, hPdl⟩ := isPowerFeasiblePair_iff bf P |>.mp hP_feas
  refine (le_trans ?_ (hmax_P P hP_psd)).trans_eq hval_eq; rw [powerLagrangian_eq_primal_add_slacks]
  linarith [sum_nonneg fun b (_ : b ∈ univ) ↦ sum_nonneg fun k (_ : k ∈ univ) ↦
    mul_nonneg (hlam_nn b k) (sub_nonneg.mpr (hPul b k)),
    sum_nonneg fun b (_ : b ∈ univ) ↦ mul_nonneg (hpsi_nn b) (sub_nonneg.mpr (hPdl b))]

end DualAndKKT

section PosDual

variable (net : MulticellFDNetwork) {Fh : CombinerFamily net} {Th : ULCovFamily net}
  {Qh : DLCovFamily net} (hT : ∀ b k, (Th b k).PosSemidef) (hQ : ∀ b j, (Qh b j).PosSemidef)
  (hF : ∀ c, Injective (Fh c).mulVec) (bf : HybridBeamformer net)
include hT hQ hF

/-- On the positive multiplier orthant, `powerLagrangian` is bounded above over PSD powers. -/
theorem bddAbove_powerLagrangian_of_pos {mu : DualMultipliers net} (hlam : ∀ b k, 0 < mu.1 b k)
    (hpsi : ∀ b, 0 < mu.2 b) :
    BddAbove (Set.range fun P : {P : ULPowerFamily net × DLPowerFamily net // IsPSDPowerPair P} ↦
      powerLagrangian net Fh Th Qh bf mu P.1.1 P.1.2) := by
  choose Cul hCul using fun b k ↦ powerAllocObj_pullback_bddAbove (net.w_ul_nonneg b k)
    (posSemidef_sigmaUL1 net hT hQ (hF b) k) (posDef_sigmaUL2 net hT hQ hF (hlam b k)) (bf.U b k)
  choose Cdl hCdl using fun b j ↦ powerAllocObj_pullback_bddAbove (net.w_dl_nonneg b j)
    (posSemidef_sigmaDL1 net hT hQ b j) (posDef_sigmaDL2 net hT hQ hF (hpsi b) j)
    (bf.W b * bf.V b j)
  refine ⟨∑ b, ((∑ k, (Cul b k + mu.1 b k * net.p_ul b k)) + (∑ j, Cdl b j) +
    mu.2 b * net.p_bs b), ?_⟩
  rintro _ ⟨P, rfl⟩; obtain ⟨hP_ul, hP_dl⟩ := isPSDPowerPair_iff P.1 |>.mp P.2
  exact sum_le_sum fun b _ ↦ add_le_add (add_le_add
    (sum_le_sum fun k _ ↦ add_le_add (hCul b k _ (hP_ul b k)) le_rfl)
    (sum_le_sum fun j _ ↦ hCdl b j _ (hP_dl b j))) le_rfl

/-- Convexity of the Lagrange dual function `powerDualFn` on the positive multiplier orthant. -/
theorem convexOn_powerDualFn_posOrthant :
    ConvexOn ℝ {mu : DualMultipliers net | (∀ b k, 0 < mu.1 b k) ∧ (∀ b, 0 < mu.2 b)}
      (powerDualFn net Fh Th Qh bf) := by
  have hpos : ∀ {a b x y : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → 0 < x → 0 < y → 0 < a * x + b * y := by
    intro a b x y ha hb hab hx hy; rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢; rwa [hab, one_mul]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  refine ⟨fun _ h₁ _ h₂ _ _ ha hb hab ↦ ⟨fun c k ↦ hpos ha hb hab (h₁.1 c k) (h₂.1 c k),
    fun c ↦ hpos ha hb hab (h₁.2 c) (h₂.2 c)⟩, ?_⟩
  rintro mu₁ ⟨hlam₁, hpsi₁⟩ mu₂ ⟨hlam₂, hpsi₂⟩ a b ha hb hab
  have : Nonempty {P : ULPowerFamily net × DLPowerFamily net // IsPSDPowerPair P} :=
    ⟨⟨(0, 0), isPSDPowerPair_iff _ |>.mpr ⟨fun _ _ ↦ .zero, fun _ _ ↦ .zero⟩⟩⟩
  refine ciSup_le fun P ↦ ?_
  rw [powerLagrangian_affine_combination net Fh Th Qh bf P.1.1 P.1.2 mu₁ mu₂ hab]
  exact add_le_add (mul_le_mul_of_nonneg_left
      (le_ciSup (bddAbove_powerLagrangian_of_pos net hT hQ hF bf hlam₁ hpsi₁) P) ha)
    (mul_le_mul_of_nonneg_left
      (le_ciSup (bddAbove_powerLagrangian_of_pos net hT hQ hF bf hlam₂ hpsi₂) P) hb)

/-- Concavity of the primal power-allocation objective `powerPrimalObj` on `{P | IsPSDPowerPair P}`
for fixed beamformers. -/
theorem concaveOn_powerPrimalObj :
    ConcaveOn ℝ {P : ULPowerFamily net × DLPowerFamily net | IsPSDPowerPair P}
      (fun P ↦ powerPrimalObj net Fh Th Qh bf P.1 P.2) := by
  refine ⟨fun P hP Q hQ a b ha hb hab ↦ isPSDPowerPair_iff _ |>.mpr
    ⟨fun c k ↦ ?_, fun c j ↦ ?_⟩, ?_⟩
  · change ((a : ℂ) • P.1 c k + (b : ℂ) • Q.1 c k).PosSemidef
    exact (hP.1 c k |>.smul (Complex.nonneg_iff.mpr ⟨ha, rfl⟩)).add
      (hQ.1 c k |>.smul (Complex.nonneg_iff.mpr ⟨hb, rfl⟩))
  · change ((a : ℂ) • P.2 c j + (b : ℂ) • Q.2 c j).PosSemidef
    exact (hP.2 c j |>.smul (Complex.nonneg_iff.mpr ⟨ha, rfl⟩)).add
      (hQ.2 c j |>.smul (Complex.nonneg_iff.mpr ⟨hb, rfl⟩))
  intro P hP R hR a b ha hb hab
  have hc_ul : ∀ c k, ConcaveOn ℝ {X : Matrix (Fin (net.d_ul c k)) _ ℂ | X.PosSemidef}
      (powerAllocObj (net.w_ul c k) ((bf.U c k)ᴴ * sigmaUL1 net Fh Th Qh c k * bf.U c k)
        ((bf.U c k)ᴴ * sigmaUL2 net Fh Th Qh 0 c k * bf.U c k)) := fun c k ↦
    concaveOn_powerAllocObj (net.w_ul_nonneg c k)
      ((posSemidef_sigmaUL1 net hT hQ (hF c) k).conjTranspose_mul_mul_same _) _
  have hc_dl : ∀ c j, ConcaveOn ℝ {X : Matrix (Fin (net.d_dl c j)) _ ℂ | X.PosSemidef}
      (powerAllocObj (net.w_dl c j)
        ((bf.W c * bf.V c j)ᴴ * sigmaDL1 net Th Qh c j * (bf.W c * bf.V c j))
        ((bf.W c * bf.V c j)ᴴ * sigmaDL2 net Fh Th Qh 0 c j * (bf.W c * bf.V c j))) := fun c j ↦
    concaveOn_powerAllocObj (net.w_dl_nonneg c j)
      ((posSemidef_sigmaDL1 net hT hQ c j).conjTranspose_mul_mul_same _) _
  change a * powerPrimalObj net Fh Th Qh bf P.1 P.2 +
      b * powerPrimalObj net Fh Th Qh bf R.1 R.2 ≤
    powerPrimalObj net Fh Th Qh bf (a • P + b • R).1 (a • P + b • R).2
  simp only [powerPrimalObj, powerLagrangian, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    zero_mul, add_zero, mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun c _ ↦ ?_
  have h1 : (∑ k, a * powerAllocObj (net.w_ul c k)
        ((bf.U c k)ᴴ * sigmaUL1 net Fh Th Qh c k * bf.U c k)
        ((bf.U c k)ᴴ * sigmaUL2 net Fh Th Qh 0 c k * bf.U c k) (P.1 c k)) +
      (∑ k, b * powerAllocObj (net.w_ul c k)
        ((bf.U c k)ᴴ * sigmaUL1 net Fh Th Qh c k * bf.U c k)
        ((bf.U c k)ᴴ * sigmaUL2 net Fh Th Qh 0 c k * bf.U c k) (R.1 c k)) ≤
      ∑ k, powerAllocObj (net.w_ul c k)
        ((bf.U c k)ᴴ * sigmaUL1 net Fh Th Qh c k * bf.U c k)
        ((bf.U c k)ᴴ * sigmaUL2 net Fh Th Qh 0 c k * bf.U c k) (a • P.1 c k + b • R.1 c k) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    simpa [smul_eq_mul] using (hc_ul c k).2 (hP.1 c k) (hR.1 c k) ha hb hab
  have h2 : (∑ j, a * powerAllocObj (net.w_dl c j)
        ((bf.W c * bf.V c j)ᴴ * sigmaDL1 net Th Qh c j * (bf.W c * bf.V c j))
        ((bf.W c * bf.V c j)ᴴ * sigmaDL2 net Fh Th Qh 0 c j * (bf.W c * bf.V c j)) (P.2 c j)) +
      (∑ j, b * powerAllocObj (net.w_dl c j)
        ((bf.W c * bf.V c j)ᴴ * sigmaDL1 net Th Qh c j * (bf.W c * bf.V c j))
        ((bf.W c * bf.V c j)ᴴ * sigmaDL2 net Fh Th Qh 0 c j * (bf.W c * bf.V c j)) (R.2 c j)) ≤
      ∑ j, powerAllocObj (net.w_dl c j)
        ((bf.W c * bf.V c j)ᴴ * sigmaDL1 net Th Qh c j * (bf.W c * bf.V c j))
        ((bf.W c * bf.V c j)ᴴ * sigmaDL2 net Fh Th Qh 0 c j * (bf.W c * bf.V c j))
        (a • P.2 c j + b • R.2 c j) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    simpa [smul_eq_mul] using (hc_dl c j).2 (hP.2 c j) (hR.2 c j) ha hb hab
  have hr : (a • P + b • R).1 c = fun k ↦ a • P.1 c k + b • R.1 c k := rfl
  have hr2 : (a • P + b • R).2 c = fun j ↦ a • P.2 c j + b • R.2 c j := rfl
  rw [hr, hr2]
  change ∑ x, powerAllocObj (net.w_ul c x)
        ((bf.U c x)ᴴ * sigmaUL1 net Fh Th Qh c x * bf.U c x)
        ((bf.U c x)ᴴ * sigmaUL2 net Fh Th Qh 0 c x * bf.U c x) (a • P.1 c x + b • R.1 c x) +
      ∑ x, powerAllocObj (net.w_dl c x)
        ((bf.W c * bf.V c x)ᴴ * sigmaDL1 net Th Qh c x * (bf.W c * bf.V c x))
        ((bf.W c * bf.V c x)ᴴ * sigmaDL2 net Fh Th Qh 0 c x * (bf.W c * bf.V c x))
        (a • P.2 c x + b • R.2 c x) ≥ _
  calc _ ≥ (∑ k, a * powerAllocObj (net.w_ul c k)
              ((bf.U c k)ᴴ * sigmaUL1 net Fh Th Qh c k * bf.U c k)
              ((bf.U c k)ᴴ * sigmaUL2 net Fh Th Qh 0 c k * bf.U c k) (P.1 c k) +
            ∑ k, b * powerAllocObj (net.w_ul c k)
              ((bf.U c k)ᴴ * sigmaUL1 net Fh Th Qh c k * bf.U c k)
              ((bf.U c k)ᴴ * sigmaUL2 net Fh Th Qh 0 c k * bf.U c k) (R.1 c k)) +
           (∑ j, a * powerAllocObj (net.w_dl c j)
              ((bf.W c * bf.V c j)ᴴ * sigmaDL1 net Th Qh c j * (bf.W c * bf.V c j))
              ((bf.W c * bf.V c j)ᴴ * sigmaDL2 net Fh Th Qh 0 c j * (bf.W c * bf.V c j))
              (P.2 c j) +
            ∑ j, b * powerAllocObj (net.w_dl c j)
              ((bf.W c * bf.V c j)ᴴ * sigmaDL1 net Th Qh c j * (bf.W c * bf.V c j))
              ((bf.W c * bf.V c j)ᴴ * sigmaDL2 net Fh Th Qh 0 c j * (bf.W c * bf.V c j))
              (R.2 c j)) := add_le_add h1 h2
    _ = _ := by simp only [← Finset.mul_sum]; ring

/-- Existence of a primal maximizer `P₀` of `powerPrimalObj` over `{P | IsPSDPowerPair P ∧
IsPowerFeasiblePair bf P}` when all digital columns `U_{k_b}` and `W_b V_{j_b}` are injective. -/
theorem exists_max_powerPrimalObj (hU_inj : ∀ b k, Injective (bf.U b k).mulVec)
    (hWV_inj : ∀ b j, Injective (bf.W b * bf.V b j).mulVec) :
    ∃ P₀ : ULPowerFamily net × DLPowerFamily net,
      IsPSDPowerPair P₀ ∧ IsPowerFeasiblePair bf P₀ ∧
      ∀ P, IsPSDPowerPair P → IsPowerFeasiblePair bf P →
        powerPrimalObj net Fh Th Qh bf P.1 P.2 ≤ powerPrimalObj net Fh Th Qh bf P₀.1 P₀.2 := by
  have hmax_ul : ∀ b k, ∃ P_ul_bk : Matrix (Fin (net.d_ul b k)) (Fin (net.d_ul b k)) ℂ,
      P_ul_bk.PosSemidef ∧ reTrace (bf.U b k * P_ul_bk * (bf.U b k)ᴴ) ≤ net.p_ul b k ∧
      ∀ P, P.PosSemidef → reTrace (bf.U b k * P * (bf.U b k)ᴴ) ≤ net.p_ul b k →
        powerAllocObj (net.w_ul b k) ((bf.U b k)ᴴ * sigmaUL1 net Fh Th Qh b k * bf.U b k)
          ((bf.U b k)ᴴ * sigmaUL2 net Fh Th Qh 0 b k * bf.U b k) P ≤
        powerAllocObj (net.w_ul b k) ((bf.U b k)ᴴ * sigmaUL1 net Fh Th Qh b k * bf.U b k)
          ((bf.U b k)ᴴ * sigmaUL2 net Fh Th Qh 0 b k * bf.U b k) P_ul_bk := by
    intro b k
    let G := (bf.U b k)ᴴ * bf.U b k
    have hG : G.PosDef := by
      simpa [G, Matrix.mul_one] using
        (PosDef.one : (1 : Matrix (Fin (net.M_ul b k)) (Fin (net.M_ul b k)) ℂ).PosDef
          ).conjTranspose_mul_mul_same (hU_inj b k)
    have htr_eq : ∀ P, reTrace (G * P) = reTrace (bf.U b k * P * (bf.U b k)ᴴ) := fun P ↦ by
      rw [show G * P = (bf.U b k)ᴴ * (bf.U b k * P) by simp only [G, Matrix.mul_assoc],
        reTrace_mul_comm]
    let S := {P : Matrix (Fin (net.d_ul b k)) (Fin (net.d_ul b k)) ℂ |
      P.PosSemidef ∧ reTrace (G * P) ≤ net.p_ul b k}
    have hS_comp : IsCompact S := isCompact_psd_trace_le hG (net.p_ul b k)
    have hS_ne : S.Nonempty := ⟨0, Matrix.PosSemidef.zero, by
      rw [Matrix.mul_zero, reTrace_zero]; exact net.p_ul_nonneg b k⟩
    have hcont : ContinuousOn (powerAllocObj (net.w_ul b k)
        ((bf.U b k)ᴴ * sigmaUL1 net Fh Th Qh b k * bf.U b k)
        ((bf.U b k)ᴴ * sigmaUL2 net Fh Th Qh 0 b k * bf.U b k)) S :=
      (continuousOn_powerAllocObj _
        ((posSemidef_sigmaUL1 net hT hQ (hF b) k).conjTranspose_mul_mul_same _) _).mono
        fun _ h ↦ h.1
    obtain ⟨P0, hP0_mem, hP0_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont
    exact ⟨P0, hP0_mem.1, htr_eq P0 ▸ hP0_mem.2, fun P hP hle ↦
      hP0_max ⟨hP, (htr_eq P).symm ▸ hle⟩⟩
  have hmax_dl : ∀ b : Fin net.B,
      ∃ P_dl_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ,
      (∀ j, (P_dl_b j).PosSemidef) ∧
      (∑ j, reTrace (bf.W b * bf.V b j * P_dl_b j * (bf.V b j)ᴴ * (bf.W b)ᴴ)) ≤ net.p_bs b ∧
      ∀ P : ∀ j, Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ,
        (∀ j, (P j).PosSemidef) →
        (∑ j, reTrace (bf.W b * bf.V b j * P j * (bf.V b j)ᴴ * (bf.W b)ᴴ)) ≤ net.p_bs b →
        ∑ j, powerAllocObj (net.w_dl b j)
          ((bf.W b * bf.V b j)ᴴ * sigmaDL1 net Th Qh b j * (bf.W b * bf.V b j))
          ((bf.W b * bf.V b j)ᴴ * sigmaDL2 net Fh Th Qh 0 b j * (bf.W b * bf.V b j)) (P j) ≤
        ∑ j, powerAllocObj (net.w_dl b j)
          ((bf.W b * bf.V b j)ᴴ * sigmaDL1 net Th Qh b j * (bf.W b * bf.V b j))
          ((bf.W b * bf.V b j)ᴴ * sigmaDL2 net Fh Th Qh 0 b j *
            (bf.W b * bf.V b j)) (P_dl_b j) := by
    intro b
    let G : ∀ j, Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ := fun j ↦
      (bf.W b * bf.V b j)ᴴ * (bf.W b * bf.V b j)
    have hG : ∀ j, (G j).PosDef := fun j ↦ by
      simpa [G, Matrix.mul_one] using
        (PosDef.one : (1 : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ).PosDef
          ).conjTranspose_mul_mul_same (hWV_inj b j)
    have htr_eq : ∀ j P, reTrace (G j * P) =
        reTrace (bf.W b * bf.V b j * P * (bf.V b j)ᴴ * (bf.W b)ᴴ) := fun j P ↦ by
      rw [show G j * P = (bf.W b * bf.V b j)ᴴ * ((bf.W b * bf.V b j) * P) by
        simp only [G, Matrix.mul_assoc], reTrace_mul_comm]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have htr_nn : ∀ j (P : Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ),
        P.PosSemidef → 0 ≤ reTrace (G j * P) := fun j P hP ↦
      reTrace_mul_nonneg (hG j).posSemidef hP
    let K : Set (∀ j : Fin (net.D_b b), Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ) :=
      Set.univ.pi fun j ↦ {X | X.PosSemidef ∧ reTrace (G j * X) ≤ net.p_bs b}
    have hK_comp : IsCompact K :=
      isCompact_univ_pi fun j ↦ isCompact_psd_trace_le (hG j) (net.p_bs b)
    let S := K ∩ {P | ∑ j, reTrace (G j * P j) ≤ net.p_bs b}
    have hS_closed : IsClosed {P : ∀ j, Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ |
        ∑ j, reTrace (G j * P j) ≤ net.p_bs b} := by
      refine isClosed_le ?_ continuous_const
      refine continuous_finsetSum _ fun j _ ↦ ?_
      simp only [reTrace_def, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have h_entry : ∀ r s : Fin (net.d_dl b j),
          Continuous fun P : ∀ j', Matrix (Fin (net.d_dl b j')) (Fin (net.d_dl b j')) ℂ ↦
            P j s r := fun r s ↦
        (continuous_apply r).comp ((continuous_apply s).comp (continuous_apply j))
      exact Complex.continuous_re.comp <| continuous_finsetSum _ fun r _ ↦
        continuous_finsetSum _ fun s _ ↦ continuous_const.mul (h_entry r s)
    have hS_comp : IsCompact S := hK_comp.inter_right hS_closed
    have hS_ne : S.Nonempty := ⟨0, fun j _ ↦ ⟨Matrix.PosSemidef.zero, by
      change reTrace (G j * 0) ≤ net.p_bs b
      rw [Matrix.mul_zero, reTrace_zero]; exact net.p_bs_nonneg b⟩, by
      change (∑ j : Fin (net.D_b b), reTrace (G j * 0)) ≤ net.p_bs b
      simp [net.p_bs_nonneg b]⟩
    have hcont : ContinuousOn (fun P : ∀ j, Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ ↦
        ∑ j, powerAllocObj (net.w_dl b j)
          ((bf.W b * bf.V b j)ᴴ * sigmaDL1 net Th Qh b j * (bf.W b * bf.V b j))
          ((bf.W b * bf.V b j)ᴴ * sigmaDL2 net Fh Th Qh 0 b j * (bf.W b * bf.V b j)) (P j)) S := by
      refine continuousOn_finsetSum _ fun j _ ↦ ?_
      exact (continuousOn_powerAllocObj _
        ((posSemidef_sigmaDL1 net hT hQ b j).conjTranspose_mul_mul_same _) _).comp
        (continuous_apply j).continuousOn fun P hP ↦ (hP.1 j (Set.mem_univ j)).1
    obtain ⟨P0, hP0_mem, hP0_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont
    refine ⟨P0, fun j ↦ (hP0_mem.1 j (Set.mem_univ j)).1, ?_, fun P hP_psd hP_le ↦ ?_⟩
    · simpa [htr_eq] using hP0_mem.2
    · have hP_mem : P ∈ S := by
        have hsum_le : ∑ j, reTrace (G j * P j) ≤ net.p_bs b := by simpa [htr_eq] using hP_le
        refine ⟨fun j _ ↦ ⟨hP_psd j, ?_⟩, hsum_le⟩
        exact (Finset.single_le_sum (fun j' _ ↦ htr_nn j' (P j') (hP_psd j'))
          (mem_univ j)).trans hsum_le
      exact hP0_max hP_mem
  choose P_ul hP_ul_psd hP_ul_feas hP_ul_max using hmax_ul
  choose P_dl hP_dl_psd hP_dl_feas hP_dl_max using hmax_dl
  refine ⟨(P_ul, P_dl), ⟨hP_ul_psd, hP_dl_psd⟩, ⟨hP_ul_feas, hP_dl_feas⟩, fun P hP_psd hP_feas ↦ ?_⟩
  simp only [powerPrimalObj, powerLagrangian, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    zero_mul, add_zero]
  exact sum_le_sum fun b _ ↦ add_le_add
    (sum_le_sum fun k _ ↦ hP_ul_max b k (P.1 b k) (hP_psd.1 b k) (hP_feas.1 b k))
    (hP_dl_max b (P.2 b) (hP_psd.2 b) (hP_feas.2 b))

omit hT hQ hF in
/-- Finite-dimensional Slater saddle-point existence for any concave primal objective `f` on a
convex set `S` subject to finitely many convex-affine inequality constraints `g P i ≤ 0` with a
strictly feasible point `P_sl ∈ S`. -/
theorem exists_slater_concave_saddlePoint {PType : Type*} [AddCommGroup PType] [Module ℝ PType]
    {ι : Type*} [Fintype ι] {S : Set PType} (hS_conv : Convex ℝ S)
    {f : PType → ℝ} (hf_conc : ConcaveOn ℝ S f)
    {g : PType → ι → ℝ} (hg_conv : ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ i, g (a • P₁ + b • P₂) i ≤ a * g P₁ i + b * g P₂ i)
    (hSlater : ∃ P_sl ∈ S, ∀ i, g P_sl i < 0)
    (hAttain : ∃ P₀ ∈ S, (∀ i, g P₀ i ≤ 0) ∧ ∀ P ∈ S, (∀ i, g P i ≤ 0) → f P ≤ f P₀) :
    ∃ (mu₀ : ι → ℝ) (P₀ : PType),
      (∀ i, 0 ≤ mu₀ i) ∧ P₀ ∈ S ∧ (∀ i, g P₀ i ≤ 0) ∧
      (∀ i, mu₀ i * g P₀ i = 0) ∧
      (∀ P ∈ S, f P - ∑ i, mu₀ i * g P i ≤ f P₀ - ∑ i, mu₀ i * g P₀ i) ∧
      (∀ mu : ι → ℝ, (∀ i, 0 ≤ mu i) →
        f P₀ - ∑ i, mu₀ i * g P₀ i ≤ f P₀ - ∑ i, mu i * g P₀ i) := by
  classical
  obtain ⟨P_sl, hP_sl_S, hP_sl_lt⟩ := hSlater
  obtain ⟨P₀, hP₀_S, hP₀_feas, hP₀_max⟩ := hAttain
  let f₀ : ℝ := f P₀
  let H := WithLp 2 (EuclideanSpace ℝ ι × ℝ)
  let W : Set H := {z : H | ∃ (P : PType) (u : ι → ℝ) (t : ℝ),
    P ∈ S ∧ (∀ i, g P i ≤ u i) ∧ t < f P - f₀ ∧
    z = WithLp.toLp 2 (WithLp.toLp 2 u, -t)}
  have hW_ne : W.Nonempty := ⟨WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ g P_sl i), -(f P_sl - f₀ - 1)),
    P_sl, fun i ↦ g P_sl i, f P_sl - f₀ - 1, hP_sl_S, fun _ ↦ le_rfl, by linarith, rfl⟩
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨P₁, u₁, t₁, hP₁, hu₁, ht₁, rfl⟩ _ ⟨P₂, u₂, t₂, hP₂, hu₂, ht₂, rfl⟩ a b ha hb hab
    have hP_comb := hS_conv hP₁ hP₂ ha hb hab
    have hobj := hf_conc.2 hP₁ hP₂ ha hb hab
    have ht_lt : a * t₁ + b * t₂ < f (a • P₁ + b • P₂) - f₀ := by
      have h1 : a * t₁ + b * t₂ < a * (f P₁ - f₀) + b * (f P₂ - f₀) := by
        rcases ha.eq_or_lt with rfl | ha'
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using ht₂
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht₁ ha')
            (mul_le_mul_of_nonneg_left ht₂.le hb)
      have h2 : a * (f P₁ - f₀) + b * (f P₂ - f₀) ≤ f (a • P₁ + b • P₂) - f₀ := by
        have hfab : (a + b) * f₀ = f₀ := by rw [hab, one_mul]
        simp only [smul_eq_mul] at hobj; linarith
      exact h1.trans_le h2
    refine ⟨a • P₁ + b • P₂, a • u₁ + b • u₂, a * t₁ + b * t₂, hP_comb, fun i ↦ ?_, ht_lt, ?_⟩
    · exact (hg_conv P₁ hP₁ P₂ hP₂ a b ha hb hab i).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hu₁ i) ha)
          (mul_le_mul_of_nonneg_left (hu₂ i) hb))
    · apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · exact (WithLp.equiv 2 _).injective (funext fun i ↦ by
          change a * u₁ i + b * u₂ i = a * u₁ i + b * u₂ i; rfl)
      · change a * (-t₁) + b * (-t₂) = -(a * t₁ + b * t₂); ring
  have h0_not_W : (0 : H) ∉ W := by
    rintro ⟨P, u, t, hP_S, hu, ht, heq⟩
    have huz : u = 0 := congrArg (fun z : H ↦ WithLp.ofLp (WithLp.ofLp z).1) heq.symm
    have htz : -t = 0 := congrArg (fun z : H ↦ (WithLp.ofLp z).2) heq.symm
    have hP_feas : ∀ i, g P i ≤ 0 := fun i ↦ (hu i).trans (by simp [huz])
    linarith [hP₀_max P hP_S hP_feas, ht, htz]
  obtain ⟨ξ, hξ_ne, hξ_nonneg⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_W
  let alpha : ι → ℝ := fun i ↦ WithLp.ofLp (WithLp.ofLp ξ).1 i
  let rho : ℝ := (WithLp.ofLp ξ).2
  have hinner_eval : ∀ (u : ι → ℝ) (s : ℝ),
      inner ℝ ξ (WithLp.toLp 2 (WithLp.toLp 2 u, s)) = (∑ i : ι, alpha i * u i) + rho * s :=
    fun u s ↦ by
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, RCLike.inner_apply]
      have h1 : ∀ i : ι, inner ℝ (WithLp.ofLp (WithLp.ofLp ξ).1 i)
          ((WithLp.toLp 2 u).ofLp i) = alpha i * u i :=
        fun i ↦ by rw [RCLike.inner_apply]; change ((WithLp.toLp 2 u).ofLp i) *
          (starRingEnd ℝ) (WithLp.ofLp (WithLp.ofLp ξ).1 i) = _; simp [alpha, mul_comm]
      change (∑ i : ι, inner ℝ (WithLp.ofLp (WithLp.ofLp ξ).1 i)
        ((WithLp.toLp 2 u).ofLp i)) + (starRingEnd ℝ) s * rho = _
      simp_rw [h1, starRingEnd_apply, star_trivial]; ring
  have hsep : ∀ P ∈ S, ∀ (u : ι → ℝ) (t : ℝ), (∀ i, g P i ≤ u i) → t < f P - f₀ →
      0 ≤ (∑ i : ι, alpha i * u i) - rho * t := fun P hP_S u t hu ht ↦ by
    have h := hξ_nonneg _ ⟨P, u, t, hP_S, hu, ht, rfl⟩
    rw [hinner_eval] at h; linarith
  have halpha_nn : ∀ i, 0 ≤ alpha i := fun i₀ ↦ by
    by_contra ha; push Not at ha
    let R : ℝ := |∑ i ∈ univ.erase i₀, alpha i * g P₀ i| + |rho * (-1)| + 1
    let M : ℝ := R / (-alpha i₀)
    have hM_pos : 0 < M := div_pos (by dsimp [R]; positivity) (neg_pos.mpr ha)
    let u i := if i = i₀ then M else g P₀ i
    have hu : ∀ i, g P₀ i ≤ u i := fun i ↦ by
      dsimp [u]; split_ifs with hi
      · subst hi; exact (hP₀_feas i).trans hM_pos.le
      · exact le_rfl
    have h := hsep P₀ hP₀_S u (-1) hu (by simp [f₀])
    have hsum_u : ∑ i, alpha i * u i =
        alpha i₀ * M + ∑ i ∈ univ.erase i₀, alpha i * g P₀ i := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀)]
      refine congrArg₂ (· + ·) (by simp [u]) (Finset.sum_congr rfl fun i hi ↦ ?_)
      simp [u, Finset.ne_of_mem_erase hi]
    rw [hsum_u] at h
    have hprod : alpha i₀ * M = -R := by
      have hne : -alpha i₀ ≠ 0 := (neg_pos.mpr ha).ne'
      calc alpha i₀ * (R / (-alpha i₀)) = -((-alpha i₀) * (R / (-alpha i₀))) := by ring
        _ = -R := by rw [mul_div_cancel₀ R hne]
    have habs1 := abs_le.mp (le_refl |∑ i ∈ univ.erase i₀, alpha i * g P₀ i|)
    have habs2 := abs_le.mp (le_refl |rho * (-1)|)
    rw [hprod] at h; dsimp [R] at h; linarith
  have hrho_nn : 0 ≤ rho := by
    by_contra hr; push Not at hr
    let M : ℝ := |∑ i, alpha i * g P₀ i| + 1
    have hlt : -(M / (-rho)) < f P₀ - f₀ := by
      rw [sub_self, neg_lt_zero]; exact div_pos (by dsimp [M]; positivity) (neg_pos.mpr hr)
    have h := hsep P₀ hP₀_S (g P₀) (-(M / (-rho))) (fun _ ↦ le_rfl) hlt
    have hprod : rho * (-(M / (-rho))) = M := by
      have hne : -rho ≠ 0 := (neg_pos.mpr hr).ne'
      calc rho * -(M / -rho) = -(rho * (M / -rho)) := mul_neg _ _
        _ = (-rho) * (M / -rho) := by ring
        _ = M := mul_div_cancel₀ M hne
    rw [hprod] at h
    have habs1 := abs_le.mp (le_refl |∑ i, alpha i * g P₀ i|)
    linarith
  have hrho_pos : 0 < rho := by
    refine lt_of_le_of_ne hrho_nn fun h0 ↦ ?_
    have hrho0 : rho = 0 := h0.symm
    have h := hsep P_sl hP_sl_S (g P_sl) (f P_sl - f₀ - 1) (fun _ ↦ le_rfl) (by linarith)
    rw [hrho0, zero_mul, sub_zero] at h
    have hsum_0 : ∑ i : ι, alpha i * g P_sl i = 0 := le_antisymm
      (sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (halpha_nn i) (hP_sl_lt i).le) h
    have halpha0 : ∀ i, alpha i = 0 := fun i ↦ by
      have heq := (sum_eq_zero_iff_of_nonpos fun i' _ ↦
        mul_nonpos_of_nonneg_of_nonpos (halpha_nn i') (hP_sl_lt i').le).mp hsum_0 i (mem_univ i)
      rcases mul_eq_zero.mp heq with ha | hp
      · exact ha
      · linarith [hP_sl_lt i]
    exact hξ_ne ((WithLp.equiv 2 _).injective
      (Prod.ext ((WithLp.equiv 2 _).injective (funext halpha0)) hrho0))
  let mu₀ : ι → ℝ := fun i ↦ alpha i / rho
  have hmu₀_nn : ∀ i, 0 ≤ mu₀ i := fun i ↦ div_nonneg (halpha_nn i) hrho_pos.le
  have hsep_P : ∀ P ∈ S, f P - ∑ i, mu₀ i * g P i ≤ f₀ := fun P hP_S ↦ by
    have hlim : ∀ ε : ℝ, 0 < ε → f P - ∑ i, mu₀ i * g P i ≤ f₀ + ε := fun ε hε ↦ by
      have h := hsep P hP_S (g P) (f P - f₀ - ε) (fun _ ↦ le_rfl) (by linarith)
      have hdiv := div_nonneg h hrho_pos.le
      rw [sub_div, Finset.sum_div,
        show rho * (f P - f₀ - ε) / rho = f P - f₀ - ε by
          rw [mul_div_cancel_left₀ _ hrho_pos.ne']] at hdiv
      have hsum : ∑ i, alpha i * g P i / rho = ∑ i, mu₀ i * g P i :=
        sum_congr rfl fun i _ ↦ by dsimp [mu₀]; ring
      rw [hsum] at hdiv; linarith
    by_contra hgt; push Not at hgt
    have hbad := hlim ((f P - ∑ i, mu₀ i * g P i - f₀) / 2) (by linarith)
    linarith
  have hcs_sum : ∑ i, mu₀ i * g P₀ i = 0 := by
    have hle := hsep_P P₀ hP₀_S
    have hnp := sum_nonpos fun i (_ : i ∈ univ) ↦
      mul_nonpos_of_nonneg_of_nonpos (hmu₀_nn i) (hP₀_feas i)
    linarith
  have hcs : ∀ i, mu₀ i * g P₀ i = 0 := fun i ↦
    (sum_eq_zero_iff_of_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hmu₀_nn j) (hP₀_feas j)).mp hcs_sum i (mem_univ i)
  refine ⟨mu₀, P₀, hmu₀_nn, hP₀_S, hP₀_feas, hcs, fun P hP_S ↦ ?_, fun mu hmu ↦ ?_⟩
  · rw [hcs_sum, sub_zero]; exact hsep_P P hP_S
  · rw [hcs_sum, sub_zero]
    linarith [sum_nonpos fun i (_ : i ∈ univ) ↦
      mul_nonpos_of_nonneg_of_nonpos (hmu i) (hP₀_feas i)]

/-- **Unconditional Finite-Dimensional Slater Strong Duality and Saddle-Point Existence**
(Section IV-E eqs. (29)–(31)): whenever all power budgets are strictly positive (`0 < p_ul, p_bs`)
and the digital beamformer columns `U_{k_b}` and `W_b V_{j_b}` are injective, there exists a saddle
point `(mu₀, P₀)` satisfying `IsPowerSaddlePoint`, achieving zero duality gap (`=` in `EReal`)
and KKT complementary slackness unconditionally. -/
theorem exists_isPowerSaddlePoint_and_strong_duality
    (hp_ul : ∀ b k, 0 < net.p_ul b k) (hp_bs : ∀ b, 0 < net.p_bs b)
    (hU_inj : ∀ b k, Injective (bf.U b k).mulVec)
    (hWV_inj : ∀ b j, Injective (bf.W b * bf.V b j).mulVec) :
    (∃ mu₀ P₀, IsPowerSaddlePoint net Fh Th Qh bf mu₀ P₀) ∧
      (⨆ P : {P : ULPowerFamily net × DLPowerFamily net // IsPSDPowerPair P},
        ⨅ mu : {mu : DualMultipliers net // IsNonnegDual mu},
          (powerLagrangian net Fh Th Qh bf mu.1 P.1.1 P.1.2 : EReal)) =
      (⨅ mu : {mu : DualMultipliers net // IsNonnegDual mu},
        ⨆ P : {P : ULPowerFamily net × DLPowerFamily net // IsPSDPowerPair P},
          (powerLagrangian net Fh Th Qh bf mu.1 P.1.1 P.1.2 : EReal)) := by
  let ι := ((b : Fin net.B) × Fin (net.U_b b)) ⊕ Fin net.B
  let S := {P : ULPowerFamily net × DLPowerFamily net | IsPSDPowerPair P}
  let g (P : ULPowerFamily net × DLPowerFamily net) : ι → ℝ := fun
    | .inl ⟨b, k⟩ => reTrace (bf.U b k * P.1 b k * (bf.U b k)ᴴ) - net.p_ul b k
    | .inr b => (∑ j, reTrace (bf.W b * bf.V b j * P.2 b j * (bf.V b j)ᴴ * (bf.W b)ᴴ)) -
        net.p_bs b
  have hS_conv : Convex ℝ S := (concaveOn_powerPrimalObj net hT hQ hF bf).1
  have hg_conv : ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ i, g (a • P₁ + b • P₂) i ≤ a * g P₁ i + b * g P₂ i := by
    intro P₁ _ P₂ _ a b _ _ hab i
    cases i with
    | inl e =>
      dsimp [g]
      change reTrace (bf.U e.1 e.2 * ((a : ℂ) • P₁.1 e.1 e.2 + (b : ℂ) • P₂.1 e.1 e.2) *
        (bf.U e.1 e.2)ᴴ) - net.p_ul e.1 e.2 ≤ _
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, reTrace_add, reTrace_coe_smul, reTrace_coe_smul]
      have h1 : (a + b) * net.p_ul e.1 e.2 = net.p_ul e.1 e.2 := by rw [hab, one_mul]
      linarith
    | inr c =>
      dsimp [g]
      change (∑ j, reTrace (bf.W c * bf.V c j *
          ((a : ℂ) • P₁.2 c j + (b : ℂ) • P₂.2 c j) * (bf.V c j)ᴴ * (bf.W c)ᴴ)) -
          net.p_bs c ≤ _
      have hsum : ∑ j, reTrace (bf.W c * bf.V c j *
          ((a : ℂ) • P₁.2 c j + (b : ℂ) • P₂.2 c j) * (bf.V c j)ᴴ * (bf.W c)ᴴ) =
          a * (∑ j, reTrace (bf.W c * bf.V c j * P₁.2 c j * (bf.V c j)ᴴ * (bf.W c)ᴴ)) +
          b * (∑ j, reTrace (bf.W c * bf.V c j * P₂.2 c j * (bf.V c j)ᴴ * (bf.W c)ᴴ)) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, reTrace_add,
          reTrace_coe_smul, sum_add_distrib, ← mul_sum]
      rw [hsum]
      have h1 : (a + b) * net.p_bs c = net.p_bs c := by rw [hab, one_mul]
      linarith
  have hSlater : ∃ P_sl ∈ S, ∀ i, g P_sl i < 0 := ⟨0, isPSDPowerPair_iff _ |>.mpr
    ⟨fun _ _ ↦ .zero, fun _ _ ↦ .zero⟩, fun i ↦ by cases i with
      | inl e =>
        change reTrace (bf.U e.1 e.2 * (0 : Matrix _ _ ℂ) * (bf.U e.1 e.2)ᴴ) - net.p_ul e.1 e.2 < 0
        rw [Matrix.mul_zero, Matrix.zero_mul, reTrace_zero, zero_sub, neg_lt_zero]
        exact hp_ul e.1 e.2
      | inr b =>
        change (∑ j, reTrace (bf.W b * bf.V b j * (0 : Matrix _ _ ℂ) *
          (bf.V b j)ᴴ * (bf.W b)ᴴ)) - net.p_bs b < 0
        simp [hp_bs b]⟩
  have hAttain : ∃ P₀ ∈ S, (∀ i, g P₀ i ≤ 0) ∧
      ∀ P ∈ S, (∀ i, g P i ≤ 0) →
        powerPrimalObj net Fh Th Qh bf P.1 P.2 ≤ powerPrimalObj net Fh Th Qh bf P₀.1 P₀.2 := by
    obtain ⟨P₀, hP₀_psd, hP₀_feas, hP₀_max⟩ :=
      exists_max_powerPrimalObj net hT hQ hF bf hU_inj hWV_inj
    refine ⟨P₀, hP₀_psd, fun i ↦ ?_, fun P hP_psd hP_g ↦ hP₀_max P hP_psd ?_⟩
    · cases i with
      | inl e => exact sub_nonpos.mpr (hP₀_feas.1 e.1 e.2)
      | inr b => exact sub_nonpos.mpr (hP₀_feas.2 b)
    · exact isPowerFeasiblePair_iff bf P |>.mpr
        ⟨fun b k ↦ sub_nonpos.mp (hP_g (.inl ⟨b, k⟩)),
         fun b ↦ sub_nonpos.mp (hP_g (.inr b))⟩
  obtain ⟨mu₀', P₀, hmu₀'_nn, hP₀_psd, _, _, hmax_sl, hmin_sl⟩ :=
    exists_slater_concave_saddlePoint hS_conv
      (concaveOn_powerPrimalObj net hT hQ hF bf) hg_conv hSlater hAttain
  let mu₀ : DualMultipliers net := (fun b k ↦ mu₀' (.inl ⟨b, k⟩), fun b ↦ mu₀' (.inr b))
  have hL_eq : ∀ (mu : DualMultipliers net) (P : ULPowerFamily net × DLPowerFamily net),
      powerLagrangian net Fh Th Qh bf mu P.1 P.2 =
        powerPrimalObj net Fh Th Qh bf P.1 P.2 -
          ∑ i : ι, (match i with | .inl ⟨b, k⟩ => mu.1 b k | .inr b => mu.2 b) * g P i := by
    intro mu P
    rw [powerLagrangian_eq_primal_add_slacks]
    have hsum : ∑ i : ι, (match i with | .inl ⟨b, k⟩ => mu.1 b k | .inr b => mu.2 b) * g P i =
        -(∑ b, ∑ k, mu.1 b k * (net.p_ul b k - reTrace (bf.U b k * P.1 b k * (bf.U b k)ᴴ))) -
        (∑ b, mu.2 b * (net.p_bs b - ∑ j,
          reTrace (bf.W b * bf.V b j * P.2 b j * (bf.V b j)ᴴ * (bf.W b)ᴴ))) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      have h1 : ∑ b, ∑ k, mu.1 b k * g P (.inl ⟨b, k⟩) =
          -∑ b, ∑ k, mu.1 b k * (net.p_ul b k - reTrace (bf.U b k * P.1 b k * (bf.U b k)ᴴ)) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun b _ ↦ ?_
        rw [← sum_neg_distrib]; refine sum_congr rfl fun k _ ↦ by dsimp [g]; ring
      have h2 : ∑ b, mu.2 b * g P (.inr b) =
          -∑ b, mu.2 b * (net.p_bs b - ∑ j,
            reTrace (bf.W b * bf.V b j * P.2 b j * (bf.V b j)ᴴ * (bf.W b)ᴴ)) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun b _ ↦ by dsimp [g]; ring
      rw [h1, h2]; ring
    rw [hsum]; ring
  have hmu₀_nn : IsNonnegDual mu₀ := isNonnegDual_iff _ |>.mpr
    ⟨fun b k ↦ hmu₀'_nn (.inl ⟨b, k⟩), fun b ↦ hmu₀'_nn (.inr b)⟩
  have hsum_mu₀ : ∀ P, (∑ i : ι,
      (match i with | .inl ⟨b, k⟩ => mu₀.1 b k | .inr b => mu₀.2 b) * g P i) =
      ∑ i : ι, mu₀' i * g P i := fun P ↦
    sum_congr rfl fun i _ ↦ by cases i <;> rfl
  have hsad : IsPowerSaddlePoint net Fh Th Qh bf mu₀ P₀ := by
    refine ⟨hmu₀_nn, hP₀_psd, fun P hP_psd ↦ ?_, fun mu hmu_nn ↦ ?_⟩
    · rw [hL_eq mu₀ P, hL_eq mu₀ P₀, hsum_mu₀ P, hsum_mu₀ P₀]
      exact hmax_sl P hP_psd
    · rw [hL_eq mu₀ P₀, hL_eq mu P₀, hsum_mu₀ P₀]
      exact hmin_sl (fun | .inl ⟨b, k⟩ => mu.1 b k | .inr b => mu.2 b) fun i ↦ by
        cases i with
        | inl e => exact hmu_nn.1 e.1 e.2
        | inr b => exact hmu_nn.2 b
  refine ⟨⟨mu₀, P₀, hsad⟩, le_antisymm (weak_duality_powerLagrangian net Fh Th Qh bf) ?_⟩
  rcases hsad with ⟨_, _, hmaxP, hminMu⟩
  have hleft : (powerLagrangian net Fh Th Qh bf mu₀ P₀.1 P₀.2 : EReal) ≤
      ⨆ P : {P : ULPowerFamily net × DLPowerFamily net // IsPSDPowerPair P},
        ⨅ mu : {mu : DualMultipliers net // IsNonnegDual mu},
          (powerLagrangian net Fh Th Qh bf mu.1 P.1.1 P.1.2 : EReal) :=
    le_iSup_of_le ⟨P₀, hP₀_psd⟩ (le_iInf fun mu ↦ EReal.coe_le_coe_iff.mpr (hminMu mu.1 mu.2))
  have hright : (⨅ mu : {mu : DualMultipliers net // IsNonnegDual mu},
      ⨆ P : {P : ULPowerFamily net × DLPowerFamily net // IsPSDPowerPair P},
        (powerLagrangian net Fh Th Qh bf mu.1 P.1.1 P.1.2 : EReal)) ≤
      (powerLagrangian net Fh Th Qh bf mu₀ P₀.1 P₀.2 : EReal) :=
    iInf_le_of_le ⟨mu₀, hmu₀_nn⟩ (iSup_le fun P ↦ EReal.coe_le_coe_iff.mpr (hmaxP P.1 P.2))
  exact hright.trans hleft

end PosDual

/-! ### 4. Bisection algorithm, root convergence, and eigenmode saddle-point construction -/

open PaperLib

/-- Single bisection step for a decreasing constraint-excess function `f : ℝ → ℝ`, reusing
`Optimization.bisectionStep` on the feasibility predicate `fun z ↦ f z ≤ 0`. -/
noncomputable def bisectionStep (f : ℝ → ℝ) (lo hi : ℝ) : ℝ × ℝ :=
  Optimization.bisectionStep (fun z ↦ f z ≤ 0) (lo, hi)

/-- Iterated bisection bracket `(lo_n, hi_n)` starting from `(lo, hi)`, reusing
`Optimization.bisectionIter`. -/
noncomputable def bisectionIter (f : ℝ → ℝ) (lo hi : ℝ) (n : ℕ) : ℝ × ℝ :=
  Optimization.bisectionIter (fun z ↦ f z ≤ 0) lo hi n

theorem bisectionIter_def (f : ℝ → ℝ) (lo hi : ℝ) (n : ℕ) :
    bisectionIter f lo hi n = Optimization.bisectionIter (fun z ↦ f z ≤ 0) lo hi n := by rfl

/-- Exact interval-width halving `(hi_n - lo_n) = (hi - lo) / 2 ^ n` of `bisectionIter`. -/
theorem bisectionIter_width (f : ℝ → ℝ) (lo hi : ℝ) (n : ℕ) :
    (bisectionIter f lo hi n).2 - (bisectionIter f lo hi n).1 = (hi - lo) / (2 : ℝ) ^ n := by
  rw [bisectionIter_def]
  exact Optimization.bisectionIter_width (fun z ↦ f z ≤ 0) lo hi n

/-- Sign-bracket preservation of `bisectionIter`: if `0 < f lo` and `f hi ≤ 0`, both hold at `n`. -/
theorem bisectionIter_sign_invariant (f : ℝ → ℝ) {lo hi : ℝ} (hlo : 0 < f lo) (hhi : f hi ≤ 0)
    (n : ℕ) : 0 < f (bisectionIter f lo hi n).1 ∧ f (bisectionIter f lo hi n).2 ≤ 0 := by
  induction n with
  | zero =>
    rw [bisectionIter_def, Optimization.bisectionIter_zero]
    exact ⟨hlo, hhi⟩
  | succ n ih =>
    rw [bisectionIter_def, Optimization.bisectionIter_succ]
    set lu := Optimization.bisectionIter (fun z ↦ f z ≤ 0) lo hi n
    have hih : 0 < f lu.1 ∧ f lu.2 ≤ 0 := by simpa [bisectionIter_def, lu] using ih
    by_cases h : f ((lu.1 + lu.2) / 2) ≤ 0
    · rw [Optimization.bisectionStep_of_pos h]
      exact ⟨hih.1, h⟩
    · rw [Optimization.bisectionStep_of_neg h]
      exact ⟨lt_of_not_ge h, hih.2⟩

private lemma bisectionIter_bounds (f : ℝ → ℝ) {lo hi : ℝ} (hle : lo ≤ hi) (n : ℕ) :
    lo ≤ (bisectionIter f lo hi n).1 ∧ (bisectionIter f lo hi n).1 ≤ (bisectionIter f lo hi n).2 ∧
      (bisectionIter f lo hi n).2 ≤ hi := by
  have h1 : lo ≤ (bisectionIter f lo hi n).1 := by
    rw [bisectionIter_def]
    simpa [Optimization.bisectionIter_zero] using
      (Optimization.bisectionIter_fst_mono (fun z ↦ f z ≤ 0) hle) (Nat.zero_le n)
  have h2 : (bisectionIter f lo hi n).1 ≤ (bisectionIter f lo hi n).2 := by
    rw [bisectionIter_def]
    exact Optimization.bisectionIter_fst_le_snd (fun z ↦ f z ≤ 0) hle n
  have h3 : (bisectionIter f lo hi n).2 ≤ hi := by
    rw [bisectionIter_def]
    simpa [Optimization.bisectionIter_zero] using
      (Optimization.bisectionIter_snd_anti (fun z ↦ f z ≤ 0) hle) (Nat.zero_le n)
  exact ⟨h1, h2, h3⟩

/-- Convergence of `bisectionIter` to a common root `mu* ∈ [lo, hi]` for continuous `f`. -/
theorem bisectionIter_tendsto_root (f : ℝ → ℝ) {lo hi : ℝ} (hle : lo ≤ hi) (hlo : 0 < f lo)
    (hhi : f hi ≤ 0) (hf : ContinuousOn f (Set.Icc lo hi)) :
    ∃ mu_star ∈ Set.Icc lo hi,
      Tendsto (fun n ↦ (bisectionIter f lo hi n).1) atTop (nhds mu_star) ∧
      Tendsto (fun n ↦ (bisectionIter f lo hi n).2) atTop (nhds mu_star) ∧ f mu_star = 0 := by
  let lo_n n := (bisectionIter f lo hi n).1; let hi_n n := (bisectionIter f lo hi n).2
  let bnd := bisectionIter_bounds f hle
  have hmono : Monotone lo_n := by
    simpa only [lo_n, bisectionIter_def] using
      Optimization.bisectionIter_fst_mono (fun z ↦ f z ≤ 0) hle
  have hbdd : BddAbove (Set.range lo_n) :=
    ⟨hi, by rintro _ ⟨n, rfl⟩; exact (bnd n).2.1.trans (bnd n).2.2⟩
  let mu_star := ⨆ n, lo_n n; have ht₁ := tendsto_atTop_ciSup hmono hbdd
  have hmem : mu_star ∈ Set.Icc lo hi :=
    ⟨(bnd 0).1.trans (le_ciSup hbdd 0), ciSup_le fun n ↦ (bnd n).2.1.trans (bnd n).2.2⟩
  have hpow0 : Tendsto (fun n : ℕ ↦ (hi - lo) * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      |>.const_mul (hi - lo))
  have ht₂ : Tendsto hi_n atTop (nhds mu_star) := by
    rw [show hi_n = fun n ↦ lo_n n + (hi - lo) * (1 / 2 : ℝ) ^ n by
      ext n; linarith [bisectionIter_width f lo hi n,
        show (hi - lo) / (2 : ℝ) ^ n = (hi - lo) * (1 / 2 : ℝ) ^ n by rw [one_div, inv_pow]; ring]]
    simpa using ht₁.add hpow0
  have hlim : ∀ {s : ℕ → ℝ}, Tendsto s atTop (nhds mu_star) → (∀ n, s n ∈ Set.Icc lo hi) →
      Tendsto (f ∘ s) atTop (nhds (f mu_star)) := fun ht hs ↦
    (hf.continuousWithinAt hmem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall hs))
  exact ⟨mu_star, hmem, ht₁, ht₂, le_antisymm
    (le_of_tendsto (hlim ht₂ fun n ↦ ⟨(bnd n).1.trans (bnd n).2.1, (bnd n).2.2⟩)
      (Eventually.of_forall fun n ↦ (bisectionIter_sign_invariant f hlo hhi n).2))
    (ge_of_tendsto (hlim ht₁ fun n ↦ ⟨(bnd n).1, (bnd n).2.1.trans (bnd n).2.2⟩)
      (Eventually.of_forall fun n ↦ (bisectionIter_sign_invariant f hlo hhi n).1.le))⟩

/-- Continuity of `mu ↦ waterFillingTotalPower w a g mu` on `[lo, hi]` for `0 < lo` and `g ≥ 0`. -/
lemma continuousOn_waterFillingTotalPower {d : Type*} [Fintype d] (w : ℝ) (a : d → ℝ)
    {g : d → ℝ} (hg : ∀ r, 0 ≤ g r) {lo hi : ℝ} (hlo_pos : 0 < lo) :
    ContinuousOn (waterFillingTotalPower w a g) (Set.Icc lo hi) := by
  classical
  have hfn : waterFillingTotalPower w a g = fun mu ↦
      ∑ r, if 0 < a r ∧ 0 < g r + mu then max 0 (w / (g r + mu) - (a r)⁻¹) else 0 :=
    funext (waterFillingTotalPower_def w a g)
  rw [hfn]
  refine continuousOn_finsetSum _ fun r _ ↦ ?_
  by_cases har : 0 < a r
  · have hden : ∀ x ∈ Set.Icc lo hi, g r + x ≠ 0 := fun x hx ↦
      (add_pos_of_nonneg_of_pos (hg r) (hlo_pos.trans_le hx.1)).ne'
    have heq : Set.EqOn
        (fun x ↦ if 0 < a r ∧ 0 < g r + x then max 0 (w / (g r + x) - (a r)⁻¹) else 0)
        (fun x ↦ max 0 (w / (g r + x) - (a r)⁻¹)) (Set.Icc lo hi) := fun x hx ↦ by
      simp [har, add_pos_of_nonneg_of_pos (hg r) (hlo_pos.trans_le hx.1)]
    exact ContinuousOn.congr (continuousOn_const.sup
      ((continuousOn_const.div (continuousOn_const.add continuousOn_id) hden).sub
        continuousOn_const)) heq
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ by simp [har]

end Papers.arxiv_2112_02335

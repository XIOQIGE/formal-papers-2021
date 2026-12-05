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

public import Papers.arxiv_2112_02335.PowerDuality
public import Papers.arxiv_2112_02335.Minorization
public import Papers.arxiv_2112_02335.DigitalAndAnalogBeamforming
public import Mathlib.Topology.Order.MonotoneConvergence
public import TauCeti.Analysis.Matrix.PosSemidef.Basic
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Power Water-Filling Saddle Point, Dual Bisection, and MM Convergence

Connects diagonal/eigenmode water-filling and bisection root convergence (`PowerDuality.lean`)
with saddle-point KKT optimality (`IsPowerSaddlePoint`, `saddlePoint_power_kkt_and_slackness`)
and proves Minorization-Maximization (MM) monotonicity, the network-only uniform WSR upper bound
`wsrUniformUpperBound`, asymptotic MM convergence (`mm_converges_globalWSR`), concrete
`dcGlobalMinorizer` MM convergence (`dcGlobalMinorizer_mm_converges`), and the terminal
phase-quantization drop witness (`erratum_post_quantization_wsr_drop`) of `arXiv:2112.02335v11`
(Section IV-D `\label{pow_alloc}`; Algorithm 1
`\label{alg_1}`; Section IV-E `\label{eqWSR2}`).
-/

public section
namespace Papers.arxiv_2112_02335
open Matrix BigOperators Filter Function Finset
open scoped ComplexOrder MatrixOrder

/-! ### 1. Eigenmode water-filling saddle point and KKT optimality via bisection -/

private lemma reTrace_coe_smul_pc {n : Type*} [Fintype n] (c : ℝ) (M : Matrix n n ℂ) :
    reTrace ((c : ℂ) • M) = c * reTrace M := by
  rw [reTrace_def, reTrace_def, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private lemma inv_real_smul_posDef_pc {d : Type*} [Fintype d] [DecidableEq d] {c : ℝ}
    (hc : 0 < c) {G : Matrix d d ℂ} (hG : G.PosDef) :
    ((c : ℂ) • G)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • G⁻¹ :=
  inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne',
      Complex.ofReal_one, one_smul, mul_nonsing_inv G (isUnit_iff_isUnit_det G |>.mp hG.isUnit)])

private lemma inv_le_smul_inv_of_le_pc {d : Type*} [Fintype d] [DecidableEq d] {c : ℝ}
    (hc : 0 < c) {G R : Matrix d d ℂ} (hG : G.PosDef) (hle : (c : ℂ) • G ≤ R) :
    R⁻¹ ≤ ((c⁻¹ : ℝ) : ℂ) • G⁻¹ :=
  inv_real_smul_posDef_pc hc hG ▸
    (hG.smul (Complex.lt_def.mpr ⟨by simp [hc], by simp⟩)).inv_le_inv hle

private lemma reTrace_mul_nonneg_pc {m : Type*} [Fintype m] {M Q : Matrix m m ℂ}
    (hM : M.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ reTrace (M * Q) := by
  classical
  have hsh : (CFC.sqrt Q)ᴴ = CFC.sqrt Q := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).1.eq
  rw [reTrace_def, ← hQ.trace_sqrt_mul_mul_sqrt M, ← reTrace_def]
  exact reTrace_nonneg_of_posSemidef (by nth_rw 1 [← hsh]; exact hM.conjTranspose_mul_mul_same _)

private lemma reTrace_mul_mono_left_pc {m : Type*} [Fintype m] {M₁ M₂ Q : Matrix m m ℂ}
    (hle : M₁ ≤ M₂) (hQ : Q.PosSemidef) : reTrace (M₁ * Q) ≤ reTrace (M₂ * Q) := by
  have hnn := reTrace_mul_nonneg_pc (Matrix.le_iff.mp hle) hQ
  rw [Matrix.sub_mul, reTrace_sub] at hnn; linarith

/-- Explicit saddle-point construction tying diagonalized water-filling `diagWaterFilling` and
dual bisection (`bisectionIter_tendsto_root`) directly to `IsPowerSaddlePoint`, exact primal-budget
satisfaction, and KKT complementary slackness (`saddlePoint_power_kkt_and_slackness`) when the
effective channels `(bf.U b k)ᴴ Σ^1 bf.U b k`, `(bf.U b k)ᴴ Σ^2 bf.U b k` (and DL counterparts)
diagonalize on unit-norm orthogonal beamformer bases (`(bf.U b k)ᴴ bf.U b k = 1`, etc.). -/
theorem diagWaterFilling_bisection_saddlePoint (net : MulticellFDNetwork)
    (Fh : CombinerFamily net) (Th : ULCovFamily net) (Qh : DLCovFamily net)
    (bf : HybridBeamformer net)
    (hU_iso : ∀ b k, (bf.U b k)ᴴ * bf.U b k = 1)
    (hWV_iso : ∀ b j, (bf.W b * bf.V b j)ᴴ * (bf.W b * bf.V b j) = 1)
    {a_ul g_ul : ∀ b : Fin net.B, ∀ k : Fin (net.U_b b), Fin (net.d_ul b k) → ℝ}
    (ha_ul : ∀ b k r, 0 ≤ a_ul b k r) (hg_ul : ∀ b k r, 0 ≤ g_ul b k r)
    (hSigUL1 : ∀ b k, (bf.U b k)ᴴ * sigmaUL1 net Fh Th Qh b k * bf.U b k =
      Matrix.diagonal fun r ↦ (a_ul b k r : ℂ))
    (hSigUL2 : ∀ b k, (bf.U b k)ᴴ * sigmaUL2 net Fh Th Qh 0 b k * bf.U b k =
      Matrix.diagonal fun r ↦ (g_ul b k r : ℂ))
    {a_dl g_dl : ∀ b : Fin net.B, ∀ j : Fin (net.D_b b), Fin (net.d_dl b j) → ℝ}
    (ha_dl : ∀ b j r, 0 ≤ a_dl b j r) (hg_dl : ∀ b j r, 0 ≤ g_dl b j r)
    (hSigDL1 : ∀ b j, (bf.W b * bf.V b j)ᴴ * sigmaDL1 net Th Qh b j * (bf.W b * bf.V b j) =
      Matrix.diagonal fun r ↦ (a_dl b j r : ℂ))
    (hSigDL2 : ∀ b j, (bf.W b * bf.V b j)ᴴ * sigmaDL2 net Fh Th Qh 0 b j * (bf.W b * bf.V b j) =
      Matrix.diagonal fun r ↦ (g_dl b j r : ℂ))
    {lo_ul hi_ul : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ}
    (hlo_ul_pos : ∀ b k, 0 < lo_ul b k) (hle_ul : ∀ b k, lo_ul b k ≤ hi_ul b k)
    (hlo_ul : ∀ b k, 0 < waterFillingTotalPower (net.w_ul b k) (a_ul b k) (g_ul b k) (lo_ul b k) -
      net.p_ul b k)
    (hhi_ul : ∀ b k, waterFillingTotalPower (net.w_ul b k) (a_ul b k) (g_ul b k) (hi_ul b k) -
      net.p_ul b k ≤ 0)
    {lo_dl hi_dl : Fin net.B → ℝ}
    (hlo_dl_pos : ∀ b, 0 < lo_dl b) (hle_dl : ∀ b, lo_dl b ≤ hi_dl b)
    (hlo_dl : ∀ b, 0 < (∑ j, waterFillingTotalPower (net.w_dl b j) (a_dl b j) (g_dl b j)
      (lo_dl b)) - net.p_bs b)
    (hhi_dl : ∀ b, (∑ j, waterFillingTotalPower (net.w_dl b j) (a_dl b j) (g_dl b j)
      (hi_dl b)) - net.p_bs b ≤ 0) :
    ∃ (mu_star : DualMultipliers net) (P_star : ULPowerFamily net × DLPowerFamily net),
      (∀ b k, mu_star.1 b k ∈ Set.Icc (lo_ul b k) (hi_ul b k) ∧
        Tendsto (fun n ↦ (bisectionIter (fun x ↦ waterFillingTotalPower (net.w_ul b k)
          (a_ul b k) (g_ul b k) x - net.p_ul b k) (lo_ul b k) (hi_ul b k) n).1)
          atTop (nhds (mu_star.1 b k)) ∧
        P_star.1 b k = diagWaterFilling (net.w_ul b k) (a_ul b k)
          (fun r ↦ g_ul b k r + mu_star.1 b k)) ∧
      (∀ b, mu_star.2 b ∈ Set.Icc (lo_dl b) (hi_dl b) ∧
        Tendsto (fun n ↦ (bisectionIter (fun x ↦ (∑ j, waterFillingTotalPower (net.w_dl b j)
          (a_dl b j) (g_dl b j) x) - net.p_bs b) (lo_dl b) (hi_dl b) n).1)
          atTop (nhds (mu_star.2 b)) ∧
        ∀ j, P_star.2 b j = diagWaterFilling (net.w_dl b j) (a_dl b j)
          (fun r ↦ g_dl b j r + mu_star.2 b)) ∧
      IsPowerSaddlePoint net Fh Th Qh bf mu_star P_star ∧
      IsPowerFeasiblePair bf P_star ∧
      (∀ P, IsPSDPowerPair P → IsPowerFeasiblePair bf P →
        powerPrimalObj net Fh Th Qh bf P.1 P.2 ≤
          powerPrimalObj net Fh Th Qh bf P_star.1 P_star.2) := by
  have hroot_ul : ∀ b k, ∃ lam_star ∈ Set.Icc (lo_ul b k) (hi_ul b k),
      Tendsto (fun n ↦ (bisectionIter (fun x ↦ waterFillingTotalPower (net.w_ul b k)
        (a_ul b k) (g_ul b k) x - net.p_ul b k) (lo_ul b k) (hi_ul b k) n).1)
        atTop (nhds lam_star) ∧
      waterFillingTotalPower (net.w_ul b k) (a_ul b k) (g_ul b k) lam_star - net.p_ul b k = 0 :=
    fun b k ↦ by
      have hcont : ContinuousOn (fun x ↦ waterFillingTotalPower (net.w_ul b k) (a_ul b k)
          (g_ul b k) x - net.p_ul b k) (Set.Icc (lo_ul b k) (hi_ul b k)) :=
        (continuousOn_waterFillingTotalPower (net.w_ul b k) (a_ul b k) (hg_ul b k)
          (hlo_ul_pos b k)).sub continuousOn_const
      obtain ⟨lam_star, hmem, ht₁, _, hroot⟩ := bisectionIter_tendsto_root _ (hle_ul b k)
        (hlo_ul b k) (hhi_ul b k) hcont
      exact ⟨lam_star, hmem, ht₁, hroot⟩
  have hroot_dl : ∀ b, ∃ psi_star ∈ Set.Icc (lo_dl b) (hi_dl b),
      Tendsto (fun n ↦ (bisectionIter (fun x ↦ (∑ j, waterFillingTotalPower (net.w_dl b j)
        (a_dl b j) (g_dl b j) x) - net.p_bs b) (lo_dl b) (hi_dl b) n).1)
        atTop (nhds psi_star) ∧
      (∑ j, waterFillingTotalPower (net.w_dl b j) (a_dl b j) (g_dl b j) psi_star) -
        net.p_bs b = 0 :=
    fun b ↦ by
      have hcont : ContinuousOn (fun x ↦ (∑ j, waterFillingTotalPower (net.w_dl b j) (a_dl b j)
          (g_dl b j) x) - net.p_bs b) (Set.Icc (lo_dl b) (hi_dl b)) := by
        refine (ContinuousOn.sub ?_ continuousOn_const)
        classical
        induction (Finset.univ : Finset (Fin (net.D_b b))) using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert j s hj ih =>
          have hs : (fun x ↦ ∑ j' ∈ insert j s,
              waterFillingTotalPower (net.w_dl b j') (a_dl b j') (g_dl b j') x) =
              fun x ↦ waterFillingTotalPower (net.w_dl b j) (a_dl b j) (g_dl b j) x +
                ∑ j' ∈ s, waterFillingTotalPower (net.w_dl b j') (a_dl b j') (g_dl b j') x := by
            ext x; exact Finset.sum_insert hj
          rw [hs]
          exact (continuousOn_waterFillingTotalPower (net.w_dl b j) (a_dl b j) (hg_dl b j)
            (hlo_dl_pos b)).add ih
      obtain ⟨psi_star, hmem, ht₁, _, hroot⟩ := bisectionIter_tendsto_root _ (hle_dl b)
        (hlo_dl b) (hhi_dl b) hcont
      exact ⟨psi_star, hmem, ht₁, hroot⟩
  choose lam_star hlam_mem hlam_lim hlam_root using hroot_ul
  choose psi_star hpsi_mem hpsi_lim hpsi_root using hroot_dl
  let mu_star : DualMultipliers net := (lam_star, psi_star)
  let P_star : ULPowerFamily net × DLPowerFamily net :=
    (fun b k ↦ diagWaterFilling (net.w_ul b k) (a_ul b k) (fun r ↦ g_ul b k r + lam_star b k),
     fun b j ↦ diagWaterFilling (net.w_dl b j) (a_dl b j) (fun r ↦ g_dl b j r + psi_star b))
  have hlam_pos : ∀ b k, 0 < lam_star b k := fun b k ↦ (hlo_ul_pos b k).trans_le (hlam_mem b k).1
  have hpsi_pos : ∀ b, 0 < psi_star b := fun b ↦ (hlo_dl_pos b).trans_le (hpsi_mem b).1
  have hmu_nn : IsNonnegDual mu_star :=
    isNonnegDual_iff _ |>.mpr ⟨fun b k ↦ (hlam_pos b k).le, fun b ↦ (hpsi_pos b).le⟩
  have hP_psd : IsPSDPowerPair P_star :=
    isPSDPowerPair_iff _ |>.mpr ⟨fun _ _ ↦ posSemidef_diagWaterFilling _ _ _,
      fun _ _ ↦ posSemidef_diagWaterFilling _ _ _⟩
  have htr_ul : ∀ b k X, reTrace (bf.U b k * X * (bf.U b k)ᴴ) = reTrace X := fun b k X ↦ by
    rw [reTrace_mul_comm (bf.U b k * X) (bf.U b k)ᴴ, ← Matrix.mul_assoc, hU_iso b k,
      Matrix.one_mul]
  have htr_dl : ∀ b j X,
      reTrace (bf.W b * bf.V b j * X * (bf.V b j)ᴴ * (bf.W b)ᴴ) = reTrace X := fun b j X ↦ by
    rw [show bf.W b * bf.V b j * X * (bf.V b j)ᴴ * (bf.W b)ᴴ =
        (bf.W b * bf.V b j * X) * (bf.W b * bf.V b j)ᴴ by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc],
      reTrace_mul_comm, ← Matrix.mul_assoc, hWV_iso b j, Matrix.one_mul]
  have hslack_ul : ∀ b k, net.p_ul b k - reTrace (bf.U b k * P_star.1 b k * (bf.U b k)ᴴ) = 0 :=
    fun b k ↦ by
      rw [htr_ul, ← waterFillingTotalPower_eq_reTrace]
      linarith [hlam_root b k]
  have hslack_dl : ∀ b, net.p_bs b -
      ∑ j, reTrace (bf.W b * bf.V b j * P_star.2 b j * (bf.V b j)ᴴ * (bf.W b)ᴴ) = 0 := fun b ↦ by
    have hsum : (∑ j, reTrace (bf.W b * bf.V b j * P_star.2 b j * (bf.V b j)ᴴ * (bf.W b)ᴴ)) =
        ∑ j, waterFillingTotalPower (net.w_dl b j) (a_dl b j) (g_dl b j) (psi_star b) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [htr_dl, ← waterFillingTotalPower_eq_reTrace]
    rw [hsum]; linarith [hpsi_root b]
  have hmax_P : ∀ P : ULPowerFamily net × DLPowerFamily net, IsPSDPowerPair P →
      powerLagrangian net Fh Th Qh bf mu_star P.1 P.2 ≤
        powerLagrangian net Fh Th Qh bf mu_star P_star.1 P_star.2 := by
    intro P hP
    obtain ⟨hP1, hP2⟩ := (isPSDPowerPair_iff P).mp hP
    rw [powerLagrangian_def, powerLagrangian_def]
    refine Finset.sum_le_sum fun b _ ↦ add_le_add (add_le_add
      (Finset.sum_le_sum fun k _ ↦ add_le_add ?_ le_rfl)
      (Finset.sum_le_sum fun j _ ↦ ?_)) le_rfl
    · have hs2 : (bf.U b k)ᴴ * sigmaUL2 net Fh Th Qh mu_star.1 b k * bf.U b k =
          Matrix.diagonal fun r ↦ ((g_ul b k r + lam_star b k : ℝ) : ℂ) := by
        have h0 : sigmaUL2 net Fh Th Qh mu_star.1 b k =
            sigmaUL2 net Fh Th Qh 0 b k + (mu_star.1 b k : ℂ) • 1 := by
          simp [sigmaUL2_def]
        rw [h0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hU_iso b k, hSigUL2 b k]
        ext i j; by_cases h : i = j <;> simp [h, mu_star]
      rw [hSigUL1 b k, hs2]
      exact powerAllocObj_diagonal_le_diagWaterFilling (net.w_ul_nonneg b k) (ha_ul b k)
        (fun r ↦ add_pos_of_nonneg_of_pos (hg_ul b k r) (hlam_pos b k)) (hP1 b k)
    · have hs2 : (bf.W b * bf.V b j)ᴴ * sigmaDL2 net Fh Th Qh mu_star.2 b j *
            (bf.W b * bf.V b j) =
          Matrix.diagonal fun r ↦ ((g_dl b j r + psi_star b : ℝ) : ℂ) := by
        have h0 : sigmaDL2 net Fh Th Qh mu_star.2 b j =
            sigmaDL2 net Fh Th Qh 0 b j + (mu_star.2 b : ℂ) • 1 := by
          simp [sigmaDL2_def]
        rw [h0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hWV_iso b j, hSigDL2 b j]
        ext i' j'; by_cases h : i' = j' <;> simp [h, mu_star]
      rw [hSigDL1 b j, hs2]
      exact powerAllocObj_diagonal_le_diagWaterFilling (net.w_dl_nonneg b j) (ha_dl b j)
        (fun r ↦ add_pos_of_nonneg_of_pos (hg_dl b j r) (hpsi_pos b)) (hP2 b j)
  have hmin_mu : ∀ mu : DualMultipliers net, IsNonnegDual mu →
      powerLagrangian net Fh Th Qh bf mu_star P_star.1 P_star.2 ≤
        powerLagrangian net Fh Th Qh bf mu P_star.1 P_star.2 := fun mu _ ↦ by
    rw [powerLagrangian_eq_primal_add_slacks, powerLagrangian_eq_primal_add_slacks]
    simp_rw [hslack_ul, hslack_dl, mul_zero, Finset.sum_const_zero, add_zero, le_rfl]
  have hsad : IsPowerSaddlePoint net Fh Th Qh bf mu_star P_star :=
    (isPowerSaddlePoint_iff net Fh Th Qh bf mu_star P_star).mpr
      ⟨hmu_nn, hP_psd, hmax_P, hmin_mu⟩
  obtain ⟨hfeas, _, _, _, hopt⟩ := saddlePoint_power_kkt_and_slackness net Fh Th Qh bf hsad
  exact ⟨mu_star, P_star, fun b k ↦ ⟨hlam_mem b k, hlam_lim b k, rfl⟩,
    fun b ↦ ⟨hpsi_mem b, hpsi_lim b, fun _ ↦ rfl⟩, hsad, hfeas, hopt⟩

/-! ### 2. MM monotonicity, uniform WSR bound, convergence, and quantization caveat -/
/-- Minorization-Maximization (MM) sandwich monotonicity of `t ↦ globalWSR (bf t)`. -/
theorem mm_monotone_globalWSR {net : MulticellFDNetwork} {S : Set (HybridBeamformer net)}
    {bf : ℕ → HybridBeamformer net} (hmem : ∀ t, bf t ∈ S)
    {surrogate : ℕ → HybridBeamformer net → ℝ}
    (htouch : ∀ t, surrogate t (bf t) = globalWSR (bf t))
    (hminor : ∀ t, ∀ x ∈ S, surrogate t x ≤ globalWSR x)
    (hascent : ∀ t, surrogate t (bf t) ≤ surrogate t (bf (t + 1))) :
    Monotone (fun t ↦ globalWSR (bf t)) := monotone_nat_of_le_succ fun t ↦
  (htouch t).symm.trans_le ((hascent t).trans (hminor t (bf (t + 1)) (hmem (t + 1))))
/-- Gram-norm channel gain factor `∑_{a,b} ‖(Hᴴ * H)_{a,b}‖`. -/
noncomputable def channelGainBound {n m : Type*} [Fintype n] [Fintype m] (H : Matrix n m ℂ) : ℝ :=
  ∑ a : m, ∑ b : m, ‖(Hᴴ * H) a b‖
private lemma reTrace_conj_le_channelGainBound_mul {n m : Type*} [Fintype n] [Fintype m]
    (H : Matrix n m ℂ) {K : Matrix m m ℂ} (hK : K.PosSemidef) :
    reTrace (H * K * Hᴴ) ≤ channelGainBound H * reTrace K := by
  have hdiag : ∀ i : m, ‖K i i‖ ≤ reTrace K := fun i ↦ by
    have hnn := Complex.nonneg_iff.mp (hK.diag_nonneg (i := i))
    rw [show ‖K i i‖ = (K i i).re by conv_lhs =>
      rw [(Complex.ext rfl hnn.2.symm : K i i = ((K i i).re : ℂ)), Complex.norm_real,
        Real.norm_of_nonneg hnn.1], reTrace_def, Matrix.trace, Complex.re_sum]
    exact single_le_sum (fun j _ ↦ (Complex.nonneg_iff.mp (hK.diag_nonneg (i := j))).1) (mem_univ i)
  rw [reTrace_mul_comm (H * K) Hᴴ, ← Matrix.mul_assoc Hᴴ H K, reTrace_def, channelGainBound,
    sum_mul]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ ?_))
  rw [Matrix.diag_apply, Matrix.mul_apply, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_); rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (Matrix.PosSemidef.norm_le_of_norm_apply_self_le hK hdiag b a)
    (norm_nonneg _)
private lemma proj_le_one_of_injective {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] {F : Matrix n r ℂ} (hF : Injective F.mulVec) :
    F * (Fᴴ * F)⁻¹ * Fᴴ ≤ (1 : Matrix n n ℂ) := by
  have hG : (Fᴴ * F).PosDef :=
    (by simpa [Matrix.mul_one] using PosDef.one.conjTranspose_mul_mul_same hF)
  let P : Matrix n n ℂ := F * (Fᴴ * F)⁻¹ * Fᴴ
  have hPh : Pᴴ = P := by simp only [P, conjTranspose_mul, conjTranspose_conjTranspose,
    hG.inv.isHermitian.eq, Matrix.mul_assoc]
  have hP2 : P * P = P := by
    rw [show P * P = F * ((Fᴴ * F)⁻¹ * (Fᴴ * F)) * (Fᴴ * F)⁻¹ * Fᴴ by
        simp only [P, Matrix.mul_assoc],
      nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hG.isUnit), Matrix.mul_one]
  rw [Matrix.le_iff, show 1 - P = (1 - P)ᴴ * (1 - P) by
    rw [conjTranspose_sub, conjTranspose_one, hPh, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hP2]; abel]
  exact posSemidef_conjTranspose_mul_self (1 - P)
private lemma logReDet_inv_mul_add_le_reTrace {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {R : Matrix n n ℂ} (hR : R.PosDef) {K : Matrix m m ℂ} (hK : K.PosSemidef) (G : Matrix n m ℂ) :
    logReDet (R⁻¹ * (R + G * K * Gᴴ)) ≤ reTrace (Gᴴ * R⁻¹ * G * K) := by
  have hX := hR.add_posSemidef (hK.mul_mul_conjTranspose_same G)
  have h1 := logReDet_le_add_reTrace_inv_mul_sub hR hX; rw [logReDet_inv_mul_of_posDef hR hX]
  rw [add_sub_cancel_left, show R⁻¹ * (G * K * Gᴴ) = (R⁻¹ * G * K) * Gᴴ by
    simp only [Matrix.mul_assoc], reTrace_mul_comm] at h1
  simp only [Matrix.mul_assoc] at h1 ⊢
  linarith
private lemma rate_le_of_inv_le {n r m : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] [Fintype m] {R : Matrix n n ℂ} (hR : R.PosDef) (G : Matrix n r ℂ)
    (H : Matrix r m ℂ) {K : Matrix m m ℂ} (hK : K.PosSemidef) {c p : ℝ} (hc : 0 ≤ c)
    (hp : reTrace K ≤ p) (hG : Gᴴ * R⁻¹ * G ≤ (c : ℂ) • (1 : Matrix r r ℂ)) :
    logReDet (R⁻¹ * (R + G * (H * K * Hᴴ) * Gᴴ)) ≤ c * (channelGainBound H * p) := by
  have hS := hK.mul_mul_conjTranspose_same H; have h2 := reTrace_mul_mono_left_pc hG hS
  rw [Matrix.smul_mul, Matrix.one_mul, reTrace_coe_smul_pc] at h2
  exact (logReDet_inv_mul_add_le_reTrace hR hS G).trans (h2.trans (mul_le_mul_of_nonneg_left
    ((reTrace_conj_le_channelGainBound_mul H hK).trans (mul_le_mul_of_nonneg_left hp
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _))) hc))
private lemma posSemidef_ldrCov {m : Type*} [DecidableEq m] {K : Matrix m m ℂ} (hK : K.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (K + (c : ℂ) • Matrix.diagonal K.diag).PosSemidef :=
  hK.add ((posSemidef_diagonal_diag hK).smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩))
private lemma psd_ldrSum {ι n : Type*} {m : ι → Type*} [Fintype ι] [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (H : ∀ i, Matrix n (m i) ℂ) {K : ∀ i, Matrix (m i) (m i) ℂ}
    (hK : ∀ i, (K i).PosSemidef) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (∑ i, H i * (K i + (c i : ℂ) • Matrix.diagonal (K i).diag) * (H i)ᴴ).PosSemidef :=
  posSemidef_sum _ fun i _ ↦ (posSemidef_ldrCov (hK i) (hc i)).mul_mul_conjTranspose_same _
private lemma le_add_posSemidef {n : Type*} {X Y Z : Matrix n n ℂ} (hXY : X ≤ Y)
    (hZ : Z.PosSemidef) : X ≤ Y + Z := by
  rw [Matrix.le_iff, show Y + Z - X = (Y - X) + Z by abel]; exact (Matrix.le_iff.mp hXY).add hZ
private lemma le_sub_of_le_sub {n : Type*} {X Y Z : Matrix n n ℂ} (h : Z ≤ X - Y) : Y ≤ X - Z := by
  rw [Matrix.le_iff] at h ⊢; rwa [show X - Z - Y = X - Y - Z by abel]
private lemma single_le_sum_of_psd {ι n : Type*} [Fintype ι] {s : Matrix n n ℂ}
    {f : ι → Matrix n n ℂ} (hf : ∀ i, (f i).PosSemidef) (i₀ : ι) (h₀ : s ≤ f i₀) :
    s ≤ ∑ i, f i := by
  classical
  rw [Matrix.le_iff, ← add_sum_erase _ _ (mem_univ i₀), add_sub_right_comm]
  exact (Matrix.le_iff.mp h₀).add (posSemidef_sum _ fun i _ ↦ hf i)
private lemma conj_mono {n m : Type*} [Fintype m] (H : Matrix n m ℂ)
    {A B : Matrix m m ℂ} (h : A ≤ B) : H * A * Hᴴ ≤ H * B * Hᴴ := by
  rw [Matrix.le_iff, show H * B * Hᴴ - H * A * Hᴴ = H * (B - A) * Hᴴ by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same H
/-- Network-only finite upper bound on `globalWSR` over power-feasible hybrid beamformers. -/
noncomputable def wsrUniformUpperBound (net : MulticellFDNetwork) : ℝ := ∑ b, ((∑ k,
    net.w_ul b k * (net.sigma_bs_sq b)⁻¹ * channelGainBound (net.H_ul b k) * net.p_ul b k) + (∑ j,
    net.w_dl b j * (net.sigma_dl_sq b j)⁻¹ * channelGainBound (net.H_dl b j) * net.p_bs b))
/-- Uniform upper bound on `globalWSR bf` for power-feasible `bf` with injective `bf.F b`. -/
theorem globalWSR_le_wsrUniformUpperBound {net : MulticellFDNetwork} (bf : HybridBeamformer net)
    (hUL : IsULPowerFeasible bf) (hDL : IsDLPowerFeasible bf)
    (hF : ∀ b, Injective (bf.F b).mulVec) : globalWSR bf ≤ wsrUniformUpperBound net := by
  set T := ulTransmitCov bf; set Q := dlTransmitCov bf
  have hT := posSemidef_ulTransmitCov bf; have hQ := posSemidef_dlTransmitCov bf
  rw [globalWSR_def, covGlobalWSR_def, wsrUniformUpperBound]
  refine sum_le_sum fun b _ ↦ add_le_add ?_ ?_
  · rw [cellULWSR_def]; refine sum_le_sum fun k _ ↦ ?_
    rw [ulWeightedRate_def, ← ulInterferenceCov_add_signal net bf.F T Q b k]
    set R_int := ulInterferenceCov net bf.F T Q b k; have hs := net.sigma_bs_sq_pos b
    have hRa : (net.sigma_bs_sq b : ℂ) • (1 : Matrix (Fin (net.N_b b)) _ ℂ) ≤
        ulAntennaInterferenceCov net T Q b k := by
      rw [ulAntennaInterferenceCov_def]; refine le_sub_of_le_sub ?_
      rw [ulAntennaTotalCov_def, add_sub_cancel_right, MulticellFDNetwork.H_ul_def]
      refine single_le_sum_of_psd (fun c ↦ (psd_ldrSum (net.H_ul_bs b c) (hT c)
        (net.k_ul_nonneg c)).add ((posSemidef_sum _ fun j_c _ ↦ posSemidef_ldrCov (hQ c j_c)
        (net.k_bs_nonneg c)).mul_mul_conjTranspose_same _)) b (le_add_posSemidef ?_
        ((posSemidef_sum _ fun j_c _ ↦ posSemidef_ldrCov (hQ b j_c)
          (net.k_bs_nonneg b)).mul_mul_conjTranspose_same _))
      exact single_le_sum_of_psd (fun k_c ↦ (posSemidef_ldrCov (hT b k_c)
        (net.k_ul_nonneg b k_c)).mul_mul_conjTranspose_same _) k (conj_mono (net.H_ul_bs b b k)
        (le_add_posSemidef le_rfl ((posSemidef_diagonal_diag (hT b k)).smul
          (Complex.nonneg_iff.mpr ⟨net.k_ul_nonneg b k, rfl⟩))))
    let Gf := (bf.F b)ᴴ * bf.F b
    have hGf : Gf.PosDef :=
      (by simpa [Gf, Matrix.mul_one] using PosDef.one.conjTranspose_mul_mul_same (hF b))
    have hle_R : (net.sigma_bs_sq b : ℂ) • Gf ≤ R_int := by
      rw [Matrix.le_iff, show R_int - (net.sigma_bs_sq b : ℂ) • Gf =
          (bf.F b)ᴴ * (ulAntennaInterferenceCov net T Q b k - (net.sigma_bs_sq b : ℂ) • 1) *
            bf.F b + (net.beta_bs b : ℂ) •
              Matrix.diagonal (ulUndistortedCov net bf.F T Q b).diag by
        simp only [R_int, Gf, ulInterferenceCov_def, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; abel, ulUndistortedCov_def]
      exact ((Matrix.le_iff.mp hRa).conjTranspose_mul_mul_same (bf.F b)).add
        ((posSemidef_diagonal_diag ((posSemidef_ulAntennaUndistortedCov net hT hQ b
          ).conjTranspose_mul_mul_same (bf.F b))).smul
          (Complex.nonneg_iff.mpr ⟨net.beta_bs_nonneg b, rfl⟩))
    have hFRF_le : bf.F b * R_int⁻¹ * (bf.F b)ᴴ ≤ (((net.sigma_bs_sq b)⁻¹ : ℝ) : ℂ) • 1 :=
      (conj_mono (bf.F b) (inv_le_smul_inv_of_le_pc hs hGf hle_R)).trans (by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp (proj_le_one_of_injective (hF b))).smul
          (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hs.le, rfl⟩))
    have hstep := rate_le_of_inv_le (posDef_ulInterferenceCov net hT hQ (hF b) k) (bf.F b)ᴴ
      (net.H_ul b k) (hT b k) (inv_nonneg.mpr hs.le) (isULPowerFeasible_iff bf |>.mp hUL b k)
      (by simpa using hFRF_le)
    rw [conjTranspose_conjTranspose] at hstep
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep (net.w_ul_nonneg b k)
  · rw [cellDLWSR_def]; refine sum_le_sum fun j _ ↦ ?_
    rw [dlWeightedRate_def, ← dlInterferenceCov_add_signal net T Q b j]
    set R_int := dlInterferenceCov net T Q b j; have hs := net.sigma_dl_sq_pos b j
    have hle_R : (net.sigma_dl_sq b j : ℂ) • (1 : Matrix (Fin (net.N_dl b j)) _ ℂ) ≤ R_int := by
      rw [show R_int = dlInterferenceCov net T Q b j from rfl, dlInterferenceCov_def]
      refine le_sub_of_le_sub ?_
      rw [dlTotalCov_def, add_sub_cancel_right, MulticellFDNetwork.H_dl_def]
      refine le_add_posSemidef ?_
        ((posSemidef_diagonal_diag (posSemidef_dlUndistortedCov net hT hQ b j)).smul
          (Complex.nonneg_iff.mpr ⟨net.beta_dl_nonneg b j, rfl⟩))
      refine single_le_sum_of_psd (fun c ↦ ((posSemidef_sum _ fun n_c _ ↦
        posSemidef_ldrCov (hQ c n_c) (net.k_bs_nonneg c)).mul_mul_conjTranspose_same
          (net.H_bs_dl b j c)).add (psd_ldrSum (net.H_ci b j c) (hT c) (net.k_ul_nonneg c))) b ?_
      exact le_add_posSemidef (conj_mono (net.H_bs_dl b j b) (single_le_sum_of_psd
        (fun n_b ↦ posSemidef_ldrCov (hQ b n_b) (net.k_bs_nonneg b)) j (le_add_posSemidef le_rfl
          ((posSemidef_diagonal_diag (hQ b j)).smul
            (Complex.nonneg_iff.mpr ⟨net.k_bs_nonneg b, rfl⟩)))))
        (psd_ldrSum (net.H_ci b j b) (hT b) (net.k_ul_nonneg b))
    have hRinv_le : R_int⁻¹ ≤ (((net.sigma_dl_sq b j)⁻¹ : ℝ) : ℂ) • 1 :=
      (by simpa using inv_le_smul_inv_of_le_pc hs PosDef.one hle_R)
    have hQ_le : reTrace (Q b j) ≤ net.p_bs b := by
      have hsum : reTrace (∑ j', Q b j') = ∑ j', reTrace (Q b j') := by
        simp [reTrace_def, trace_sum]
      exact (single_le_sum (fun j' _ ↦ reTrace_nonneg_of_posSemidef (hQ b j'))
        (mem_univ j)).trans (hsum ▸ (isDLPowerFeasible_iff bf |>.mp hDL b))
    have hstep := rate_le_of_inv_le (posDef_dlInterferenceCov net hT hQ b j) 1 (net.H_dl b j)
      (hQ b j) (inv_nonneg.mpr hs.le) hQ_le (by simpa using hRinv_le)
    simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at hstep
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep (net.w_dl_nonneg b j)
/-- Convergence of the alternating MM WSR sequence to a limit `≤ wsrUniformUpperBound net`. -/
theorem mm_converges_globalWSR {net : MulticellFDNetwork} {S : Set (HybridBeamformer net)}
    {bf : ℕ → HybridBeamformer net} (hmem : ∀ t, bf t ∈ S)
    (hfeas : ∀ x ∈ S, IsULPowerFeasible x ∧ IsDLPowerFeasible x ∧ ∀ b, Injective (x.F b).mulVec)
    {surrogate : ℕ → HybridBeamformer net → ℝ} (htouch : ∀ t, surrogate t (bf t) = globalWSR (bf t))
    (hminor : ∀ t, ∀ x ∈ S, surrogate t x ≤ globalWSR x)
    (hascent : ∀ t, surrogate t (bf t) ≤ surrogate t (bf (t + 1))) :
    Monotone (fun t ↦ globalWSR (bf t)) ∧ ∃ L : ℝ, L ≤ wsrUniformUpperBound net ∧
      Tendsto (fun t ↦ globalWSR (bf t)) atTop (nhds L) := by
  have hmono := mm_monotone_globalWSR hmem htouch hminor hascent
  have hub : ∀ t, globalWSR (bf t) ≤ wsrUniformUpperBound net := fun t ↦
    let ⟨hUL, hDL, hF⟩ := hfeas (bf t) (hmem t); globalWSR_le_wsrUniformUpperBound (bf t) hUL hDL hF
  exact ⟨hmono, ⨆ t, globalWSR (bf t), ciSup_le hub,
    tendsto_atTop_ciSup hmono ⟨wsrUniformUpperBound net, by rintro _ ⟨t, rfl⟩; exact hub t⟩⟩

/-- Concrete MM convergence theorem instantiating `mm_converges_globalWSR` on the unconditional
DC minorizer `dcGlobalMinorizer` (allowing arbitrary non-negative LDR factors) whenever each step
achieves surrogate ascent `dcGlobalMinorizer ... (bf t) ≤ dcGlobalMinorizer ... (bf (t + 1))`
over power-feasible iterates with full-column-rank combiners `bf.F`. -/
theorem dcGlobalMinorizer_mm_converges {net : MulticellFDNetwork}
    {bf : ℕ → HybridBeamformer net}
    (hUL : ∀ t, IsULPowerFeasible (bf t)) (hDL : ∀ t, IsDLPowerFeasible (bf t))
    (hF : ∀ t b, Injective ((bf t).F b).mulVec)
    (hascent : ∀ t,
      dcGlobalMinorizer net (bf (t + 1)).F (ulTransmitCov (bf t)) (dlTransmitCov (bf t))
        (ulTransmitCov (bf t)) (dlTransmitCov (bf t)) ≤
      dcGlobalMinorizer net (bf (t + 1)).F (ulTransmitCov (bf t)) (dlTransmitCov (bf t))
        (ulTransmitCov (bf (t + 1))) (dlTransmitCov (bf (t + 1))))
    (hF_step : ∀ t, globalWSR (bf t) ≤ covGlobalWSR net (bf (t + 1)).F
      (ulTransmitCov (bf t)) (dlTransmitCov (bf t))) :
    Monotone (fun t ↦ globalWSR (bf t)) ∧ ∃ L : ℝ, L ≤ wsrUniformUpperBound net ∧
      Tendsto (fun t ↦ globalWSR (bf t)) atTop (nhds L) := by
  have hmono : Monotone (fun t ↦ globalWSR (bf t)) := monotone_nat_of_le_succ fun t ↦ by
    have htouch : dcGlobalMinorizer net (bf (t + 1)).F (ulTransmitCov (bf t))
        (dlTransmitCov (bf t)) (ulTransmitCov (bf t)) (dlTransmitCov (bf t)) =
        covGlobalWSR net (bf (t + 1)).F (ulTransmitCov (bf t)) (dlTransmitCov (bf t)) :=
      dcGlobalMinorizer_touching net (bf (t + 1)).F (posSemidef_ulTransmitCov (bf t))
        (posSemidef_dlTransmitCov (bf t)) (hF (t + 1))
    have hmin : dcGlobalMinorizer net (bf (t + 1)).F (ulTransmitCov (bf t))
        (dlTransmitCov (bf t)) (ulTransmitCov (bf (t + 1))) (dlTransmitCov (bf (t + 1))) ≤
        globalWSR (bf (t + 1)) := by
      rw [globalWSR_def]
      exact dcGlobalMinorizer_le_covGlobalWSR net (bf (t + 1)).F
        (posSemidef_ulTransmitCov (bf t)) (posSemidef_dlTransmitCov (bf t))
        (posSemidef_ulTransmitCov (bf (t + 1))) (posSemidef_dlTransmitCov (bf (t + 1)))
        (hF (t + 1))
    exact (hF_step t).trans ((htouch.symm.trans_le (hascent t)).trans hmin)
  have hub : ∀ t, globalWSR (bf t) ≤ wsrUniformUpperBound net := fun t ↦
    globalWSR_le_wsrUniformUpperBound (bf t) (hUL t) (hDL t) (hF t)
  exact ⟨hmono, ⨆ t, globalWSR (bf t), ciSup_le hub,
    tendsto_atTop_ciSup hmono ⟨wsrUniformUpperBound net, by rintro _ ⟨t, rfl⟩; exact hub t⟩⟩
/-- Concrete 1-cell network and power-feasible unit-modulus beamformer whose terminal discrete
phase quantization onto `phaseAlphabet 2` strictly decreases `globalWSR` while yielding
`IsWSRFeasible`. -/
theorem erratum_post_quantization_wsr_drop :
    ∃ (net : MulticellFDNetwork) (bf_unq : HybridBeamformer net),
      IsULPowerFeasible bf_unq ∧ IsDLPowerFeasible bf_unq ∧
      (∀ b m n, ‖bf_unq.W b m n‖ = 1) ∧ (∀ b m n, ‖bf_unq.F b m n‖ = 1) ∧
      let bf_q : HybridBeamformer net :=
        { U := bf_unq.U
          V := bf_unq.V
          W := fun b ↦ quantizePhaseMatrix (net.n_phase b) (bf_unq.W b)
          F := fun b ↦ quantizePhaseMatrix (net.n_phase b) (bf_unq.F b) }
      IsWSRFeasible bf_q ∧ globalWSR bf_q < globalWSR bf_unq := by
  let net : MulticellFDNetwork :=
    { B := 1, D_b := fun _ ↦ 1, U_b := fun _ ↦ 0, M_b := fun _ ↦ 2,
      N_b := fun _ ↦ 1, M_RF := fun _ ↦ 1, N_RF := fun _ ↦ 1, N_dl := fun _ _ ↦ 1,
      M_ul := fun _ _ ↦ 1, d_dl := fun _ _ ↦ 1, d_ul := fun _ _ ↦ 1, n_phase := fun _ ↦ 2,
      k_ul := fun _ _ ↦ 0, beta_dl := fun _ _ ↦ 0, k_bs := fun _ ↦ 0, beta_bs := fun _ ↦ 0,
      sigma_bs_sq := fun _ ↦ 1, sigma_dl_sq := fun _ _ ↦ 1, w_ul := fun _ _ ↦ 1,
      w_dl := fun _ _ ↦ 1, p_ul := fun _ _ ↦ 1, p_bs := fun _ ↦ 2, H_ul_bs := fun _ _ _ ↦ 0,
      H_ci := fun _ _ _ _ ↦ 0, H_bs_bs := fun _ _ ↦ 0,
      H_bs_dl := fun _ _ _ ↦ Matrix.of fun _ n ↦ if n.1 = 0 then 1 else .I,
      sigma_bs_sq_pos := fun _ ↦ zero_lt_one, sigma_dl_sq_pos := fun _ _ ↦ zero_lt_one,
      k_ul_nonneg := fun _ _ ↦ le_rfl, beta_dl_nonneg := fun _ _ ↦ le_rfl,
      k_bs_nonneg := fun _ ↦ le_rfl, beta_bs_nonneg := fun _ ↦ le_rfl,
      w_ul_nonneg := fun _ _ ↦ zero_le_one, w_dl_nonneg := fun _ _ ↦ zero_le_one,
      p_ul_nonneg := fun _ _ ↦ zero_le_one, p_bs_nonneg := fun _ ↦ zero_le_two,
      n_phase_pos := fun _ ↦ zero_lt_two }
  let bf0 : HybridBeamformer net :=
    { U := fun _ k ↦ Fin.elim0 k, V := fun _ _ ↦ 1, F := fun _ ↦ 1,
      W := fun _ ↦ Matrix.of fun (m : Fin 2) (_ : Fin 1) ↦ if m.1 = 0 then 1 else -Complex.I }
  let bf1 : HybridBeamformer net :=
    { U := bf0.U, V := bf0.V,
      W := fun b ↦ quantizePhaseMatrix (net.n_phase b) (bf0.W b),
      F := fun b ↦ quantizePhaseMatrix (net.n_phase b) (bf0.F b) }
  have ha2 : ∀ {z : ℂ}, z ∈ phaseAlphabet 2 → z = 1 ∨ z = -1 := by
    intro z hz; rw [phaseAlphabet_def] at hz; rcases hz with ⟨m, rfl⟩; fin_cases m
    · exact .inl (by simp)
    · exact .inr ((congr_arg Complex.exp (show ((2 * Real.pi * ((1 : Fin 2) : ℝ) / (2 : ℕ) : ℝ) :
        ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I by simp)).trans Complex.exp_pi_mul_I)
  have hDL_of : ∀ bf : HybridBeamformer net, bf.V = (fun _ _ ↦ 1) →
      (∀ m n, ‖bf.W 0 m n‖ = 1) → IsDLPowerFeasible bf := fun bf hV hW ↦ by
    rw [isDLPowerFeasible_iff]; intro b; fin_cases b
    change reTrace (∑ j : Fin 1, dlTransmitCov bf 0 j) ≤ 2
    rw [Fin.sum_univ_one, dlTransmitCov_def, hV, Matrix.mul_one, reTrace_def, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
    have hsq : ∀ i j, (bf.W 0 i j * star (bf.W 0 i j)).re = 1 := fun i j ↦ by
      change (bf.W 0 i j * (starRingEnd ℂ) (bf.W 0 i j)).re = 1
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hW i j]; norm_num
    simp_rw [hsq]; simp [net]
  have hnorm_W : ∀ b m n, ‖bf0.W b m n‖ = 1 := fun b m n ↦ by
    fin_cases b; fin_cases m <;> fin_cases n <;> simp [bf0]
  have hnorm_F : ∀ b m n, ‖bf0.F b m n‖ = 1 := fun b m n ↦ by
    fin_cases b; fin_cases m; fin_cases n; simp [bf0]
  have hpq : IsPhaseFeasible bf1 := isPhaseFeasible_iff _ |>.mpr fun b ↦
    ⟨quantizePhaseMatrix_mem_phaseAlphabet (net.n_phase_pos b) (bf0.W b),
     quantizePhaseMatrix_mem_phaseAlphabet (net.n_phase_pos b) (bf0.F b)⟩
  have heval : ∀ bf : HybridBeamformer net, bf.V = (fun _ _ ↦ 1) →
      globalWSR bf = Real.log (1 + Complex.normSq (bf.W 0 0 0 + Complex.I * bf.W 0 1 0)) := by
    intro bf hV; rw [globalWSR_def, covGlobalWSR_def, Fin.sum_univ_one, cellULWSR_def,
      cellDLWSR_def, Fin.sum_univ_one, dlWeightedRate_def]
    have hdi : dlInterferenceCov net (ulTransmitCov bf) (dlTransmitCov bf) 0 0 = 1 :=
      (by rw [dlInterferenceCov_def, dlTotalCov_def, MulticellFDNetwork.H_dl_def]; simp [net])
    let M : Matrix (Fin 1) (Fin 1) ℂ := net.H_dl 0 0 * bf.W 0
    have hdt : dlTotalCov net (ulTransmitCov bf) (dlTransmitCov bf) 0 0 = 1 + M * Mᴴ := by
      rw [← dlInterferenceCov_add_signal net (ulTransmitCov bf) (dlTransmitCov bf) 0 0,
        hdi, dlTransmitCov_def, hV, Matrix.mul_one]
      simp only [M, conjTranspose_mul, Matrix.mul_assoc]
    rw [show (∑ k : Fin 0, ulWeightedRate net bf.F (ulTransmitCov bf) (dlTransmitCov bf) 0 k) = 0 by
      simp, zero_add, show net.w_dl 0 0 = 1 from rfl, one_mul, hdi, inv_one, Matrix.one_mul, hdt,
      logReDet_def, det_fin_one, show ((1 : Matrix (Fin 1) (Fin 1) ℂ) + M * Mᴴ) 0 0 =
        ((1 + Complex.normSq (M 0 0) : ℝ) : ℂ) by
          simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_one,
            conjTranspose_apply]
          change (1 : ℂ) + M 0 0 * (starRingEnd ℂ) (M 0 0) = _; rw [Complex.mul_conj]; norm_cast,
      Complex.ofReal_re, show M 0 0 = bf.W 0 0 0 + Complex.I * bf.W 0 1 0 by
        simp [M, net, MulticellFDNetwork.H_dl_def, Matrix.mul_apply, Fin.sum_univ_two]]
  have hw0_eq : globalWSR bf0 = Real.log 5 := by
    rw [heval bf0 rfl, show bf0.W 0 0 0 + Complex.I * bf0.W 0 1 0 = 2 by simp [bf0]; norm_num]
    norm_num
  have hw1_eq : globalWSR bf1 = Real.log 3 := by
    rw [heval bf1 rfl]; rcases ha2 ((isPhaseFeasible_iff bf1 |>.mp hpq 0).1 0 0) with hw0 | hw0 <;>
      rcases ha2 ((isPhaseFeasible_iff bf1 |>.mp hpq 0).1 1 0) with hw1 | hw1 <;>
      { rw [hw0, hw1]; simp [Complex.normSq_apply]; norm_num }
  refine ⟨net, bf0, isULPowerFeasible_iff _ |>.mpr fun _ k ↦ Fin.elim0 k,
    hDL_of bf0 rfl (hnorm_W 0), hnorm_W, hnorm_F,
    (isWSRFeasible_iff bf1).mpr ⟨isULPowerFeasible_iff _ |>.mpr fun _ k ↦ Fin.elim0 k,
      hDL_of bf1 rfl fun m n ↦
        norm_eq_one_of_mem_phaseAlphabet ((isPhaseFeasible_iff bf1 |>.mp hpq 0).1 m n), hpq⟩, ?_⟩
  rw [hw1_eq, hw0_eq]; exact Real.log_lt_log (by norm_num) (by norm_num)

end Papers.arxiv_2112_02335

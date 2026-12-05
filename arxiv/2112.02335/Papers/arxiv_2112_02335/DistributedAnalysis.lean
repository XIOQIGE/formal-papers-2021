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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2112_02335.DistributedSubproblems
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Parallel & Distributed Non-Convergence, Asymptotic Complexity, and FD Benchmarks

Formalizes Sections V-C, V-D, and VI of `arXiv:2112.02335v11`:
1. **Distributed errata counterexamples and P&D-HYBF non-convergence** (Section V-A/B/C):
   explicit witnesses refuting the `Z_{j_b}^1` print typo, the
   swapped water-filling inverse order (`\label{optimal_pow_UL_per_link}` /
   `\label{power_DL_parallel}`), the per-user `ψ_b p_b` overcount, and
   synchronous P&D-HYBF convergence via an exact 3-cell 2-cycle `(0, 0, 1) ↔ (1/4, 1/4, 1)` where
   `globalWSR` drops `ln 5 → ln (297 / 64)` and fails to converge.
2. **Section V-D asymptotic computational complexity**: exact polynomial flop models and
`Asymptotics.IsBigO` /
   `IsLittleO` / `IsTheta` quadratic (`Θ(B^2)` / `Θ(n^2)`) vs. linear (`O(B)` / `O(n)`) scaling.
3. **Section VI benchmarks**: FD-over-HD gain percentage, BS SNR,
   time-split HD benchmark, 100% zero-interference theoretical gain, and end-to-end 2-cell check.
-/

public section

namespace Papers.arxiv_2112_02335

open Matrix BigOperators Filter Finset Asymptotics
open scoped ComplexOrder MatrixOrder

/-! ### 1. Distributed errata counterexamples and P&D-HYBF non-convergence 2-cycle -/

section DistributedErrata

/-- 1-cell, 1-DL-user, 0-UL-user unit-channel network used to witness the `Z_{j_b}^1` trace typo
at `\label{Largrangian_decoupled}` line 954. -/
noncomputable abbrev decoupledTraceErratumNet : MulticellFDNetwork :=
  { B := 1, D_b := fun _ ↦ 1, U_b := fun _ ↦ 0, M_b := fun _ ↦ 1, N_b := fun _ ↦ 1,
    M_RF := fun _ ↦ 1, N_RF := fun _ ↦ 1, N_dl := fun _ _ ↦ 1, M_ul := fun _ k ↦ Fin.elim0 k,
    d_dl := fun _ _ ↦ 1, d_ul := fun _ k ↦ Fin.elim0 k, n_phase := fun _ ↦ 1,
    k_ul := fun _ k ↦ Fin.elim0 k, beta_dl := fun _ _ ↦ 0, k_bs := fun _ ↦ 0,
    beta_bs := fun _ ↦ 0, sigma_bs_sq := fun _ ↦ 1, sigma_dl_sq := fun _ _ ↦ 1,
    w_ul := fun _ k ↦ Fin.elim0 k, w_dl := fun _ _ ↦ 1, p_ul := fun _ k ↦ Fin.elim0 k,
    p_bs := fun _ ↦ 1, H_bs_dl := fun _ _ _ ↦ 1, H_ul_bs := fun _ _ k ↦ Fin.elim0 k,
    H_ci := fun _ _ _ k ↦ Fin.elim0 k, H_bs_bs := fun _ _ ↦ 0,
    sigma_bs_sq_pos := fun _ ↦ zero_lt_one, sigma_dl_sq_pos := fun _ _ ↦ zero_lt_one,
    k_ul_nonneg := fun _ k ↦ Fin.elim0 k, beta_dl_nonneg := fun _ _ ↦ le_rfl,
    k_bs_nonneg := fun _ ↦ le_rfl, beta_bs_nonneg := fun _ ↦ le_rfl,
    w_ul_nonneg := fun _ k ↦ Fin.elim0 k, w_dl_nonneg := fun _ _ ↦ zero_le_one,
    p_ul_nonneg := fun _ k ↦ Fin.elim0 k, p_bs_nonneg := fun _ ↦ zero_le_one,
    n_phase_pos := fun _ ↦ zero_lt_one }

/-- Erratum counterexample for line 954, which prints `Z_{j_b}^1`
instead of `Z_{j_b}^2` inside the downlink trace penalty: on a 1-cell, 1-DL-user unit network
with `σ = 1, ψ = 2`, `decoupledLagrangian` gives `ln 2` whereas substituting `Z_{j_b}^1 = 1`
gives `ln 2 + 1`. -/
theorem erratum_decoupledLagrangian_zDL1_typo :
    let F_hat : CombinerFamily decoupledTraceErratumNet := fun _ ↦ 1
    let T_hat : ULCovFamily decoupledTraceErratumNet := fun _ k ↦ Fin.elim0 k
    let Q_hat : DLCovFamily decoupledTraceErratumNet := fun _ _ ↦ 1
    let bf : HybridBeamformer decoupledTraceErratumNet :=
      { U := fun _ k ↦ Fin.elim0 k, V := fun _ _ ↦ 1, W := fun _ ↦ 1, F := fun _ ↦ 1 }
    let cache := synchronizedCache decoupledTraceErratumNet F_hat T_hat Q_hat
    let literal954 := ∑ b : Fin decoupledTraceErratumNet.B,
      ((∑ k : Fin (decoupledTraceErratumNet.U_b b),
        localULLinkLagrangian cache b k (bf.F b) 0 (bf.U b k)) +
       ∑ j : Fin (decoupledTraceErratumNet.D_b b),
        (decoupledTraceErratumNet.w_dl b j *
          logReDet (1 + (bf.V b j)ᴴ * (bf.W b)ᴴ * zDL1 cache b j * bf.W b * bf.V b j) -
         reTrace ((bf.V b j)ᴴ * (bf.W b)ᴴ * zDL1 cache b j * bf.W b * bf.V b j) +
         2 * decoupledTraceErratumNet.p_bs b))
    literal954 ≠
      decoupledLagrangian cache (fun _ k ↦ Fin.elim0 k) (fun _ ↦ 2) bf := by
  intro F_hat T_hat Q_hat bf cache literal954
  have hz1 : zDL1 cache 0 0 = 1 := by
    rw [zDL1_def]
    have hR : cache.R_dl_inv 0 0 = (dlInterferenceCov decoupledTraceErratumNet T_hat Q_hat 0 0)⁻¹ :=
      rfl
    have hdi : dlInterferenceCov decoupledTraceErratumNet T_hat Q_hat 0 0 = 1 := by
      rw [dlInterferenceCov_def, dlTotalCov_def, MulticellFDNetwork.H_dl_def]
      simp [Q_hat]
    rw [hR, hdi, inv_one]; simp [MulticellFDNetwork.H_dl_def]
  have hz2 : zDL2 cache 0 0 2 = (2 : ℂ) • 1 := by
    rw [zDL2_def]
    have hL1 : cache.L_dl_in 0 0 =
        gradDLInCellUL decoupledTraceErratumNet F_hat T_hat Q_hat 0 +
          gradDLInCellDL decoupledTraceErratumNet T_hat Q_hat 0 0 := rfl
    have hL2 : cache.L_dl_out 0 0 =
        gradDLOutCellUL decoupledTraceErratumNet F_hat T_hat Q_hat 0 +
          gradDLOutCellDL decoupledTraceErratumNet T_hat Q_hat 0 := rfl
    rw [hL1, hL2, gradDLInCellUL_def, gradDLInCellDL_def, gradDLOutCellUL_def, gradDLOutCellDL_def]
    simp
  have h1 : literal954 = Real.log 2 + 1 := by
    dsimp [literal954]; rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.sum_univ_zero, zero_add, bf, hz1, Matrix.conjTranspose_one, one_mul, mul_one]
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℂ) + 1 = (2 : ℂ) • 1 by
      ext i j; fin_cases i; fin_cases j; simp; norm_num,
      logReDet_def, reTrace_def, Matrix.det_smul, Matrix.det_one, Matrix.trace_one]
    simp only [Fintype.card_fin, pow_one, mul_one]
    norm_num; ring
  have h2 : decoupledLagrangian cache (fun _ k ↦ Fin.elim0 k) (fun _ ↦ 2) bf = Real.log 2 := by
    rw [decoupledLagrangian_def, Fin.sum_univ_one, localDLCellLagrangian_def, Fin.sum_univ_one]
    simp only [Fin.sum_univ_zero, zero_add, bf, hz1, hz2, Matrix.conjTranspose_one, one_mul,
      mul_one]
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℂ) + 1 = (2 : ℂ) • 1 by
      ext i j; fin_cases i; fin_cases j; simp; norm_num,
      logReDet_def, reTrace_def, Matrix.det_smul, Matrix.det_one, Matrix.trace_smul,
      Matrix.trace_one]
    simp only [Fintype.card_fin, pow_one, mul_one, smul_eq_mul]
    norm_num
  rw [h1, h2]; intro heq; linarith

/-- Erratum counterexample for the swapped inverse order in `\label{optimal_pow_UL_per_link}`
(line 1020) and `\label{power_DL_parallel}` (line 1119): on positive scalars `z₁ = 1/4, z₂ = 1`,
`w = 1`, `w * z₂⁻¹ - z₁⁻¹ = -3` (active water-filling power `0`) whereas `w * z₁⁻¹ - z₂⁻¹ = 3`. -/
theorem erratum_parallel_waterfilling_swapped_inverse :
    let w : ℝ := 1
    let z1 : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 4 : ℝ) : ℂ) • 1
    let z2 : Matrix (Fin 1) (Fin 1) ℂ := 1
    let P_correct := diagWaterFilling w (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) (fun _ : Fin 1 ↦ 1)
    let P_printed := ((w : ℂ) • z1⁻¹ - z2⁻¹)
    P_correct = 0 ∧ P_printed = (3 : ℂ) • 1 ∧
      powerAllocObj w z1 z2 P_printed < powerAllocObj w z1 z2 P_correct := by
  intro w z1 z2 P_correct P_printed
  have hz1_inv : z1⁻¹ = (4 : ℂ) • 1 := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]; norm_num)
  have hP0 : P_correct = 0 := by
    dsimp [P_correct]; rw [diagWaterFilling_def]
    ext i j; fin_cases i; fin_cases j; simp [w]
  have hP1 : P_printed = (3 : ℂ) • 1 := by
    dsimp [P_printed]; rw [hz1_inv, inv_one]
    ext i j; fin_cases i; fin_cases j; simp [w]; norm_num
  refine ⟨hP0, hP1, ?_⟩
  rw [hP0, hP1, powerAllocObj_def, powerAllocObj_def]
  simp_rw [Matrix.mul_zero]
  rw [add_zero, logReDet_one, mul_zero, reTrace_zero, sub_zero,
    show (1 : Matrix (Fin 1) (Fin 1) ℂ) + z1 * ((3 : ℂ) • 1) = ((7 / 4 : ℝ) : ℂ) • 1 by
      ext i j; fin_cases i; fin_cases j; simp [z1]; norm_num,
    logReDet_def, Matrix.det_smul, Matrix.det_one, show z2 * ((3 : ℂ) • 1) = (3 : ℂ) • 1 by
      simp [z2], reTrace_def, Matrix.trace_smul, Matrix.trace_one]
  norm_num [w]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 4)
  linarith

/-- Erratum counterexample for Section V (`\label{lag_DL_vj}` line 1080): moving the cell-wide
sum-power penalty `ψ_b p_b` inside `∑_{j ∈ 𝒟_b}` multiplies it by `|𝒟_b| = 2 ≠ 1`, whereas
`localDLCellLagrangian` and `cellDLPowLagrangian` place `ψ_b p_b` once per cell (`= 1`). -/
theorem erratum_localDLCellLagrangian_psi_overcount :
    let net : MulticellFDNetwork :=
      { B := 1, D_b := fun _ ↦ 2, U_b := fun _ ↦ 0, M_b := fun _ ↦ 1, N_b := fun _ ↦ 1,
        M_RF := fun _ ↦ 1, N_RF := fun _ ↦ 1, N_dl := fun _ _ ↦ 1, M_ul := fun _ k ↦ Fin.elim0 k,
        d_dl := fun _ _ ↦ 1, d_ul := fun _ k ↦ Fin.elim0 k, n_phase := fun _ ↦ 1,
        k_ul := fun _ k ↦ Fin.elim0 k, beta_dl := fun _ _ ↦ 0, k_bs := fun _ ↦ 0,
        beta_bs := fun _ ↦ 0, sigma_bs_sq := fun _ ↦ 1, sigma_dl_sq := fun _ _ ↦ 1,
        w_ul := fun _ k ↦ Fin.elim0 k, w_dl := fun _ _ ↦ 1, p_ul := fun _ k ↦ Fin.elim0 k,
        p_bs := fun _ ↦ 1, H_bs_dl := fun _ _ _ ↦ 1, H_ul_bs := fun _ _ k ↦ Fin.elim0 k,
        H_ci := fun _ _ _ k ↦ Fin.elim0 k, H_bs_bs := fun _ _ ↦ 0,
        sigma_bs_sq_pos := fun _ ↦ zero_lt_one, sigma_dl_sq_pos := fun _ _ ↦ zero_lt_one,
        k_ul_nonneg := fun _ k ↦ Fin.elim0 k, beta_dl_nonneg := fun _ _ ↦ le_rfl,
        k_bs_nonneg := fun _ ↦ le_rfl, beta_bs_nonneg := fun _ ↦ le_rfl,
        w_ul_nonneg := fun _ k ↦ Fin.elim0 k, w_dl_nonneg := fun _ _ ↦ zero_le_one,
        p_ul_nonneg := fun _ k ↦ Fin.elim0 k, p_bs_nonneg := fun _ ↦ zero_le_one,
        n_phase_pos := fun _ ↦ zero_lt_one }
    let cache := synchronizedCache net (fun _ ↦ 1) (fun _ k ↦ Fin.elim0 k) (fun _ _ ↦ 0)
    let W0 : Matrix (Fin (net.M_b 0)) (Fin (net.M_RF 0)) ℂ := 1
    let V0 : ∀ j : Fin (net.D_b 0), Matrix (Fin (net.M_RF 0)) (Fin (net.d_dl 0 j)) ℂ := fun _ ↦ 1
    let literal1068 : ℝ := ∑ j : Fin (net.D_b 0),
      (net.w_dl 0 j *
          logReDet ((1 : Matrix (Fin (net.d_dl 0 j)) (Fin (net.d_dl 0 j)) ℂ) +
            (V0 j)ᴴ * W0ᴴ * zDL1 cache 0 j * W0 * V0 j) -
        reTrace ((V0 j)ᴴ * W0ᴴ * zDL2 cache 0 j 1 * W0 * V0 j) + 1 * net.p_bs 0)
    literal1068 - localDLCellLagrangian cache 0 1 W0 V0 = 1 ∧
      literal1068 ≠ localDLCellLagrangian cache 0 1 W0 V0 ∧
      localDLCellLagrangian cache 0 1 W0 V0 =
        cellDLPowLagrangian cache 0 W0 V0 1 (fun _ ↦ 1) := by
  intro net cache W0 V0 literal1068
  have h1 : ∀ j : Fin (net.D_b 0), zDL1 cache 0 j = 1 := fun j ↦ by
    have hR : cache.R_dl_inv 0 j = (dlInterferenceCov net (fun _ k ↦ Fin.elim0 k)
        (fun _ _ ↦ 0) 0 j)⁻¹ := rfl
    rw [zDL1_def, hR, MulticellFDNetwork.H_dl_def]
    simp [dlInterferenceCov_def, dlTotalCov_def, net]
  have h2 : ∀ j : Fin (net.D_b 0), zDL2 cache 0 j 1 = 1 := fun j ↦ by
    have hlin_eq : cache.L_dl_in 0 j =
        gradDLInCellUL net (fun _ ↦ 1) (fun _ k ↦ Fin.elim0 k) (fun _ _ ↦ 0) 0 +
          gradDLInCellDL net (fun _ k ↦ Fin.elim0 k) (fun _ _ ↦ 0) 0 j := rfl
    have hlout_eq : cache.L_dl_out 0 j =
        gradDLOutCellUL net (fun _ ↦ 1) (fun _ k ↦ Fin.elim0 k) (fun _ _ ↦ 0) 0 +
          gradDLOutCellDL net (fun _ k ↦ Fin.elim0 k) (fun _ _ ↦ 0) 0 := rfl
    rw [zDL2_def]
    have hlin : cache.L_dl_in 0 j = 0 := by
      rw [hlin_eq]
      simp [gradDLInCellUL_def, gradDLInCellDL_def, ldrChannelPullback_def,
        dlRateDiffInv_def, dlTotalCov_def, dlInterferenceCov_def, net]
    have hlout : cache.L_dl_out 0 j = 0 := by
      rw [hlout_eq]
      simp [gradDLOutCellUL_def, gradDLOutCellDL_def, net]
    rw [hlin, hlout, zero_add, zero_add, Complex.ofReal_one, one_smul]
  have hterm : ∀ j : Fin (net.D_b 0),
      net.w_dl 0 j * logReDet ((1 : Matrix (Fin (net.d_dl 0 j)) (Fin (net.d_dl 0 j)) ℂ) +
        (V0 j)ᴴ * W0ᴴ * zDL1 cache 0 j * W0 * V0 j) -
      reTrace ((V0 j)ᴴ * W0ᴴ * zDL2 cache 0 j 1 * W0 * V0 j) = Real.log 2 - 1 := fun j ↦ by
    rw [h1 j, h2 j]
    simp only [W0, V0, net, Matrix.conjTranspose_one, one_mul, reTrace_def, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_one, Complex.one_re, logReDet_def]
    have hdet2 : ((1 : Matrix (Fin 1) (Fin 1) ℂ) + 1).det = 2 := by
      rw [show (1 : Matrix (Fin 1) (Fin 1) ℂ) + 1 = (2 : ℂ) • 1 by ext i j; simp; ring,
        Matrix.det_smul, Matrix.det_one]; norm_num
    rw [hdet2]; norm_num
  have hlit : literal1068 = 2 * Real.log 2 := by
    have hsum : literal1068 = ∑ j : Fin (net.D_b 0), Real.log 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        have ht := hterm j
        rw [show 1 * net.p_bs 0 = 1 by simp [net]]
        linarith
    rw [hsum]; simp [net]
  have hloc : localDLCellLagrangian cache 0 1 W0 V0 = 2 * Real.log 2 - 1 := by
    rw [localDLCellLagrangian_def]
    simp_rw [hterm]
    simp [net]; ring
  have hcell : cellDLPowLagrangian cache 0 W0 V0 1 (fun _ ↦ 1) =
      localDLCellLagrangian cache 0 1 W0 V0 := by
    rw [cellDLPowLagrangian_def, localDLCellLagrangian_def]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [powerAllocObj_def]
    simp only [Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨?_, ?_, hcell.symm⟩
  · rw [hlit, hloc]; ring
  · rw [hlit, hloc]; linarith

/-- Concrete 3-cell (`B = 3, U_b = 1, D_b = 0`) single-antenna network witnessing non-convergence
of synchronous parallel & distributed MM (Section V-C, `main.tex:1193–1194`): channels
`H_{0,0} = H_{1,1} = 1`, `H_{2,2} = 2`, `H_{0,1} = H_{1,0} = 2`, `H_{2,0} = H_{2,1} = 1`, with
unit noise, weights, and power budgets (`σ = 1, w = 1, p = 1, k = 0, β = 0`). -/
noncomputable abbrev nonConvergenceCounterexampleNet : MulticellFDNetwork :=
  { B := 3, D_b := fun _ ↦ 0, U_b := fun _ ↦ 1, M_b := fun _ ↦ 1, N_b := fun _ ↦ 1,
    M_RF := fun _ ↦ 1, N_RF := fun _ ↦ 1, N_dl := fun _ j ↦ Fin.elim0 j, M_ul := fun _ _ ↦ 1,
    d_dl := fun _ j ↦ Fin.elim0 j, d_ul := fun _ _ ↦ 1, n_phase := fun _ ↦ 1,
    k_ul := fun _ _ ↦ 0, beta_dl := fun _ j ↦ Fin.elim0 j, k_bs := fun _ ↦ 0,
    beta_bs := fun _ ↦ 0, sigma_bs_sq := fun _ ↦ 1, sigma_dl_sq := fun _ j ↦ Fin.elim0 j,
    w_ul := fun _ _ ↦ 1, w_dl := fun _ j ↦ Fin.elim0 j, p_ul := fun _ _ ↦ 1, p_bs := fun _ ↦ 0,
    H_bs_dl := fun _ j _ ↦ Fin.elim0 j,
    H_ul_bs := fun b c _ ↦
      if b.1 = 0 ∧ c.1 = 0 then (1 : Matrix (Fin 1) (Fin 1) ℂ)
      else if b.1 = 1 ∧ c.1 = 1 then 1
      else if b.1 = 2 ∧ c.1 = 2 then (2 : ℂ) • 1
      else if (b.1 = 0 ∧ c.1 = 1) ∨ (b.1 = 1 ∧ c.1 = 0) then (2 : ℂ) • 1
      else if b.1 = 2 ∧ (c.1 = 0 ∨ c.1 = 1) then 1
      else 0,
    H_ci := fun _ j _ _ ↦ Fin.elim0 j, H_bs_bs := fun _ _ ↦ 0,
    sigma_bs_sq_pos := fun _ ↦ zero_lt_one, sigma_dl_sq_pos := fun _ j ↦ Fin.elim0 j,
    k_ul_nonneg := fun _ _ ↦ le_rfl, beta_dl_nonneg := fun _ j ↦ Fin.elim0 j,
    k_bs_nonneg := fun _ ↦ le_rfl, beta_bs_nonneg := fun _ ↦ le_rfl,
    w_ul_nonneg := fun _ _ ↦ zero_le_one, w_dl_nonneg := fun _ j ↦ Fin.elim0 j,
    p_ul_nonneg := fun _ _ ↦ zero_le_one, p_bs_nonneg := fun _ ↦ le_rfl,
    n_phase_pos := fun _ ↦ zero_lt_one }

/-- State 0 (`p = (0, 0, 1)`) and State 1 (`p = (1/4, 1/4, 1)`) form an exact 2-cycle of
simultaneous constrained local-cache maximizers for synchronous P&D-HYBF along which `globalWSR`
drops strictly from `ln 5` to `ln (297 / 64)` and oscillates forever without converging. -/
theorem erratum_pdHYBF_nonconvergence_twoCycle :
    let F : CombinerFamily nonConvergenceCounterexampleNet := fun _ ↦ 1
    let Q : DLCovFamily nonConvergenceCounterexampleNet := fun _ j ↦ Fin.elim0 j
    let mkBf : (Fin 3 → ℝ) → HybridBeamformer nonConvergenceCounterexampleNet := fun amp ↦
      { U := fun b _ ↦ (amp b : ℂ) • 1
        V := fun _ j ↦ Fin.elim0 j
        W := fun _ ↦ 1
        F := F }
    let bf0 := mkBf ![0, 0, 1]
    let bf1 := mkBf ![1 / 2, 1 / 2, 1]
    let lam0 : Fin 3 → Fin 1 → ℝ := fun b _ ↦ if b.1 = 2 then 4 / 5 else 0
    let lam1 : Fin 3 → Fin 1 → ℝ := fun b _ ↦ if b.1 = 2 then 8 / 11 else 0
    let step : ℕ → HybridBeamformer nonConvergenceCounterexampleNet :=
      fun t ↦ if t % 2 = 0 then bf0 else bf1
    IsWSRFeasible bf0 ∧ IsWSRFeasible bf1 ∧
      (∀ b : Fin 3, ∀ k : Fin 1, ∀ U : Matrix (Fin 1) (Fin 1) ℂ,
        reTrace (U * Uᴴ) ≤ nonConvergenceCounterexampleNet.p_ul b k →
        localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
          (ulTransmitCov bf0) Q) b k (F b) 0 U ≤
        localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
          (ulTransmitCov bf0) Q) b k (F b) 0 (bf1.U b k)) ∧
      (∀ b : Fin 3, ∀ k : Fin 1, ∀ U : Matrix (Fin 1) (Fin 1) ℂ,
        localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
          (ulTransmitCov bf0) Q) b k (F b) (lam0 b k) U ≤
        localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
          (ulTransmitCov bf0) Q) b k (F b) (lam0 b k) (bf1.U b k)) ∧
      (∀ b : Fin 3, ∀ k : Fin 1, ∀ U : Matrix (Fin 1) (Fin 1) ℂ,
        reTrace (U * Uᴴ) ≤ nonConvergenceCounterexampleNet.p_ul b k →
        localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
          (ulTransmitCov bf1) Q) b k (F b) 0 U ≤
        localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
          (ulTransmitCov bf1) Q) b k (F b) 0 (bf0.U b k)) ∧
      (∀ b : Fin 3, ∀ k : Fin 1, ∀ U : Matrix (Fin 1) (Fin 1) ℂ,
        localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
          (ulTransmitCov bf1) Q) b k (F b) (lam1 b k) U ≤
        localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
          (ulTransmitCov bf1) Q) b k (F b) (lam1 b k) (bf0.U b k)) ∧
      globalWSR (step 0) = Real.log 5 ∧
      globalWSR (step 1) = Real.log (297 / 64) ∧
      globalWSR (step 1) < globalWSR (step 0) ∧
      (∀ t : ℕ, step (t + 2) = step t) ∧
      ¬ ∃ L : ℝ, Tendsto (fun t ↦ globalWSR (step t)) atTop (nhds L) := by
  intro F Q mkBf bf0 bf1 lam0 lam1 step
  have hphase1 : (1 : ℂ) ∈ phaseAlphabet 1 := by
    rw [phaseAlphabet_def]; exact ⟨0, by simp⟩
  have hT_eq (amp : Fin 3 → ℝ) (b : Fin 3) (k : Fin 1) :
      ulTransmitCov (mkBf amp) b k = ((amp b ^ 2 : ℝ) : ℂ) • 1 := by
    rw [ulTransmitCov_def]; ext i j; fin_cases i; fin_cases j
    simp [mkBf, sq]
  have hfeas (amp : Fin 3 → ℝ) (hamp : ∀ b, amp b ^ 2 ≤ 1) : IsWSRFeasible (mkBf amp) := by
    rw [isWSRFeasible_iff, isULPowerFeasible_iff, isDLPowerFeasible_iff, isPhaseFeasible_iff]
    refine ⟨fun b k ↦ ?_, fun b ↦ ?_, fun b ↦ ⟨fun m n ↦ ?_, fun m n ↦ ?_⟩⟩
    · rw [hT_eq, reTrace_def, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        Fintype.card_fin, Nat.cast_one, mul_one, Complex.ofReal_re]
      exact hamp b
    · simp [nonConvergenceCounterexampleNet]
    · change ((mkBf amp).W b m n) ∈ phaseAlphabet 1
      change (1 : Matrix (Fin 1) (Fin 1) ℂ) m n ∈ phaseAlphabet 1
      fin_cases m; fin_cases n; simpa using hphase1
    · change ((mkBf amp).F b m n) ∈ phaseAlphabet 1
      change (1 : Matrix (Fin 1) (Fin 1) ℂ) m n ∈ phaseAlphabet 1
      fin_cases m; fin_cases n; simpa using hphase1
  have hnorm1 (U : Matrix (Fin 1) (Fin 1) ℂ) :
      U * Uᴴ = ((Complex.normSq (U 0 0) : ℝ) : ℂ) • 1 ∧
      Uᴴ * U = ((Complex.normSq (U 0 0) : ℝ) : ℂ) • 1 ∧
      reTrace (U * Uᴴ) = Complex.normSq (U 0 0) := by
    have hm1 : U * Uᴴ = ((Complex.normSq (U 0 0) : ℝ) : ℂ) • 1 := by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      change U 0 0 * (starRingEnd ℂ) (U 0 0) = ((Complex.normSq (U 0 0) : ℝ) : ℂ) * 1
      rw [Complex.mul_conj, mul_one]
    have hm2 : Uᴴ * U = ((Complex.normSq (U 0 0) : ℝ) : ℂ) • 1 := by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      change (starRingEnd ℂ) (U 0 0) * U 0 0 = ((Complex.normSq (U 0 0) : ℝ) : ℂ) * 1
      rw [mul_comm, Complex.mul_conj, mul_one]
    refine ⟨hm1, hm2, ?_⟩
    rw [hm1, reTrace_def, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      Fintype.card_fin, Nat.cast_one, mul_one, Complex.ofReal_re]
  have hH_val (b c : Fin 3) :
      nonConvergenceCounterexampleNet.H_ul_bs b c 0 =
        ((if b.1 = 0 ∧ c.1 = 0 then (1 : ℝ)
          else if b.1 = 1 ∧ c.1 = 1 then 1
          else if b.1 = 2 ∧ c.1 = 2 then 2
          else if (b.1 = 0 ∧ c.1 = 1) ∨ (b.1 = 1 ∧ c.1 = 0) then 2
          else if b.1 = 2 ∧ (c.1 = 0 ∨ c.1 = 1) then 1
          else 0 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    fin_cases b <;> fin_cases c <;>
      simp [nonConvergenceCounterexampleNet]
  have hRint_gen (amp : Fin 3 → ℝ) (b : Fin 3) :
      ulInterferenceCov nonConvergenceCounterexampleNet F (ulTransmitCov (mkBf amp)) Q b 0 =
        ((1 + ∑ c ∈ Finset.univ.erase b,
          (if b.1 = 0 ∧ c.1 = 0 then (1 : ℝ)
           else if b.1 = 1 ∧ c.1 = 1 then 1
           else if b.1 = 2 ∧ c.1 = 2 then 2
           else if (b.1 = 0 ∧ c.1 = 1) ∨ (b.1 = 1 ∧ c.1 = 0) then 2
           else if b.1 = 2 ∧ (c.1 = 0 ∨ c.1 = 1) then 1
           else 0) ^ 2 * amp c ^ 2 : ℝ) : ℂ) • 1 := by
    rw [ulInterferenceCov_eq_of_beta_bs_zero _ _ _ _ (by simp),
      ulAntennaInterferenceCov_def, ulAntennaTotalCov_def]
    simp only [F, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Fin.sum_univ_one,
      Fin.sum_univ_zero, Matrix.zero_mul, Complex.ofReal_one, one_smul, add_zero,
      Complex.ofReal_zero, zero_smul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    simp only [MulticellFDNetwork.H_ul_def, hT_eq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one]
    fin_cases b <;>
      (simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
       ext i j; fin_cases i; fin_cases j; simp; ring)
  have hRtot_gen (amp : Fin 3 → ℝ) (b : Fin 3) :
      ulTotalCov nonConvergenceCounterexampleNet F (ulTransmitCov (mkBf amp)) Q b =
        ((1 + ∑ c : Fin 3,
          (if b.1 = 0 ∧ c.1 = 0 then (1 : ℝ)
           else if b.1 = 1 ∧ c.1 = 1 then 1
           else if b.1 = 2 ∧ c.1 = 2 then 2
           else if (b.1 = 0 ∧ c.1 = 1) ∨ (b.1 = 1 ∧ c.1 = 0) then 2
           else if b.1 = 2 ∧ (c.1 = 0 ∨ c.1 = 1) then 1
           else 0) ^ 2 * amp c ^ 2 : ℝ) : ℂ) • 1 := by
    rw [← ulInterferenceCov_add_signal nonConvergenceCounterexampleNet F (ulTransmitCov (mkBf amp))
      Q b 0, hRint_gen, hT_eq, MulticellFDNetwork.H_ul_def, hH_val]
    simp only [F, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_smul,
      Matrix.conjTranspose_smul, smul_smul, ← Complex.ofReal_mul, ← sq]
    fin_cases b <;>
      (simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
       ext i j; fin_cases i; fin_cases j; simp; ring)
  have hRint0 : ∀ b : Fin 3,
      ulInterferenceCov nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q b 0 =
        ((if b.1 = 0 then 1 else if b.1 = 1 then 1 else 1 : ℝ) : ℂ) • 1 := fun b ↦ by
    have h := hRint_gen ![0, 0, 1] b
    dsimp only [bf0]
    fin_cases b <;> simpa [Fin.sum_univ_three, Finset.sum_erase_eq_sub] using h
  have hRtot0 : ∀ b : Fin 3,
      ulTotalCov nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q b =
        ((if b.1 = 0 then 1 else if b.1 = 1 then 1 else 5 : ℝ) : ℂ) • 1 := fun b ↦ by
    have h := hRtot_gen ![0, 0, 1] b
    dsimp only [bf0]
    fin_cases b
    · rw [h]; congr 1; simp [Fin.sum_univ_three]
    · rw [h]; congr 1; simp [Fin.sum_univ_three]
    · rw [h]; congr 1; simp [Fin.sum_univ_three]; norm_num
  have hRint1 : ∀ b : Fin 3,
      ulInterferenceCov nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q b 0 =
        ((if b.1 = 0 then 2 else if b.1 = 1 then 2 else 3 / 2 : ℝ) : ℂ) • 1 := fun b ↦ by
    have h := hRint_gen ![1 / 2, 1 / 2, 1] b
    dsimp only [bf1]
    fin_cases b <;>
      (rw [h]; congr 1; simp [Fin.sum_univ_three, Finset.sum_erase_eq_sub]; norm_num)
  have hRtot1 : ∀ b : Fin 3,
      ulTotalCov nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q b =
        ((if b.1 = 0 then 9 / 4 else if b.1 = 1 then 9 / 4 else 11 / 2 : ℝ) : ℂ) • 1 := fun b ↦ by
    have h := hRtot_gen ![1 / 2, 1 / 2, 1] b
    dsimp only [bf1]
    fin_cases b <;> (rw [h]; congr 1; simp [Fin.sum_univ_three]; norm_num)
  have hz_eval (bf_ref : HybridBeamformer nonConvergenceCounterexampleNet) (lam_v : Fin 3 → ℝ)
      (a1 a2 : Fin 3 → ℝ)
      (hz1 : ∀ b : Fin 3,
        zUL1 (synchronizedCache nonConvergenceCounterexampleNet F (ulTransmitCov bf_ref) Q)
          (F b) 0 = ((a1 b : ℝ) : ℂ) • 1)
      (hz2 : ∀ b : Fin 3,
        zUL2 (synchronizedCache nonConvergenceCounterexampleNet F (ulTransmitCov bf_ref) Q)
          b 0 (lam_v b) = ((a2 b : ℝ) : ℂ) • 1)
      (b : Fin 3) (U : Matrix (Fin 1) (Fin 1) ℂ) :
      localULLinkLagrangian
        (synchronizedCache nonConvergenceCounterexampleNet F (ulTransmitCov bf_ref) Q)
        b 0 (F b) (lam_v b) U =
        Real.log (1 + a1 b * Complex.normSq (U 0 0)) - a2 b * Complex.normSq (U 0 0) +
          lam_v b := by
    obtain ⟨_, hUU, _⟩ := hnorm1 U
    have harg1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) +
        Uᴴ * zUL1 (synchronizedCache nonConvergenceCounterexampleNet F (ulTransmitCov bf_ref) Q)
          (F b) 0 * U = ((1 + a1 b * Complex.normSq (U 0 0) : ℝ) : ℂ) • 1 := by
      rw [hz1 b, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, smul_smul,
        ← Complex.ofReal_mul]
      ext i j; fin_cases i; fin_cases j; simp [mul_comm]
    have harg2 : Uᴴ * zUL2 (synchronizedCache nonConvergenceCounterexampleNet F
        (ulTransmitCov bf_ref) Q) b 0 (lam_v b) * U =
        ((a2 b * Complex.normSq (U 0 0) : ℝ) : ℂ) • 1 := by
      rw [hz2 b, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, smul_smul,
        ← Complex.ofReal_mul]
    rw [localULLinkLagrangian_def, harg1, harg2, logReDet_def, Matrix.det_smul, Matrix.det_one,
      reTrace_def, Matrix.trace_smul, Matrix.trace_one]
    simp
  have h1_s0 : ∀ b : Fin 3,
      zUL1 (synchronizedCache nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q) (F b) 0 =
        ((if b.1 = 0 then (1 : ℝ) else if b.1 = 1 then 1 else 4 : ℝ) : ℂ) • 1 := fun b ↦ by
    rw [synchronizedCache_zUL1_eq, sigmaUL1_def, hRint0]
    fin_cases b
    · simp only [F, Matrix.conjTranspose_one, Matrix.mul_one, MulticellFDNetwork.H_ul_def]
      ext i j; fin_cases i; fin_cases j; simp
    · simp only [F, Matrix.conjTranspose_one, Matrix.mul_one, MulticellFDNetwork.H_ul_def]
      ext i j; fin_cases i; fin_cases j; simp
    · simp only [F, Matrix.conjTranspose_one, Matrix.mul_one, MulticellFDNetwork.H_ul_def]
      ext i j; fin_cases i; fin_cases j; simp; norm_num
  have h2_s0 : ∀ (lam_v : Fin 3 → ℝ) (b : Fin 3),
      zUL2 (synchronizedCache nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q)
        b 0 (lam_v b) =
        (((if b.1 = 0 then (4 / 5 : ℝ) else if b.1 = 1 then 4 / 5 else 0) +
          lam_v b : ℝ) : ℂ) • 1 := fun lam_v b ↦ by
    rw [synchronizedCache_zUL2_eq nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q
        (fun c _ ↦ lam_v c) b 0,
      sigmaUL2_def, gradULInCell_def, gradULToInCellDL_def, gradULOutCellDL_def,
      gradULOutCellUL_def]
    have hdiff : ∀ c : Fin 3, ulRateDiffInv nonConvergenceCounterexampleNet F
        (ulTransmitCov bf0) Q c 0 =
        ((if c.1 = 2 then (4 / 5 : ℝ) else 0 : ℝ) : ℂ) • 1 := fun c ↦ by
      rw [ulRateDiffInv_def, hRint0, hRtot0]
      fin_cases c
      · ext i j; fin_cases i; fin_cases j; simp
      · ext i j; fin_cases i; fin_cases j; simp
      · ext i j; fin_cases i; fin_cases j; simp; norm_num
    fin_cases b
    · simp only [Fin.sum_univ_zero, add_zero, F, Matrix.conjTranspose_one, Matrix.one_mul,
        ldrChannelPullback_def, hdiff, hH_val, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
        zero_smul, Fin.sum_univ_one]
      simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
      ext i j; fin_cases i; fin_cases j; simp
    · simp only [Fin.sum_univ_zero, add_zero, F, Matrix.conjTranspose_one, Matrix.one_mul,
        ldrChannelPullback_def, hdiff, hH_val, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
        zero_smul, Fin.sum_univ_one]
      simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
      ext i j; fin_cases i; fin_cases j; simp
    · simp only [Fin.sum_univ_zero, add_zero, F, Matrix.conjTranspose_one, Matrix.one_mul,
        ldrChannelPullback_def, hdiff, hH_val, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
        zero_smul, Fin.sum_univ_one]
      simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
      ext i j; fin_cases i; fin_cases j; simp
  have hinv (r : ℝ) (hr : r ≠ 0) :
      (((r : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = ((r⁻¹ : ℝ) : ℂ) • 1 :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_cast; simp [hr])
  have h1_s1 : ∀ b : Fin 3,
      zUL1 (synchronizedCache nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q) (F b) 0 =
        ((if b.1 = 0 then (1 / 2 : ℝ) else if b.1 = 1 then 1 / 2 else 8 / 3 : ℝ) : ℂ) • 1 :=
    fun b ↦ by
      rw [synchronizedCache_zUL1_eq, sigmaUL1_def, hRint1, MulticellFDNetwork.H_ul_def]
      fin_cases b
      · simp only [↓reduceIte, hinv 2 (by norm_num), F]
        ext i j; fin_cases i; fin_cases j; simp
      · simp only [one_ne_zero, ↓reduceIte, hinv 2 (by norm_num), F]
        ext i j; fin_cases i; fin_cases j; simp
      · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one,
          hinv (3 / 2) (by norm_num), F]
        ext i j; fin_cases i; fin_cases j; simp; norm_num
  have h2_s1 : ∀ (lam_v : Fin 3 → ℝ) (b : Fin 3),
      zUL2 (synchronizedCache nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q)
        b 0 (lam_v b) =
        (((if b.1 = 0 then (70 / 99 : ℝ) else if b.1 = 1 then 70 / 99 else 0) +
          lam_v b : ℝ) : ℂ) • 1 := fun lam_v b ↦ by
    rw [synchronizedCache_zUL2_eq nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q
        (fun c _ ↦ lam_v c) b 0,
      sigmaUL2_def, gradULInCell_def, gradULToInCellDL_def, gradULOutCellDL_def,
      gradULOutCellUL_def]
    have hdiff : ∀ c : Fin 3, ulRateDiffInv nonConvergenceCounterexampleNet F
        (ulTransmitCov bf1) Q c 0 =
        ((if c.1 = 2 then (16 / 33 : ℝ) else 1 / 18 : ℝ) : ℂ) • 1 := fun c ↦ by
      rw [ulRateDiffInv_def, hRint1, hRtot1]
      fin_cases c
      · simp only [↓reduceIte]
        rw [hinv 2 (by norm_num), hinv (9 / 4) (by norm_num)]
        ext i j; fin_cases i; fin_cases j; simp; norm_num
      · simp only [one_ne_zero, ↓reduceIte]
        rw [hinv 2 (by norm_num), hinv (9 / 4) (by norm_num)]
        ext i j; fin_cases i; fin_cases j; simp; norm_num
      · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
        rw [hinv (3 / 2) (by norm_num), hinv (11 / 2) (by norm_num)]
        ext i j; fin_cases i; fin_cases j; simp; norm_num
    fin_cases b
    · simp only [Fin.sum_univ_zero, add_zero, F, Matrix.conjTranspose_one, Matrix.one_mul,
        ldrChannelPullback_def, hdiff, hH_val, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
        zero_smul, Fin.sum_univ_one]
      simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    · simp only [Fin.sum_univ_zero, add_zero, F, Matrix.conjTranspose_one, Matrix.one_mul,
        ldrChannelPullback_def, hdiff, hH_val, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
        zero_smul, Fin.sum_univ_one]
      simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    · simp only [Fin.sum_univ_zero, add_zero, F, Matrix.conjTranspose_one, Matrix.one_mul,
        ldrChannelPullback_def, hdiff, MulticellFDNetwork.H_ul_def, Complex.ofReal_one,
        Complex.ofReal_zero, one_smul, zero_smul, Fin.sum_univ_one]
      simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
      ext i j; fin_cases i; fin_cases j; simp
  have hscal_opt : ∀ (a b_val p : ℝ), 0 < a → 0 < b_val →
      p = max 0 (1 / b_val - a⁻¹) → ∀ q : ℝ, 0 ≤ q →
        Real.log (1 + a * q) - b_val * q ≤ Real.log (1 + a * p) - b_val * p := by
    intro a b_val p ha hb hopt q hq
    subst hopt
    have hsw := scalar_waterfilling_le (w := 1 / b_val) (μ := a) (p := q)
      (one_div_nonneg.mpr hb.le) ha.le hq
    have hpow : optStreamPower (1 / b_val) a = max 0 (1 / b_val - a⁻¹) := by
      rw [optStreamPower_def]; simp [ha]
    rw [hpow] at hsw
    have hm := mul_le_mul_of_nonneg_left hsw hb.le
    have hL : b_val * (1 / b_val * Real.log (1 + a * q) - q) =
        Real.log (1 + a * q) - b_val * q := by field_simp [hb.ne']
    have hR : b_val * (1 / b_val * Real.log (1 + a * max 0 (1 / b_val - a⁻¹)) -
        max 0 (1 / b_val - a⁻¹)) =
        Real.log (1 + a * max 0 (1 / b_val - a⁻¹)) - b_val * max 0 (1 / b_val - a⁻¹) := by
      field_simp [hb.ne']
    rwa [hL, hR] at hm
  have hmax_s0_c : ∀ b : Fin 3, ∀ k : Fin 1, ∀ U : Matrix (Fin 1) (Fin 1) ℂ,
      reTrace (U * Uᴴ) ≤ nonConvergenceCounterexampleNet.p_ul b k →
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
        (ulTransmitCov bf0) Q) b k (F b) 0 U ≤
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
        (ulTransmitCov bf0) Q) b k (F b) 0 (bf1.U b k) := by
    intro b k U hU; fin_cases k
    let a1 : Fin 3 → ℝ := fun c ↦ if c.1 = 0 then 1 else if c.1 = 1 then 1 else 4
    let a2 : Fin 3 → ℝ := fun c ↦ if c.1 = 0 then 4 / 5 else if c.1 = 1 then 4 / 5 else 0
    change localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
      (ulTransmitCov bf0) Q) b 0 (F b) 0 U ≤
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
      (ulTransmitCov bf0) Q) b 0 (F b) 0 (bf1.U b 0)
    rw [hz_eval bf0 (fun _ ↦ 0) a1 a2 h1_s0
        (fun c ↦ by simpa [a2] using h2_s0 (fun _ ↦ 0) c) b U,
      hz_eval bf0 (fun _ ↦ 0) a1 a2 h1_s0
        (fun c ↦ by simpa [a2] using h2_s0 (fun _ ↦ 0) c) b (bf1.U b 0)]
    obtain ⟨_, _, htrU⟩ := hnorm1 U
    have hq_nn : 0 ≤ Complex.normSq (U 0 0) := Complex.normSq_nonneg _
    have hq_le : Complex.normSq (U 0 0) ≤ 1 := by
      simpa [htrU, nonConvergenceCounterexampleNet] using hU
    have hbf1_sq : ∀ c : Fin 3, Complex.normSq (bf1.U c 0 0 0) =
        if c.1 = 2 then 1 else 1 / 4 := fun c ↦ by
      fin_cases c <;> simp [bf1, mkBf, Complex.normSq_apply] <;> norm_num
    fin_cases b
    · simp only [a1, a2, hbf1_sq, ↓reduceIte, add_zero]
      exact hscal_opt 1 (4 / 5) (1 / 4) (by norm_num) (by norm_num) (by norm_num) _ hq_nn
    · simp only [a1, a2, hbf1_sq, one_ne_zero, ↓reduceIte, add_zero]
      exact hscal_opt 1 (4 / 5) (1 / 4) (by norm_num) (by norm_num) (by norm_num) _ hq_nn
    · simp only [a1, a2, hbf1_sq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        ↓reduceIte, zero_mul, sub_zero, add_zero, mul_one]
      exact Real.log_le_log (by linarith) (by linarith)
  have hmax_s0_u : ∀ b : Fin 3, ∀ k : Fin 1, ∀ U : Matrix (Fin 1) (Fin 1) ℂ,
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
        (ulTransmitCov bf0) Q) b k (F b) (lam0 b k) U ≤
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
        (ulTransmitCov bf0) Q) b k (F b) (lam0 b k) (bf1.U b k) := by
    intro b k U; fin_cases k
    let a1 : Fin 3 → ℝ := fun c ↦ if c.1 = 0 then 1 else if c.1 = 1 then 1 else 4
    let a2 : Fin 3 → ℝ := fun _ ↦ 4 / 5
    have hz2_u : ∀ c : Fin 3,
        zUL2 (synchronizedCache nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q)
          c 0 (lam0 c 0) = ((a2 c : ℝ) : ℂ) • 1 := fun c ↦ by
      have h := h2_s0 (fun d ↦ lam0 d 0) c
      fin_cases c <;> (simp only [lam0, a2] at h ⊢; convert h using 2; norm_num)
    change localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
      (ulTransmitCov bf0) Q) b 0 (F b) (lam0 b 0) U ≤
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
      (ulTransmitCov bf0) Q) b 0 (F b) (lam0 b 0) (bf1.U b 0)
    rw [hz_eval bf0 (fun c ↦ lam0 c 0) a1 a2 h1_s0 hz2_u b U,
      hz_eval bf0 (fun c ↦ lam0 c 0) a1 a2 h1_s0 hz2_u b (bf1.U b 0)]
    have hbf1_sq : ∀ c : Fin 3, Complex.normSq (bf1.U c 0 0 0) =
        if c.1 = 2 then 1 else 1 / 4 := fun c ↦ by
      fin_cases c <;> simp [bf1, mkBf, Complex.normSq_apply] <;> norm_num
    refine add_le_add ?_ le_rfl
    fin_cases b
    · simp only [a1, a2, hbf1_sq, ↓reduceIte]
      exact hscal_opt 1 (4 / 5) (1 / 4) (by norm_num) (by norm_num) (by norm_num) _
        (Complex.normSq_nonneg _)
    · simp only [a1, a2, hbf1_sq, one_ne_zero, ↓reduceIte]
      exact hscal_opt 1 (4 / 5) (1 / 4) (by norm_num) (by norm_num) (by norm_num) _
        (Complex.normSq_nonneg _)
    · simp only [a1, a2, hbf1_sq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      exact hscal_opt 4 (4 / 5) 1 (by norm_num) (by norm_num) (by norm_num) _
        (Complex.normSq_nonneg _)
  have hmax_s1_c : ∀ b : Fin 3, ∀ k : Fin 1, ∀ U : Matrix (Fin 1) (Fin 1) ℂ,
      reTrace (U * Uᴴ) ≤ nonConvergenceCounterexampleNet.p_ul b k →
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
        (ulTransmitCov bf1) Q) b k (F b) 0 U ≤
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
        (ulTransmitCov bf1) Q) b k (F b) 0 (bf0.U b k) := by
    intro b k U hU; fin_cases k
    let a1 : Fin 3 → ℝ := fun c ↦ if c.1 = 0 then 1 / 2 else if c.1 = 1 then 1 / 2 else 8 / 3
    let a2 : Fin 3 → ℝ := fun c ↦ if c.1 = 0 then 70 / 99 else if c.1 = 1 then 70 / 99 else 0
    change localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
      (ulTransmitCov bf1) Q) b 0 (F b) 0 U ≤
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
      (ulTransmitCov bf1) Q) b 0 (F b) 0 (bf0.U b 0)
    rw [hz_eval bf1 (fun _ ↦ 0) a1 a2 h1_s1
        (fun c ↦ by simpa [a2] using h2_s1 (fun _ ↦ 0) c) b U,
      hz_eval bf1 (fun _ ↦ 0) a1 a2 h1_s1
        (fun c ↦ by simpa [a2] using h2_s1 (fun _ ↦ 0) c) b (bf0.U b 0)]
    obtain ⟨_, _, htrU⟩ := hnorm1 U
    have hq_nn : 0 ≤ Complex.normSq (U 0 0) := Complex.normSq_nonneg _
    have hq_le : Complex.normSq (U 0 0) ≤ 1 := by
      simpa [htrU, nonConvergenceCounterexampleNet] using hU
    have hbf0_sq : ∀ c : Fin 3, Complex.normSq (bf0.U c 0 0 0) =
        if c.1 = 2 then 1 else 0 := fun c ↦ by
      fin_cases c <;> simp [bf0, mkBf, Complex.normSq_apply]
    fin_cases b
    · simp only [a1, a2, hbf0_sq, ↓reduceIte, add_zero]
      exact hscal_opt (1 / 2) (70 / 99) 0 (by norm_num) (by norm_num) (by norm_num) _ hq_nn
    · simp only [a1, a2, hbf0_sq, one_ne_zero, ↓reduceIte, add_zero]
      exact hscal_opt (1 / 2) (70 / 99) 0 (by norm_num) (by norm_num) (by norm_num) _ hq_nn
    · simp only [a1, a2, hbf0_sq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        ↓reduceIte, zero_mul, sub_zero, add_zero, mul_one]
      exact Real.log_le_log (by linarith) (by linarith)
  have hmax_s1_u : ∀ b : Fin 3, ∀ k : Fin 1, ∀ U : Matrix (Fin 1) (Fin 1) ℂ,
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
        (ulTransmitCov bf1) Q) b k (F b) (lam1 b k) U ≤
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
        (ulTransmitCov bf1) Q) b k (F b) (lam1 b k) (bf0.U b k) := by
    intro b k U; fin_cases k
    let a1 : Fin 3 → ℝ := fun c ↦ if c.1 = 0 then 1 / 2 else if c.1 = 1 then 1 / 2 else 8 / 3
    let a2 : Fin 3 → ℝ := fun c ↦
      if c.1 = 0 then 70 / 99 else if c.1 = 1 then 70 / 99 else 8 / 11
    have hz2_u : ∀ c : Fin 3,
        zUL2 (synchronizedCache nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q)
          c 0 (lam1 c 0) = ((a2 c : ℝ) : ℂ) • 1 := fun c ↦ by
      have h := h2_s1 (fun d ↦ lam1 d 0) c
      fin_cases c <;> (simp only [lam1, a2] at h ⊢; convert h using 2; norm_num)
    change localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
      (ulTransmitCov bf1) Q) b 0 (F b) (lam1 b 0) U ≤
      localULLinkLagrangian (synchronizedCache nonConvergenceCounterexampleNet F
      (ulTransmitCov bf1) Q) b 0 (F b) (lam1 b 0) (bf0.U b 0)
    rw [hz_eval bf1 (fun c ↦ lam1 c 0) a1 a2 h1_s1 hz2_u b U,
      hz_eval bf1 (fun c ↦ lam1 c 0) a1 a2 h1_s1 hz2_u b (bf0.U b 0)]
    have hbf0_sq : ∀ c : Fin 3, Complex.normSq (bf0.U c 0 0 0) =
        if c.1 = 2 then 1 else 0 := fun c ↦ by
      fin_cases c <;> simp [bf0, mkBf, Complex.normSq_apply]
    refine add_le_add ?_ le_rfl
    fin_cases b
    · simp only [a1, a2, hbf0_sq, ↓reduceIte]
      exact hscal_opt (1 / 2) (70 / 99) 0 (by norm_num) (by norm_num) (by norm_num) _
        (Complex.normSq_nonneg _)
    · simp only [a1, a2, hbf0_sq, one_ne_zero, ↓reduceIte]
      exact hscal_opt (1 / 2) (70 / 99) 0 (by norm_num) (by norm_num) (by norm_num) _
        (Complex.normSq_nonneg _)
    · simp only [a1, a2, hbf0_sq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      exact hscal_opt (8 / 3) (8 / 11) 1 (by norm_num) (by norm_num) (by norm_num) _
        (Complex.normSq_nonneg _)
  have hwsr0 : globalWSR (step 0) = Real.log 5 := by
    have hstep0 : step 0 = bf0 := rfl
    have hF : bf0.F = F := rfl
    have hQ : dlTransmitCov bf0 = Q := by funext b j; exact j.elim0
    rw [hstep0, globalWSR_def, covGlobalWSR_def, Fin.sum_univ_three]
    simp only [cellULWSR_def, cellDLWSR_def, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero,
      ulWeightedRate_def, hF, hQ]
    change 1 * logReDet ((ulInterferenceCov nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q
        0 0)⁻¹ * ulTotalCov nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q 0) +
      1 * logReDet ((ulInterferenceCov nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q
        1 0)⁻¹ * ulTotalCov nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q 1) +
      1 * logReDet ((ulInterferenceCov nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q
        2 0)⁻¹ * ulTotalCov nonConvergenceCounterexampleNet F (ulTransmitCov bf0) Q 2) =
      Real.log 5
    rw [hRint0 0, hRtot0 0, hRint0 1, hRtot0 1, hRint0 2, hRtot0 2]
    norm_num [logReDet_def]
  have hwsr1 : globalWSR (step 1) = Real.log (297 / 64) := by
    have hstep1 : step 1 = bf1 := rfl
    have hF : bf1.F = F := rfl
    have hQ : dlTransmitCov bf1 = Q := by funext b j; exact j.elim0
    rw [hstep1, globalWSR_def, covGlobalWSR_def, Fin.sum_univ_three]
    simp only [cellULWSR_def, cellDLWSR_def, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero,
      ulWeightedRate_def, hF, hQ]
    change 1 * logReDet ((ulInterferenceCov nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q
        0 0)⁻¹ * ulTotalCov nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q 0) +
      1 * logReDet ((ulInterferenceCov nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q
        1 0)⁻¹ * ulTotalCov nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q 1) +
      1 * logReDet ((ulInterferenceCov nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q
        2 0)⁻¹ * ulTotalCov nonConvergenceCounterexampleNet F (ulTransmitCov bf1) Q 2) =
      Real.log (297 / 64)
    rw [hRint1 0, hRtot1 0, hRint1 1, hRtot1 1, hRint1 2, hRtot1 2]
    have hinv2 : ((((2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *
        (((9 / 4 : ℝ) : ℂ) • 1)) = ((9 / 8 : ℝ) : ℂ) • 1 := by
      rw [hinv 2 (by norm_num), Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
      congr 1; push_cast; norm_num
    have hinv3 : ((((3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *
        (((11 / 2 : ℝ) : ℂ) • 1)) = ((11 / 3 : ℝ) : ℂ) • 1 := by
      rw [hinv (3 / 2) (by norm_num), Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
      congr 1; push_cast; norm_num
    simp only [one_mul, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.val_two,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [hinv2, hinv3, logReDet_def, logReDet_def, Matrix.det_smul, Matrix.det_smul, Matrix.det_one]
    change Real.log ((((9 / 8 : ℝ) : ℂ) ^ 1 * 1).re) +
        Real.log ((((9 / 8 : ℝ) : ℂ) ^ 1 * 1).re) +
        Real.log ((((11 / 3 : ℝ) : ℂ) ^ 1 * 1).re) = Real.log (297 / 64)
    norm_num
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hper : ∀ t : ℕ, step (t + 2) = step t := fun t ↦ by
    simp [step]
  refine ⟨hfeas _ (fun b ↦ by fin_cases b <;> norm_num),
    hfeas _ (fun b ↦ by fin_cases b <;> norm_num),
    hmax_s0_c, hmax_s0_u, hmax_s1_c, hmax_s1_u, hwsr0, hwsr1, ?_, hper, ?_⟩
  · rw [hwsr0, hwsr1]; exact Real.log_lt_log (by norm_num) (by norm_num)
  · rintro ⟨L, hL⟩
    have h_even : Tendsto (fun k : ℕ ↦ globalWSR (step (2 * k))) atTop (nhds L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have h_odd : Tendsto (fun k : ℕ ↦ globalWSR (step (2 * k + 1))) atTop (nhds L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have h0' : (fun k : ℕ ↦ globalWSR (step (2 * k))) = fun _ ↦ Real.log 5 := by
      ext k; induction k with
      | zero => exact hwsr0
      | succ k ih => simpa [Nat.mul_add] using (congr_arg globalWSR (hper (2 * k))).trans ih
    have h1' : (fun k : ℕ ↦ globalWSR (step (2 * k + 1))) = fun _ ↦ Real.log (297 / 64) := by
      ext k; induction k with
      | zero => exact hwsr1
      | succ k ih =>
          simpa [Nat.mul_add, Nat.add_assoc] using (congr_arg globalWSR (hper (2 * k + 1))).trans ih
    rw [h0'] at h_even; rw [h1'] at h_odd
    have hlt : Real.log (297 / 64) < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith [tendsto_nhds_unique h_even tendsto_const_nhds,
      tendsto_nhds_unique h_odd tendsto_const_nhds]

end DistributedErrata

/-! ### 2. Section V-D asymptotic computational complexity analysis -/

section Complexity

/-- Per-iteration computational cost of centralized C-HYBF
(`\label{compl_C_HYBF}`, `main.tex:1222–1226`). -/
def centralizedComplexity (B U D N_RF N_dl M_RF M_b N_b d_dl d_ul N_ul : ℝ) : ℝ :=
  B ^ 2 * U ^ 2 * N_RF ^ 3 + B ^ 2 * U * D * N_dl ^ 3 + B ^ 2 * D ^ 2 * N_dl ^ 3 +
    B ^ 2 * D * U * N_RF ^ 3 + B * M_RF ^ 2 * M_b ^ 2 + B * N_RF * N_b ^ 2 +
    B * D * d_dl * M_RF ^ 2 + B * D * d_ul * N_ul ^ 2

/-- Worst-case per-processor DL cost for P&D-HYBF
(`\label{analisi_complessita}`, `main.tex:1234/1249`). -/
def pdDLComplexity (K B D U N_dl N_RF d_dl M_RF M_b : ℝ) : ℝ :=
  K * B * D * N_dl ^ 3 + K * B * U * N_RF ^ 3 + K * d_dl * M_RF ^ 2 + M_RF ^ 2 * M_b ^ 2

/-- Worst-case per-processor UL cost for P&D-HYBF
(`\label{analisi_complessita}`, `main.tex:1238/1253`). -/
def pdULComplexity (N B U D N_RF N_dl d_ul N_ul N_b : ℝ) : ℝ :=
  N * B * U * N_RF ^ 3 + N * B * D * N_dl ^ 3 + N * d_ul * N_ul ^ 2 + N_RF * N_b ^ 2

private lemma poly_linear_isBigO (a b : ℝ) :
    (fun x : ℝ ↦ a * x + b) =O[atTop] (fun x : ℝ ↦ x) := by
  have ha : (fun x : ℝ ↦ a * x) =O[atTop] (fun x : ℝ ↦ x) := by
    simpa [smul_eq_mul] using
      (Asymptotics.IsBigO.const_smul_self (f' := fun x : ℝ ↦ x) (l := atTop) a)
  have hb : (fun _ : ℝ ↦ b) =O[atTop] (fun x : ℝ ↦ x) :=
    Asymptotics.IsBigO.of_bound |b| <| Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ by
      simp only [Real.norm_eq_abs]; exact le_mul_of_one_le_right (abs_nonneg b)
        (le_trans hx (le_abs_self x))⟩
  exact ha.add hb

private lemma poly_quad_isTheta {a b c : ℝ} (ha : 0 < a) :
    (fun x : ℝ ↦ a * x ^ 2 + b * x + c) =Θ[atTop] (fun x : ℝ ↦ x ^ 2) := by
  have hO : (fun x : ℝ ↦ a * x ^ 2 + b * x + c) =O[atTop] (fun x : ℝ ↦ x ^ 2) := by
    have h1 : (fun x : ℝ ↦ a * x ^ 2) =O[atTop] (fun x : ℝ ↦ x ^ 2) := by
      simpa [smul_eq_mul] using
        (Asymptotics.IsBigO.const_smul_self (f' := fun x : ℝ ↦ x ^ 2) (l := atTop) a)
    have h2 : (fun x : ℝ ↦ b * x) =O[atTop] (fun x : ℝ ↦ x ^ 2) :=
      Asymptotics.IsBigO.of_bound |b| <| Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ by
        have hx0 : 0 ≤ x := zero_le_one.trans hx
        have hxx2 : x ≤ x ^ 2 := by nlinarith
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0]
        exact mul_le_mul_of_nonneg_left hxx2 (abs_nonneg b)⟩
    have h3 : (fun _ : ℝ ↦ c) =O[atTop] (fun x : ℝ ↦ x ^ 2) :=
      Asymptotics.IsBigO.of_bound |c| <| Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ by
        have hx0 : 0 ≤ x := zero_le_one.trans hx
        have h1x2 : 1 ≤ x ^ 2 := by nlinarith
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_nonneg hx0]
        exact le_mul_of_one_le_right (abs_nonneg c) h1x2⟩
    exact (h1.add h2).add h3
  have hOmega : (fun x : ℝ ↦ x ^ 2) =O[atTop] (fun x : ℝ ↦ a * x ^ 2 + b * x + c) := by
    refine Asymptotics.IsBigO.of_bound (2 / a) ?_
    refine Filter.eventually_atTop.mpr ⟨max 1 (2 * (|b| + |c|) / a), fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hx2 : 2 * (|b| + |c|) / a ≤ x := (le_max_right _ _).trans hx
    have hax : 2 * (|b| + |c|) ≤ a * x := by
      have hm := mul_le_mul_of_nonneg_left hx2 ha.le
      rwa [mul_div_cancel₀ _ ha.ne'] at hm
    have hbc : |b| * x + |c| ≤ (|b| + |c|) * x := by
      have hcx : |c| ≤ |c| * x := le_mul_of_one_le_right (abs_nonneg c) hx1
      linarith [add_mul |b| |c| x]
    have hneg : -b * x - c ≤ |b| * x + |c| := by
      linarith [neg_le_abs (b * x), neg_le_abs c, show |b * x| = |b| * x by
        rw [abs_mul, abs_of_nonneg (zero_le_one.trans hx1)]]
    have hlow : (a / 2) * x ^ 2 ≤ a * x ^ 2 + b * x + c := by
      have hxb : (|b| + |c|) * x ≤ (a / 2) * x ^ 2 := by nlinarith [zero_le_one.trans hx1]
      linarith
    have hnorm : ‖x ^ 2‖ ≤ (2 / a) * ‖a * x ^ 2 + b * x + c‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x),
        abs_of_nonneg (le_trans (by positivity) hlow)]
      have hm := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 / a)
      rwa [show 2 / a * ((a / 2) * x ^ 2) = x ^ 2 by field_simp [ha.ne']] at hm
    exact hnorm
  exact ⟨hO, hOmega⟩

private lemma linear_isLittleO_quad {a b c d e : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ a * x + b) =o[atTop] (fun x : ℝ ↦ c * x ^ 2 + d * x + e) := by
  have h1 : (fun x : ℝ ↦ a * x + b) =O[atTop] (fun x : ℝ ↦ x ^ 1) := by
    simpa [pow_one] using poly_linear_isBigO a b
  have h2 : (fun x : ℝ ↦ x ^ 1) =o[atTop] (fun x : ℝ ↦ x ^ 2) :=
    Asymptotics.isLittleO_pow_pow_atTop_of_lt (by norm_num : (1 : ℕ) < 2)
  have h3 : (fun x : ℝ ↦ x ^ 2) =O[atTop] (fun x : ℝ ↦ c * x ^ 2 + d * x + e) :=
    (poly_quad_isTheta (a := c) (b := d) (c := e) hc).isBigO_symm
  exact h1.trans_isLittleO (h2.trans_isBigO h3)

/-- Exact asymptotic scaling laws in cell count `B → ∞`: P&D-HYBF DL/UL worst-case complexities
scale as `O(B)`, whereas centralized C-HYBF scales as `Θ(B^2)` and dominates P&D-HYBF (`o`). -/
theorem complexity_asymptotics_in_cells
    {K N U D N_RF N_dl M_RF M_b N_b d_dl d_ul N_ul : ℝ}
    (hU : 0 < U) (hD : 0 < D) (hNRF : 0 < N_RF) (hNdl : 0 < N_dl) :
    ((fun B ↦ pdDLComplexity K B D U N_dl N_RF d_dl M_RF M_b) =O[atTop] (fun B ↦ B)) ∧
      ((fun B ↦ pdULComplexity N B U D N_RF N_dl d_ul N_ul N_b) =O[atTop] (fun B ↦ B)) ∧
      ((fun B ↦ centralizedComplexity B U D N_RF N_dl M_RF M_b N_b d_dl d_ul N_ul) =Θ[atTop]
        (fun B ↦ B ^ 2)) ∧
      ((fun B ↦ pdDLComplexity K B D U N_dl N_RF d_dl M_RF M_b) =o[atTop]
        (fun B ↦ centralizedComplexity B U D N_RF N_dl M_RF M_b N_b d_dl d_ul N_ul)) ∧
      ((fun B ↦ pdULComplexity N B U D N_RF N_dl d_ul N_ul N_b) =o[atTop]
        (fun B ↦ centralizedComplexity B U D N_RF N_dl M_RF M_b N_b d_dl d_ul N_ul)) := by
  have hdl_eq : (fun B ↦ pdDLComplexity K B D U N_dl N_RF d_dl M_RF M_b) =
      fun B ↦ (K * D * N_dl ^ 3 + K * U * N_RF ^ 3) * B +
        (K * d_dl * M_RF ^ 2 + M_RF ^ 2 * M_b ^ 2) := by
    ext B; dsimp [pdDLComplexity]; ring
  have hul_eq : (fun B ↦ pdULComplexity N B U D N_RF N_dl d_ul N_ul N_b) =
      fun B ↦ (N * U * N_RF ^ 3 + N * D * N_dl ^ 3) * B +
        (N * d_ul * N_ul ^ 2 + N_RF * N_b ^ 2) := by
    ext B; dsimp [pdULComplexity]; ring
  have hc_eq : (fun B ↦ centralizedComplexity B U D N_RF N_dl M_RF M_b N_b d_dl d_ul N_ul) =
      fun B ↦ (U ^ 2 * N_RF ^ 3 + U * D * N_dl ^ 3 + D ^ 2 * N_dl ^ 3 + D * U * N_RF ^ 3) *
        B ^ 2 + (M_RF ^ 2 * M_b ^ 2 + N_RF * N_b ^ 2 + D * d_dl * M_RF ^ 2 +
          D * d_ul * N_ul ^ 2) * B + 0 := by
    ext B; dsimp [centralizedComplexity]; ring
  have hc_pos :
      0 < U ^ 2 * N_RF ^ 3 + U * D * N_dl ^ 3 + D ^ 2 * N_dl ^ 3 + D * U * N_RF ^ 3 :=
    by positivity
  rw [hdl_eq, hul_eq, hc_eq]
  exact ⟨poly_linear_isBigO _ _, poly_linear_isBigO _ _, poly_quad_isTheta hc_pos,
    linear_isLittleO_quad hc_pos, linear_isLittleO_quad hc_pos⟩

/-- Exact asymptotic scaling laws in per-cell user density `(U = n, D = n), n → ∞` with fixed
`K, N, B`: P&D-HYBF scales as `O(n)`, whereas centralized C-HYBF scales as `Θ(n^2)`. -/
theorem complexity_asymptotics_in_users
    {K N B N_RF N_dl M_RF M_b N_b d_dl d_ul N_ul : ℝ}
    (hB : 0 < B) (hNRF : 0 < N_RF) (hNdl : 0 < N_dl) :
    ((fun n ↦ pdDLComplexity K B n n N_dl N_RF d_dl M_RF M_b) =O[atTop] (fun n ↦ n)) ∧
      ((fun n ↦ pdULComplexity N B n n N_RF N_dl d_ul N_ul N_b) =O[atTop] (fun n ↦ n)) ∧
      ((fun n ↦ centralizedComplexity B n n N_RF N_dl M_RF M_b N_b d_dl d_ul N_ul) =Θ[atTop]
        (fun n ↦ n ^ 2)) ∧
      ((fun n ↦ pdDLComplexity K B n n N_dl N_RF d_dl M_RF M_b) =o[atTop]
        (fun n ↦ centralizedComplexity B n n N_RF N_dl M_RF M_b N_b d_dl d_ul N_ul)) ∧
      ((fun n ↦ pdULComplexity N B n n N_RF N_dl d_ul N_ul N_b) =o[atTop]
        (fun n ↦ centralizedComplexity B n n N_RF N_dl M_RF M_b N_b d_dl d_ul N_ul)) := by
  have hdl_eq : (fun n ↦ pdDLComplexity K B n n N_dl N_RF d_dl M_RF M_b) =
      fun n ↦ (K * B * N_dl ^ 3 + K * B * N_RF ^ 3) * n +
        (K * d_dl * M_RF ^ 2 + M_RF ^ 2 * M_b ^ 2) := by
    ext n; dsimp [pdDLComplexity]; ring
  have hul_eq : (fun n ↦ pdULComplexity N B n n N_RF N_dl d_ul N_ul N_b) =
      fun n ↦ (N * B * N_RF ^ 3 + N * B * N_dl ^ 3) * n +
        (N * d_ul * N_ul ^ 2 + N_RF * N_b ^ 2) := by
    ext n; dsimp [pdULComplexity]; ring
  have hc_eq : (fun n ↦ centralizedComplexity B n n N_RF N_dl M_RF M_b N_b d_dl d_ul N_ul) =
      fun n ↦ (2 * B ^ 2 * N_RF ^ 3 + 2 * B ^ 2 * N_dl ^ 3) * n ^ 2 +
        (B * d_dl * M_RF ^ 2 + B * d_ul * N_ul ^ 2) * n +
        (B * M_RF ^ 2 * M_b ^ 2 + B * N_RF * N_b ^ 2) := by
    ext n; dsimp [centralizedComplexity]; ring
  have hc_pos : 0 < 2 * B ^ 2 * N_RF ^ 3 + 2 * B ^ 2 * N_dl ^ 3 := by positivity
  rw [hdl_eq, hul_eq, hc_eq]
  exact ⟨poly_linear_isBigO _ _, poly_linear_isBigO _ _, poly_quad_isTheta hc_pos,
    linear_isLittleO_quad hc_pos, linear_isLittleO_quad hc_pos⟩

end Complexity

/-! ### 3. Section VI benchmarks: FD-over-HD gain and two-cell end-to-end check -/

section Benchmarks

/-- Percentage FD-over-HD weighted sum-rate gain `(WSR_FD - WSR_HD) / WSR_HD * 100`
(`\label{simulazioni}`, `main.tex:1322`). -/
noncomputable def fdOverHdGainPct (wsr_fd wsr_hd : ℝ) : ℝ :=
  (wsr_fd - wsr_hd) / wsr_hd * 100

/-- Base-station signal-to-noise ratio `p_b / σ_b^2` (`\label{simulazioni}`, `main.tex:1324`). -/
noncomputable def snrValue (p_b sigma_sq : ℝ) : ℝ := p_b / sigma_sq

/-- Time-split interference-free half-duplex (HD) benchmark WSR with LDR noise, corresponding
to the time-separated HD benchmark of Section VI (`\label{simulazioni}`, `main.tex:1318`). -/
noncomputable def hdTimeSplitWSR {net : MulticellFDNetwork} (bf : HybridBeamformer net) : ℝ :=
  (1 / 2 : ℝ) * ∑ b : Fin net.B,
    ((∑ k : Fin (net.U_b b), net.w_ul b k *
      logReDet (1 + ((bf.F b)ᴴ * net.H_ul b k * bf.U b k)ᴴ *
        ((bf.F b)ᴴ * ((net.sigma_bs_sq b : ℂ) •
            (1 : Matrix (Fin (net.N_b b)) (Fin (net.N_b b)) ℂ)) * bf.F b +
          (net.beta_bs b : ℂ) • Matrix.diagonal ((bf.F b)ᴴ *
            (net.H_ul b k * ulTransmitCov bf b k * (net.H_ul b k)ᴴ) * bf.F b).diag +
          (bf.F b)ᴴ *
            (net.H_ul b k *
              ((net.k_ul b k : ℂ) • Matrix.diagonal (ulTransmitCov bf b k).diag) *
              (net.H_ul b k)ᴴ) * bf.F b)⁻¹ *
        ((bf.F b)ᴴ * net.H_ul b k * bf.U b k))) +
     (∑ j : Fin (net.D_b b), net.w_dl b j *
      logReDet (1 + (net.H_dl b j * bf.W b * bf.V b j)ᴴ *
        ((net.sigma_dl_sq b j : ℂ) • 1 +
          (net.beta_dl b j : ℂ) • Matrix.diagonal
            (net.H_dl b j * dlTransmitCov bf b j * (net.H_dl b j)ᴴ).diag +
          net.H_dl b j * ((net.k_bs b : ℂ) • Matrix.diagonal (dlTransmitCov bf b j).diag) *
            (net.H_dl b j)ᴴ)⁻¹ *
        (net.H_dl b j * bf.W b * bf.V b j))))

/-- Ideal FD doubling identity: when interference-free FD doubles symmetric HD
(`wsr_fd = 2 * wsr_hd` with `wsr_hd > 0`), `fdOverHdGainPct = 100`. -/
theorem fdOverHdGainPct_doubling {wsr_hd : ℝ} (hpos : 0 < wsr_hd) :
    fdOverHdGainPct (2 * wsr_hd) wsr_hd = 100 := by
  rw [fdOverHdGainPct]; field_simp [hpos.ne']; ring

private lemma det_re_one_add_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    (1 + M).det.re = ∏ i : n, (1 + hM.eigenvalues i) := by
  let U : Matrix n n ℂ := hM.eigenvectorUnitary.1
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  have hM_eq : M = U * Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose, U]
      using hM.spectral_theorem
  have hsum : 1 + M = U * Matrix.diagonal (fun i ↦ ((1 + hM.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    calc 1 + M
        = U * (1 : Matrix n n ℂ) * Uᴴ +
            U * Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) * Uᴴ := by
            rw [Matrix.mul_one, hUU, ← hM_eq]
      _ = U * (1 + Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ))) * Uᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = _ := by congr 2; ext i j; by_cases h : i = j <;> simp [h]
  rw [hsum, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
    Matrix.det_one, one_mul, Matrix.det_diagonal]
  norm_cast

private lemma prod_one_add_ge_one_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    1 ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    nlinarith [hf a]

private lemma prod_one_add_gt_one {ι : Type*} [Fintype ι] (i₀ : ι) (f : ι → ℝ)
    (hf0 : 0 < f i₀) (hf : ∀ i, 0 ≤ f i) :
    1 < ∏ i : ι, (1 + f i) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ 1 + f i) (Finset.mem_univ i₀)]
  have hrest := prod_one_add_ge_one_finset (Finset.univ.erase i₀) f hf
  nlinarith

/-- End-to-end two-cell benchmark verification: `twoCellFeasibleBeamformer` satisfies joint
power and phase-shifter feasibility, has column-injective analog and digital beamformers and
combiners, achieves strictly positive `0 < globalWSR twoCellFeasibleBeamformer`, and matches
`decoupledLagrangian` with `minorizedLagrangian` under `synchronizedCache`. -/
theorem twoCellBenchmark_endToEnd :
    IsWSRFeasible twoCellFeasibleBeamformer ∧
      (∀ b : Fin twoCellBenchmarkNetwork.B,
        Function.Injective (twoCellFeasibleBeamformer.F b).mulVec ∧
        Function.Injective (twoCellFeasibleBeamformer.W b).mulVec) ∧
      (∀ b k, Function.Injective (twoCellFeasibleBeamformer.U b k).mulVec) ∧
      (∀ b j, Function.Injective
        (twoCellFeasibleBeamformer.W b * twoCellFeasibleBeamformer.V b j).mulVec) ∧
      0 < globalWSR twoCellFeasibleBeamformer ∧
      decoupledLagrangian
        (synchronizedCache twoCellBenchmarkNetwork twoCellFeasibleBeamformer.F
          (ulTransmitCov twoCellFeasibleBeamformer) (dlTransmitCov twoCellFeasibleBeamformer))
        (fun _ _ ↦ 0) (fun _ ↦ 0) twoCellFeasibleBeamformer =
      minorizedLagrangian twoCellBenchmarkNetwork twoCellFeasibleBeamformer.F
        (ulTransmitCov twoCellFeasibleBeamformer) (dlTransmitCov twoCellFeasibleBeamformer)
        (fun _ _ ↦ 0) (fun _ ↦ 0) twoCellFeasibleBeamformer := by
  obtain ⟨hfeas, hFW, hUinj, hWVinj⟩ := twoCellFeasibleBeamformer_isWSRFeasible_and_injective
  have hT := posSemidef_ulTransmitCov twoCellFeasibleBeamformer
  have hQ := posSemidef_dlTransmitCov twoCellFeasibleBeamformer
  have hdl_pos : ∀ (b : Fin twoCellBenchmarkNetwork.B) (j : Fin (twoCellBenchmarkNetwork.D_b b)),
      0 < dlWeightedRate twoCellBenchmarkNetwork (ulTransmitCov twoCellFeasibleBeamformer)
        (dlTransmitCov twoCellFeasibleBeamformer) b j := by
    intro b j
    let R_int := dlInterferenceCov twoCellBenchmarkNetwork
      (ulTransmitCov twoCellFeasibleBeamformer) (dlTransmitCov twoCellFeasibleBeamformer) b j
    let R_tot := dlTotalCov twoCellBenchmarkNetwork
      (ulTransmitCov twoCellFeasibleBeamformer) (dlTransmitCov twoCellFeasibleBeamformer) b j
    have hR_int : R_int.PosDef := posDef_dlInterferenceCov twoCellBenchmarkNetwork hT hQ b j
    let L := twoCellBenchmarkNetwork.H_dl b j *
      (twoCellFeasibleBeamformer.W b * twoCellFeasibleBeamformer.V b j)
    have hL_inj : Function.Injective L.mulVec := by
      have hH_inj : Function.Injective (twoCellBenchmarkNetwork.H_dl b j).mulVec := by
        have hH : twoCellBenchmarkNetwork.H_dl b j =
            ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [MulticellFDNetwork.H_dl_def, twoCellBenchmarkNetwork_H_bs_dl]
          simp only [↓reduceIte, ← one_add_one_eq_two]
          ext i j'; by_cases hij : i = j' <;> simp [hij]
        rw [hH]
        change Function.Injective ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec
        intro x y hxy
        ext i
        have hi := congr_fun hxy i
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hi
        exact mul_left_cancel₀ (by norm_num) hi
      intro x y hxy
      have hxy' : (twoCellBenchmarkNetwork.H_dl b j).mulVec
            ((twoCellFeasibleBeamformer.W b * twoCellFeasibleBeamformer.V b j).mulVec x) =
          (twoCellBenchmarkNetwork.H_dl b j).mulVec
            ((twoCellFeasibleBeamformer.W b * twoCellFeasibleBeamformer.V b j).mulVec y) := by
        simpa only [Matrix.mulVec_mulVec] using hxy
      exact hWVinj b j (hH_inj hxy')
    have hsig_eq : twoCellBenchmarkNetwork.H_dl b j * dlTransmitCov twoCellFeasibleBeamformer b j *
        (twoCellBenchmarkNetwork.H_dl b j)ᴴ = L * Lᴴ := by
      rw [dlTransmitCov_def]
      simp only [L, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hlog_eq : logReDet (R_int⁻¹ * R_tot) = logReDet (1 + Lᴴ * R_int⁻¹ * L) := by
      change logReDet (R_int⁻¹ * dlTotalCov twoCellBenchmarkNetwork
        (ulTransmitCov twoCellFeasibleBeamformer) (dlTransmitCov twoCellFeasibleBeamformer) b j) = _
      rw [← dlInterferenceCov_add_signal twoCellBenchmarkNetwork
        (ulTransmitCov twoCellFeasibleBeamformer) (dlTransmitCov twoCellFeasibleBeamformer) b j,
        hsig_eq]
      exact logReDet_inv_mul_add_mul_conjTranspose hR_int L
    have hM_pd : (Lᴴ * R_int⁻¹ * L).PosDef := hR_int.inv.conjTranspose_mul_mul_same hL_inj
    have hdet_gt : 1 < ((1 : Matrix (Fin (twoCellBenchmarkNetwork.d_dl b j))
        (Fin (twoCellBenchmarkNetwork.d_dl b j)) ℂ) + Lᴴ * R_int⁻¹ * L).det.re := by
      rw [det_re_one_add_of_isHermitian hM_pd.isHermitian]
      exact prod_one_add_gt_one ⟨0, by change 0 < 2; decide⟩ _
        (hM_pd.eigenvalues_pos _) fun i ↦ (hM_pd.eigenvalues_pos i).le
    have hw1 : twoCellBenchmarkNetwork.w_dl b j = 1 := rfl
    rw [dlWeightedRate_def, hw1, one_mul, hlog_eq, logReDet_def]
    exact Real.log_pos hdet_gt
  have hul_nn : ∀ (b : Fin twoCellBenchmarkNetwork.B) (k : Fin (twoCellBenchmarkNetwork.U_b b)),
      0 ≤ ulWeightedRate twoCellBenchmarkNetwork twoCellFeasibleBeamformer.F
        (ulTransmitCov twoCellFeasibleBeamformer)
        (dlTransmitCov twoCellFeasibleBeamformer) b k := by
    intro b k
    let R_int := ulInterferenceCov twoCellBenchmarkNetwork twoCellFeasibleBeamformer.F
      (ulTransmitCov twoCellFeasibleBeamformer) (dlTransmitCov twoCellFeasibleBeamformer) b k
    have hR_int : R_int.PosDef := posDef_ulInterferenceCov twoCellBenchmarkNetwork hT hQ
      (hFW b).1 k
    let L := (twoCellFeasibleBeamformer.F b)ᴴ * twoCellBenchmarkNetwork.H_ul b k *
      twoCellFeasibleBeamformer.U b k
    have hsig_eq : (twoCellFeasibleBeamformer.F b)ᴴ *
        (twoCellBenchmarkNetwork.H_ul b k * ulTransmitCov twoCellFeasibleBeamformer b k *
          (twoCellBenchmarkNetwork.H_ul b k)ᴴ) * twoCellFeasibleBeamformer.F b = L * Lᴴ := by
      rw [ulTransmitCov_def]
      simp only [L, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hlog_eq : logReDet (R_int⁻¹ * ulTotalCov twoCellBenchmarkNetwork
        twoCellFeasibleBeamformer.F (ulTransmitCov twoCellFeasibleBeamformer)
        (dlTransmitCov twoCellFeasibleBeamformer) b) = logReDet (1 + Lᴴ * R_int⁻¹ * L) := by
      rw [← ulInterferenceCov_add_signal twoCellBenchmarkNetwork twoCellFeasibleBeamformer.F
        (ulTransmitCov twoCellFeasibleBeamformer) (dlTransmitCov twoCellFeasibleBeamformer) b k,
        hsig_eq]
      exact logReDet_inv_mul_add_mul_conjTranspose hR_int L
    have hM_psd : (Lᴴ * R_int⁻¹ * L).PosSemidef :=
      hR_int.inv.posSemidef.conjTranspose_mul_mul_same L
    have hdet_ge : 1 ≤ ((1 : Matrix (Fin (twoCellBenchmarkNetwork.d_ul b k))
        (Fin (twoCellBenchmarkNetwork.d_ul b k)) ℂ) + Lᴴ * R_int⁻¹ * L).det.re := by
      rw [det_re_one_add_of_isHermitian hM_psd.isHermitian]
      exact prod_one_add_ge_one_finset Finset.univ _ fun i ↦ hM_psd.eigenvalues_nonneg i
    rw [ulWeightedRate_def, hlog_eq, logReDet_def]
    exact mul_nonneg (twoCellBenchmarkNetwork.w_ul_nonneg b k) (Real.log_nonneg hdet_ge)
  have hwsr_pos : 0 < globalWSR twoCellFeasibleBeamformer := by
    rw [globalWSR_def, covGlobalWSR_def]
    have hcell : ∀ b : Fin twoCellBenchmarkNetwork.B,
        0 < cellULWSR twoCellBenchmarkNetwork twoCellFeasibleBeamformer.F
          (ulTransmitCov twoCellFeasibleBeamformer) (dlTransmitCov twoCellFeasibleBeamformer) b +
        cellDLWSR twoCellBenchmarkNetwork (ulTransmitCov twoCellFeasibleBeamformer)
          (dlTransmitCov twoCellFeasibleBeamformer) b := fun b ↦ by
      have h0 : 0 < dlWeightedRate twoCellBenchmarkNetwork
          (ulTransmitCov twoCellFeasibleBeamformer) (dlTransmitCov twoCellFeasibleBeamformer)
          b ⟨0, by change 0 < 1; decide⟩ := hdl_pos b ⟨0, by change 0 < 1; decide⟩
      have h1 : dlWeightedRate twoCellBenchmarkNetwork (ulTransmitCov twoCellFeasibleBeamformer)
          (dlTransmitCov twoCellFeasibleBeamformer) b ⟨0, by change 0 < 1; decide⟩ ≤
          cellDLWSR twoCellBenchmarkNetwork (ulTransmitCov twoCellFeasibleBeamformer)
            (dlTransmitCov twoCellFeasibleBeamformer) b := by
        rw [cellDLWSR_def]
        exact Finset.single_le_sum (fun j _ ↦ (hdl_pos b j).le) (Finset.mem_univ _)
      have h2 : 0 ≤ cellULWSR twoCellBenchmarkNetwork twoCellFeasibleBeamformer.F
          (ulTransmitCov twoCellFeasibleBeamformer)
          (dlTransmitCov twoCellFeasibleBeamformer) b := by
        rw [cellULWSR_def]
        exact Finset.sum_nonneg fun k _ ↦ hul_nn b k
      linarith
    exact Finset.sum_pos (fun b _ ↦ hcell b) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  exact ⟨hfeas, hFW, hUinj, hWVinj, hwsr_pos,
    decoupledLagrangian_synchronizedCache_eq_minorizedLagrangian _ _ _ _ _ _ _ fun _ ↦ rfl⟩

/-- Joint non-vacuity witness for `IsPowerSaddlePoint`, `IsNonnegDual`, `IsPSDPowerPair`, and
`IsPowerFeasiblePair` on the non-degenerate two-cell network `twoCellBenchmarkNetwork` and
`twoCellFeasibleBeamformer`. -/
theorem twoCellBenchmark_powerSaddlePoint_nonvacuity :
    ∃ (mu₀ : DualMultipliers twoCellBenchmarkNetwork)
      (P₀ : ULPowerFamily twoCellBenchmarkNetwork × DLPowerFamily twoCellBenchmarkNetwork),
      IsPowerSaddlePoint twoCellBenchmarkNetwork twoCellFeasibleBeamformer.F
        (ulTransmitCov twoCellFeasibleBeamformer) (dlTransmitCov twoCellFeasibleBeamformer)
        twoCellFeasibleBeamformer mu₀ P₀ ∧
      IsPowerFeasiblePair twoCellFeasibleBeamformer P₀ := by
  obtain ⟨_, hFW, hUinj, hWVinj⟩ := twoCellFeasibleBeamformer_isWSRFeasible_and_injective
  obtain ⟨⟨mu₀, P₀, hsad⟩, _⟩ := exists_isPowerSaddlePoint_and_strong_duality
    twoCellBenchmarkNetwork (posSemidef_ulTransmitCov twoCellFeasibleBeamformer)
    (posSemidef_dlTransmitCov twoCellFeasibleBeamformer) (fun b ↦ (hFW b).1)
    twoCellFeasibleBeamformer (fun _ _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hUinj hWVinj
  obtain ⟨hfeas, _⟩ := saddlePoint_power_kkt_and_slackness twoCellBenchmarkNetwork
    twoCellFeasibleBeamformer.F (ulTransmitCov twoCellFeasibleBeamformer)
    (dlTransmitCov twoCellFeasibleBeamformer) twoCellFeasibleBeamformer hsad
  exact ⟨mu₀, P₀, hsad, hfeas⟩

end Benchmarks

end Papers.arxiv_2112_02335

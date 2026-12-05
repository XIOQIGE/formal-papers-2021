module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sribalaji C. Anand, André M. H. Teixeira,
   "Stealthy Cyber-Attack Design Using Dynamic Programming", arXiv:2109.02954 (v1),
   https://arxiv.org/abs/2109.02954, DOI: https://doi.org/10.1109/CDC45484.2021.9683451.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02954.PrimalOptimality

/-!
# Power Generating System Example and Multi-Step Closed-Loop Witnesses

Formalizes the numerical power generating system example of Section V (`5_Example.tex:1-45`) of
Sribalaji C. Anand and André M. H. Teixeira, *Stealthy Cyber-Attack Design Using Dynamic
Programming* (`arXiv:2109.02954v1`), together with concrete non-degenerate multi-step (`Fin 2`)
and dynamic (`X_1 ≠ 0`) closed-loop benchmark witnesses verifying the joint satisfiability of all
hypotheses of Theorem 3.1 (``), Lemma 3.2 (``), Theorem 4.1
(``), Lemma 4.2 (``), Lemma 4.3 (``),
and Lemma 4.4 (``):

1. **Section V (`5_Example.tex:1-45`): 3-State Power Generating System**:
   - The continuous-time 3-state load-frequency/hydro-turbine/governor state-space matrices
     `\eqref{power_AB}` (`powerSystemContinuousA`, `powerSystemContinuousB`) and the measurement
     and performance output matrices `\eqref{power_C}` (`powerSystemC`, `powerSystemCJ`).
   - The Section V physical parameters $T_{lm} = 6$, $T_h = 4$, $T_g = 0.2$, $R = 0.05$,
     $K_{lm} = 1$, sampling time $T_s = 0.1$, static output-feedback controller gain $D_c = 19$,
     Luenberger observer gain $K_e = [0.17, -2.83, -7.43]^T$ with $A_e = A_d - K_e C_d$,
     $B_e = B_d$, $C_e = C_d$, actuator-only attack channel matrices $B_a = 1$, $D_a = 0$,
     horizon length $N_h = 50$, and discrete-time impulse optimal generator vector
     $v^*[k] = 33.9024\,\delta[k]$ (`\eqref{5_Example.tex:37-40}`).
   - Explicit evaluations of the continuous-time system matrices at the Section V parameters, the
     closed-loop interconnection matrices (`powerSystemAcl`, `powerSystemBcl`, `powerSystemCp`,
     `powerSystemCr`), the zero direct-feedthrough identities $D_p = 0$ and $D_r = 0$
     (`powerSystem_closedLoopDp_eq_zero`, `powerSystem_closedLoopDr_eq_zero`), and the absence of
     the Lemma 4.4 direct-feedthrough limitation (`powerSystem_no_feedthrough_limitation`,
     `5_Example.tex:44`).
2. **Concrete Non-Degenerate Closed-Loop Benchmark Witnesses**:
   - A 2-state (`Fin 2`) closed-loop system over horizon $N_h = 1$ with coupled state dynamics
     $A_{cl} = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} \ne 0$,
     $B_{cl} = \begin{bmatrix} 1 \\ 1 \end{bmatrix} \ne 0$,
     $C_p = \begin{bmatrix} 2 & 0 \end{bmatrix} \ne 0$,
     $C_r = \begin{bmatrix} 1 & 0 \end{bmatrix} \ne 0$, and zero feedthroughs $D_p = 0$, $D_r = 0$,
     satisfying `IsAtEquilibrium`, $\ker(\mathcal{T}_r) \subseteq \ker(\mathcal{T}_p)$ with a
     nontrivial kernel, `IsBoundedOOGDual`, `IsAdmissibleGRE` at the positive optimal dual value
     $\gamma^* = 4 > 0$, zero duality gap `oogPrimalValue = oogDualValue = 4`, and exact primal
     attainment by the DP optimal attack policy `dpOptimalAttack` with
     $\|y_r\|_{\ell_2,[0,1]}^2 = 1$ and $\|y_p\|_{\ell_2,[0,1]}^2 = 4$
     (`benchmarkTwoState_joint_satisfiability`).
   - A dynamic witness with $Q \ne 0$, $R \ne 0$, and nonzero Riccati matrix $X_1 = -1 \ne 0$
     showing joint satisfiability of Assumption 2.1, Assumption 4.1 ($\gamma^* = 1 > 0$),
     `IsReachableAdmissibleGRE`, equilibrium Theorem 4.1, and Lemma 4.2 even when full-space
     `IsAdmissibleGRE` fails (`benchmarkDynamic_joint_satisfiability`).
   - A 2-channel (`Fin 2`) closed-loop witness for Lemma 4.4 (``) with non-zero
     feedthrough matrices $D_r \ne 0$ and $D_p \ne 0$ admitting a stealthy feedthrough direction
     $s \ne 0$ with $D_r s = 0$ and $D_p s \ne 0$, for which `IsAdmissibleGRE`, `IsBoundedOOGDual`,
     and `BddAbove (oogPrimalObjectiveSet 𝒯p 𝒯r)` all fail
     (`benchmarkLimitation_unbounded_witness`).

## Main declarations

- `Papers.arxiv_2109_02954.powerSystemContinuousA`,
  `Papers.arxiv_2109_02954.powerSystemContinuousB`,
  `Papers.arxiv_2109_02954.powerSystemC`,
  `Papers.arxiv_2109_02954.powerSystemCJ`.
- `Papers.arxiv_2109_02954.powerSystemTlm`, `Papers.arxiv_2109_02954.powerSystemTh`,
  `Papers.arxiv_2109_02954.powerSystemTg`, `Papers.arxiv_2109_02954.powerSystemRgov`,
  `Papers.arxiv_2109_02954.powerSystemKlm`, `Papers.arxiv_2109_02954.powerSystemTs`,
  `Papers.arxiv_2109_02954.powerSystemDc`, `Papers.arxiv_2109_02954.powerSystemKe`,
  `Papers.arxiv_2109_02954.powerSystemBa`, `Papers.arxiv_2109_02954.powerSystemDa`,
  `Papers.arxiv_2109_02954.powerSystemHorizon`,
  `Papers.arxiv_2109_02954.powerSystemOptimalV`.
- `Papers.arxiv_2109_02954.powerSystemContinuousA_eval`,
  `Papers.arxiv_2109_02954.powerSystemContinuousB_eval`,
  `Papers.arxiv_2109_02954.powerSystem_closedLoopDp_eq_zero`,
  `Papers.arxiv_2109_02954.powerSystem_closedLoopDr_eq_zero`,
  `Papers.arxiv_2109_02954.powerSystem_no_feedthrough_limitation`.
- `Papers.arxiv_2109_02954.benchmarkTwoState_joint_satisfiability`,
  `Papers.arxiv_2109_02954.benchmarkDynamic_joint_satisfiability`,
  `Papers.arxiv_2109_02954.benchmarkLimitation_unbounded_witness`.

## Source correspondence

- `\eqref{power_AB}` (`5_Example.tex:3-18`): `powerSystemContinuousA`, `powerSystemContinuousB`,
  `powerSystemContinuousA_eval`, `powerSystemContinuousB_eval`.
- `\eqref{power_C}` (`5_Example.tex:20-31`): `powerSystemC`, `powerSystemCJ`.
- Section V parameters, observer, controller, and impulse generator (`5_Example.tex:33-44`):
  `powerSystemTlm`, `powerSystemTh`, `powerSystemTg`, `powerSystemRgov`, `powerSystemKlm`,
  `powerSystemTs`, `powerSystemDc`, `powerSystemKe`, `powerSystemBa`, `powerSystemDa`,
  `powerSystemDJ`, `powerSystemDe`, `powerSystemEe`, `powerSystemHorizon`, `powerSystemOptimalV`,
  `powerSystemAe`, `powerSystemAcl`, `powerSystemBcl`, `powerSystemCp`, `powerSystemCr`,
  `powerSystem_closedLoopDp_eq_zero`, `powerSystem_closedLoopDr_eq_zero`,
  `powerSystem_no_feedthrough_limitation`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2109_02954

/-! ### Section V: 3-State Power Generating System (`\eqref{power_AB}`, `\eqref{power_C}`) -/

section PowerSystemModel

/-- Continuous-time state matrix
$$A_c = \begin{bmatrix}
  -1 / T_{lm} & K_{lm} / T_{lm} & -2 K_{lm} / T_{lm} \\
  0 & -2 / T_h & 6 / T_h \\
  -1 / (T_g R) & 0 & -1 / T_g
\end{bmatrix}$$
of the 3-state power generating system `\eqref{power_AB}` (`5_Example.tex:3-18`). -/
def powerSystemContinuousA (Tlm Th Tg Rgov Klm : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of ![![-1 / Tlm, Klm / Tlm, -2 * Klm / Tlm],
       ![0, -2 / Th, 6 / Th],
       ![-1 / (Tg * Rgov), 0, -1 / Tg]]

theorem powerSystemContinuousA_def (Tlm Th Tg Rgov Klm : ℝ) :
    powerSystemContinuousA Tlm Th Tg Rgov Klm =
      of ![![-1 / Tlm, Klm / Tlm, -2 * Klm / Tlm],
           ![0, -2 / Th, 6 / Th],
           ![-1 / (Tg * Rgov), 0, -1 / Tg]] := by rfl

/-- Continuous-time input matrix $B_c = [0, 0, 1 / T_g]^T$ of the 3-state power generating system
`\eqref{power_AB}` (`5_Example.tex:14-17`). -/
def powerSystemContinuousB (Tg : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  of ![![0], ![0], ![1 / Tg]]

theorem powerSystemContinuousB_def (Tg : ℝ) :
    powerSystemContinuousB Tg = of ![![0], ![0], ![1 / Tg]] := by rfl

/-- Measurement output matrix $C = \begin{bmatrix} 1 & 0 & 0 \end{bmatrix}$ of `\eqref{power_C}`
(`5_Example.tex:20-24`). -/
def powerSystemC : Matrix (Fin 1) (Fin 3) ℝ :=
  of ![![1, 0, 0]]

theorem powerSystemC_def :
    powerSystemC = of ![![1, 0, 0]] := by rfl

/-- Performance output matrix
$C_J = \begin{bmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \end{bmatrix}$ (denoted $C_p$ in `\eqref{power_C}`,
`5_Example.tex:25-30`). -/
def powerSystemCJ : Matrix (Fin 2) (Fin 3) ℝ :=
  of ![![1, 0, 0], ![0, 1, 0]]

theorem powerSystemCJ_def :
    powerSystemCJ = of ![![1, 0, 0], ![0, 1, 0]] := by rfl

/-- Load and machine time constant $T_{lm} = 6$ (`5_Example.tex:33`). -/
def powerSystemTlm : ℝ := 6

/-- Hydro turbine time constant $T_h = 4$ (`5_Example.tex:33`). -/
def powerSystemTh : ℝ := 4

/-- Governor time constant $T_g = 0.2 = 1 / 5$ (`5_Example.tex:33`). -/
def powerSystemTg : ℝ := 1 / 5

/-- Speed regulation constant $R = 0.05 = 1 / 20$ (Hz/p.u.) (`5_Example.tex:33`). -/
def powerSystemRgov : ℝ := 1 / 20

/-- Steady-state gain of load and machine $K_{lm} = 1$ (`5_Example.tex:33`). -/
def powerSystemKlm : ℝ := 1

/-- Zero-order-hold discretization sampling period $T_s = 0.1 = 1 / 10$ seconds
(`5_Example.tex:33`). -/
def powerSystemTs : ℝ := 1 / 10

/-- Static output-feedback controller feedthrough matrix $D_c = [19]$ (`5_Example.tex:33`). -/
def powerSystemDc : Matrix (Fin 1) (Fin 1) ℝ :=
  of ![![19]]

/-- Observer injection gain $K_e = [0.17, -2.83, -7.43]^T$ (`5_Example.tex:33`). -/
def powerSystemKe : Matrix (Fin 3) (Fin 1) ℝ :=
  of ![![17 / 100], ![-283 / 100], ![-743 / 100]]

/-- Actuator attack channel matrix $B_a = [1]$ for an actuator-only attack (`5_Example.tex:33`). -/
def powerSystemBa : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Sensor attack channel matrix $D_a = [0]$ for an actuator-only attack (`5_Example.tex:33`). -/
def powerSystemDa : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Direct-feedthrough matrix $D_J = 0$ of the performance output (`5_Example.tex:33`). -/
def powerSystemDJ : Matrix (Fin 2) (Fin 1) ℝ := 0

/-- Direct-feedthrough matrix $D_e = 0$ from control input to residual (`5_Example.tex:33`). -/
def powerSystemDe : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Direct-feedthrough matrix $E_e = 0$ from measurement output to residual
(`5_Example.tex:33`). -/
def powerSystemEe : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Attack horizon length $N_h = 50$ (`5_Example.tex:33`). -/
def powerSystemHorizon : ℕ := 50

/-- Optimal discrete-time impulse generator sequence
$v^*[k] = 33.9024\,\delta[k]$ (`5_Example.tex:37-41`). -/
def powerSystemOptimalV (k : ℕ) : Fin 1 → ℝ :=
  fun _ ↦ if k = 0 then 339024 / 10000 else 0

theorem powerSystemOptimalV_def (k : ℕ) :
    powerSystemOptimalV k = fun _ ↦ if k = 0 then 339024 / 10000 else 0 := by rfl

@[simp, grind =]
lemma powerSystemOptimalV_zero (i : Fin 1) :
    powerSystemOptimalV 0 i = 339024 / 10000 := by
  simp [powerSystemOptimalV]

@[simp, grind =]
lemma powerSystemOptimalV_of_ne_zero {k : ℕ} (hk : k ≠ 0) (i : Fin 1) :
    powerSystemOptimalV k i = 0 := by
  simp [powerSystemOptimalV, hk]

/-- Explicit numerical entries of the continuous-time state matrix `\eqref{power_AB}` at the
Section V parameters $T_{lm} = 6$, $T_h = 4$, $T_g = 0.2$, $R = 0.05$, $K_{lm} = 1$. -/
theorem powerSystemContinuousA_eval :
    powerSystemContinuousA
        powerSystemTlm powerSystemTh powerSystemTg powerSystemRgov powerSystemKlm =
      of ![![-1 / 6, 1 / 6, -1 / 3],
           ![0, -1 / 2, 3 / 2],
           ![-100, 0, -5]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powerSystemContinuousA, powerSystemTlm, powerSystemTh, powerSystemTg,
      powerSystemRgov, powerSystemKlm] <;>
    norm_num

/-- Explicit numerical entries of the continuous-time input matrix `\eqref{power_AB}` at
$T_g = 0.2$. -/
theorem powerSystemContinuousB_eval :
    powerSystemContinuousB powerSystemTg = of ![![0], ![0], ![5]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [powerSystemContinuousB, powerSystemTg]

/-- Observer state matrix $A_e = A_d - K_e C_d$ from `5_Example.tex:33`. -/
def powerSystemAe (Ad : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Ad - powerSystemKe * powerSystemC

theorem powerSystemAe_def (Ad : Matrix (Fin 3) (Fin 3) ℝ) :
    powerSystemAe Ad = Ad - powerSystemKe * powerSystemC := by rfl

/-- Closed-loop state matrix $A_{cl}$ of the Section V power system interconnection with static
output feedback ($n_z = \mathrm{PEmpty}$, $D_c = 19$) and observer $A_e = A_d - K_e C_d$,
$B_e = B_d$ (`5_Example.tex:33`). -/
def powerSystemAcl (Ad : Matrix (Fin 3) (Fin 3) ℝ) (Bd : Matrix (Fin 3) (Fin 1) ℝ) :
    Matrix ((Fin 3 ⊕ PEmpty) ⊕ Fin 3) ((Fin 3 ⊕ PEmpty) ⊕ Fin 3) ℝ :=
  closedLoopA Ad Bd powerSystemC
    (0 : Matrix PEmpty PEmpty ℝ) (0 : Matrix PEmpty (Fin 1) ℝ)
    (0 : Matrix (Fin 1) PEmpty ℝ) powerSystemDc
    (powerSystemAe Ad) Bd powerSystemKe

/-- Closed-loop attack input matrix $B_{cl}$ of the Section V power system under actuator-only
attack $B_a = 1$, $D_a = 0$ (`5_Example.tex:33`). -/
def powerSystemBcl (Bd : Matrix (Fin 3) (Fin 1) ℝ) :
    Matrix ((Fin 3 ⊕ PEmpty) ⊕ Fin 3) (Fin 1) ℝ :=
  closedLoopB Bd (0 : Matrix PEmpty (Fin 1) ℝ) powerSystemDc
    Bd powerSystemKe powerSystemBa powerSystemDa

/-- Closed-loop performance output state matrix $C_p$ of the Section V power system. -/
def powerSystemCp : Matrix (Fin 2) ((Fin 3 ⊕ PEmpty) ⊕ Fin 3) ℝ :=
  closedLoopCp powerSystemC powerSystemCJ powerSystemDJ
    (0 : Matrix (Fin 1) PEmpty ℝ) powerSystemDc

/-- Closed-loop detector residual state matrix $C_r$ of the Section V power system with
$C_e = C_d = \mathrm{powerSystemC}$ and $D_e = 0$, $E_e = 0$ (`5_Example.tex:33`). -/
def powerSystemCr : Matrix (Fin 1) ((Fin 3 ⊕ PEmpty) ⊕ Fin 3) ℝ :=
  closedLoopCr powerSystemC (0 : Matrix (Fin 1) PEmpty ℝ) powerSystemDc
    powerSystemC powerSystemDe powerSystemEe

/-- Action of `powerSystemCp` on a composite state: since $D_J = 0$, the closed-loop performance
output depends only on the process state $\eta$ via $C_J \eta$ (`\eqref{power_C}`). -/
theorem powerSystemCp_mulVec_compositeState
    (xp : Fin 3 → ℝ) (z : PEmpty → ℝ) (s : Fin 3 → ℝ) :
    powerSystemCp *ᵥ compositeState xp z s = powerSystemCJ *ᵥ xp := by
  have h := closedLoop_perfOutput_eq powerSystemC powerSystemCJ powerSystemDJ
    (0 : Matrix (Fin 1) PEmpty ℝ) powerSystemDc powerSystemBa powerSystemDa xp z s 0
  simpa [powerSystemCp, powerSystemDJ] using h.symm

/-- Action of `powerSystemCr` on a composite state: since $D_e = 0$, $E_e = 0$, and $C_e = C_d$,
the closed-loop detector residual output is $C_d s$ (`5_Example.tex:33`). -/
theorem powerSystemCr_mulVec_compositeState
    (xp : Fin 3 → ℝ) (z : PEmpty → ℝ) (s : Fin 3 → ℝ) :
    powerSystemCr *ᵥ compositeState xp z s = powerSystemC *ᵥ s := by
  have h := closedLoop_detOutput_eq powerSystemC (0 : Matrix (Fin 1) PEmpty ℝ) powerSystemDc
    powerSystemC powerSystemDe powerSystemEe powerSystemDa xp z s 0
  simpa [powerSystemCr, powerSystemDe, powerSystemEe] using h.symm

/-- **Section V zero performance direct-feedthrough (`5_Example.tex:44`)**:
in the power generating system example, $D_p = 0$. -/
@[simp, grind =]
theorem powerSystem_closedLoopDp_eq_zero :
    closedLoopDp powerSystemDJ powerSystemDc powerSystemBa powerSystemDa = 0 := by
  rw [closedLoopDp_def, powerSystemDJ, Matrix.zero_mul]

/-- **Section V zero detector direct-feedthrough (`5_Example.tex:44`)**:
in the power generating system example, $D_r = 0$. -/
@[simp, grind =]
theorem powerSystem_closedLoopDr_eq_zero :
    closedLoopDr powerSystemDc powerSystemDe powerSystemEe powerSystemDa = 0 := by
  rw [closedLoopDr_def, powerSystemDa, Matrix.mul_zero]

/-- **Absence of the Lemma 4.4 direct-feedthrough limitation in Section V (`5_Example.tex:44`)**:
because $D_p = 0$ and $D_r = 0$, there is no attack vector $s \ne 0$ satisfying $D_r s = 0$ and
$D_p s \ne 0$. -/
theorem powerSystem_no_feedthrough_limitation :
    ¬ ∃ s : Fin 1 → ℝ,
      s ≠ 0 ∧
      closedLoopDr powerSystemDc powerSystemDe powerSystemEe powerSystemDa *ᵥ s = 0 ∧
      closedLoopDp powerSystemDJ powerSystemDc powerSystemBa powerSystemDa *ᵥ s ≠ 0 := by
  rintro ⟨s, _, _, hDp⟩
  rw [powerSystem_closedLoopDp_eq_zero, zero_mulVec] at hDp
  exact hDp rfl

end PowerSystemModel

/-! ### Concrete Non-Degenerate `Fin 2` Closed-Loop Benchmark Witnesses -/

section TwoStateBenchmarkWitness

/-- Coupled 2-state closed-loop transition matrix
$A_{cl} = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ for the multi-step benchmark witness. -/
def benchmarkAcl : Matrix (Fin 2) (Fin 2) ℝ :=
  of ![![1, 1], ![0, 1]]

/-- 2-state closed-loop attack input matrix $B_{cl} = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$. -/
def benchmarkBcl : Matrix (Fin 2) (Fin 1) ℝ :=
  of ![![1], ![1]]

/-- 2-state performance output matrix $C_p = \begin{bmatrix} 2 & 0 \end{bmatrix}$. -/
def benchmarkCp : Matrix (Fin 1) (Fin 2) ℝ :=
  of ![![2, 0]]

/-- 2-state detector residual output matrix $C_r = \begin{bmatrix} 1 & 0 \end{bmatrix}$. -/
def benchmarkCr : Matrix (Fin 1) (Fin 2) ℝ :=
  of ![![1, 0]]

/-- Strictly proper performance feedthrough matrix $D_p = 0$. -/
def benchmarkDp : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Strictly proper detector feedthrough matrix $D_r = 0$. -/
def benchmarkDr : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Equilibrium initial state $x_0 = 0 \in \mathbb{R}^2$. -/
def benchmarkInit : Fin 2 → ℝ := 0

/-- Optimal dual multiplier $\gamma^* = 4$ for the 2-state benchmark system. -/
def benchmarkGammaStar : ℝ := 4

/-- Discrete-time unit impulse generator sequence $v^*[k] = \delta[k]$ on `Fin 1 → ℝ`. -/
def benchmarkImpulseV (k : ℕ) : Fin 1 → ℝ :=
  fun _ ↦ if k = 0 then 1 else 0

theorem benchmarkAcl_ne_zero : benchmarkAcl ≠ 0 := by
  intro h
  have h01 : benchmarkAcl 0 1 = 0 := by simp [h]
  norm_num [benchmarkAcl] at h01

theorem benchmarkBcl_ne_zero : benchmarkBcl ≠ 0 := by
  intro h
  have h00 : benchmarkBcl 0 0 = 0 := by simp [h]
  norm_num [benchmarkBcl] at h00

theorem benchmarkCp_ne_zero : benchmarkCp ≠ 0 := by
  intro h
  have h00 : benchmarkCp 0 0 = 0 := by simp [h]
  norm_num [benchmarkCp] at h00

theorem benchmarkCr_ne_zero : benchmarkCr ≠ 0 := by
  intro h
  have h00 : benchmarkCr 0 0 = 0 := by simp [h]
  norm_num [benchmarkCr] at h00

private lemma benchmarkCp_eq_two_smul_benchmarkCr :
    benchmarkCp = (2 : ℝ) • benchmarkCr := by
  ext i j
  fin_cases i; fin_cases j <;> simp [benchmarkCp, benchmarkCr]

private lemma benchmark_blockToeplitz_Cp_eq_two_smul (Nh : ℕ) :
    blockToeplitz benchmarkAcl benchmarkBcl benchmarkCp benchmarkDp Nh =
      (2 : ℝ) • blockToeplitz benchmarkAcl benchmarkBcl benchmarkCr benchmarkDr Nh := by
  ext ⟨i, r⟩ ⟨j, c⟩
  by_cases h1 : j.1 = i.1
  · have hjeq : j = i := Fin.ext h1
    subst hjeq
    simp [benchmarkDp, benchmarkDr]
  · by_cases h2 : j.1 < i.1
    · rw [blockToeplitz_apply_lt _ _ _ _ _ h2, Matrix.smul_apply,
        blockToeplitz_apply_lt _ _ _ _ _ h2, benchmarkCp_eq_two_smul_benchmarkCr,
        smul_mul, smul_mul, Matrix.smul_apply]
    · have hgt : i.1 < j.1 := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
      rw [blockToeplitz_apply_gt _ _ _ _ _ hgt, Matrix.smul_apply,
        blockToeplitz_apply_gt _ _ _ _ _ hgt, smul_zero]

private lemma benchmark_transpose_mul_self_Cp (Nh : ℕ) :
    let 𝒯p := blockToeplitz benchmarkAcl benchmarkBcl benchmarkCp benchmarkDp Nh
    let 𝒯r := blockToeplitz benchmarkAcl benchmarkBcl benchmarkCr benchmarkDr Nh
    𝒯pᵀ * 𝒯p = benchmarkGammaStar • (𝒯rᵀ * 𝒯r) := by
  intro 𝒯p 𝒯r
  change 𝒯pᵀ * 𝒯p = (4 : ℝ) • (𝒯rᵀ * 𝒯r)
  have hTp : 𝒯p = (2 : ℝ) • 𝒯r := benchmark_blockToeplitz_Cp_eq_two_smul Nh
  rw [hTp, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num

@[simp]
theorem benchmark_lagrangeQ_gammaStar :
    lagrangeQ benchmarkCp benchmarkCr benchmarkGammaStar = 0 := by
  rw [lagrangeQ_def, benchmarkCp_eq_two_smul_benchmarkCr, transpose_smul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, benchmarkGammaStar]
  norm_num

@[simp]
theorem benchmark_lagrangeS_gammaStar :
    lagrangeS benchmarkCp benchmarkDp benchmarkCr benchmarkDr benchmarkGammaStar = 0 := by
  rw [lagrangeS_def, benchmarkDp, benchmarkDr, Matrix.mul_zero, Matrix.mul_zero, smul_zero,
    sub_self]

@[simp]
theorem benchmark_lagrangeR_gammaStar :
    lagrangeR benchmarkDp benchmarkDr benchmarkGammaStar = 0 := by
  rw [lagrangeR_def, benchmarkDp, benchmarkDr, Matrix.mul_zero, smul_zero, sub_self]

private lemma benchmark_greBackwardIter_zero (m : ℕ) :
    greBackwardIter benchmarkAcl benchmarkBcl
      (lagrangeQ benchmarkCp benchmarkCr benchmarkGammaStar)
      (lagrangeS benchmarkCp benchmarkDp benchmarkCr benchmarkDr benchmarkGammaStar)
      (lagrangeR benchmarkDp benchmarkDr benchmarkGammaStar) m = 0 := by
  induction m with
  | zero => exact greBackwardIter_zero _ _ _ _ _
  | succ m ih =>
    rw [greBackwardIter_succ, ih, greStep_def, greCross_def, greHessian_def,
      benchmark_lagrangeQ_gammaStar, benchmark_lagrangeS_gammaStar, benchmark_lagrangeR_gammaStar]
    simp

theorem benchmark_greMatrix_eq_zero (Nh k : ℕ) :
    greMatrix benchmarkAcl benchmarkBcl
      (lagrangeQ benchmarkCp benchmarkCr benchmarkGammaStar)
      (lagrangeS benchmarkCp benchmarkDp benchmarkCr benchmarkDr benchmarkGammaStar)
      (lagrangeR benchmarkDp benchmarkDr benchmarkGammaStar) Nh k = 0 := by
  rw [greMatrix_def, benchmark_greBackwardIter_zero]

theorem benchmark_greGain_eq_zero (Nh k : ℕ) :
    greGain benchmarkAcl benchmarkBcl
      (lagrangeQ benchmarkCp benchmarkCr benchmarkGammaStar)
      (lagrangeS benchmarkCp benchmarkDp benchmarkCr benchmarkDr benchmarkGammaStar)
      (lagrangeR benchmarkDp benchmarkDr benchmarkGammaStar) Nh k = 0 := by
  rw [greGain_def, benchmark_greMatrix_eq_zero, greGainStep_def, greCross_def,
    benchmark_lagrangeS_gammaStar]
  simp

theorem benchmark_greNullProj_eq_one (Nh k : ℕ) :
    greNullProj benchmarkAcl benchmarkBcl
      (lagrangeQ benchmarkCp benchmarkCr benchmarkGammaStar)
      (lagrangeS benchmarkCp benchmarkDp benchmarkCr benchmarkDr benchmarkGammaStar)
      (lagrangeR benchmarkDp benchmarkDr benchmarkGammaStar) Nh k = 1 := by
  rw [greNullProj_def, benchmark_greMatrix_eq_zero, greNullProjStep_def, greHessian_def,
    benchmark_lagrangeR_gammaStar]
  simp

/-- Full-horizon GRE admissibility (`Lemma 4.3`, ``) holds for the 2-state
benchmark system at the optimal dual multiplier $\gamma^* = 4$. -/
theorem benchmark_isAdmissibleGRE (Nh : ℕ) :
    IsAdmissibleGRE benchmarkAcl benchmarkBcl
      (lagrangeQ benchmarkCp benchmarkCr benchmarkGammaStar)
      (lagrangeS benchmarkCp benchmarkDp benchmarkCr benchmarkDr benchmarkGammaStar)
      (lagrangeR benchmarkDp benchmarkDr benchmarkGammaStar) Nh := by
  rw [isAdmissibleGRE_def]
  intro k _
  rw [isAdmissibleGREStep_def, benchmark_greMatrix_eq_zero, greHessian_def, greCross_def,
    benchmark_lagrangeR_gammaStar, benchmark_lagrangeS_gammaStar]
  simp [PosSemidef.zero]

/-- On the 2-state benchmark system at $\gamma^* = 4$, `dpOptimalAttack` reproduces any generator
sequence $v$. -/
theorem benchmark_dpOptimalAttack_eq (Nh : ℕ) (v : ℕ → Fin 1 → ℝ) (k : ℕ) :
    dpOptimalAttack benchmarkAcl benchmarkBcl
      (lagrangeQ benchmarkCp benchmarkCr benchmarkGammaStar)
      (lagrangeS benchmarkCp benchmarkDp benchmarkCr benchmarkDr benchmarkGammaStar)
      (lagrangeR benchmarkDp benchmarkDr benchmarkGammaStar)
      Nh benchmarkInit v k = v k := by
  rw [dpOptimalAttack_def, benchmark_greGain_eq_zero, benchmark_greNullProj_eq_one,
    zero_mulVec, neg_zero, one_mulVec, zero_add]

/-- The 1-step state of the 2-state benchmark system under the optimal DP impulse attack is
$x[1] = [1, 1]^T$. -/
theorem benchmark_controlTrajectory_one :
    controlTrajectory benchmarkAcl benchmarkBcl benchmarkInit
      (dpOptimalAttack benchmarkAcl benchmarkBcl
        (lagrangeQ benchmarkCp benchmarkCr benchmarkGammaStar)
        (lagrangeS benchmarkCp benchmarkDp benchmarkCr benchmarkDr benchmarkGammaStar)
        (lagrangeR benchmarkDp benchmarkDr benchmarkGammaStar)
        1 benchmarkInit benchmarkImpulseV) 1 = ![1, 1] := by
  ext i
  rw [controlTrajectory_succ, controlTrajectory_zero, benchmark_dpOptimalAttack_eq]
  fin_cases i <;>
    simp [benchmarkInit, benchmarkBcl, benchmarkImpulseV, dotProduct]

/-- Over horizon $N_h = 1$, the DP optimal impulse attack achieves unit detector residual energy
$\|y_r\|_{\ell_2,[0,1]}^2 = 1$ (`5_Example.tex:44`). -/
theorem benchmark_detEnergy_dpOptimalAttack :
    l2HorizonEnergy 1
      (linearOutput benchmarkAcl benchmarkBcl benchmarkCr benchmarkDr benchmarkInit
        (dpOptimalAttack benchmarkAcl benchmarkBcl
          (lagrangeQ benchmarkCp benchmarkCr benchmarkGammaStar)
          (lagrangeS benchmarkCp benchmarkDp benchmarkCr benchmarkDr benchmarkGammaStar)
          (lagrangeR benchmarkDp benchmarkDr benchmarkGammaStar)
          1 benchmarkInit benchmarkImpulseV)) = 1 := by
  rw [l2HorizonEnergy_def, Finset.sum_range_succ, Finset.sum_range_one,
    linearOutput_apply, linearOutput_apply, controlTrajectory_zero,
    benchmark_controlTrajectory_one]
  simp [benchmarkInit, benchmarkDr, benchmarkCr, dotProduct]

/-- Over horizon $N_h = 1$, the DP optimal impulse attack achieves maximum performance output
energy $\|y_p\|_{\ell_2,[0,1]}^2 = \gamma^* = 4$ (`5_Example.tex:44`). -/
theorem benchmark_perfEnergy_dpOptimalAttack :
    l2HorizonEnergy 1
      (linearOutput benchmarkAcl benchmarkBcl benchmarkCp benchmarkDp benchmarkInit
        (dpOptimalAttack benchmarkAcl benchmarkBcl
          (lagrangeQ benchmarkCp benchmarkCr benchmarkGammaStar)
          (lagrangeS benchmarkCp benchmarkDp benchmarkCr benchmarkDr benchmarkGammaStar)
          (lagrangeR benchmarkDp benchmarkDr benchmarkGammaStar)
          1 benchmarkInit benchmarkImpulseV)) = benchmarkGammaStar := by
  rw [l2HorizonEnergy_def, Finset.sum_range_succ, Finset.sum_range_one,
    linearOutput_apply, linearOutput_apply, controlTrajectory_zero,
    benchmark_controlTrajectory_one]
  simp [benchmarkInit, benchmarkDp, benchmarkCp, benchmarkGammaStar, dotProduct]
  norm_num

/-- **Joint hypothesis satisfiability and primal-dual-DP attainment on the 2-state (`Fin 2`)
closed-loop benchmark system**: all hypotheses and conclusions of Theorem 3.1 (``),
Lemma 3.2 (``), Theorem 4.1 (``), and Lemma 4.3
(``) hold simultaneously with $\gamma^* = 4 > 0$. -/
theorem benchmarkTwoState_joint_satisfiability :
    let 𝒯p := blockToeplitz benchmarkAcl benchmarkBcl benchmarkCp benchmarkDp 1
    let 𝒯r := blockToeplitz benchmarkAcl benchmarkBcl benchmarkCr benchmarkDr 1
    let Q := lagrangeQ benchmarkCp benchmarkCr benchmarkGammaStar
    let S := lagrangeS benchmarkCp benchmarkDp benchmarkCr benchmarkDr benchmarkGammaStar
    let R := lagrangeR benchmarkDp benchmarkDr benchmarkGammaStar
    let aStar := dpOptimalAttack benchmarkAcl benchmarkBcl Q S R 1 benchmarkInit benchmarkImpulseV
    benchmarkAcl ≠ 0 ∧
      benchmarkBcl ≠ 0 ∧
      benchmarkCp ≠ 0 ∧
      benchmarkCr ≠ 0 ∧
      IsAtEquilibrium benchmarkInit ∧
      LinearMap.ker 𝒯r.mulVecLin ≤ LinearMap.ker 𝒯p.mulVecLin ∧
      IsBoundedOOGDual 𝒯p 𝒯r ∧
      IsAdmissibleGRE benchmarkAcl benchmarkBcl Q S R 1 ∧
      oogPrimalValue 𝒯p 𝒯r = benchmarkGammaStar ∧
      oogDualValue 𝒯p 𝒯r = benchmarkGammaStar ∧
      0 < oogPrimalValue 𝒯p 𝒯r ∧
      l2HorizonEnergy 1 (linearOutput benchmarkAcl benchmarkBcl benchmarkCr benchmarkDr
        benchmarkInit aStar) = 1 ∧
      l2HorizonEnergy 1 (linearOutput benchmarkAcl benchmarkBcl benchmarkCp benchmarkDp
        benchmarkInit aStar) = oogPrimalValue 𝒯p 𝒯r ∧
      IsOptimalOOGAttack 𝒯p 𝒯r (stackSignal 1 aStar) := by
  intro 𝒯p 𝒯r Q S R aStar
  have hEquil : IsAtEquilibrium benchmarkInit := isAtEquilibrium_zero
  have hRel : 𝒯pᵀ * 𝒯p = benchmarkGammaStar • (𝒯rᵀ * 𝒯r) := benchmark_transpose_mul_self_Cp 1
  have hDualMem : benchmarkGammaStar ∈ oogDualFeasibleSet 𝒯p 𝒯r := by
    rw [mem_oogDualFeasibleSet_iff, hRel, sub_self]
    exact ⟨by norm_num [benchmarkGammaStar], PosSemidef.zero⟩
  have hBdd : IsBoundedOOGDual 𝒯p 𝒯r := isBoundedOOGDual_iff.mpr ⟨benchmarkGammaStar, hDualMem⟩
  have hKer : LinearMap.ker 𝒯r.mulVecLin ≤ LinearMap.ker 𝒯p.mulVecLin :=
    (lemma_bound_T_iff 𝒯p 𝒯r).mp hBdd
  have hPrimalMem : benchmarkGammaStar ∈ oogPrimalObjectiveSet 𝒯p 𝒯r := by
    rw [← closedLoop_stealthy_impact_set_eq_oogPrimalObjectiveSet
      benchmarkAcl benchmarkBcl benchmarkCp benchmarkDp benchmarkCr benchmarkDr 1 hEquil]
    exact ⟨aStar, le_of_eq benchmark_detEnergy_dpOptimalAttack,
      benchmark_perfEnergy_dpOptimalAttack⟩
  have hPrimalVal : oogPrimalValue 𝒯p 𝒯r = benchmarkGammaStar := by
    apply le_antisymm
    · exact oogPrimalValue_le_of_mem_oogDualFeasibleSet hDualMem
    · rw [oogPrimalValue_def]
      refine le_csSup ?_ hPrimalMem
      rw [BddAbove, ← oogDualFeasibleSet_eq_upperBounds_primal]
      exact ⟨benchmarkGammaStar, hDualMem⟩
  have hDualVal : oogDualValue 𝒯p 𝒯r = benchmarkGammaStar := by
    rw [← thm_OOG_strong_duality, hPrimalVal]
  have hUnitV :
      let K := greGain benchmarkAcl benchmarkBcl Q S R 1
      let G := greNullProj benchmarkAcl benchmarkBcl Q S R 1
      let 𝒯rv := dpBlockToeplitz benchmarkAcl benchmarkBcl benchmarkCr benchmarkDr K G 1
      stackSignal 1 benchmarkImpulseV ⬝ᵥ ((𝒯rvᵀ * 𝒯rv) *ᵥ stackSignal 1 benchmarkImpulseV) = 1 := by
    have hE := l2HorizonEnergy_dpOptimalAttack_eq_quad benchmarkAcl benchmarkBcl benchmarkCr
      benchmarkDr Q S R 1 hEquil benchmarkImpulseV
    dsimp only at hE ⊢
    rw [← hE]
    exact benchmark_detEnergy_dpOptimalAttack
  have hOpt : IsOptimalOOGAttack 𝒯p 𝒯r (stackSignal 1 aStar) :=
    (lemma_primal_attack_iff benchmarkAcl benchmarkBcl benchmarkCp benchmarkDp benchmarkCr
      benchmarkDr 1 hBdd hDualVal.symm (by norm_num [benchmarkGammaStar]) hEquil
      benchmarkImpulseV).mpr hUnitV
  refine ⟨benchmarkAcl_ne_zero, benchmarkBcl_ne_zero, benchmarkCp_ne_zero, benchmarkCr_ne_zero,
    hEquil, hKer, hBdd, benchmark_isAdmissibleGRE 1, hPrimalVal, hDualVal, ?_,
    benchmark_detEnergy_dpOptimalAttack, ?_, hOpt⟩
  · rw [hPrimalVal]
    norm_num [benchmarkGammaStar]
  · rw [benchmark_perfEnergy_dpOptimalAttack, hPrimalVal]

/-- **Non-degenerate dynamic witness with $Q \ne 0$, $R \ne 0$, and $X_1 \ne 0$**: for the system
$A_{cl} = 1$, $B_{cl} = 1$, $C_p = 1$, $D_p = 0$, $C_r = 0$, $D_r = 1$ over horizon $N_h = 1$,
Assumption 2.1, Assumption 4.1 ($\gamma^* = 1 > 0$), `IsReachableAdmissibleGRE`, Theorem 4.1 at
equilibrium, and Lemma 4.2 (`lemma_primal_attack_iff`) all hold jointly with nonzero Riccati
matrix $X_1 = -1 \ne 0$ and optimal impulse generator $v^*[k] = \delta[k]$, even though full-space
`IsAdmissibleGRE` fails at $k = 0$. -/
theorem benchmarkDynamic_joint_satisfiability :
    let Acl : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Bcl : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cp : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Dp : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Cr : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Dr : Matrix (Fin 1) (Fin 1) ℝ := 1
    let 𝒯p := blockToeplitz Acl Bcl Cp Dp 1
    let 𝒯r := blockToeplitz Acl Bcl Cr Dr 1
    let γStar := oogDualValue 𝒯p 𝒯r
    let Q := lagrangeQ Cp Cr γStar
    let S := lagrangeS Cp Dp Cr Dr γStar
    let R := lagrangeR Dp Dr γStar
    let aStar := dpOptimalAttack Acl Bcl Q S R 1 0 benchmarkImpulseV
    IsBoundedOOGDual 𝒯p 𝒯r ∧
      γStar = 1 ∧
      greMatrix Acl Bcl Q S R 1 1 ≠ 0 ∧
      IsReachableAdmissibleGRE Acl Bcl Q S R 1 ∧
      ¬ IsAdmissibleGRE Acl Bcl Q S R 1 ∧
      IsOptimalOOGAttack 𝒯p 𝒯r (stackSignal 1 aStar) ∧
      l2HorizonEnergy 1 (linearOutput Acl Bcl Cr Dr 0 aStar) = 1 ∧
      l2HorizonEnergy 1 (linearOutput Acl Bcl Cp Dp 0 aStar) = γStar := by
  intro Acl Bcl Cp Dp Cr Dr 𝒯p 𝒯r γStar Q S R aStar
  obtain ⟨hBdd, hγ1, hReach, hNotAdm, _⟩ := thm_DP_nonEquilibrium_counterexample
  have hγ1' : γStar = 1 := hγ1
  have hQeq : Q = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [Q, Cp, Cr]
    rw [lagrangeQ_def, hγ1']
    simp
  have hSeq : S = 0 := by
    dsimp only [S, Cp, Dp, Cr, Dr]
    rw [lagrangeS_def, hγ1']
    simp
  have hReq : R = 1 := by
    dsimp only [R, Dp, Dr]
    rw [lagrangeR_def, hγ1']
    simp
  have hX1 : greMatrix Acl Bcl Q S R 1 1 = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [greMatrix_step Acl Bcl Q S R 1 (le_refl 1), greMatrix_terminal, greStep_def, greCross_def,
      hQeq, hSeq]
    simp
  have hX1_ne : greMatrix Acl Bcl Q S R 1 1 ≠ 0 := by
    rw [hX1]
    intro h
    have h00 : (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = 0 := congrFun (congrFun h 0) 0
    norm_num at h00
  have hK0 : greGain Acl Bcl Q S R 1 0 = 0 := by
    rw [greGain_def, greGainStep_def, greHessian_def, hX1, hReq]
    simp [Bcl]
  have hG0 : greNullProj Acl Bcl Q S R 1 0 = 1 := by
    rw [greNullProj_def, greNullProjStep_def, greHessian_def, hX1, hReq]
    simp [Bcl]
  have hK1 : greGain Acl Bcl Q S R 1 1 = 0 := by
    rw [greGain_def, greMatrix_terminal, greGainStep_def, greCross_def, hSeq]
    simp
  have hG1 : greNullProj Acl Bcl Q S R 1 1 = 0 := by
    rw [greNullProj_def, greMatrix_terminal, greNullProjStep_def, greHessian_def, hReq]
    simp
  have ha0 : aStar 0 = benchmarkImpulseV 0 := by
    dsimp only [aStar]
    rw [dpOptimalAttack_def, hK0, hG0, zero_mulVec, neg_zero, one_mulVec, zero_add]
  have ha1 : aStar 1 = 0 := by
    dsimp only [aStar]
    rw [dpOptimalAttack_def, hK1, hG1, zero_mulVec, zero_mulVec, neg_zero, add_zero]
  have hDet : l2HorizonEnergy 1 (linearOutput Acl Bcl Cr Dr 0 aStar) = 1 := by
    rw [l2HorizonEnergy_def, Finset.sum_range_succ, Finset.sum_range_one, linearOutput_apply,
      linearOutput_apply, ha0, ha1]
    simp [Cr, Dr, benchmarkImpulseV, dotProduct]
  have hPerf : l2HorizonEnergy 1 (linearOutput Acl Bcl Cp Dp 0 aStar) = γStar := by
    rw [hγ1', l2HorizonEnergy_def, Finset.sum_range_succ, Finset.sum_range_one, linearOutput_apply,
      linearOutput_apply, controlTrajectory_zero, controlTrajectory_succ, controlTrajectory_zero,
      ha0]
    simp [Acl, Bcl, Cp, Dp, benchmarkImpulseV, dotProduct]
  have hUnitV :
      let K := greGain Acl Bcl Q S R 1
      let G := greNullProj Acl Bcl Q S R 1
      let 𝒯rv := dpBlockToeplitz Acl Bcl Cr Dr K G 1
      stackSignal 1 benchmarkImpulseV ⬝ᵥ ((𝒯rvᵀ * 𝒯rv) *ᵥ stackSignal 1 benchmarkImpulseV) = 1 := by
    have hE := l2HorizonEnergy_dpOptimalAttack_eq_quad Acl Bcl Cr Dr Q S R 1
      (isAtEquilibrium_zero (nx := Fin 1)) benchmarkImpulseV
    dsimp only at hE ⊢
    rw [← hE]
    exact hDet
  have hOpt : IsOptimalOOGAttack 𝒯p 𝒯r (stackSignal 1 aStar) :=
    (lemma_primal_attack_iff Acl Bcl Cp Dp Cr Dr 1 hBdd rfl (by linarith [hγ1'])
      (isAtEquilibrium_zero (nx := Fin 1)) benchmarkImpulseV).mpr hUnitV
  exact ⟨hBdd, hγ1', hX1_ne, hReach, hNotAdm, hOpt, hDet, hPerf⟩

end TwoStateBenchmarkWitness

/-! ### Concrete Non-Degenerate `Fin 2` Witness for Lemma 4.4 (``) -/

section LimitationWitness

/-- Non-zero 2-channel performance feedthrough matrix
$D_p = \begin{bmatrix} 1 & 0 \\ 0 & 1 \end{bmatrix}$ for the Lemma 4.4 witness. -/
def limitationDp : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Non-zero rank-deficient 2-channel detector feedthrough matrix
$D_r = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ for the Lemma 4.4 witness. -/
def limitationDr : Matrix (Fin 2) (Fin 2) ℝ :=
  of ![![1, 0], ![0, 0]]

/-- Stealthy direct-feedthrough attack direction $s = [0, 1]^T \in \mathbb{R}^2$. -/
def limitationDir : Fin 2 → ℝ := ![0, 1]

/-- **Concrete `Fin 2` witness for Lemma 4.4 (``,
`4_Framework_attack.tex:96-101`)**: with non-zero feedthrough matrices $D_r \ne 0$ and
$D_p \ne 0$, the vector $s = [0, 1]^T \ne 0$ satisfies $D_r s = 0$ and $D_p s \ne 0$, causing
GRE admissibility to fail for every $\gamma \in \mathbb{R}$, the dual feasible set to be empty,
and the primal stealthy attack impact objective set to be unbounded above. -/
theorem benchmarkLimitation_unbounded_witness (Nh : ℕ) :
    let Acl : Matrix (Fin 2) (Fin 2) ℝ := benchmarkAcl
    let Bcl : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Cp : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Cr : Matrix (Fin 2) (Fin 2) ℝ := 1
    let 𝒯p := blockToeplitz Acl Bcl Cp limitationDp Nh
    let 𝒯r := blockToeplitz Acl Bcl Cr limitationDr Nh
    limitationDp ≠ 0 ∧
      limitationDr ≠ 0 ∧
      limitationDir ≠ 0 ∧
      limitationDr *ᵥ limitationDir = 0 ∧
      limitationDp *ᵥ limitationDir ≠ 0 ∧
      (∀ γ : ℝ,
        ¬ IsAdmissibleGRE Acl Bcl (lagrangeQ Cp Cr γ)
          (lagrangeS Cp limitationDp Cr limitationDr γ)
          (lagrangeR limitationDp limitationDr γ) Nh) ∧
      oogDualFeasibleSet 𝒯p 𝒯r = ∅ ∧
      ¬ IsBoundedOOGDual 𝒯p 𝒯r ∧
      ¬ BddAbove (oogPrimalObjectiveSet 𝒯p 𝒯r) := by
  intro Acl Bcl Cp Cr 𝒯p 𝒯r
  have hDp_ne : limitationDp ≠ 0 := by
    intro h
    have h00 : limitationDp 0 0 = 0 := by simp [h]
    norm_num [limitationDp] at h00
  have hDr_ne : limitationDr ≠ 0 := by
    intro h
    have h00 : limitationDr 0 0 = 0 := by simp [h]
    norm_num [limitationDr] at h00
  have hs_ne : limitationDir ≠ 0 := by
    intro h
    have h1 : limitationDir 1 = 0 := congrFun h 1
    norm_num [limitationDir] at h1
  have hDr_mul : limitationDr *ᵥ limitationDir = 0 := by
    ext i
    fin_cases i <;> simp [limitationDr, limitationDir, mulVec, dotProduct, Fin.sum_univ_two]
  have hDp_mul : limitationDp *ᵥ limitationDir ≠ 0 := by
    rw [limitationDp, one_mulVec]
    exact hs_ne
  have hs : ∃ s : Fin 2 → ℝ, s ≠ 0 ∧ limitationDr *ᵥ s = 0 ∧ limitationDp *ᵥ s ≠ 0 :=
    ⟨limitationDir, hs_ne, hDr_mul, hDp_mul⟩
  have hUnb := lemma_limitation_unbounded_impact Acl Bcl Cp limitationDp Cr limitationDr Nh hs
  refine ⟨hDp_ne, hDr_ne, hs_ne, hDr_mul, hDp_mul, fun γ ↦ ?_, hUnb.1, hUnb.2.1, hUnb.2.2⟩
  exact lemma_limitation_not_isAdmissibleGRE Acl Bcl Cp limitationDp Cr limitationDr γ Nh hs

end LimitationWitness

end Papers.arxiv_2109_02954

end

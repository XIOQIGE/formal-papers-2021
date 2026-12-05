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

public import Papers.arxiv_2102_02403.BandwidthConstraints
public import Papers.arxiv_2102_02403.CodesignKC
public import Papers.arxiv_2102_02403.CodesignKOmega
public import Papers.arxiv_2102_02403.InnerADMMSteps

import Mathlib.Tactic

/-!
# Outer Co-Design Programs (`O2.1`, `O2.2`), Direct `c_min` Step, and `Algorithm 1`

This module formalizes the outer-loop optimization programs **O2.1** and **O2.2**
(``, eqs. `(42a)`–`(42d)`), the optional direct `c_min` update from Section IV-C
(`MAIN.tex:563`), the structured inner-loop ADMM trace, and the outer hierarchical **Algorithm 1**
(``, `MAIN.tex:535-565`) of Nandini Negi and Aranya Chakrabortty, *Optimal
Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical Systems*
(`arXiv:2102.02403v1`).

## Main declarations

- `Papers.arxiv_2102_02403.o21Obj`, `Papers.arxiv_2102_02403.o22Obj`: linearized outer-loop
  objectives for **O2.1** and **O2.2**, with `\tilde{C}^*` matching `MAIN.tex:534` and exact
  connection to `kMinObj` and `h2Cost`.
- `Papers.arxiv_2102_02403.IsO21Feasible`, `Papers.arxiv_2102_02403.IsO22Feasible`,
  `Papers.arxiv_2102_02403.o21Feasible_preserves_stability_and_bandwidth`,
  `Papers.arxiv_2102_02403.o22Feasible_preserves_stability_and_bandwidth`: feasibility and joint
  stability-and-bandwidth invariance of **O2.1** and **O2.2**.
- `Papers.arxiv_2102_02403.IsDirectCMinStep`,
  `Papers.arxiv_2102_02403.directCMinStep_preserves_stability_and_bandwidth`: direct `c_min`
  minimizer branch when `\hat{K}` remains Hurwitz stable at `c_min`.
- `Papers.arxiv_2102_02403.InnerAdmmState`, `Papers.arxiv_2102_02403.stepInnerADMM`,
  `Papers.arxiv_2102_02403.ValidInnerAdmmStep`, `Papers.arxiv_2102_02403.ValidInnerAdmmTrace`:
  certified inner ADMM iterates using the repaired linear system and Armijo line search.
- `Papers.arxiv_2102_02403.OuterLoopState`, `Papers.arxiv_2102_02403.stepOuterLoop`,
  `Papers.arxiv_2102_02403.ValidOuterLoopStep`, `Papers.arxiv_2102_02403.ValidOuterLoopRun`,
  `Papers.arxiv_2102_02403.outerLoop_preserves_stability_and_bandwidth`: faithful multi-step
  invariant preservation for **Algorithm 1**.

## Source correspondence

- Outer programs **O2.1** and **O2.2** (``, eqs. `(42a)`–`(42d)`,
  `MAIN.tex:522-534`).
- Hierarchical **Algorithm 1** (``, ``,
  `MAIN.tex:535-565`).
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder

/-! ### 1. Outer Programs `O2.1`, `O2.2`, and Direct `c_min` Step -/

section OuterSubproblems

/-- Linearized quadratic co-design objective for the `(K, \tau_o)` outer step. -/
noncomputable def o21Obj {N n m r : ℕ} (plant : CpsPlant n m r) (rho : ℝ)
    (UStar K : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) : ℝ :=
  ((scriptBw N plant.Bw)ᵀ * P * scriptBw N plant.Bw).trace +
    (rho / 2) * frobeniusNormSq (K - UStar)

theorem o21Obj_def {N n m r : ℕ} (plant : CpsPlant n m r) (rho : ℝ)
    (UStar K : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    o21Obj plant rho UStar K P =
      ((scriptBw N plant.Bw)ᵀ * P * scriptBw N plant.Bw).trace +
        (rho / 2) * frobeniusNormSq (K - UStar) := rfl

/-- When `P` is the exact observability Gramian `lyapunovP`, the `(K, \tau_o)` outer objective
equals `kMinObj`. -/
theorem o21Obj_eq_kMinObj_when_lyapunovP {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (tauO c rho : ℝ) (UStar K : Matrix (Fin m) (Fin n) ℝ) :
    o21Obj plant rho UStar K (lyapunovP (N := N) wts T K tauO c) =
      kMinObj (N := N) wts T tauO c rho UStar K := by
  rw [o21Obj_def, kMinObj_def, h2Cost_def]

/-- Linearized quadratic co-design objective for the `(K, c)` outer step using the fixed feedback
output matrix `\tilde{C}(K^*, c^*)`. -/
noncomputable def o22Obj {N n m ncn : ℕ} [NeZero N] (T : CyberTopology n m ncn)
    (KStar : Matrix (Fin m) (Fin n) ℝ) (cStar rho : ℝ)
    (UStar K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) : ℝ :=
  (L * (tildeC (N := N) T KStar cStar)ᵀ * tildeC (N := N) T KStar cStar).trace +
    (rho / 2) * frobeniusNormSq (K - UStar)

theorem o22Obj_def {N n m ncn : ℕ} [NeZero N] (T : CyberTopology n m ncn)
    (KStar : Matrix (Fin m) (Fin n) ℝ) (cStar rho : ℝ)
    (UStar K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    o22Obj (N := N) T KStar cStar rho UStar K L =
      (L * (tildeC (N := N) T KStar cStar)ᵀ * tildeC (N := N) T KStar cStar).trace +
        (rho / 2) * frobeniusNormSq (K - UStar) := rfl

/-- Trace cyclic permutation rewriting the `(K, c)` outer objective with `\tilde{C}^* L
(\tilde{C}^*)^T`. -/
theorem o22Obj_eq_trace_tildeC_L_tildeCT {N n m ncn : ℕ} [NeZero N] (T : CyberTopology n m ncn)
    (KStar : Matrix (Fin m) (Fin n) ℝ) (cStar rho : ℝ)
    (UStar K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    o22Obj (N := N) T KStar cStar rho UStar K L =
      (tildeC (N := N) T KStar cStar * L * (tildeC (N := N) T KStar cStar)ᵀ).trace +
        (rho / 2) * frobeniusNormSq (K - UStar) := by
  rw [o22Obj_def]
  congr 1
  rw [Matrix.trace_mul_comm (L * (tildeC (N := N) T KStar cStar)ᵀ) _, Matrix.mul_assoc]

/-- When `R = I_m` and `L` is the exact controllability Gramian at `(K^*, \tau_o, c^*)`,
adding `Tr(\tilde{Q} L)` to the `(K, c)` outer objective recovers the `\mathcal{H}_2` cost plus the
proximal penalty. -/
theorem o22Obj_add_tildeQ_eq_h2Cost_when_R_one {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {KStar : Matrix (Fin m) (Fin n) ℝ} {tauO cStar : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T KStar tauO cStar).IsHurwitzStable)
    (hR : wts.R = 1) (rho : ℝ) (UStar K : Matrix (Fin m) (Fin n) ℝ) :
    o22Obj (N := N) T KStar cStar rho UStar K (lyapunovL (N := N) plant T KStar tauO cStar) +
        (tildeQ N wts.Q * lyapunovL (N := N) plant T KStar tauO cStar).trace =
      h2Cost (N := N) wts T KStar tauO cStar + (rho / 2) * frobeniusNormSq (K - UStar) := by
  set L := lyapunovL (N := N) plant T KStar tauO cStar
  set C := scriptC (N := N) wts T KStar cStar
  set Ct := tildeC (N := N) T KStar cStar
  have htr : (tildeQ N wts.Q * L).trace + (L * Ctᵀ * Ct).trace =
      (C * L * Cᵀ).trace := by
    have h1 : (L * Ctᵀ * Ct).trace = ((Ctᵀ * Ct) * L).trace := by
      rw [Matrix.mul_assoc L Ctᵀ Ct, Matrix.trace_mul_comm L (Ctᵀ * Ct)]
    have h2 : (C * L * Cᵀ).trace = ((Cᵀ * C) * L).trace := by
      rw [Matrix.mul_assoc C L Cᵀ, Matrix.trace_mul_comm C (L * Cᵀ),
        Matrix.mul_assoc L Cᵀ C, Matrix.trace_mul_comm L (Cᵀ * C)]
    rw [h1, h2, scriptC_transpose_mul_self wts T KStar cStar, closedLoopOutputGram_def, hR,
      Matrix.mul_one, Matrix.add_mul, Matrix.trace_add]
  rw [o22Obj_def, h2Cost_eq_trace_C_L_CT wts T hAcl]
  linarith

/-- Combined repaired feasibility predicate for the `(K, \tau_o)` co-design outer subproblem,
uniting the repaired `(K, \tau_o)` SDP, the repaired bandwidth inequality `\delta S_{BW}(\tau_o) \le
0`, and non-increasing sparsity link counts. -/
def IsO21Feasible {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (bp : BandwidthParams)
    (KStar : Matrix (Fin m) (Fin n) ℝ) (tauOStar cStar : ℝ)
    (dK : Matrix (Fin m) (Fin n) ℝ) (dOmega : ℝ) (dP : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (alpha zeta1 zeta2 : ℝ) : Prop :=
  let omegaStar := 1 / tauOStar
  let tauO := 1 / (omegaStar + dOmega)
  let ncpStar := interLinkCount KStar
  let nccStar := intraChannelCount T KStar
  let mCp := bp.kappa * bp.mCp
  let mCc := bp.kappa * bp.mCc
  let SbwStar := bandwidthCostDelays bp.tauDpr bp.tauCpr mCp mCc ncpStar nccStar
    (cStar * tauOStar) tauOStar
  0 < cStar ∧ cStar < 1 ∧
  IsCodesignKOmegaFeasible (N := N) wts T KStar omegaStar cStar dK dOmega dP alpha zeta1 zeta2 ∧
  bp.tauDpr / cStar < tauO ∧
  bp.tauCpr / (1 - cStar) < tauO ∧
  bwDeltaTauNum SbwStar cStar bp.tauDpr bp.tauCpr mCp mCc ncpStar nccStar tauO ≤ 0 ∧
  interLinkCount (KStar + dK) ≤ ncpStar ∧
  intraChannelCount T (KStar + dK) ≤ nccStar

/-- Combined repaired feasibility predicate for the `(K, c)` co-design outer subproblem, uniting
the repaired `(K, c)` SDP, the repaired bandwidth inequality `\delta S_{BW}(c) \le 0`, and
non-increasing sparsity link counts. -/
def IsO22Feasible {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (bp : BandwidthParams)
    (KStar : Matrix (Fin m) (Fin n) ℝ) (tauOStar cStar : ℝ)
    (dK : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
    (ndApprox : ℝ → Matrix (DiscIdx N n) (Fin n) ℝ)
    (alpha beta Sd epsD : ℝ) : Prop :=
  let ncpStar := interLinkCount KStar
  let nccStar := intraChannelCount T KStar
  let mCp := bp.kappa * bp.mCp
  let mCc := bp.kappa * bp.mCc
  let SbwStar := bandwidthCostDelays bp.tauDpr bp.tauCpr mCp mCc ncpStar nccStar
    (cStar * tauOStar) tauOStar
  IsCodesignKCFeasible (N := N) plant T KStar tauOStar cStar dK c dL ndApprox
    alpha beta Sd epsD ∧
  bp.tauDpr / tauOStar < c ∧
  c < 1 - bp.tauCpr / tauOStar ∧
  bwDeltaCNum SbwStar tauOStar bp.tauDpr bp.tauCpr mCp mCc ncpStar nccStar c ≤ 0 ∧
  interLinkCount (KStar + dK) ≤ ncpStar ∧
  intraChannelCount T (KStar + dK) ≤ nccStar

/-- Any feasible `(K, \tau_o)` co-design step preserves `\mathbb{K}`-stability, keeps the true
bandwidth cost at most `S_b`, and preserves the open delay feasibility inequalities. -/
theorem o21Feasible_preserves_stability_and_bandwidth {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (bp : BandwidthParams) {KStar : Matrix (Fin m) (Fin n) ℝ} {tauOStar cStar Sb : ℝ}
    (hstar : InStabilitySet (N := N) plant T (KStar, tauOStar, cStar))
    {dK : Matrix (Fin m) (Fin n) ℝ} {dOmega : ℝ} {dP : Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    {alpha zeta1 zeta2 : ℝ}
    (hfeas : IsO21Feasible (N := N) wts T bp KStar tauOStar cStar dK dOmega dP alpha zeta1 zeta2)
    (hSb : bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
      (interLinkCount KStar) (intraChannelCount T KStar) (cStar * tauOStar) tauOStar ≤ Sb) :
    let KNew := KStar + dK
    let tauONew := 1 / (1 / tauOStar + dOmega)
    InStabilitySet (N := N) plant T (KNew, tauONew, cStar) ∧
      bp.tauDpr < cStar * tauONew ∧
      cStar * tauONew + bp.tauCpr < tauONew ∧
      bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        (interLinkCount KNew) (intraChannelCount T KNew) (cStar * tauONew) tauONew ≤ Sb := by
  rcases hfeas with ⟨hc0, hc1, hsdp, htau1, htau2, hnum, hncp, hncc⟩
  have hstar_inv :
      InStabilitySetOpen (N := N) plant T (KStar, 1 / (1 / tauOStar), cStar) := by
    simpa [one_div_one_div] using hstar.1
  have hstab_open := codesignKOmega_repaired_isHurwitz hN wts T hstar_inv hsdp
  set tauONew := 1 / (1 / tauOStar + dOmega)
  have hd1 : bp.tauDpr < cStar * tauONew := by
    simpa [mul_comm] using (div_lt_iff₀ hc0).mp htau1
  have hd2 : cStar * tauONew + bp.tauCpr < tauONew := by
    have h2 := (div_lt_iff₀ (sub_pos.mpr hc1)).mp htau2
    linarith
  have hmCp : 0 ≤ bp.kappa * bp.mCp := mul_nonneg bp.kappa_pos.le bp.mCp_pos.le
  have hmCc : 0 ≤ bp.kappa * bp.mCc := mul_nonneg bp.kappa_pos.le bp.mCc_pos.le
  have hmono := bandwidthCostDelays_mono_counts hmCp hmCc hd1 hd2 hncp hncc
  have hbud := bandwidthCostDelays_le_budget_of_tauO
    (bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
      (interLinkCount KStar) (intraChannelCount T KStar) (cStar * tauOStar) tauOStar)
    Sb cStar bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
    (interLinkCount KStar) (intraChannelCount T KStar) hc0 hc1 htau1 htau2 hSb hnum
  exact ⟨⟨hstab_open, hstar.2.1, hstar.2.2⟩, hd1, hd2, hmono.trans hbud⟩

/-- Any feasible `(K, c)` co-design step preserves `\mathbb{K}`-stability, keeps the true bandwidth
cost at most `S_b`, and preserves the open delay feasibility inequalities. -/
theorem o22Feasible_preserves_stability_and_bandwidth {N n m r ncn : ℕ} [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn) (bp : BandwidthParams)
    {KStar : Matrix (Fin m) (Fin n) ℝ} {tauOStar cStar Sb : ℝ}
    (hstar : InStabilitySet (N := N) plant T (KStar, tauOStar, cStar))
    {dK : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} {dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    {ndApprox : ℝ → Matrix (DiscIdx N n) (Fin n) ℝ} {alpha beta Sd epsD : ℝ}
    (hfeas : IsO22Feasible (N := N) plant T bp KStar tauOStar cStar dK c dL ndApprox
      alpha beta Sd epsD)
    (hSb : bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
      (interLinkCount KStar) (intraChannelCount T KStar) (cStar * tauOStar) tauOStar ≤ Sb) :
    let KNew := KStar + dK
    InStabilitySet (N := N) plant T (KNew, tauOStar, c) ∧
      bp.tauDpr < c * tauOStar ∧
      c * tauOStar + bp.tauCpr < tauOStar ∧
      bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        (interLinkCount KNew) (intraChannelCount T KNew) (c * tauOStar) tauOStar ≤ Sb := by
  rcases hfeas with ⟨hsdp, hclo, hchi, hnum, hncp, hncc⟩
  have hstab := codesignKC_repaired_isHurwitz plant T hstar.1 hsdp
  have htau : 0 < tauOStar := hstar.1.1
  have hd1 : bp.tauDpr < c * tauOStar := (div_lt_iff₀ htau).mp hclo
  have hd2 : c * tauOStar + bp.tauCpr < tauOStar := by
    have hc' : bp.tauCpr / tauOStar < 1 - c := by linarith
    have h2 := (div_lt_iff₀ htau).mp hc'
    linarith
  have hmCp : 0 ≤ bp.kappa * bp.mCp := mul_nonneg bp.kappa_pos.le bp.mCp_pos.le
  have hmCc : 0 ≤ bp.kappa * bp.mCc := mul_nonneg bp.kappa_pos.le bp.mCc_pos.le
  have hmono := bandwidthCostDelays_mono_counts hmCp hmCc hd1 hd2 hncp hncc
  have hbud := bandwidthCostDelays_le_budget_of_c
    (bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
      (interLinkCount KStar) (intraChannelCount T KStar) (cStar * tauOStar) tauOStar)
    Sb tauOStar bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
    (interLinkCount KStar) (intraChannelCount T KStar) htau hclo hchi hSb hnum
  exact ⟨hstab, hd1, hd2, hmono.trans hbud⟩

/-- Direct delay-ratio minimization step choosing a global minimizer `c_{min}` of the convex
bandwidth cost `c \mapsto S_{BW}(c)` on `(\tau_{dpr}/\tau_o, 1 - \tau_{cpr}/\tau_o)` whenever
`\hat{K}` remains Hurwitz stable at `(\hat{K}, \tau_o, c_{min})`. -/
def IsDirectCMinStep {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (bp : BandwidthParams)
    (KHat : Matrix (Fin m) (Fin n) ℝ) (tauO cStar cMin : ℝ) : Prop :=
  let ncp := interLinkCount KHat
  let ncc := intraChannelCount T KHat
  let mCp := bp.kappa * bp.mCp
  let mCc := bp.kappa * bp.mCc
  let interval := Set.Ioo (bp.tauDpr / tauO) (1 - bp.tauCpr / tauO)
  0 < tauO ∧
  cStar ∈ interval ∧
  cMin ∈ interval ∧
  IsMinOn (fun c ↦ bandwidthCostDelays bp.tauDpr bp.tauCpr mCp mCc ncp ncc (c * tauO) tauO)
    interval cMin ∧
  (closedLoopMat (N := N) plant T KHat tauO cMin).IsHurwitzStable

/-- Direct `c_{min}` minimization preserves `\mathbb{K}`-stability, the open delay feasibility
inequalities, and the bandwidth budget `S_{BW} \le S_b`. -/
theorem directCMinStep_preserves_stability_and_bandwidth {N n m r ncn : ℕ} [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn) (bp : BandwidthParams)
    {KHat : Matrix (Fin m) (Fin n) ℝ} {tauO cStar cMin Sb : ℝ}
    (hstep : IsDirectCMinStep (N := N) plant T bp KHat tauO cStar cMin)
    (hSb : bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
      (interLinkCount KHat) (intraChannelCount T KHat) (cStar * tauO) tauO ≤ Sb) :
    InStabilitySet (N := N) plant T (KHat, tauO, cMin) ∧
      bp.tauDpr < cMin * tauO ∧
      cMin * tauO + bp.tauCpr < tauO ∧
      bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        (interLinkCount KHat) (intraChannelCount T KHat) (cMin * tauO) tauO ≤ Sb := by
  rcases hstep with ⟨htau, hcStar, hcMin, hmin, hHurw⟩
  have hcMin_lo : 0 < cMin := lt_trans (div_pos bp.tauDpr_pos htau) hcMin.1
  have hcMin_hi : cMin < 1 := by
    have hfrac : 0 < bp.tauCpr / tauO := div_pos bp.tauCpr_pos htau
    linarith [hcMin.2]
  have hd1 : bp.tauDpr < cMin * tauO := (div_lt_iff₀ htau).mp hcMin.1
  have hd2 : cMin * tauO + bp.tauCpr < tauO := by
    have h' : bp.tauCpr / tauO < 1 - cMin := by linarith [hcMin.2]
    have h2 := (div_lt_iff₀ htau).mp h'
    linarith
  have hbw : bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
      (interLinkCount KHat) (intraChannelCount T KHat) (cMin * tauO) tauO ≤ Sb :=
    (hmin hcStar).trans hSb
  exact ⟨⟨⟨htau, hHurw⟩, hcMin_lo.le, hcMin_hi.le⟩, hd1, hd2, hbw⟩

end OuterSubproblems

/-! ### 2. Certified Inner-Loop ADMM Steps and Finite Traces -/

section InnerAdmmExecution

/-- State of one inner-loop ADMM iteration `(K_k, F_k, \Theta_k)`. -/
@[ext]
structure InnerAdmmState (m n : ℕ) where
  /-- Feedback gain iterate `K_k`. -/
  K : Matrix (Fin m) (Fin n) ℝ
  /-- Sparse surrogate iterate `F_k`. -/
  F : Matrix (Fin m) (Fin n) ℝ
  /-- Dual Lagrange multiplier iterate `\Theta_k`. -/
  Theta : Matrix (Fin m) (Fin n) ℝ

/-- One inner ADMM step given the `K`-min update `K_{k+1}`, computing `F_{k+1}` by scalar soft
thresholding and `\Theta_{k+1}` by dual ascent. -/
noncomputable def stepInnerADMM {m n : ℕ} (gamma rho : ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) (KNext : Matrix (Fin m) (Fin n) ℝ)
    (s : InnerAdmmState m n) : InnerAdmmState m n :=
  let FNext := fMinStep W (admmV rho KNext s.Theta) gamma rho
  { K := KNext
    F := FNext
    Theta := admmDualUpdate rho s.Theta KNext FNext }

theorem stepInnerADMM_fMin_optimal {m n : ℕ} {gamma rho : ℝ} (hgamma : 0 ≤ gamma) (hrho : 0 < rho)
    (W : Matrix (Fin m) (Fin n) ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (KNext : Matrix (Fin m) (Fin n) ℝ) (s : InnerAdmmState m n) :
    IsMinOn (fMinObj gamma rho W (admmV rho KNext s.Theta)) Set.univ
      (stepInnerADMM gamma rho W KNext s).F :=
  isMinOn_fMinObj_fMinStep W (admmV rho KNext s.Theta) hgamma hrho hW

/-- Certified single inner-loop ADMM step: either `K_k` is already stationary for `\Phi_1` and
`K_{k+1} = K_k`, or `K_{k+1}` is obtained by an Armijo step along `\bar{K} - K_k` from the
repaired linear system remaining inside `\mathbb{K}_{open}` and strictly decreasing `\Phi_1`,
followed by exact `F`-min and dual updates in `stepInnerADMM`. -/
def ValidInnerAdmmStep {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (tauO c gamma rho : ℝ) (W : Matrix (Fin m) (Fin n) ℝ)
    (s sNext : InnerAdmmState m n) : Prop :=
  let U := admmU rho s.F s.Theta
  (admmGradPhi1 (N := N) wts T s.K tauO c rho U = 0 ∧
    sNext = stepInnerADMM gamma rho W s.K s) ∨
  (∃ (Kbar KNext : Matrix (Fin m) (Fin n) ℝ) (step : ℝ),
    0 < step ∧
    KNext = s.K + step • (Kbar - s.K) ∧
    repairedKMinSystem (lyapunovL (N := N) plant T s.K tauO c) wts.R
        (ndMat N n c) (noMat N n) T rho *ᵥ Kbar.vec =
      kMinRhsMu plant.B (lyapunovP (N := N) wts T s.K tauO c)
        (lyapunovL (N := N) plant T s.K tauO c) (ndMat N n c) (noMat N n) T rho U ∧
    InStabilitySetOpen (N := N) plant T (KNext, tauO, c) ∧
    kMinObj (N := N) wts T tauO c rho U KNext <
      kMinObj (N := N) wts T tauO c rho U s.K ∧
    sNext = stepInnerADMM gamma rho W KNext s)

/-- Existence of a certified inner-loop ADMM step from every interior stabilizing state whenever
`N ≥ 2` and `\rho > 0`. -/
theorem exists_validInnerAdmmStep {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {tauO c : ℝ} (gamma : ℝ) {rho : ℝ} (hrho : 0 < rho)
    (W : Matrix (Fin m) (Fin n) ℝ) (s : InnerAdmmState m n)
    (hstar : InStabilitySetOpen (N := N) plant T (s.K, tauO, c)) :
    ∃ sNext : InnerAdmmState m n,
      ValidInnerAdmmStep (N := N) wts T tauO c gamma rho W s sNext := by
  by_cases hgrad : admmGradPhi1 (N := N) wts T s.K tauO c rho (admmU rho s.F s.Theta) = 0
  · exact ⟨stepInnerADMM gamma rho W s.K s, Or.inl ⟨hgrad, rfl⟩⟩
  · obtain ⟨Kbar, hsolve, _⟩ :=
      existsUnique_repairedKMin_sol (N := N) wts T hstar.2 hrho (admmU rho s.F s.Theta)
    obtain ⟨s0, hs0, harm⟩ :=
      kMinDescent_armijo_exists hN wts T hstar hrho (admmU rho s.F s.Theta) Kbar hsolve hgrad
    have hmem : s0 / 2 ∈ Set.Ioo 0 s0 := ⟨half_pos hs0, half_lt_self hs0⟩
    obtain ⟨hopen, hdec⟩ := harm (s0 / 2) hmem
    let KNext := s.K + (s0 / 2) • (Kbar - s.K)
    refine ⟨stepInnerADMM gamma rho W KNext s,
      Or.inr ⟨Kbar, KNext, s0 / 2, half_pos hs0, rfl, hsolve, hopen, hdec, rfl⟩⟩

/-- Every certified inner-loop ADMM step preserves `InStabilitySetOpen`. -/
theorem validInnerAdmmStep_preserves_open {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} {wts : LqrWeights plant} {T : CyberTopology n m ncn}
    {tauO c gamma rho : ℝ} {W : Matrix (Fin m) (Fin n) ℝ} {s sNext : InnerAdmmState m n}
    (hstar : InStabilitySetOpen (N := N) plant T (s.K, tauO, c))
    (hstep : ValidInnerAdmmStep (N := N) wts T tauO c gamma rho W s sNext) :
    InStabilitySetOpen (N := N) plant T (sNext.K, tauO, c) := by
  rcases hstep with ⟨_, rfl⟩ | ⟨_, KNext, _, _, _, _, hopen, _, rfl⟩
  · exact hstar
  · exact hopen

/-- Every certified inner-loop ADMM step preserves `InStabilitySet`. -/
theorem validInnerAdmmStep_preserves {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} {wts : LqrWeights plant} {T : CyberTopology n m ncn}
    {tauO c gamma rho : ℝ} {W : Matrix (Fin m) (Fin n) ℝ} {s sNext : InnerAdmmState m n}
    (hstar : InStabilitySet (N := N) plant T (s.K, tauO, c))
    (hstep : ValidInnerAdmmStep (N := N) wts T tauO c gamma rho W s sNext) :
    InStabilitySet (N := N) plant T (sNext.K, tauO, c) :=
  ⟨validInnerAdmmStep_preserves_open hstar.1 hstep, hstar.2⟩

/-- Finite sequence of zero or more certified inner-loop ADMM steps at fixed `(\tau_o, c)` and
weights `W`. -/
inductive ValidInnerAdmmTrace (N : ℕ) [NeZero N] {n m r ncn : ℕ} {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (tauO c gamma rho : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    InnerAdmmState m n → InnerAdmmState m n → Prop
  | refl (s : InnerAdmmState m n) :
      ValidInnerAdmmTrace N wts T tauO c gamma rho W s s
  | tail {s₀ s₁ s₂ : InnerAdmmState m n}
      (htrace : ValidInnerAdmmTrace N wts T tauO c gamma rho W s₀ s₁)
      (hstep : ValidInnerAdmmStep (N := N) wts T tauO c gamma rho W s₁ s₂) :
      ValidInnerAdmmTrace N wts T tauO c gamma rho W s₀ s₂

/-- Any certified finite inner-loop ADMM trace preserves `InStabilitySetOpen`. -/
theorem validInnerAdmmTrace_preserves_open {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} {wts : LqrWeights plant} {T : CyberTopology n m ncn}
    {tauO c gamma rho : ℝ} {W : Matrix (Fin m) (Fin n) ℝ} {s₀ sEnd : InnerAdmmState m n}
    (hstar : InStabilitySetOpen (N := N) plant T (s₀.K, tauO, c))
    (htrace : ValidInnerAdmmTrace N wts T tauO c gamma rho W s₀ sEnd) :
    InStabilitySetOpen (N := N) plant T (sEnd.K, tauO, c) := by
  induction htrace with
  | refl => exact hstar
  | tail _ hstep ih => exact validInnerAdmmStep_preserves_open ih hstep

/-- Any certified finite inner-loop ADMM trace preserves `InStabilitySet`. -/
theorem validInnerAdmmTrace_preserves {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} {wts : LqrWeights plant} {T : CyberTopology n m ncn}
    {tauO c gamma rho : ℝ} {W : Matrix (Fin m) (Fin n) ℝ} {s₀ sEnd : InnerAdmmState m n}
    (hstar : InStabilitySet (N := N) plant T (s₀.K, tauO, c))
    (htrace : ValidInnerAdmmTrace N wts T tauO c gamma rho W s₀ sEnd) :
    InStabilitySet (N := N) plant T (sEnd.K, tauO, c) :=
  ⟨validInnerAdmmTrace_preserves_open hstar.1 htrace, hstar.2⟩

end InnerAdmmExecution

/-! ### 3. Outer-Loop State, Certified Transitions, and Multi-Step Invariance -/

section OuterLoopExecution

/-- Outer-loop state `(K, \tau_o, c, W)`. -/
@[ext]
structure OuterLoopState (m n : ℕ) where
  /-- Current stabilizing feedback gain `K^*`. -/
  K : Matrix (Fin m) (Fin n) ℝ
  /-- Current total round-trip delay `\tau_o^*`. -/
  tauO : ℝ
  /-- Current delay ratio `c^* = \tau_d^* / \tau_o^*`. -/
  c : ℝ
  /-- Current reweighted `\ell_1` weight matrix `W`. -/
  W : Matrix (Fin m) (Fin n) ℝ

/-- Outer-loop transition updating `(K, \tau_o, c)` and reweighting
`W_{ij} = (|K_{ij}| + \varepsilon)^{-1}`. -/
noncomputable def stepOuterLoop {m n : ℕ} (eps : ℝ) (KNext : Matrix (Fin m) (Fin n) ℝ)
    (tauONext cNext : ℝ) : OuterLoopState m n :=
  { K := KNext
    tauO := tauONext
    c := cNext
    W := reweightedMatrix eps KNext }

theorem stepOuterLoop_W_pos {m n : ℕ} {eps : ℝ} (heps : 0 < eps)
    (KNext : Matrix (Fin m) (Fin n) ℝ) (tauONext cNext : ℝ) (i : Fin m) (j : Fin n) :
    0 < (stepOuterLoop eps KNext tauONext cNext).W i j :=
  reweightedMatrix_pos heps KNext i j

/-- Certified single outer-loop iteration composing a feasible `(K, \tau_o)` co-design step,
either a feasible `(K, c)` co-design step or a direct `c_{min}` minimization step, a certified
inner-loop ADMM trace preserving inter-layer and intra-layer sparsity counts `(n_{cp}, n_{cc})`,
and weight matrix reweighting. -/
def ValidOuterLoopStep {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (bp : BandwidthParams) (eps : ℝ)
    (sPrev sNext : OuterLoopState m n) : Prop :=
  ∃ (dK1 : Matrix (Fin m) (Fin n) ℝ) (dOmega : ℝ)
    (dP : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) (alpha1 zeta1 zeta2 : ℝ)
    (KMid : Matrix (Fin m) (Fin n) ℝ) (cNew gamma rho : ℝ)
    (sIn0 sInEnd : InnerAdmmState m n),
    let tauONew := 1 / (1 / sPrev.tauO + dOmega)
    let KHat := sPrev.K + dK1
    IsO21Feasible (N := N) wts T bp sPrev.K sPrev.tauO sPrev.c dK1 dOmega dP
      alpha1 zeta1 zeta2 ∧
    ((∃ (dK2 : Matrix (Fin m) (Fin n) ℝ) (dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ)
        (ndApprox : ℝ → Matrix (DiscIdx N n) (Fin n) ℝ) (alpha2 beta Sd epsD : ℝ),
        KMid = KHat + dK2 ∧
        IsO22Feasible (N := N) plant T bp KHat tauONew sPrev.c dK2 cNew dL ndApprox
          alpha2 beta Sd epsD) ∨
      (KMid = KHat ∧
        IsDirectCMinStep (N := N) plant T bp KHat tauONew sPrev.c cNew)) ∧
    0 ≤ gamma ∧
    0 < rho ∧
    sIn0.K = KMid ∧
    ValidInnerAdmmTrace N wts T tauONew cNew gamma rho sPrev.W sIn0 sInEnd ∧
    interLinkCount sInEnd.K ≤ interLinkCount KMid ∧
    intraChannelCount T sInEnd.K ≤ intraChannelCount T KMid ∧
    sNext = stepOuterLoop eps sInEnd.K tauONew cNew

/-- Multi-step sequence of `k` certified outer-loop iterations from `s₀` to `s_k`. -/
inductive ValidOuterLoopRun (N : ℕ) [NeZero N] {n m r ncn : ℕ} {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (bp : BandwidthParams) (eps : ℝ) :
    ℕ → OuterLoopState m n → OuterLoopState m n → Prop
  | zero (s : OuterLoopState m n) :
      ValidOuterLoopRun N wts T bp eps 0 s s
  | succ {k : ℕ} {s₀ s₁ s₂ : OuterLoopState m n}
      (hrun : ValidOuterLoopRun N wts T bp eps k s₀ s₁)
      (hstep : ValidOuterLoopStep (N := N) wts T bp eps s₁ s₂) :
      ValidOuterLoopRun N wts T bp eps (k + 1) s₀ s₂

/-- Any certified single outer-loop iteration preserves `\mathbb{K}`-stability and keeps the true
bandwidth cost within the budget `S_b`. -/
theorem validOuterLoopStep_preserves {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (eps Sb : ℝ) {sPrev sNext : OuterLoopState m n}
    (hs_stab : InStabilitySet (N := N) plant T (sPrev.K, sPrev.tauO, sPrev.c))
    (hs_bw : bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
      (interLinkCount sPrev.K) (intraChannelCount T sPrev.K) (sPrev.c * sPrev.tauO) sPrev.tauO ≤ Sb)
    (hstep : ValidOuterLoopStep (N := N) wts T bp eps sPrev sNext) :
    InStabilitySet (N := N) plant T (sNext.K, sNext.tauO, sNext.c) ∧
      bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        (interLinkCount sNext.K) (intraChannelCount T sNext.K)
        (sNext.c * sNext.tauO) sNext.tauO ≤ Sb := by
  rcases hstep with ⟨dK1, dOmega, dP, alpha1, zeta1, zeta2, KMid, cNew, gamma, rho,
    sIn0, sInEnd, ho21, hbranch, _hgamma, _hrho, hK0, htrace, hncp, hncc, rfl⟩
  have h1 := o21Feasible_preserves_stability_and_bandwidth hN wts T bp hs_stab ho21 hs_bw
  have hmid : InStabilitySet (N := N) plant T (KMid, 1 / (1 / sPrev.tauO + dOmega), cNew) ∧
      bp.tauDpr < cNew * (1 / (1 / sPrev.tauO + dOmega)) ∧
      cNew * (1 / (1 / sPrev.tauO + dOmega)) + bp.tauCpr < 1 / (1 / sPrev.tauO + dOmega) ∧
      bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        (interLinkCount KMid) (intraChannelCount T KMid)
        (cNew * (1 / (1 / sPrev.tauO + dOmega))) (1 / (1 / sPrev.tauO + dOmega)) ≤ Sb := by
    rcases hbranch with ⟨dK2, dL, ndApprox, alpha2, beta, Sd, epsD, rfl, ho22⟩ |
        ⟨rfl, hcmin⟩
    · exact o22Feasible_preserves_stability_and_bandwidth plant T bp h1.1 ho22 h1.2.2.2
    · exact directCMinStep_preserves_stability_and_bandwidth plant T bp hcmin h1.2.2.2
  have hsIn0 :
      InStabilitySet (N := N) plant T (sIn0.K, 1 / (1 / sPrev.tauO + dOmega), cNew) := by
    rw [hK0]
    exact hmid.1
  have hsEnd := validInnerAdmmTrace_preserves hsIn0 htrace
  have hmCp : 0 ≤ bp.kappa * bp.mCp := mul_nonneg bp.kappa_pos.le bp.mCp_pos.le
  have hmCc : 0 ≤ bp.kappa * bp.mCc := mul_nonneg bp.kappa_pos.le bp.mCc_pos.le
  have hmono := bandwidthCostDelays_mono_counts hmCp hmCc hmid.2.1 hmid.2.2.1 hncp hncc
  exact ⟨hsEnd, hmono.trans hmid.2.2.2⟩

/-- Multi-step induction: every finite certified outer-loop run starting from a stabilizing tuple
with bandwidth cost at most `S_b` preserves `\mathbb{K}`-stability and `S_{BW} \le S_b` for all
iterations `k : \mathbb{N}`. -/
theorem validOuterLoopRun_preserves {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (eps Sb : ℝ) {k : ℕ} {s₀ sK : OuterLoopState m n}
    (hs_stab : InStabilitySet (N := N) plant T (s₀.K, s₀.tauO, s₀.c))
    (hs_bw : bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
      (interLinkCount s₀.K) (intraChannelCount T s₀.K) (s₀.c * s₀.tauO) s₀.tauO ≤ Sb)
    (hrun : ValidOuterLoopRun N wts T bp eps k s₀ sK) :
    InStabilitySet (N := N) plant T (sK.K, sK.tauO, sK.c) ∧
      bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        (interLinkCount sK.K) (intraChannelCount T sK.K) (sK.c * sK.tauO) sK.tauO ≤ Sb := by
  induction hrun with
  | zero => exact ⟨hs_stab, hs_bw⟩
  | succ _ hstep ih =>
    have ih' := ih hs_stab hs_bw
    exact validOuterLoopStep_preserves hN wts T bp eps Sb ih'.1 ih'.2 hstep

/-- Composing a feasible `(K, \tau_o)` co-design step and a feasible `(K, c)` co-design step
preserves `\mathbb{K}`-stability and the bandwidth budget `S_{BW} \le S_b`. -/
theorem outerLoop_preserves_stability_and_bandwidth {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (eps Sb : ℝ) {s : OuterLoopState m n}
    (hs_stab : InStabilitySet (N := N) plant T (s.K, s.tauO, s.c))
    (hs_bw : bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
      (interLinkCount s.K) (intraChannelCount T s.K) (s.c * s.tauO) s.tauO ≤ Sb)
    {dK1 dK2 : Matrix (Fin m) (Fin n) ℝ} {dOmega cNew : ℝ}
    {dP : Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    {dL : Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    {ndApprox : ℝ → Matrix (DiscIdx N n) (Fin n) ℝ}
    {alpha1 zeta1 zeta2 alpha2 beta Sd epsD : ℝ}
    (ho21 : IsO21Feasible (N := N) wts T bp s.K s.tauO s.c dK1 dOmega dP alpha1 zeta1 zeta2)
    (ho22 : IsO22Feasible (N := N) plant T bp (s.K + dK1) (1 / (1 / s.tauO + dOmega)) s.c
      dK2 cNew dL ndApprox alpha2 beta Sd epsD) :
    let sNext := stepOuterLoop eps (s.K + dK1 + dK2) (1 / (1 / s.tauO + dOmega)) cNew
    InStabilitySet (N := N) plant T (sNext.K, sNext.tauO, sNext.c) ∧
      bandwidthCostDelays bp.tauDpr bp.tauCpr (bp.kappa * bp.mCp) (bp.kappa * bp.mCc)
        (interLinkCount sNext.K) (intraChannelCount T sNext.K)
        (sNext.c * sNext.tauO) sNext.tauO ≤ Sb := by
  have h1 := o21Feasible_preserves_stability_and_bandwidth hN wts T bp hs_stab ho21 hs_bw
  have h2 := o22Feasible_preserves_stability_and_bandwidth plant T bp h1.1 ho22 h1.2.2.2
  simpa [stepOuterLoop, add_assoc] using And.intro h2.1 h2.2.2.2

end OuterLoopExecution

end Papers.arxiv_2102_02403

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.FiniteDimensionalQP
public import Papers.arxiv_2111_00407.NonSimplePoleQP
public import Papers.arxiv_2111_00407.ZeroSpectralRadius
public import Papers.arxiv_2111_00407.ErrataCyclicCounterexample
public import Papers.arxiv_2111_00407.ErrataSnpQPCounterexample

/-!
# Counterexamples to Compiled-Source Discrepancies

Formal counterexamples on genuine canonical sequence RKHS (`RKHS.SeqRKHS`), state-space
(`PositiveSystem.LinearStateSpace`), and QP carriers witnessing every mathematical erratum in the
compiled LaTeX of M. Khosravi and R. S. Smith, *Regularized Identification with Internal Positivity
Side-Information*, `arXiv:2111.00407v1`, proved under standard Lean axioms.

## Main declarations

1. **Reconstruction summation upper indices (`erratum_hm_rep_reconstructSeqVerbatim_ne`,
   `erratum_g_rep_zsrReconstructSeqVerbatim_ne`)**: `\label{eqn:hm_rep}`
   (`sec_005_TowardsFiniteDim.tex`, lines 462--465, 555) and `\label{eqn:g_rep}`
   (`sec_007_Extentions.tex`, line 360) print upper summation limit $n_{\mathscr{D}}$ instead of
   $n_{\mathscr{D}} - 1$, introducing a spurious $i = n_{\mathscr{D}}$ term.
2. **DC kernel diagonal relaxation remark (`erratum_dc_diag_relaxation_counterexample`)**: the
   unnumbered Remark (`sec_005_TowardsFiniteDim.tex`, lines 746--748) claiming $|\mathbb{k}(t, t)|
   \le \rho_{\mathrm{d}}^t$ ($\rho_{\mathrm{d}} \in (0, \rho)$) suffices for
   $m^* \le t_{n_{\mathscr{D}} - 1} - \underline{t} + 1$ holds for $\mathbb{k}_{\mathrm{TC}}$
   (`FiniteDimensionalQP.mStar_le_algInitHorizon_tcKernel_of_diag_le`) but fails for
   $\mathbb{k}_{\mathrm{DC}}$ at every finite horizon $m \in \mathbb{N}$.
3. **Top-mode excitation in non-simple dominant poles (`erratum_nup_domPoleExciting_insufficient`)**
   : Theorem `\label{prp:rep_posi_id_NUP}` (`sec_007_Extentions.tex`, line 101) cites
   `\label{ass:dom_pole_exciting}` (`DomPoleExciting D ρ`) instead of `TopPolyModeExciting D ρ n`,
   causing non-uniqueness and non-stabilization across all $m \in \mathbb{N}$ when $n \ge 2$.
4. **Multiple simple dominant pole `liminf` perturbation
   (`erratum_cyclicDomPoleSetVerbatim_counterexample`, re-exported from
   `ErrataCyclicCounterexample`)**: Equation `\label{eqn:Pscrna}`
   (`sec_007_Extentions.tex`, lines 171, 176--177) uses
   $\liminf_{t \to \infty} \rho^{-t} |h_t| = 0$ instead of $\lim_{t \to \infty} \rho^{-t} h_t = 0$.
5. **SNP QP data-fit sign (`erratum_snpQPObjectiveVerbatim_counterexample`, re-exported from
   `ErrataSnpQPCounterexample`)**: Equation `\label{eqn:min_rho_x_finite_dim_SNP}`
   (`sec_007_Extentions.tex`, line 289) writes $- B^{\mathrm{i}} a^{\mathrm{i}}$ instead of
   $+ B^{\mathrm{i}} a^{\mathrm{i}}$.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 1. Summation Upper Indices in `\label{eqn:hm_rep}` and `\label{eqn:g_rep}` -/

/-- Counterexample showing that the verbatim summation upper limit $n_{\mathscr{D}}$ in
`\label{eqn:hm_rep}` (`sec_005_TowardsFiniteDim.tex`, lines 462--465, 555) disagrees with the true
representer sequence `reconstructH` / `reconstructSeq` even at $n_{\mathscr{D}} = 1, m = 0$. -/
theorem erratum_hm_rep_reconstructSeqVerbatim_ne :
    let K : ℕ → ℕ → ℝ := RKHS.tcKernel (1 / 4)
    let hM : RKHS.IsMercerKernel K := RKHS.isMercerKernel_tcKernel (by norm_num) (by norm_num)
    let H := RKHS.SeqRKHS K hM.posSemidef
    let D : IdentificationData 1 :=
      { u := fun k : ℤ ↦ if k = 0 then 1 else 0, t := ![0], y := ![0] }
    let tExt : Fin 2 → ℤ := ![0, 0]
    let x : Fin (1 + (0 + 1)) → ℝ := ![0, 1]
    VanishesBefore D.u 0 ∧
      reconstructH H D 0 0 x 0 = 1 ∧
      reconstructSeq K D 0 x 0 = 1 ∧
      reconstructSeqVerbatim K D.u tExt 0 x 0 = 2 ∧
      reconstructSeqVerbatim K D.u tExt 0 x 0 ≠ reconstructSeq K D 0 x 0 := by
  intro K hM H D tExt x
  have hKH : RKHS.IsSeqRKHS K H := RKHS.isSeqRKHS_seqRKHS hM.posSemidef
  have hu0 : ∀ k : ℤ, k < 0 → D.u k = 0 :=
    fun _ hk ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_lt hk)
  have hu : VanishesBefore D.u 0 := vanishesBefore_iff.mpr ⟨le_rfl, hu0⟩
  have hread : PositiveSystem.causalReadoutSeq D.u 0 (RKHS.kernelSection K 0) = 1 := by
    rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 0]
    norm_num [D, RKHS.kernelSection_apply, K, RKHS.tcKernel_apply]
  have hseq : reconstructSeq K D 0 x 0 = 1 := by
    rw [reconstructSeq_apply, Fin.sum_univ_one]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have hx0 : x (Fin.castAdd (0 + 1) 0) = 0 := rfl
    have hx1 : x (Fin.natAdd 1 0) = 1 := rfl
    have ht0 : D.t 0 = 0 := rfl
    rw [hx0, hx1, ht0, hread]
    norm_num [K, RKHS.tcKernel_apply]
  have hverb : reconstructSeqVerbatim K D.u tExt 0 x 0 = 2 := by
    rw [reconstructSeqVerbatim_def]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have h0 : x (Fin.castLE (by omega) (0 : Fin 2)) = 0 := rfl
    have h1 : x (Fin.castLE (by omega) (Fin.succ (0 : Fin 1))) = 1 := rfl
    have h2 : x (Fin.natAdd 1 0) = 1 := rfl
    have ht0 : tExt 0 = 0 := rfl
    have ht1 : tExt (Fin.succ 0) = 0 := rfl
    rw [h0, h1, h2, ht0, ht1, hread]
    norm_num [K, RKHS.tcKernel_apply]
  refine ⟨hu, ?_, hseq, hverb, ?_⟩
  · rw [reconstructH_apply hKH D hu 0 x 0, hseq]
  · rw [hseq, hverb]; norm_num

/-- Counterexample showing that the verbatim summation upper limit $n_{\mathscr{D}}$ in
`\label{eqn:g_rep}` (`sec_007_Extentions.tex`, line 360) disagrees with the repaired ZSR
reconstruction `zsrReconstructSeq` at $n_{\mathscr{D}} = 1, n_g = 1$. -/
theorem erratum_g_rep_zsrReconstructSeqVerbatim_ne :
    let K : ℕ → ℕ → ℝ := fun s t ↦ if s = 0 ∧ t = 0 then 1 else 0
    let D : IdentificationData 1 :=
      { u := fun k : ℤ ↦ if k = 0 then 1 else 0, t := ![0], y := ![0] }
    let tExt : Fin 2 → ℤ := ![0, 0]
    let x : Fin (1 + ((1 - 1) + 1)) → ℝ := ![0, 1]
    IsSupportedBefore K 1 ∧
      zsrReconstructSeq K D 1 x 0 = 1 ∧
      zsrReconstructSeqVerbatim K D.u tExt 1 x 0 = 2 ∧
      zsrReconstructSeqVerbatim K D.u tExt 1 x 0 ≠ zsrReconstructSeq K D 1 x 0 := by
  intro K D tExt x
  have hK_supp : IsSupportedBefore K 1 := by
    rw [isSupportedBefore_iff]
    intro s t hst
    dsimp [K]; rw [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; omega
  have hu0 : ∀ k : ℤ, k < 0 → D.u k = 0 :=
    fun _ hk ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_lt hk)
  have hread : PositiveSystem.causalReadoutSeq D.u 0 (RKHS.kernelSection K 0) = 1 := by
    rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 0]
    norm_num [D, RKHS.kernelSection_apply, K]
  have hseq : zsrReconstructSeq K D 1 x 0 = 1 := by
    rw [zsrReconstructSeq_apply, Fin.sum_univ_one]
    simp only [Fin.sum_univ_succ]
    have hx0 : x (Fin.castAdd (1 - 1 + 1) 0) = 0 := rfl
    have hx1 : x (Fin.natAdd 1 0) = 1 := rfl
    have ht0 : D.t 0 = 0 := rfl
    rw [hx0, hx1, ht0, hread]
    norm_num [K]
  have hverb : zsrReconstructSeqVerbatim K D.u tExt 1 x 0 = 2 := by
    rw [zsrReconstructSeqVerbatim_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have h0 : x (Fin.castLE (by omega) (0 : Fin 2)) = 0 := rfl
    have h1 : x (Fin.castLE (by omega) (Fin.succ (0 : Fin 1))) = 1 := rfl
    have h2 : x (Fin.natAdd 1 0) = 1 := rfl
    have ht0 : tExt 0 = 0 := rfl
    have ht1 : tExt (Fin.succ 0) = 0 := rfl
    rw [h0, h1, h2, ht0, ht1, hread]
    norm_num [K]
  refine ⟨hK_supp, hseq, hverb, ?_⟩
  rw [hseq, hverb]; norm_num

/-! ### 2. Unnumbered Remark on Diagonal Kernel Relaxation for $\mathbb{k}_{\mathrm{DC}}$ -/

private lemma dc_quarter_one_seqKerFun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS (RKHS.dcKernel (1 / 4 : ℝ) 1) H) (t : ℕ) :
    RKHS.seqKerFun H t = (1 / 2 : ℝ) ^ t • RKHS.seqKerFun H 0 := by
  refine RKHS.ext fun s ↦ ?_
  have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt : RKHS.seqKerFun H t s = (1 / 2 : ℝ) ^ (t + s) := by
    rw [RKHS.seqKerFun_apply hKH, RKHS.dcKernel_eq_sqrt_pow (by norm_num) 1 t s, h4, one_pow,
      mul_one]
  have h0 : RKHS.seqKerFun H 0 s = (1 / 2 : ℝ) ^ s := by
    rw [RKHS.seqKerFun_apply hKH, RKHS.dcKernel_eq_sqrt_pow (by norm_num) 1 0 s, h4, one_pow,
      mul_one, zero_add]
  have hsmul : ((1 / 2 : ℝ) ^ t • RKHS.seqKerFun H 0) s = (1 / 2 : ℝ) ^ t * RKHS.seqKerFun H 0 s :=
    by rw [← RKHS.inner_seqKerFun _ s, inner_smul_left, RKHS.inner_seqKerFun]; simp
  rw [hlt, hsmul, h0, pow_add]

private lemma dc_quarter_one_eval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS (RKHS.dcKernel (1 / 4 : ℝ) 1) H) (h : H) (t : ℕ) :
    h t = (1 / 2 : ℝ) ^ t * h 0 := by
  rw [← RKHS.inner_seqKerFun h t, dc_quarter_one_seqKerFun hKH t, inner_smul_right,
    RKHS.inner_seqKerFun, mul_comm]

/-- Counterexample refuting the unnumbered Remark (`sec_005_TowardsFiniteDim.tex`, lines 746--748)
for the diagonal/correlated kernel $\mathbb{k}_{\mathrm{DC}}(\beta, \gamma)$: taking $\beta = 1/4$,
$\gamma = 1$, $\rho_{\mathrm{d}} = 1/3$, and $\rho = 2/5$, the relaxed diagonal condition
$|\mathbb{k}_{\mathrm{DC}}(t, t)| = (1/4)^t \le \rho_{\mathrm{d}}^t$ holds alongside
`DomPoleExciting D ρ` and `VanishesBefore D.u 0`, yet for *every* truncation horizon $m \in
\mathbb{N}$ (including $m = t_{n_{\mathscr{D}} - 1} - \underline{t} + 1 = 1$), the truncated
optimizer violates infinite-horizon feasibility (`J_inf = ⊤`), differs from `optSolInf`, and
produces a negative impulse entry. -/
theorem erratum_dc_diag_relaxation_counterexample :
    let β : ℝ := 1 / 4
    let γ : ℝ := 1
    let ρ_d : ℝ := 1 / 3
    let ρ : ℝ := 2 / 5
    let K := RKHS.dcKernel β γ
    let hM : RKHS.IsMercerKernel K := RKHS.isMercerKernel_dcKernel (by norm_num) (by norm_num)
    let H := RKHS.SeqRKHS K hM.posSemidef
    let D : IdentificationData 1 :=
      { u := fun k : ℤ ↦ if k = 0 then 1 else 0, t := ![0], y := ![0] }
    0 ≤ β ∧ β < 1 ∧ |γ| ≤ 1 ∧ 0 < ρ_d ∧ ρ_d < ρ ∧ ρ < 1 ∧
      (∀ t : ℕ, |K t t| ≤ ρ_d ^ t) ∧
      RKHS.IsSeqRKHS K H ∧ RKHS.IsFiniteHankelRankKernel K ∧
      DomPoleExciting D ρ ∧ VanishesBefore D.u 0 ∧
      algInitHorizon D.t 0 = 1 ∧
      (∀ m : ℕ,
        J_inf D ρ 1 1 (optSolTrunc H D ρ 1 1 m) = ⊤ ∧
        optSolTrunc H D ρ 1 1 m ≠ optSolInf H D ρ 1 1 ∧
        ∃ t : ℕ, synthesizedImpulse ρ (augFst (optSolTrunc H D ρ 1 1 m))
          ⇑(augSnd (optSolTrunc H D ρ 1 1 m)) t < 0) ∧
      ¬ ∃ m_star : ℕ, ∀ m ≥ m_star, optSolTrunc H D ρ 1 1 m = optSolInf H D ρ 1 1 := by
  intro β γ ρ_d ρ K hM H D
  have hKH : RKHS.IsSeqRKHS K H := RKHS.isSeqRKHS_seqRKHS hM.posSemidef
  have hK_fhr :=
    RKHS.isFiniteHankelRankKernel_dcKernel (β := β) (γ := γ) (by norm_num) (by norm_num)
  have hu0 : ∀ k : ℤ, k < 0 → D.u k = 0 :=
    fun _ hk ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_lt hk)
  have hu : VanishesBefore D.u 0 := vanishesBefore_iff.mpr ⟨le_rfl, hu0⟩
  have hFin : FiniteInputPast D.u := (finiteInputPast_def D.u).mpr ⟨0, hu⟩
  have hDom : DomPoleExciting D ρ := by
    rw [domPoleExciting_iff]; refine ⟨0, ?_⟩
    have ht0 : D.t 0 = 0 := rfl
    rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 0), ht0]
    norm_num [D, geomMode_apply]
  have hdiag : ∀ t : ℕ, |K t t| ≤ ρ_d ^ t := fun t ↦ by
    dsimp [K]; rw [RKHS.dcKernel_self, abs_of_nonneg (pow_nonneg (by norm_num) t)]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have hinit : algInitHorizon D.t 0 = 1 := by rw [algInitHorizon_def]; decide
  have hread_gen : ∀ g : ℕ → ℝ, PositiveSystem.causalReadoutSeq D.u (D.t 0) g = g 0 := fun g ↦ by
    have ht0 : D.t 0 = (0 : ℤ) := rfl
    rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 0), ht0]
    simp [D]
  have hobj_ge_one : ∀ v ∈ allPositivitySet (H := H) ρ 1,
      1 ≤ regObjective D ρ 1 (augFst v) (augSnd v) := fun v hv ↦ by
    obtain ⟨hpos, ha⟩ := mem_allPositivitySet_iff.mp hv
    have h0_nn : 0 ≤ augSnd v 0 := by
      have ht_nonneg : ∀ t : ℕ, 0 ≤ augSnd v 0 + augFst v * (4 / 5 : ℝ) ^ t := fun t ↦ by
        have hpos_t := hpos t
        rw [dc_quarter_one_eval hKH (augSnd v) t] at hpos_t
        have hpow_pos : (0 : ℝ) < (1 / 2) ^ t := pow_pos (by norm_num) t
        have heq : augSnd v 0 + augFst v * (4 / 5 : ℝ) ^ t =
            (augSnd v 0 * (1 / 2) ^ t + augFst v * ρ ^ t) / (1 / 2) ^ t := by
          have h45 : (4 / 5 : ℝ) ^ t * (1 / 2) ^ t = ρ ^ t := by
            rw [← mul_pow]; norm_num [ρ]
          field_simp [hpow_pos.ne']
          rw [add_mul, mul_assoc, h45]
        rw [heq]
        refine div_nonneg ?_ hpow_pos.le
        linarith
      have hlim : Filter.Tendsto (fun t : ℕ ↦ augSnd v 0 + augFst v * (4 / 5 : ℝ) ^ t)
          Filter.atTop (nhds (augSnd v 0 + 0)) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
            (by norm_num : (4 / 5 : ℝ) < 1)).const_mul (augFst v))
      rw [add_zero] at hlim
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall ht_nonneg)
    have hemp : empiricalLoss D ρ (augFst v) ⇑(augSnd v) = (augFst v + augSnd v 0) ^ 2 := by
      have hy0 : D.y 0 = 0 := rfl
      rw [empiricalLoss_def, Fin.sum_univ_one, hread_gen, hread_gen, hy0]
      simp [geomMode_apply]
      ring
    rw [regObjective_apply, hemp]
    have hsq1 : 1 ≤ (augFst v + augSnd v 0) ^ 2 := by nlinarith
    have hn2 : 0 ≤ ‖augSnd v‖ ^ 2 := sq_nonneg _
    linarith
  have hm_fail : ∀ m : ℕ,
      J_inf D ρ 1 1 (optSolTrunc H D ρ 1 1 m) = ⊤ ∧
      optSolTrunc H D ρ 1 1 m ≠ optSolInf H D ρ 1 1 ∧
      ∃ t : ℕ, synthesizedImpulse ρ (augFst (optSolTrunc H D ρ 1 1 m))
        ⇑(augSnd (optSolTrunc H D ρ 1 1 m)) t < 0 := fun m ↦ by
    let c : ℝ := (4 / 5 : ℝ) ^ m * (9 / 10 : ℝ)
    let w : AugmentedRKHS H := augPair (1 : ℝ) ((-c) • RKHS.seqKerFun H 0)
    have hc_pos : 0 < c := mul_pos (pow_pos (by norm_num) m) (by norm_num)
    have hc_lt1 : c < 1 :=
      calc c = (4 / 5 : ℝ) ^ m * (9 / 10 : ℝ) := rfl
        _ ≤ 1 * (9 / 10 : ℝ) := mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ < 1 := by norm_num
    have hw_feas : w ∈ truncPositivitySet ρ 1 m := by
      rw [mem_truncPositivitySet_iff]
      refine ⟨fun s hsm ↦ ?_, by simp [w]⟩
      have hs_eval : augSnd w s = -c * (1 / 2 : ℝ) ^ s := by
        dsimp [w]
        rw [augSnd_augPair, dc_quarter_one_eval hKH ((-c) • RKHS.seqKerFun H 0) s]
        rw [← RKHS.inner_seqKerFun _ 0, inner_smul_left, RKHS.inner_seqKerFun_seqKerFun hKH]
        simp [K]; ring
      have hpow_le : (4 / 5 : ℝ) ^ m ≤ (4 / 5 : ℝ) ^ s :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hsm
      have hc_le : c ≤ (4 / 5 : ℝ) ^ s := by
        calc c = (4 / 5 : ℝ) ^ m * (9 / 10) := rfl
          _ ≤ (4 / 5 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ ≤ (4 / 5 : ℝ) ^ s := by simpa using hpow_le
      have hmul := mul_le_mul_of_nonneg_right hc_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) s)
      have h45 : (4 / 5 : ℝ) ^ s * (1 / 2 : ℝ) ^ s = ρ ^ s := by
        rw [← mul_pow]; norm_num [ρ]
      rw [h45] at hmul
      dsimp [w] at hs_eval ⊢
      rw [hs_eval, augFst_augPair, one_mul]
      linarith
    have hw_lt1 : regObjective D ρ 1 (augFst w) (augSnd w) < 1 := by
      have hw0 : augSnd w 0 = -c := by
        dsimp [w]
        rw [augSnd_augPair, ← RKHS.inner_seqKerFun _ 0, inner_smul_left,
          RKHS.inner_seqKerFun_seqKerFun hKH]
        simp [K]
      have hnorm : ‖augSnd w‖ ^ 2 = c ^ 2 := by
        dsimp [w]
        rw [augSnd_augPair, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          RKHS.norm_sq_seqKerFun hKH 0]
        simp [K]
      have hy0 : D.y 0 = 0 := rfl
      rw [regObjective_apply, empiricalLoss_def, Fin.sum_univ_one, hread_gen, hread_gen, hw0, hnorm,
        hy0]
      dsimp [w]
      rw [augFst_augPair]
      simp only [geomMode_apply, pow_zero, mul_one, one_mul]
      nlinarith
    have hv_le := isMinOn_iff.mp
      (isMinOn_J_trunc_optSolTrunc (H := H) D (by norm_num) zero_le_one zero_lt_one hDom hFin m)
      w (Set.mem_univ _)
    rw [J_trunc_optSolTrunc_eq_regObjective D (by norm_num) zero_le_one zero_lt_one hDom hFin m,
      J_trunc_def, indicatorWithTop_of_mem hw_feas, add_zero, WithTop.coe_le_coe] at hv_le
    have hv_lt1 : regObjective D ρ 1 (augFst (optSolTrunc H D ρ 1 1 m))
        (augSnd (optSolTrunc H D ρ 1 1 m)) < 1 := hv_le.trans_lt hw_lt1
    have hv_notAll : optSolTrunc H D ρ 1 1 m ∉ allPositivitySet ρ 1 :=
      fun hall ↦ not_lt_of_ge (hobj_ge_one _ hall) hv_lt1
    have hinf_top : J_inf D ρ 1 1 (optSolTrunc H D ρ 1 1 m) = ⊤ := by
      rw [J_inf_def, indicatorWithTop_of_notMem hv_notAll, WithTop.add_top]
    have hne : optSolTrunc H D ρ 1 1 m ≠ optSolInf H D ρ 1 1 := fun heq ↦ by
      have hlt := J_inf_optSolInf_lt_top (H := H) D (by norm_num) zero_le_one zero_lt_one hDom hFin
      rw [← heq, hinf_top] at hlt
      exact lt_irrefl ⊤ hlt
    have hneg : ∃ t : ℕ, synthesizedImpulse ρ (augFst (optSolTrunc H D ρ 1 1 m))
        ⇑(augSnd (optSolTrunc H D ρ 1 1 m)) t < 0 := by
      by_contra hnot
      push Not at hnot
      exact hne ((optSolTrunc_eq_optSolInf_iff_synthesizedImpulse_nonneg D (by norm_num)
        zero_le_one zero_lt_one hDom hFin m).mpr hnot)
    exact ⟨hinf_top, hne, hneg⟩
  refine ⟨by norm_num, by norm_num, by norm_num [γ], by norm_num, by norm_num [ρ_d, ρ],
    by norm_num [ρ], hdiag, hKH, hK_fhr, hDom, hu, hinit, hm_fail, ?_⟩
  rintro ⟨m_star, hm_star⟩
  exact (hm_fail m_star).2.1 (hm_star m_star le_rfl)

/-! ### 3. Insufficient Excitation Assumption in `\label{prp:rep_posi_id_NUP}` -/

/-- Counterexample showing that citing `DomPoleExciting D ρ` (`\label{ass:dom_pole_exciting}`)
instead of `TopPolyModeExciting D ρ n` in Theorem `\label{prp:rep_posi_id_NUP}`
(`sec_007_Extentions.tex`, line 101) leaves the unpenalized top coefficient $a \ge a_{\min}$
unconstrained at $n = 2$, so uniqueness and stabilization fail across every $m \in \mathbb{N}$
despite all stated hypotheses of Proposition `\ref{prp:rep_posi_id_NUP}` holding. -/
theorem erratum_nup_domPoleExciting_insufficient :
    let K : ℕ → ℕ → ℝ := RKHS.tcKernel (1 / 16)
    let hM : RKHS.IsMercerKernel K := RKHS.isMercerKernel_tcKernel (by norm_num) (by norm_num)
    let H := RKHS.SeqRKHS K hM.posSemidef
    let D : IdentificationData 1 :=
      { u := fun k : ℤ ↦ if k = 0 then 1 else 0, t := ![0], y := ![1] }
    let aVec_star : Fin (2 - 1) → ℝ := fun _ ↦ 1 / 3
    let h_star : H := (1 / 3 : ℝ) • RKHS.seqKerFun H 0
    RKHS.IsFiniteHankelRankKernel K ∧
      RKHS.IsSeqRKHS K H ∧
      KernelDominated K (1 / 2) ∧
      VanishesBefore D.u 0 ∧
      DomPoleExciting D (1 / 2) ∧
      ¬ TopPolyModeExciting D (1 / 2) 2 ∧
      (∀ (m : ℕ) (a : ℝ), 1 ≤ a →
        let x_star : Fin (1 + (m + 1)) → ℝ := joinParamVec 0 (Pi.single 0 (1 / 3))
        h_star = reconstructH H D 0 m x_star ∧
        (a, aVec_star, h_star) ∈ nupTruncPositivitySet (1 / 2) 2 1 m ∧
        IsMinOn (J_trunc_NUP D (1 / 2) 2 1 1 1 m) Set.univ (a, aVec_star, h_star) ∧
        IsMinOn (J_F_NUP D (1 / 2) 2 1 1 1) Set.univ (a, aVec_star, h_star) ∧
        IsNUPQPFeasible K D.u D.t (1 / 2) 2 1 m a aVec_star x_star ∧
        IsMinOn (fun p : ℝ × (Fin (2 - 1) → ℝ) × (Fin (1 + (m + 1)) → ℝ) ↦
            nupQPObjective K D (1 / 2) 2 1 1 m p.1 p.2.1 p.2.2)
          {p | IsNUPQPFeasible K D.u D.t (1 / 2) 2 1 m p.1 p.2.1 p.2.2}
          (a, aVec_star, x_star)) ∧
      (∃ aSeq : ℕ → ℝ,
        (∀ m : ℕ,
          let x_star : Fin (1 + (m + 1)) → ℝ := joinParamVec 0 (Pi.single 0 (1 / 3))
          h_star = reconstructH H D 0 m x_star ∧
          (aSeq m, aVec_star, h_star) ∈ nupTruncPositivitySet (1 / 2) 2 1 m ∧
          IsMinOn (J_trunc_NUP D (1 / 2) 2 1 1 1 m) Set.univ (aSeq m, aVec_star, h_star) ∧
          IsMinOn (J_F_NUP D (1 / 2) 2 1 1 1) Set.univ (aSeq m, aVec_star, h_star) ∧
          IsNUPQPFeasible K D.u D.t (1 / 2) 2 1 m (aSeq m) aVec_star x_star ∧
          IsMinOn (fun p : ℝ × (Fin (2 - 1) → ℝ) × (Fin (1 + (m + 1)) → ℝ) ↦
              nupQPObjective K D (1 / 2) 2 1 1 m p.1 p.2.1 p.2.2)
            {p | IsNUPQPFeasible K D.u D.t (1 / 2) 2 1 m p.1 p.2.1 p.2.2}
            (aSeq m, aVec_star, x_star)) ∧
        ¬ ∃ m_star : ℕ, ∀ m₁ ≥ m_star, ∀ m₂ ≥ m_star,
          (aSeq m₁, aVec_star, h_star) = (aSeq m₂, aVec_star, h_star)) := by
  intro K hM H D aVec_star h_star
  have hKH : RKHS.IsSeqRKHS K H := RKHS.isSeqRKHS_seqRKHS hM.posSemidef
  have hK_fhr := RKHS.isFiniteHankelRankKernel_tcKernel (β := 1 / 16) (by norm_num) (by norm_num)
  have hdom : KernelDominated K (1 / 2) := by
    rw [kernelDominated_iff]; refine ⟨1, zero_le_one, 1 / 4, by norm_num, by norm_num, fun t ↦ ?_⟩
    change |RKHS.tcKernel (1 / 16) t t| ≤ 1 * (1 / 4 : ℝ) ^ (2 * t)
    rw [RKHS.tcKernel_self, one_mul, pow_mul, abs_of_nonneg (pow_nonneg (by norm_num) t)]; norm_num
  have hu0 : ∀ k : ℤ, k < 0 → D.u k = 0 :=
    fun _ hk ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_lt hk)
  have hu : VanishesBefore D.u 0 := vanishesBefore_iff.mpr ⟨le_rfl, hu0⟩
  have hDom : DomPoleExciting D (1 / 2) := by
    rw [domPoleExciting_iff]; refine ⟨0, ?_⟩
    have ht0 : D.t 0 = 0 := rfl
    rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 0), ht0]
    norm_num [D, geomMode_apply]
  have hNotTop : ¬ TopPolyModeExciting D (1 / 2) 2 := by
    rw [topPolyModeExciting_iff]; push Not; intro i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have ht0 : D.t 0 = 0 := rfl
    rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 0), ht0]
    norm_num [D, polyMode_apply]
  have hread_gen : ∀ g : ℕ → ℝ, PositiveSystem.causalReadoutSeq D.u (D.t 0) g = g 0 := fun g ↦ by
    have ht0 : D.t 0 = (0 : ℤ) := rfl
    rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 0), ht0]; simp [D]
  have hobj_ge : ∀ (a : ℝ) (aVec : Fin (2 - 1) → ℝ) (h : H),
      (1 / 3 : ℝ) ≤ nupRegObjective D (1 / 2) 2 1 1 a aVec h := fun a aVec h ↦ by
    have hnorm_ge : (h 0) ^ 2 ≤ ‖h‖ ^ 2 := by
      have hk0 : ‖RKHS.seqKerFun H 0‖ = 1 := by
        have hsq : ‖RKHS.seqKerFun H 0‖ ^ 2 = 1 := by
          rw [RKHS.norm_sq_seqKerFun hKH 0]; simp [K]
        nlinarith [norm_nonneg (RKHS.seqKerFun H 0)]
      have hcs := abs_real_inner_le_norm h (RKHS.seqKerFun H 0)
      rw [RKHS.inner_seqKerFun, hk0, mul_one] at hcs
      have hcs2 : |h 0| ≤ |‖h‖| := by rwa [abs_of_nonneg (norm_nonneg h)]
      exact sq_le_sq.mpr hcs2
    have hdom0 : nupDominantMode (1 / 2) 2 a aVec 0 = aVec 0 := by
      simp [nupDominantMode_apply, polyMode_apply]
    rw [nupRegObjective_apply, nupEmpiricalLoss_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      hread_gen, hread_gen, hdom0, one_mul, one_mul]
    have hdy0 : D.y 0 = 1 := rfl
    rw [hdy0]
    nlinarith [sq_nonneg ((aVec 0 - 1 / 3) + (h 0 - 1 / 3)), sq_nonneg (aVec 0 - 1 / 3),
      sq_nonneg (h 0 - 1 / 3)]
  have hobj_star : ∀ a : ℝ, nupRegObjective D (1 / 2) 2 1 1 a aVec_star h_star = 1 / 3 := fun a ↦ by
    have h0 : h_star 0 = 1 / 3 := by
      dsimp [h_star]; rw [← RKHS.inner_seqKerFun _ 0, inner_smul_left,
        RKHS.inner_seqKerFun_seqKerFun hKH]
      simp [K]
    have hnorm : ‖h_star‖ ^ 2 = 1 / 9 := by
      dsimp [h_star]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        RKHS.norm_sq_seqKerFun hKH 0]
      norm_num [K]
    have hdom0 : nupDominantMode (1 / 2) 2 a aVec_star 0 = 1 / 3 := by
      simp [nupDominantMode_apply, polyMode_apply, aVec_star]
    rw [nupRegObjective_apply, nupEmpiricalLoss_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      hread_gen, hread_gen, hdom0, one_mul, one_mul, h0, hnorm]
    have hdy0 : D.y 0 = 1 := rfl
    rw [hdy0]; norm_num [aVec_star]
  have hall_star : ∀ a : ℝ, 1 ≤ a →
      (a, aVec_star, h_star) ∈ nupAllPositivitySet (1 / 2) 2 1 := fun a ha ↦ by
    rw [mem_nupAllPositivitySet_iff]
    refine ⟨fun t ↦ ?_, ha⟩
    have ht_eval : h_star t = (1 / 3 : ℝ) * (1 / 16 : ℝ) ^ t := by
      dsimp [h_star]; rw [← RKHS.inner_seqKerFun _ t, inner_smul_left,
        RKHS.inner_seqKerFun_seqKerFun hKH]
      simp [K, RKHS.tcKernel_apply]
    have ht_dom : nupDominantMode (1 / 2) 2 a aVec_star t =
        a * ((t : ℝ) * (1 / 2 : ℝ) ^ t) + (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ t := by
      simp [nupDominantMode_apply, polyMode_apply, aVec_star]
    rw [ht_eval, ht_dom]
    positivity
  have hmin_all : ∀ (m : ℕ) (a : ℝ), 1 ≤ a →
      let x_star : Fin (1 + (m + 1)) → ℝ := joinParamVec 0 (Pi.single 0 (1 / 3))
      h_star = reconstructH H D 0 m x_star ∧
      (a, aVec_star, h_star) ∈ nupTruncPositivitySet (1 / 2) 2 1 m ∧
      IsMinOn (J_trunc_NUP D (1 / 2) 2 1 1 1 m) Set.univ (a, aVec_star, h_star) ∧
      IsMinOn (J_F_NUP D (1 / 2) 2 1 1 1) Set.univ (a, aVec_star, h_star) ∧
      IsNUPQPFeasible K D.u D.t (1 / 2) 2 1 m a aVec_star x_star ∧
      IsMinOn (fun p : ℝ × (Fin (2 - 1) → ℝ) × (Fin (1 + (m + 1)) → ℝ) ↦
          nupQPObjective K D (1 / 2) 2 1 1 m p.1 p.2.1 p.2.2)
        {p | IsNUPQPFeasible K D.u D.t (1 / 2) 2 1 m p.1 p.2.1 p.2.2}
        (a, aVec_star, x_star) := fun m a ha ↦ by
    dsimp only
    let x_star : Fin (1 + (m + 1)) → ℝ := joinParamVec 0 (Pi.single 0 (1 / 3))
    have hx_eq : h_star = reconstructH H D 0 m x_star := by
      dsimp [h_star, x_star]
      rw [reconstructH_def, xData_joinParamVec, xPos_joinParamVec]
      simp [Pi.single_apply]
    have htrunc_mem : (a, aVec_star, h_star) ∈ nupTruncPositivitySet (1 / 2) 2 1 m := by
      have hall := mem_nupAllPositivitySet_iff.mp (hall_star a ha)
      exact mem_nupTruncPositivitySet_iff.mpr ⟨fun t _ ↦ hall.1 t, hall.2⟩
    have hJtrunc : IsMinOn (J_trunc_NUP D (1 / 2) 2 1 1 1 m) Set.univ (a, aVec_star, h_star) := by
      rw [isMinOn_iff]; intro v _
      by_cases hv : v ∈ nupTruncPositivitySet (1 / 2) 2 1 m
      · rw [J_trunc_NUP_def, J_trunc_NUP_def, indicatorWithTop_of_mem htrunc_mem,
          indicatorWithTop_of_mem hv, add_zero, add_zero, WithTop.coe_le_coe, hobj_star a]
        exact hobj_ge v.1 v.2.1 v.2.2
      · rw [J_trunc_NUP_def, J_trunc_NUP_def, indicatorWithTop_of_notMem hv, WithTop.add_top]
        exact le_top
    have hfhr_star : h_star ∈ finiteRankSubspaceSet H := by
      rw [mem_finiteRankSubspaceSet_iff, hx_eq]
      exact hasFiniteHankelRank_reconstructH hK_fhr hKH D 0 m x_star
    have hJF : IsMinOn (J_F_NUP D (1 / 2) 2 1 1 1) Set.univ (a, aVec_star, h_star) := by
      rw [isMinOn_iff]; intro v _
      by_cases hv : v ∈ nupAllPositivitySet (1 / 2) 2 1
      · rw [J_F_NUP_def, J_F_NUP_def, indicatorWithTop_of_mem (hall_star a ha),
          indicatorWithTop_of_mem hfhr_star, indicatorWithTop_of_mem hv, add_zero, add_zero,
          add_zero]
        dsimp only
        rw [hobj_star a]
        exact (WithTop.coe_le_coe.mpr (hobj_ge v.1 v.2.1 v.2.2)).trans
          (le_add_of_nonneg_right (indicatorWithTop_nonneg _ _))
      · rw [J_F_NUP_def, J_F_NUP_def, indicatorWithTop_of_notMem hv, WithTop.add_top,
          WithTop.top_add]
        exact le_top
    have hqp_feas : IsNUPQPFeasible K D.u D.t (1 / 2) 2 1 m a aVec_star x_star := by
      rw [isNUPQPFeasible_iff_trunc hKH (by decide : 0 < 2) D hu, ← hx_eq]; exact htrunc_mem
    have hqp_min : IsMinOn (fun p : ℝ × (Fin (2 - 1) → ℝ) × (Fin (1 + (m + 1)) → ℝ) ↦
          nupQPObjective K D (1 / 2) 2 1 1 m p.1 p.2.1 p.2.2)
        {p | IsNUPQPFeasible K D.u D.t (1 / 2) 2 1 m p.1 p.2.1 p.2.2}
        (a, aVec_star, x_star) := by
      rw [isMinOn_iff]; intro p _
      rw [nupQPObjective_eq_regObjective hKH (by decide : 0 < 2) D hu,
        nupQPObjective_eq_regObjective hKH (by decide : 0 < 2) D hu, ← hx_eq, hobj_star a]
      exact hobj_ge p.1 p.2.1 (reconstructH H D 0 m p.2.2)
    exact ⟨hx_eq, htrunc_mem, hJtrunc, hJF, hqp_feas, hqp_min⟩
  refine ⟨hK_fhr, hKH, hdom, hu, hDom, hNotTop, hmin_all, fun m ↦ m + 1,
    fun m ↦ hmin_all m ((m : ℝ) + 1) (by linarith), ?_⟩
  rintro ⟨m_star, hm_star⟩
  have heq := hm_star m_star le_rfl (m_star + 1) (Nat.le_succ m_star)
  have hfst : (m_star + 1 : ℝ) = ((m_star + 1 : ℕ) + 1 : ℝ) := congrArg Prod.fst heq
  push_cast at hfst
  linarith

end Papers.arxiv_2111_00407

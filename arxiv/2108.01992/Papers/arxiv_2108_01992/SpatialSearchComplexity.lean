module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Tanaka, Mohamed Sabri, Renato
   Portugal, "Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk",
   arXiv:2108.01992, https://arxiv.org/abs/2108.01992, DOI:
   https://doi.org/10.1007/s11128-022-03417-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01992.SpatialSearchCore

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spatial Search Complexity, Phase Alignment, and Asymptotic Optimality on Johnson Graphs

Formalizes Section 3.1 (lines 373–396), Section 3.2 (lines 398–404, 418–420), and the headline
spatial search theorems of Hajime Tanaka, Mohamed Sabri, and Renato Portugal, *Spatial Search on
Johnson Graphs by Continuous-Time Quantum Walk* (`arXiv:2108.01992v1`), under standard Lean
axioms.

## Main declarations
- `isBigO_lambdaPlus_div_etaPlus`, `isLittleO_phaseDiff_runTimeEps_sub_pi`, `redSearchState`,
  `redSuccessProb`, `isLittleO_toLp_redSearchStateCirc_runTimeEps_sub_phase_sum_xi`,
  `isLittleO_redSuccessProbCirc_runTimeEps_sub_one`, `groverRunTime`, `optimalCoupling`,
  `tendsto_successProb_of_gamma`, `tendsto_successProb_gammaCircReal_groverRunTime`,
  `tendsto_successProb_optimalCoupling_groverRunTime`.

## Source correspondence
- `main.tex`, Section 3.1 (lines 373–396) and Section 3.2
  (lines 398–404, 418–420).

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter Set
open scoped Asymptotics InnerProductSpace Matrix Matrix.Norms.L2Operator Topology
namespace Papers.arxiv_2108_01992
universe u
private lemma continuousAt_etaCircReal_zero {k : ℕ} (hk : 1 ≤ k) :
    ContinuousAt (etaCircReal k) 0 := by
  have hk' : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * k - 1 by omega)
  have hdisk := ((continuous_pow 2 : Continuous fun ε : ℝ ↦ ε ^ 2).tendsto' 0 0
    (by norm_num)).eventually (gt_mem_nhds (inv_pos.mpr hk'))
  refine (Complex.continuous_re.continuousAt.comp ((analyticAt_etaCirc hk).continuousAt.comp_of_eq
    Complex.continuous_ofReal.continuousAt (by simp))).congr (hdisk.mono fun ε hε ↦ ?_)
  have hcast : ((etaCircReal k ε : ℝ) : ℂ) = etaCirc k (ε : ℂ) := by
    rw [etaCircReal_def, etaCirc_def, Complex.ofReal_inv, Complex.ofReal_sum]; congr 1
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [Complex.ofReal_div, Complex.ofReal_pow,
      ofReal_projWeightReal hk (Finset.mem_Icc.mp hℓ).2 hε, Complex.ofReal_sub,
      ofReal_rescaledEigReal, ofReal_rescaledEigReal]
  simpa using congrArg Complex.re hcast.symm
private lemma runTimeEps_pos_of_pos (k : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < runTimeEps k ε := by
  rw [runTimeEps_def]; exact div_pos Real.pi_pos (mul_pos
    (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos))) (pow_pos hε k))
private lemma tendsto_div_self_of_pos {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : ∀ᶠ x in l, 0 < f x) : Tendsto (fun x ↦ f x / f x) l (𝓝 1) :=
  tendsto_const_nhds.congr' (hf.mono fun _ hx ↦ (div_self hx.ne').symm)
private lemma tendsto_runTimeEps_div_self (k : ℕ) :
    Tendsto (fun ε : ℝ ↦ runTimeEps k ε / runTimeEps k ε) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  tendsto_div_self_of_pos
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ ↦ runTimeEps_pos_of_pos k)
private lemma isBigO_sub_self (f g : ℝ → ℝ) : (fun ε ↦ f ε - f ε) =O[𝓝 0] g := by
  simpa using Asymptotics.isBigO_zero g (𝓝 0)
/-! ### 1. Real Eigenvalue-to-Coupling Ratio Expansions and Phase Difference -/
/-- Real eigenvalue branch expansion around $\epsilon = 0$ for $1 \le k$ and $a \ne 0$. -/
theorem isBigO_lambdaRealBranch {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    (fun ε : ℝ ↦ lambdaRealBranch k a ε - (rescaledEigReal k 0 ε +
      Real.sqrt k.factorial * (k : ℝ) / a * ε ^ k)) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp ((isBigO_lambdaBranch hk
    (Complex.ofReal_ne_zero.mpr ha)).comp_tendsto
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero))
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, eventually_ofReal_lambdaRealBranch hk ha] with ε hε h_lam
  rw [← Complex.norm_real]; push_cast; rw [h_lam, show ‖ε ^ (k + 1)‖ = ‖(ε : ℂ) ^ (k + 1)‖ by
    rw [← Complex.ofReal_pow, Complex.norm_real]]; exact hε
/-- Asymptotic expansion of $\lambda^+(\epsilon)$ around $\epsilon = 0$. -/
theorem isBigO_lambdaPlus {k : ℕ} (hk : 1 ≤ k) : (fun ε : ℝ ↦ lambdaPlus k ε -
    (rescaledEigReal k 0 ε + Real.sqrt k.factorial * (k : ℝ) * ε ^ k)) =O[𝓝 0]
    (fun ε ↦ ε ^ (k + 1)) := by
  simpa only [lambdaPlus_def, div_one] using isBigO_lambdaRealBranch hk one_ne_zero
/-- Asymptotic expansion of $\lambda^-(\epsilon)$ around $\epsilon = 0$. -/
theorem isBigO_lambdaMinus {k : ℕ} (hk : 1 ≤ k) : (fun ε : ℝ ↦ lambdaMinus k ε -
    (rescaledEigReal k 0 ε - Real.sqrt k.factorial * (k : ℝ) * ε ^ k)) =O[𝓝 0]
    (fun ε ↦ ε ^ (k + 1)) := (isBigO_lambdaRealBranch hk (by norm_num : (-1 : ℝ) ≠ 0)).congr'
  (Eventually.of_forall fun _ ↦ by dsimp only; rw [lambdaMinus_def]; ring)
  (Eventually.of_forall fun _ ↦ rfl)
private lemma isBigO_lambdaRealBranch_div_of_sq_eq_one {k : ℕ} {a : ℝ} (hk : 1 ≤ k)
    (ha : a ^ 2 = 1) : (fun ε : ℝ ↦ lambdaRealBranch k a ε / etaRealBranch k a ε -
      (rescaledEigReal k 0 ε / etaCircReal k ε + Real.sqrt k.factorial / a * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℝ := Real.sqrt k.factorial / a; have hη_ana := analyticAt_etaRealBranch hk ha0
  have hη_inv := hη_ana.inv (by rw [etaRealBranch_zero]; exact hk_ne)
  have ht1 := (((isBigO_lambdaRealBranch hk ha0).congr_left
    fun ε ↦ show _ = lambdaRealBranch k a ε - (rescaledEigReal k 0 ε + c * (k : ℝ) * ε ^ k) by
      dsimp [c]; ring).mul (hη_inv.continuousAt.isBigO_one ℝ)).congr_right fun _ ↦ mul_one _
  have hinv_sub : (fun ε ↦ (etaRealBranch k a ε)⁻¹ - (k : ℝ)⁻¹) =O[𝓝 0] (fun ε ↦ ε) := by
    simpa [etaRealBranch_zero] using hη_inv.differentiableAt.isBigO_sub
  have ht2 := (((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ k) (𝓝 0)).const_mul_left
    (c * (k : ℝ))).mul hinv_sub).congr_right fun _ ↦ (pow_succ _ _).symm
  have hfac := (analyticAt_rescaledEigReal k 0 0).continuousAt.mul
    ((hη_ana.continuousAt.mul (continuousAt_etaCircReal_zero hk)).inv₀ (by
      rw [Pi.mul_apply, etaRealBranch_zero, etaCircReal_zero hk]; exact mul_ne_zero hk_ne hk_ne))
  have ht3 := (((isBigO_etaRealBranch_of_sq_eq_one hk ha).neg_left).mul
    (hfac.isBigO_one ℝ)).congr_right fun _ ↦ mul_one _
  refine ((ht1.add ht2).add ht3).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hη_ana.continuousAt.eventually_ne (by rw [etaRealBranch_zero]; exact hk_ne),
    (continuousAt_etaCircReal_zero hk).eventually_ne (by rw [etaCircReal_zero hk]; exact hk_ne)]
    with ε hη0 hcirc0
  dsimp only [c, Pi.mul_apply, Pi.inv_apply]; field_simp [hη0, hcirc0, hk_ne, ha0]; ring
/-- Ratio expansion of $\lambda^+(\epsilon) / \eta^+(\epsilon)$ around $\epsilon = 0$. -/
theorem isBigO_lambdaPlus_div_etaPlus {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ lambdaPlus k ε / etaPlus k ε -
      (rescaledEigReal k 0 ε / etaCircReal k ε + Real.sqrt k.factorial * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by simpa only [lambdaPlus_def, etaPlus_def, div_one] using
  isBigO_lambdaRealBranch_div_of_sq_eq_one hk (by norm_num : (1 : ℝ) ^ 2 = 1)
/-- Ratio expansion of $\lambda^-(\epsilon) / \eta^-(\epsilon)$ around $\epsilon = 0$. -/
theorem isBigO_lambdaMinus_div_etaMinus {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ lambdaMinus k ε / etaMinus k ε -
      (rescaledEigReal k 0 ε / etaCircReal k ε - Real.sqrt k.factorial * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) :=
  (isBigO_lambdaRealBranch_div_of_sq_eq_one hk (by norm_num : (-1 : ℝ) ^ 2 = 1)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [lambdaMinus_def, etaMinus_def]; ring)
    (Eventually.of_forall fun _ ↦ rfl)
/-- Spectral gap ratio expansion around $\epsilon = 0$. -/
theorem isBigO_lambdaPlus_div_sub_lambdaMinus_div {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ (lambdaPlus k ε / etaPlus k ε - lambdaMinus k ε / etaMinus k ε) -
      2 * Real.sqrt k.factorial * ε ^ k) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) :=
  ((isBigO_lambdaPlus_div_etaPlus hk).sub (isBigO_lambdaMinus_div_etaMinus hk)).congr'
    (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
/-- Quantitative $O(\epsilon)$ phase-shift bound at $t_{\mathrm{run}}(\epsilon)$. -/
theorem isBigO_phaseDiff_runTimeEps_sub_pi {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ (lambdaPlus k ε / etaPlus k ε - lambdaMinus k ε / etaMinus k ε) *
      runTimeEps k ε - Real.pi) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
  have hk_ne := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr k.factorial_pos)
  have hc : (fun ε : ℝ ↦ ε ^ (k + 1) * runTimeEps k ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) _).const_mul_left
      (Real.pi / (2 * Real.sqrt k.factorial))).congr' (Filter.Eventually.mono self_mem_nhdsWithin
        fun ε (hε : 0 < ε) ↦ by dsimp only; rw [runTimeEps_def, pow_succ]
                                field_simp [hk_ne, (pow_pos hε k).ne'])
      (Eventually.of_forall fun _ ↦ rfl)
  refine ((((isBigO_lambdaPlus_div_sub_lambdaMinus_div hk).mono nhdsWithin_le_nhds).mul
    (Asymptotics.isBigO_refl (runTimeEps k) _)).trans hc).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      dsimp only; rw [runTimeEps_def]; field_simp [hk_ne, (pow_pos hε k).ne'])
    (Eventually.of_forall fun _ ↦ rfl)
/-- Phase-shift $\pi + o(1)$ asymptotic at $t_{\mathrm{run}}(\epsilon)$ as $\epsilon \to 0^+$. -/
theorem isLittleO_phaseDiff_runTimeEps_sub_pi {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ (lambdaPlus k ε / etaPlus k ε - lambdaMinus k ε / etaMinus k ε) *
      runTimeEps k ε - Real.pi) =o[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
  (isBigO_phaseDiff_runTimeEps_sub_pi hk).trans_isLittleO
    ((Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_id.mono_left nhdsWithin_le_nhds))
/-- Phase-shift limit $\to \pi$ whenever $t(\epsilon) / t_{\mathrm{run}}(\epsilon) \to 1$. -/
theorem tendsto_phaseDiff_of_tendsto_div_runTimeEps {k : ℕ} (hk : 1 ≤ k) {t : ℝ → ℝ}
    (ht : Tendsto (fun ε : ℝ ↦ t ε / runTimeEps k ε) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun ε : ℝ ↦ (lambdaPlus k ε / etaPlus k ε - lambdaMinus k ε / etaMinus k ε) * t ε)
      (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
  have hbase : Tendsto (fun ε : ℝ ↦ (lambdaPlus k ε / etaPlus k ε -
      lambdaMinus k ε / etaMinus k ε) * runTimeEps k ε) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
    simpa using ((Asymptotics.isLittleO_one_iff ℝ).mp
      (isLittleO_phaseDiff_runTimeEps_sub_pi hk)).add_const Real.pi
  have hmul := hbase.mul ht; rw [mul_one] at hmul
  exact hmul.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
    dsimp only; field_simp [(runTimeEps_pos_of_pos k hε).ne'])
/-- Phase-shift limit $\to \pi$ at $t_{\mathrm{run}}(\epsilon)$ as $\epsilon \to 0^+$. -/
theorem tendsto_phaseDiff_runTimeEps {k : ℕ} (hk : 1 ≤ k) : Tendsto (fun ε : ℝ ↦
    (lambdaPlus k ε / etaPlus k ε - lambdaMinus k ε / etaMinus k ε) * runTimeEps k ε)
    (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) :=
  tendsto_phaseDiff_of_tendsto_div_runTimeEps hk (tendsto_runTimeEps_div_self k)
/-! ### 2. Reduced Evolved State, State Alignment, and Continuum Success Probability -/
/-- Reduced coordinate evolution $\mathrm{e}^{-\mathrm{i} H(\epsilon, \eta) t} e_0$. -/
def redSearchState (k : ℕ) (η ε t : ℝ) : Fin (k + 1) → ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • paramRedHamiltonian k ε η) *ᵥ Pi.single 0 1
theorem redSearchState_def (k : ℕ) (η ε t : ℝ) : redSearchState k η ε t =
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • paramRedHamiltonian k ε η) *ᵥ Pi.single 0 1 := by rfl
@[simp, grind =] theorem redSearchState_apply (k : ℕ) (η ε t : ℝ) (ℓ : Fin (k + 1)) :
    redSearchState k η ε t ℓ =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • paramRedHamiltonian k ε η) ℓ 0 := by
  simp [redSearchState_def]
/-- Optimal reduced coordinate evolution $\mathrm{e}^{-\mathrm{i} H^\circ(\epsilon) t} e_0$. -/
def redSearchStateCirc (k : ℕ) (ε t : ℝ) : Fin (k + 1) → ℂ :=
  redSearchState k (etaCircReal k ε) ε t
theorem redSearchStateCirc_def (k : ℕ) (ε t : ℝ) :
    redSearchStateCirc k ε t = redSearchState k (etaCircReal k ε) ε t := by rfl
@[simp, grind =] theorem redSearchStateCirc_apply (k : ℕ) (ε t : ℝ) (ℓ : Fin (k + 1)) :
    redSearchStateCirc k ε t ℓ = NormedSpace.exp
      ((-Complex.I * (t : ℂ)) • paramRedHamiltonian k ε (etaCircReal k ε)) ℓ 0 := by
  simp [redSearchStateCirc_def]
/-- Continuum reduced success probability $|\langle w \mid \psi_{\mathrm{red}} \rangle|^2$. -/
def redSuccessProb (k : ℕ) (η ε t : ℝ) : ℝ :=
  ‖⟪WithLp.toLp 2 (redMarkedState k ε), WithLp.toLp 2 (redSearchState k η ε t)⟫_ℂ‖ ^ 2
theorem redSuccessProb_def (k : ℕ) (η ε t : ℝ) : redSuccessProb k η ε t =
    ‖⟪WithLp.toLp 2 (redMarkedState k ε), WithLp.toLp 2 (redSearchState k η ε t)⟫_ℂ‖ ^ 2 := by rfl
/-- Optimal continuum reduced success probability at $\eta^\circ(\epsilon)$. -/
def redSuccessProbCirc (k : ℕ) (ε t : ℝ) : ℝ := redSuccessProb k (etaCircReal k ε) ε t
theorem redSuccessProbCirc_def (k : ℕ) (ε t : ℝ) :
    redSuccessProbCirc k ε t = redSuccessProb k (etaCircReal k ε) ε t := by rfl
/-- Unit Euclidean norm of `redSearchState` at all parameters and times. -/
@[simp] theorem norm_toLp_redSearchState (k : ℕ) (η ε t : ℝ) :
    ‖WithLp.toLp 2 (redSearchState k η ε t)‖ = 1 := by
  rw [redSearchState_def,
    norm_toLp_exp_neg_I_smul_mulVec (isHermitian_paramRedHamiltonian k ε η) t]
  change ‖(EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℂ))‖ = 1; rw [PiLp.norm_single, norm_one]
/-- Exact bridge embedding `redSearchState` into `searchState` on $J(V, k)$. -/
theorem searchState_div_eq_eigCoordEmbed_redSearchState {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card V) {η : ℝ} (hη : η ≠ 0)
    (w : JohnsonVertex V k) (t : ℝ) :
    searchState V k ((1 / Real.sqrt (Fintype.card V)) ^ 2 / η) w t =
      eigCoordEmbed w (redSearchState k η (1 / Real.sqrt (Fintype.card V)) t) := by
  rw [searchState_eq_eigCoordEmbed h2k, redSearchHamiltonian_div_eq_paramRedHamiltonian hk h2k hη,
    ← redSearchState_def]
/-- Exact bridge embedding `redSearchStateCirc` into `searchState` at `gammaCircReal`. -/
theorem searchState_gammaCircReal_eq_eigCoordEmbed {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card V) (w : JohnsonVertex V k) (t : ℝ) :
    searchState V k (gammaCircReal k (1 / Real.sqrt (Fintype.card V))) w t =
      eigCoordEmbed w (redSearchStateCirc k (1 / Real.sqrt (Fintype.card V)) t) := by
  obtain ⟨hη, _, hγ⟩ := etaCircReal_and_gammaCircReal_one_div_sqrt hk h2k
  rw [hγ, redSearchStateCirc_def, searchState_div_eq_eigCoordEmbed_redSearchState hk h2k hη.ne']
/-- Exact equality between full-graph `successProb` and `redSuccessProb`. -/
theorem successProb_div_eq_redSuccessProb {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card V) {η : ℝ} (hη : η ≠ 0)
    (w : JohnsonVertex V k) (t : ℝ) :
    successProb V k ((1 / Real.sqrt (Fintype.card V)) ^ 2 / η) w t =
      redSuccessProb k η (1 / Real.sqrt (Fintype.card V)) t := by
  rw [successProb_def, ← eigCoordEmbed_redMarkedState hk h2k w,
    searchState_div_eq_eigCoordEmbed_redSearchState hk h2k hη w t, inner_eigCoordEmbed h2k,
    ← redSuccessProb_def]
/-- Exact equality between `successProb` at `gammaCircReal` and `redSuccessProbCirc`. -/
theorem successProb_gammaCircReal_eq_redSuccessProbCirc {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card V) (w : JohnsonVertex V k) (t : ℝ) :
    successProb V k (gammaCircReal k (1 / Real.sqrt (Fintype.card V))) w t =
      redSuccessProbCirc k (1 / Real.sqrt (Fintype.card V)) t := by
  obtain ⟨hη, _, hγ⟩ := etaCircReal_and_gammaCircReal_one_div_sqrt hk h2k
  rw [hγ, redSuccessProbCirc_def, successProb_div_eq_redSuccessProb hk h2k hη.ne']

private lemma eventually_eta_bounds_of_isBigO {k : ℕ} (hk : 1 ≤ k) {η_tilde : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1))) :
    ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 ∧ (k : ℝ) / 2 ≤ etaCircReal k ε ∧ (k : ℝ) / 2 ≤ η_tilde ε := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpow0 := (continuous_pow (k + 1) : Continuous fun ε : ℝ ↦ ε ^ (k + 1)).tendsto' 0 0
    (zero_pow (by omega)); have hcirc : Tendsto (etaCircReal k) (𝓝 0) (𝓝 (k : ℝ)) := by
    simpa only [etaCircReal_zero hk] using (continuousAt_etaCircReal_zero hk).tendsto
  have htilde : Tendsto η_tilde (𝓝 0) (𝓝 (k : ℝ)) := by
    simpa using (hη.trans_tendsto hpow0).add hcirc
  have hlt : (k : ℝ) / 2 < k := by linarith
  filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (gt_mem_nhds one_pos),
    hcirc.eventually (lt_mem_nhds hlt), htilde.eventually (lt_mem_nhds hlt)] with _ h1 h2 h3
  exact ⟨h1.le, h2.le, h3.le⟩

/-- Operator-norm propagator closeness as $\epsilon \to 0^+$ for $t = O(t_{\mathrm{run}})$. -/
theorem isLittleO_exp_paramRedHamiltonian_sub_hamCirc_of_isBigO {k : ℕ} (hk : 1 ≤ k)
    {η_tilde t : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)))
    (ht : t =O[𝓝[>] (0 : ℝ)] runTimeEps k) : (fun ε : ℝ ↦ NormedSpace.exp
      ((-Complex.I * (t ε : ℂ)) • paramRedHamiltonian k ε (η_tilde ε)) -
      NormedSpace.exp ((-Complex.I * (t ε : ℂ)) • hamCirc k ε)) =o[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h0 : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hc0 : Tendsto (fun ε : ℝ ↦ Real.pi / (2 * Real.sqrt k.factorial) * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.const_mul (Real.pi / (2 * Real.sqrt k.factorial))
  have hrhs : Tendsto (fun ε : ℝ ↦ runTimeEps k ε * ε ^ (k + 1)) (𝓝[>] 0) (𝓝 0) :=
    hc0.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      have hk_ne := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr k.factorial_pos)
      dsimp only; rw [runTimeEps_def, pow_succ]; field_simp [hk_ne, (pow_pos hε k).ne'])
  have hprod := (ht.mul (hη.mono nhdsWithin_le_nhds)).trans_tendsto hrhs
  rw [Asymptotics.isLittleO_one_iff ℝ]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  dsimp only [Matrix.zero_apply, Matrix.sub_apply]; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_
    (by simpa only [abs_zero, mul_zero] using hprod.abs.const_mul (propagatorLipConst k))
  filter_upwards [(eventually_eta_bounds_of_isBigO hk hη).filter_mono nhdsWithin_le_nhds]
    with ε ⟨h1, h2, h3⟩; rw [Real.norm_of_nonneg (norm_nonneg _), hamCirc_def]
  exact norm_exp_paramRedHamiltonian_sub_apply_le hk h1 h3 h2 (t ε) i j

private lemma isLittleO_toLp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {l : Filter ℝ}
    {M : ℝ → Matrix ι ι ℂ} {v : ℝ → ι → ℂ} (hM : M =o[l] (fun _ ↦ (1 : ℝ)))
    (hv : (fun ε ↦ WithLp.toLp 2 (v ε)) =O[l] (fun _ ↦ (1 : ℝ))) :
    (fun ε ↦ WithLp.toLp 2 (M ε *ᵥ v ε)) =o[l] (fun _ ↦ (1 : ℝ)) := by
  have hle : (fun ε ↦ WithLp.toLp 2 (M ε *ᵥ v ε)) =O[l] (fun ε ↦ ‖M ε‖ * ‖WithLp.toLp 2 (v ε)‖) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ε ↦ by
      simpa [one_mul] using Matrix.l2_opNorm_mulVec (M ε) (WithLp.toLp 2 (v ε)))
  simpa using hle.trans_isLittleO (hM.norm_left.mul_isBigO hv.norm_left)
private lemma isBigO_toLp_of_norm_sq {k : ℕ} {f : ℝ → Fin (k + 1) → ℂ}
    (hf : Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 (f ε)‖ ^ 2) (𝓝 0) (𝓝 2)) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (f ε)) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
  (Asymptotics.isBigO_norm_left.mp <| (((Real.continuous_sqrt.tendsto 2).comp hf).congr
    fun _ ↦ by simp [Real.sqrt_sq (norm_nonneg _)]).isBigO_one ℝ).mono nhdsWithin_le_nhds
private lemma norm_exp_I_mul_div (a b c : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ) / (c : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) / (c : ℂ) = ((a * b / c : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Propagator decomposition of `redSearchState` into $H^\pm$ evolutions of $\xi^\pm$. -/
theorem isLittleO_toLp_redSearchState_sub_exp_xi {k : ℕ} (hk : 1 ≤ k) {η_tilde t : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)))
    (ht : Tendsto (fun ε : ℝ ↦ t ε / runTimeEps k ε) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (redSearchState k (η_tilde ε) ε (t ε) - ((2 : ℂ)⁻¹ •
      (NormedSpace.exp ((-Complex.I * (t ε : ℂ)) • hamPlus k ε) *ᵥ xiPlusC k ε) - (2 : ℂ)⁻¹ •
      (NormedSpace.exp ((-Complex.I * (t ε : ℂ)) • hamMinus k ε) *ᵥ xiMinusC k ε)))) =o[𝓝[>] 0]
      (fun _ ↦ (1 : ℝ)) := by
  have htO : t =O[𝓝[>] (0 : ℝ)] runTimeEps k :=
    ((ht.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (runTimeEps k) _)).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦
        div_mul_cancel₀ _ (runTimeEps_pos_of_pos k hε).ne')
      (Eventually.of_forall fun _ ↦ one_mul _)
  have hU_tilde := isLittleO_exp_paramRedHamiltonian_sub_hamCirc_of_isBigO hk hη htO
  have hU_plus := isLittleO_exp_paramRedHamiltonian_sub_hamCirc_of_isBigO hk
    (isBigO_etaPlus_sub_etaCircReal hk) htO; simp_rw [← hamPlus_def] at hU_plus
  have hU_minus := isLittleO_exp_paramRedHamiltonian_sub_hamCirc_of_isBigO hk
    (isBigO_etaMinus_sub_etaCircReal hk) htO; simp_rw [← hamMinus_def] at hU_minus
  have ht1 := isLittleO_toLp_mulVec (v := fun _ ↦ Pi.single 0 1) hU_tilde
    (tendsto_const_nhds.isBigO_one ℝ)
  have ht2 : (fun ε ↦ WithLp.toLp 2 (NormedSpace.exp ((-Complex.I * (t ε : ℂ)) • hamCirc k ε) *ᵥ
      (Pi.single (0 : Fin (k + 1)) (1 : ℂ) -
        ((2 : ℂ)⁻¹ • xiPlusC k ε - (2 : ℂ)⁻¹ • xiMinusC k ε)))) =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff ℝ, tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_zero_iff_norm_tendsto_zero.mp ((Asymptotics.isLittleO_one_iff ℝ).mp
      ((isLittleO_toLp_single_zero_sub_xiPlusC_xiMinusC hk).mono nhdsWithin_le_nhds))).congr
      fun ε ↦ (norm_toLp_exp_neg_I_smul_mulVec (isHermitian_hamCirc k ε) (t ε) _).symm
  have ht3 := (isLittleO_toLp_mulVec hU_plus
    (isBigO_toLp_of_norm_sq (tendsto_norm_sq_xiPlusC hk))).const_smul_left (2 : ℂ)⁻¹
  have ht4 := (isLittleO_toLp_mulVec hU_minus
    (isBigO_toLp_of_norm_sq (tendsto_norm_sq_xiMinusC hk))).const_smul_left (2 : ℂ)⁻¹
  refine (((ht1.add ht2).sub ht3).add ht4).congr' (Eventually.of_forall fun _ ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  ext ℓ; simp only [redSearchState_def, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  ring
/-- Optimal specialization of `isLittleO_toLp_redSearchState_sub_exp_xi` at `runTimeEps`. -/
theorem isLittleO_toLp_redSearchStateCirc_runTimeEps_sub_exp_xi {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (redSearchStateCirc k ε (runTimeEps k ε) - ((2 : ℂ)⁻¹ •
      (NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamPlus k ε) *ᵥ xiPlusC k ε) -
      (2 : ℂ)⁻¹ • (NormedSpace.exp ((-Complex.I * (runTimeEps k ε : ℂ)) • hamMinus k ε) *ᵥ
        xiMinusC k ε)))) =o[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
  isLittleO_toLp_redSearchState_sub_exp_xi hk (isBigO_sub_self _ _)
    (tendsto_runTimeEps_div_self k)
/-- Phase-eigenmode decomposition of `redSearchState` along $\xi^\pm$ in $\ell^2$. -/
theorem isLittleO_toLp_redSearchState_sub_phase_diff_xi {k : ℕ} (hk : 1 ≤ k) {η_tilde t : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)))
    (ht : Tendsto (fun ε : ℝ ↦ t ε / runTimeEps k ε) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (redSearchState k (η_tilde ε) ε (t ε) - ((2 : ℂ)⁻¹ •
      (Complex.exp (Complex.I * (lambdaPlus k ε : ℂ) * (t ε : ℂ) / (etaPlus k ε : ℂ)) •
        xiPlusC k ε) - (2 : ℂ)⁻¹ •
      (Complex.exp (Complex.I * (lambdaMinus k ε : ℂ) * (t ε : ℂ) / (etaMinus k ε : ℂ)) •
        xiMinusC k ε)))) =o[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  refine (isLittleO_toLp_redSearchState_sub_exp_xi hk hη ht).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [(eventually_exp_hamPlus_mulVec_xiPlusC hk).filter_mono nhdsWithin_le_nhds,
    (eventually_exp_hamMinus_mulVec_xiMinusC hk).filter_mono nhdsWithin_le_nhds] with ε hp hm
  rw [hp (t ε), hm (t ε)]
/-- Optimal specialization of `isLittleO_toLp_redSearchState_sub_phase_diff_xi`. -/
theorem isLittleO_toLp_redSearchStateCirc_runTimeEps_sub_phase_diff_xi {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (redSearchStateCirc k ε (runTimeEps k ε) - ((2 : ℂ)⁻¹ •
      (Complex.exp (Complex.I * (lambdaPlus k ε : ℂ) * (runTimeEps k ε : ℂ) / (etaPlus k ε : ℂ)) •
        xiPlusC k ε) - (2 : ℂ)⁻¹ •
      (Complex.exp (Complex.I * (lambdaMinus k ε : ℂ) * (runTimeEps k ε : ℂ) /
        (etaMinus k ε : ℂ)) • xiMinusC k ε)))) =o[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
  isLittleO_toLp_redSearchState_sub_phase_diff_xi hk (isBigO_sub_self _ _)
    (tendsto_runTimeEps_div_self k)
/-- Phase-aligned $\ell^2$ state asymptotic along $\frac{1}{2}\xi^+ + \frac{1}{2}\xi^-$. -/
theorem isLittleO_toLp_redSearchState_sub_phase_sum_xi {k : ℕ} (hk : 1 ≤ k) {η_tilde t : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)))
    (ht : Tendsto (fun ε : ℝ ↦ t ε / runTimeEps k ε) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (redSearchState k (η_tilde ε) ε (t ε) -
      Complex.exp (Complex.I * (lambdaPlus k ε : ℂ) * (t ε : ℂ) / (etaPlus k ε : ℂ)) •
        ((2 : ℂ)⁻¹ • xiPlusC k ε + (2 : ℂ)⁻¹ • xiMinusC k ε))) =o[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) := by
  let Δ (ε : ℝ) := (lambdaPlus k ε / etaPlus k ε - lambdaMinus k ε / etaMinus k ε) * t ε
  let eP (ε : ℝ) := Complex.exp (Complex.I * (lambdaPlus k ε : ℂ) * (t ε : ℂ) / (etaPlus k ε : ℂ))
  let eM (ε : ℝ) :=
    Complex.exp (Complex.I * (lambdaMinus k ε : ℂ) * (t ε : ℂ) / (etaMinus k ε : ℂ))
  have hexp : Tendsto (fun ε ↦ Complex.exp (-Complex.I * (Δ ε : ℂ)) + 1) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Complex.continuous_exp.tendsto _ |>.comp
      ((Complex.continuous_ofReal.tendsto Real.pi |>.comp
        (tendsto_phaseDiff_of_tendsto_div_runTimeEps hk ht)).const_mul (-Complex.I))).add
      (tendsto_const_nhds (x := (1 : ℂ)))
    rwa [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, show (-1 : ℂ)⁻¹ + 1 = 0 by norm_num] at hc
  have hsc : (fun ε ↦ (2 : ℂ)⁻¹ * eP ε * (Complex.exp (-Complex.I * (Δ ε : ℂ)) + 1)) =o[𝓝[>] 0]
      (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff ℝ, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_)
      (by simpa only [norm_zero, mul_zero] using hexp.norm.const_mul (2 : ℝ)⁻¹)
    rw [norm_mul, norm_mul, norm_exp_I_mul_div, mul_one, norm_inv, Complex.norm_ofNat]
  have hrem := (hsc.smul_isBigO
    (isBigO_toLp_of_norm_sq (tendsto_norm_sq_xiMinusC hk))).congr_right fun _ ↦ mul_one _
  refine ((isLittleO_toLp_redSearchState_sub_phase_diff_xi hk hη ht).sub hrem).congr'
    (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  have heq : eP ε * Complex.exp (-Complex.I * (Δ ε : ℂ)) = eM ε := by
    dsimp only [eP, eM, Δ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  ext ℓ; dsimp only [eP, eM] at heq ⊢
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ← heq]; ring
/-- Optimal specialization of `isLittleO_toLp_redSearchState_sub_phase_sum_xi`. -/
theorem isLittleO_toLp_redSearchStateCirc_runTimeEps_sub_phase_sum_xi {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ WithLp.toLp 2 (redSearchStateCirc k ε (runTimeEps k ε) -
      Complex.exp (Complex.I * (lambdaPlus k ε : ℂ) * (runTimeEps k ε : ℂ) / (etaPlus k ε : ℂ)) •
        ((2 : ℂ)⁻¹ • xiPlusC k ε + (2 : ℂ)⁻¹ • xiMinusC k ε))) =o[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) := isLittleO_toLp_redSearchState_sub_phase_sum_xi hk (isBigO_sub_self _ _)
  (tendsto_runTimeEps_div_self k)
private lemma tendsto_norm_sq_half_sum_xi {k : ℕ} (hk : 1 ≤ k) : Tendsto (fun ε : ℝ ↦
    ‖WithLp.toLp 2 ((2 : ℂ)⁻¹ • xiPlusC k ε + (2 : ℂ)⁻¹ • xiMinusC k ε)‖ ^ 2) (𝓝 0) (𝓝 1) := by
  have horth := Complex.continuous_re.tendsto 0 |>.comp
    ((Asymptotics.isLittleO_one_iff ℝ).mp (isLittleO_inner_xiPlusC_xiMinusC hk))
  have hcomb := (((tendsto_norm_sq_xiPlusC hk).const_mul (4 : ℝ)⁻¹).add
    (horth.const_mul (2 : ℝ)⁻¹)).add ((tendsto_norm_sq_xiMinusC hk).const_mul (4 : ℝ)⁻¹)
  rw [show (4 : ℝ)⁻¹ * 2 + (2 : ℝ)⁻¹ * (0 : ℂ).re + (4 : ℝ)⁻¹ * 2 = 1 by simp; norm_num] at hcomb
  refine hcomb.congr fun ε ↦ ?_
  let X : EuclideanSpace ℂ (Fin (k + 1)) := WithLp.toLp 2 (xiPlusC k ε)
  let Y : EuclideanSpace ℂ (Fin (k + 1)) := WithLp.toLp 2 (xiMinusC k ε)
  have hre : RCLike.re ⟪(2 : ℂ)⁻¹ • X, (2 : ℂ)⁻¹ • Y⟫_ℂ = (4 : ℝ)⁻¹ * (⟪X, Y⟫_ℂ).re := by
    rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofNat, RCLike.re_eq_complex_re,
      show (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ⟪X, Y⟫_ℂ) = ((4⁻¹ : ℝ) : ℂ) * ⟪X, Y⟫_ℂ by push_cast; ring,
      Complex.re_ofReal_mul]
  rw [show WithLp.toLp 2 ((2 : ℂ)⁻¹ • xiPlusC k ε + (2 : ℂ)⁻¹ • xiMinusC k ε) =
      (2 : ℂ)⁻¹ • X + (2 : ℂ)⁻¹ • Y by ext ℓ; simp [X, Y],
    @norm_add_sq ℂ, hre, norm_smul, norm_smul, mul_pow, mul_pow, norm_inv, Complex.norm_ofNat]
  dsimp only [X, Y, Function.comp_apply]; ring
/-- Continuum limit $p_{\mathrm{succ}}(\tilde{\eta}, \epsilon, t) \to 1$ as $\epsilon \to 0^+$. -/
theorem tendsto_redSuccessProb_of_isBigO {k : ℕ} (hk : 1 ≤ k) {η_tilde t : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)))
    (ht : Tendsto (fun ε : ℝ ↦ t ε / runTimeEps k ε) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun ε : ℝ ↦ redSuccessProb k (η_tilde ε) ε (t ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let w (ε : ℝ) := WithLp.toLp 2 (redMarkedState k ε)
  let ψ (ε : ℝ) := WithLp.toLp 2 (redSearchState k (η_tilde ε) ε (t ε))
  let u (ε : ℝ) := WithLp.toLp 2 ((2 : ℂ)⁻¹ • xiPlusC k ε + (2 : ℂ)⁻¹ • xiMinusC k ε)
  let φ (ε : ℝ) := Complex.exp (Complex.I * (lambdaPlus k ε : ℂ) * (t ε : ℂ) / (etaPlus k ε : ℂ))
  have hwu : Tendsto (fun ε ↦ ‖w ε - u ε‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp <| ((Asymptotics.isLittleO_one_iff ℝ).mp
      ((isLittleO_toLp_redMarkedState_sub_xiPlusC_xiMinusC hk).mono nhdsWithin_le_nhds)).congr
      fun _ ↦ by ext ℓ; simp [w, u]
  have hψu : Tendsto (fun ε ↦ ‖ψ ε - φ ε • u ε‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp <| ((Asymptotics.isLittleO_one_iff ℝ).mp
      (isLittleO_toLp_redSearchState_sub_phase_sum_xi hk hη ht)).congr fun _ ↦ by
      ext ℓ; simp [ψ, φ, u]
  have hu_sq : Tendsto (fun ε ↦ ‖u ε‖ ^ 2) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_norm_sq_half_sum_xi hk).mono_left nhdsWithin_le_nhds
  have hu_n : Tendsto (fun ε ↦ ‖u ε‖) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.sqrt_one] using ((Real.continuous_sqrt.tendsto 1).comp hu_sq).congr
      fun ε ↦ Real.sqrt_sq (norm_nonneg (u ε))
  have hdiff : Tendsto (fun ε ↦ ⟪w ε, (φ ε)⁻¹ • ψ ε⟫_ℂ - ((‖u ε‖ ^ 2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun ε ↦ ?_) (by simpa using hwu.add (hu_n.mul hψu))
    rw [show ⟪w ε, (φ ε)⁻¹ • ψ ε⟫_ℂ - ((‖u ε‖ ^ 2 : ℝ) : ℂ) =
        ⟪w ε - u ε, (φ ε)⁻¹ • ψ ε⟫_ℂ + ⟪u ε, (φ ε)⁻¹ • (ψ ε - φ ε • u ε)⟫_ℂ by
      rw [smul_sub, inv_smul_smul₀ (Complex.exp_ne_zero _), inner_sub_left, inner_sub_right,
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]; ring]
    exact (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
      (norm_inner_le_norm _ _)).trans_eq (by rw [norm_smul, norm_smul, norm_inv,
        norm_exp_I_mul_div, inv_one, one_mul, one_mul, norm_toLp_redSearchState, mul_one]))
  have hin : Tendsto (fun ε ↦ ⟪w ε, (φ ε)⁻¹ • ψ ε⟫_ℂ) (𝓝[>] 0) (𝓝 1) := by
    simpa using hdiff.add (Complex.continuous_ofReal.tendsto 1 |>.comp hu_sq)
  refine (show Tendsto (fun ε ↦ ‖⟪w ε, (φ ε)⁻¹ • ψ ε⟫_ℂ‖ ^ 2) (𝓝[>] 0) (𝓝 1) by
    simpa using hin.norm.pow 2).congr fun ε ↦ by
    rw [inner_smul_right, norm_mul, norm_inv, norm_exp_I_mul_div, inv_one, one_mul,
      redSuccessProb_def]
/-- Landau $1 + o(1)$ form of `tendsto_redSuccessProb_of_isBigO`. -/
theorem isLittleO_redSuccessProb_sub_one_of_isBigO {k : ℕ} (hk : 1 ≤ k) {η_tilde t : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)))
    (ht : Tendsto (fun ε : ℝ ↦ t ε / runTimeEps k ε) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    (fun ε : ℝ ↦ redSuccessProb k (η_tilde ε) ε (t ε) - 1) =o[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
  (Asymptotics.isLittleO_one_iff ℝ).mpr
    (by simpa using (tendsto_redSuccessProb_of_isBigO hk hη ht).sub_const 1)
/-- Optimal continuum limit $p_{\mathrm{succ}}^\circ(\epsilon, t_{\mathrm{run}}) \to 1$. -/
theorem tendsto_redSuccessProbCirc_runTimeEps {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun ε : ℝ ↦ redSuccessProbCirc k ε (runTimeEps k ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  tendsto_redSuccessProb_of_isBigO hk (isBigO_sub_self _ _) (tendsto_runTimeEps_div_self k)
/-- Landau $1 + o(1)$ form of `tendsto_redSuccessProbCirc_runTimeEps`. -/
theorem isLittleO_redSuccessProbCirc_runTimeEps_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ redSuccessProbCirc k ε (runTimeEps k ε) - 1) =o[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) := (Asymptotics.isLittleO_one_iff ℝ).mpr
  (by simpa using (tendsto_redSuccessProbCirc_runTimeEps hk).sub_const 1)

/-! ### 3. Full-Graph Discrete Spatial Search Theorems on $J(V, k)$ -/

/-- Grover lower-bound running time $\frac{\pi \sqrt{\binom{n}{k}}}{2}$ on $J(n, k)$. -/
def groverRunTimeNat (n k : ℕ) : ℝ := Real.pi * Real.sqrt (n.choose k : ℝ) / 2
theorem groverRunTimeNat_def (n k : ℕ) :
    groverRunTimeNat n k = Real.pi * Real.sqrt (n.choose k : ℝ) / 2 := by rfl
/-- Grover lower-bound running time $\frac{\pi \sqrt{\binom{|V|}{k}}}{2}$ on $J(V, k)$. -/
def groverRunTime (V : Type*) [Fintype V] (k : ℕ) : ℝ := groverRunTimeNat (Fintype.card V) k
theorem groverRunTime_def (V : Type*) [Fintype V] (k : ℕ) :
    groverRunTime V k = groverRunTimeNat (Fintype.card V) k := by rfl
/-- Asymptotic ratio `groverRunTimeNat n k / runTimeNat n k → 1` as $n \to \infty$. -/
theorem tendsto_groverRunTimeNat_div_runTimeNat (k : ℕ) :
    Tendsto (fun n : ℕ ↦ groverRunTimeNat n k / runTimeNat n k) atTop (𝓝 1) := by
  simpa only [groverRunTimeNat_def, inv_div, inv_one] using
    (tendsto_runTimeNat_div_grover k).inv₀ one_ne_zero
private lemma tendsto_runTimeNat_div_self (k : ℕ) :
    Tendsto (fun n : ℕ ↦ runTimeNat n k / runTimeNat n k) atTop (𝓝 1) :=
  tendsto_div_self_of_pos ((eventually_gt_atTop 0).mono fun n hn ↦ by
    rw [runTimeNat_def]; exact div_pos
      (mul_pos Real.pi_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _))
      (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos))))
/-- Right-neighborhood convergence $1 / \sqrt{n} \to 0^+$ as $n \to \infty$. -/
theorem tendsto_one_div_sqrt_nhdsWithin_oi :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
  ⟨tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop),
    (eventually_gt_atTop 0).mono fun _ hn ↦
      div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))⟩
/-- Discrete reduced limit $p_{\mathrm{succ}} \to 1$ at $\epsilon = 1 / \sqrt{n}$. -/
theorem tendsto_nat_redSuccessProb_of_eta {k : ℕ} (hk : 1 ≤ k) {η_tilde : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)))
    {t_seq : ℕ → ℝ} (ht : Tendsto (fun n : ℕ ↦ t_seq n / runTimeNat n k) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      redSuccessProb k (η_tilde (1 / Real.sqrt n)) (1 / Real.sqrt n) (t_seq n)) atTop (𝓝 1) := by
  classical
  let tc : ℝ → ℝ := fun ε ↦
    if ∃ n : ℕ, 1 ≤ n ∧ ε = 1 / Real.sqrt n then t_seq ⌊ε⁻¹ ^ 2⌋₊ else runTimeEps k ε
  have htc_at {n : ℕ} (hn : 1 ≤ n) : tc (1 / Real.sqrt n) = t_seq n := by
    have hex : ∃ m : ℕ, 1 ≤ m ∧ (1 : ℝ) / Real.sqrt n = 1 / Real.sqrt m := ⟨n, hn, rfl⟩
    simp only [tc, hex, ↓reduceIte, inv_div, div_one, Real.sq_sqrt (Nat.cast_nonneg n),
      Nat.floor_natCast]
  have htc_lim : Tendsto (fun ε ↦ tc ε / runTimeEps k ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht δ hδ)
    refine ⟨1 / Real.sqrt (N + 1 : ℕ), div_pos one_pos
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))), fun {ε} (hε : 0 < ε) hdist ↦ ?_⟩
    by_cases hex : ∃ n : ℕ, 1 ≤ n ∧ ε = 1 / Real.sqrt n
    · obtain ⟨n, hn1, rfl⟩ := hex; have hNn : N ≤ n := by
        by_contra! hlt
        have hle := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))
          (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ_of_le (Nat.le_of_lt hlt) :
            (n : ℝ) ≤ (N + 1 : ℕ))); rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hdist; linarith
      rw [htc_at hn1, ← runTimeNat_eq_runTimeEps hn1 k]; exact hN n hNn
    · dsimp only [tc]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex,
        div_self (runTimeEps_pos_of_pos k hε).ne', dist_self]; exact hδ
  refine ((tendsto_redSuccessProb_of_isBigO hk hη htc_lim).comp
    tendsto_one_div_sqrt_nhdsWithin_oi).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only [Function.comp_apply]; rw [htc_at hn]
/-- Uniform finite-set spatial search for $\tilde{\eta} = \eta^\circ + O(\epsilon^{k+1})$. -/
theorem exists_card_le_forall_successProb_of_eta {k : ℕ} (hk : 1 ≤ k) {η_tilde : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)))
    {t_seq : ℕ → ℝ} (ht : Tendsto (fun n : ℕ ↦ t_seq n / runTimeNat n k) atTop (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ w : JohnsonVertex V k,
        0 < (1 / Real.sqrt (Fintype.card V)) ^ 2 / η_tilde (1 / Real.sqrt (Fintype.card V)) ∧
          |successProb V k ((1 / Real.sqrt (Fintype.card V)) ^ 2 /
            η_tilde (1 / Real.sqrt (Fintype.card V))) w (t_seq (Fintype.card V)) - 1| < δ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hη_pos : ∀ᶠ n : ℕ in atTop, 0 < η_tilde (1 / Real.sqrt n) :=
    ((tendsto_nhdsWithin_iff.mp tendsto_one_div_sqrt_nhdsWithin_oi).1.eventually
      (eventually_eta_bounds_of_isBigO hk hη)).mono fun _ ⟨_, _, h3⟩ ↦ by linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (2 * k)).and (hη_pos.and
    (Metric.tendsto_nhds.mp (tendsto_nat_redSuccessProb_of_eta hk hη ht) δ hδ)))
  refine ⟨N₀, fun {V} _ _ hcard w ↦ ?_⟩; obtain ⟨h2k, hη_n, hprob_n⟩ := hN₀ (Fintype.card V) hcard
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  refine ⟨div_pos (pow_pos (div_pos one_pos (Real.sqrt_pos.mpr hn_pos)) 2) hη_n, ?_⟩
  rwa [successProb_div_eq_redSuccessProb hk h2k hη_n.ne' w (t_seq (Fintype.card V))]
/-- Sequence-form convergence $p_{\mathrm{succ}} \to 1$ for $\tilde{\eta}$ schedules. -/
theorem tendsto_successProb_of_eta {k : ℕ} (hk : 1 ≤ k) {η_tilde : ℝ → ℝ}
    (hη : (fun ε : ℝ ↦ η_tilde ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)))
    {t_seq : ℕ → ℝ} (ht : Tendsto (fun n : ℕ ↦ t_seq n / runTimeNat n k) atTop (𝓝 1))
    {V : ℕ → Type u} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k
      ((1 / Real.sqrt (Fintype.card (V m))) ^ 2 / η_tilde (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (t_seq (Fintype.card (V m)))) atTop (𝓝 1) := Metric.tendsto_nhds.mpr fun _ hδ ↦
  let ⟨N₀, hN₀⟩ := exists_card_le_forall_successProb_of_eta.{u} hk hη ht hδ
  (hcard.eventually (eventually_ge_atTop N₀)).mono fun m hm ↦ (hN₀ hm (w m)).2
/-- Positivity and reciprocal closeness for $\tilde{\gamma}$ schedules. -/
theorem isBigO_sq_div_sub_etaCircReal_of_gamma {k : ℕ} (hk : 1 ≤ k) {γ_tilde : ℝ → ℝ}
    (hγ : (fun ε : ℝ ↦ γ_tilde ε - gammaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 3))) :
    ((fun ε : ℝ ↦ (if ε = 0 then (k : ℝ) else ε ^ 2 / γ_tilde ε) - etaCircReal k ε) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1))) ∧ (∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ), 0 < γ_tilde ε) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let q : ℝ → ℝ := fun ε ↦ if ε = 0 then (k : ℝ)⁻¹ else γ_tilde ε / ε ^ 2
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hγ
  have hq_diff : (fun ε ↦ q ε - (etaCircReal k ε)⁻¹) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨|C|, hC.mono fun ε hε ↦ ?_⟩; by_cases h0 : ε = 0
    · subst h0; simp [q, etaCircReal_zero hk, zero_pow (by omega : k + 1 ≠ 0)]
    · have hsq : 0 < ε ^ 2 := sq_pos_of_ne_zero h0
      have hrew : q ε - (etaCircReal k ε)⁻¹ = (γ_tilde ε - gammaCircReal k ε) / ε ^ 2 := by
        simp only [q, h0, ↓reduceIte, gammaCircReal_eq_sq_div_etaCircReal]; field_simp [hsq.ne']
      rw [hrew, Real.norm_eq_abs, abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hε
      simpa [Real.norm_eq_abs, abs_pow, show k + 3 = (k + 1) + 2 by omega, pow_add, sq_abs,
        mul_assoc] using hε.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hη_lim : Tendsto (etaCircReal k) (𝓝 0) (𝓝 (k : ℝ)) := by
    simpa only [etaCircReal_zero hk] using (continuousAt_etaCircReal_zero hk).tendsto
  have hq_lim : Tendsto q (𝓝 0) (𝓝 (k : ℝ)⁻¹) := by
    simpa using (hq_diff.trans_tendsto ((continuous_pow (k + 1) :
      Continuous fun ε : ℝ ↦ ε ^ (k + 1)).tendsto' 0 0 (zero_pow (by omega)))).add
      (hη_lim.inv₀ hk_pos.ne')
  have hq_pos : ∀ᶠ ε in 𝓝 0, 0 < q ε := hq_lim.eventually (lt_mem_nhds (inv_pos.mpr hk_pos))
  have hprod : Tendsto (fun ε ↦ (q ε)⁻¹ * etaCircReal k ε) (𝓝 0) (𝓝 ((k : ℝ) * k)) := by
    simpa [inv_inv] using (hq_lim.inv₀ (inv_ne_zero hk_pos.ne')).mul hη_lim
  refine ⟨((hq_diff.neg_left.mul (hprod.isBigO_one ℝ)).congr' ?_
    (Eventually.of_forall fun _ ↦ mul_one _)), ?_⟩
  · filter_upwards [hq_pos, hη_lim.eventually_ne hk_pos.ne'] with ε hq0 hη0; by_cases h0 : ε = 0
    · subst h0; simp [q, etaCircReal_zero hk]
    · have hγ0 : γ_tilde ε ≠ 0 := fun h ↦ by simp [q, h0, h] at hq0
      simp only [q, h0, ↓reduceIte, inv_div]; field_simp [hγ0, hη0, (sq_pos_of_ne_zero h0).ne']
      ring
  · filter_upwards [hq_pos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hq0
      (h0 : ε ≠ 0)
    simp only [q, h0, ↓reduceIte] at hq0
    exact (div_pos_iff_of_pos_right (sq_pos_of_ne_zero h0)).mp hq0
/-- Uniform finite-set spatial search for $\tilde{\gamma} = \gamma^\circ + O(\epsilon^{k+3})$. -/
theorem exists_card_le_forall_successProb_of_gamma {k : ℕ} (hk : 1 ≤ k) {γ_tilde : ℝ → ℝ}
    (hγ : (fun ε : ℝ ↦ γ_tilde ε - gammaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 3)))
    {t_seq : ℕ → ℝ} (ht : Tendsto (fun n : ℕ ↦ t_seq n / runTimeNat n k) atTop (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ w : JohnsonVertex V k,
        0 < γ_tilde (1 / Real.sqrt (Fintype.card V)) ∧ |successProb V k
          (γ_tilde (1 / Real.sqrt (Fintype.card V))) w (t_seq (Fintype.card V)) - 1| < δ := by
  obtain ⟨hη, hγ_pos⟩ := isBigO_sq_div_sub_etaCircReal_of_gamma hk hγ
  obtain ⟨N₁, hN₁⟩ := exists_card_le_forall_successProb_of_eta.{u} hk hη ht hδ
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    ((tendsto_one_div_sqrt_nhdsWithin_oi.mono_right
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).eventually hγ_pos))
  refine ⟨max N₁ N₂, fun {V} _ _ hcard w ↦ ?_⟩
  obtain ⟨hn_pos, hγ_n⟩ := hN₂ (Fintype.card V) ((le_max_right N₁ N₂).trans hcard)
  have hε_ne := (div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos))).ne'
  have h1 := (hN₁ ((le_max_left N₁ N₂).trans hcard) w).2; simp only [hε_ne, ↓reduceIte] at h1
  refine ⟨hγ_n, ?_⟩; convert h1 using 3; field_simp [pow_ne_zero 2 hε_ne, hγ_n.ne']
/-- Sequence-form convergence $p_{\mathrm{succ}} \to 1$ for $\tilde{\gamma}$ schedules. -/
theorem tendsto_successProb_of_gamma {k : ℕ} (hk : 1 ≤ k) {γ_tilde : ℝ → ℝ}
    (hγ : (fun ε : ℝ ↦ γ_tilde ε - gammaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 3)))
    {t_seq : ℕ → ℝ} (ht : Tendsto (fun n : ℕ ↦ t_seq n / runTimeNat n k) atTop (𝓝 1))
    {V : ℕ → Type u} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k (γ_tilde (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (t_seq (Fintype.card (V m)))) atTop (𝓝 1) := Metric.tendsto_nhds.mpr fun _ hδ ↦
  let ⟨N₀, hN₀⟩ := exists_card_le_forall_successProb_of_gamma.{u} hk hγ ht hδ
  (hcard.eventually (eventually_ge_atTop N₀)).mono fun m hm ↦ (hN₀ hm (w m)).2
/-- Wong's truncated coupling achieves $p_{\mathrm{succ}} \to 1$ on $J(V_m, 3)$. -/
theorem tendsto_successProb_wong_three {V : ℕ → Type u} [∀ m, Fintype (V m)]
    [∀ m, DecidableEq (V m)] (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop)
    (w : ∀ m, JohnsonVertex (V m) 3) : Tendsto (fun m ↦ successProb (V m) 3
      ((1 / Real.sqrt (Fintype.card (V m))) ^ 2 / 3 +
        7 * (1 / Real.sqrt (Fintype.card (V m))) ^ 4 / 6) (w m) (groverRunTime (V m) 3))
      atTop (𝓝 1) := tendsto_successProb_of_gamma (by decide : 1 ≤ 3)
  isBigO_gammaCircReal_three.symm (tendsto_groverRunTimeNat_div_runTimeNat 3) hcard w
/-- Uniform finite-set optimal spatial search on $J(V, k)$ ($1 \le k$) at `runTimeNat`. -/
theorem exists_card_le_forall_successProb_gammaCircReal_runTimeNat {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ w : JohnsonVertex V k, 0 < gammaCircReal k (1 / Real.sqrt (Fintype.card V)) ∧
        |successProb V k (gammaCircReal k (1 / Real.sqrt (Fintype.card V))) w
          (runTimeNat (Fintype.card V) k) - 1| < δ := exists_card_le_forall_successProb_of_gamma
  hk (isBigO_sub_self _ _) (tendsto_runTimeNat_div_self k) hδ
/-- Uniform finite-set optimal spatial search on $J(V, k)$ ($1 \le k$) at `groverRunTime`. -/
theorem exists_card_le_forall_successProb_gammaCircReal_groverRunTime {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ w : JohnsonVertex V k, 0 < gammaCircReal k (1 / Real.sqrt (Fintype.card V)) ∧
        |successProb V k (gammaCircReal k (1 / Real.sqrt (Fintype.card V))) w
          (groverRunTime V k) - 1| < δ := exists_card_le_forall_successProb_of_gamma hk
  (isBigO_sub_self _ _) (tendsto_groverRunTimeNat_div_runTimeNat k) hδ
/-- Sequence-form optimal spatial search on $J(V_m, k)$ ($1 \le k$) at `runTimeNat`. -/
theorem tendsto_successProb_gammaCircReal_runTimeNat {k : ℕ} (hk : 1 ≤ k) {V : ℕ → Type u}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k (gammaCircReal k (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (runTimeNat (Fintype.card (V m)) k)) atTop (𝓝 1) :=
  tendsto_successProb_of_gamma hk (isBigO_sub_self _ _) (tendsto_runTimeNat_div_self k) hcard w
/-- Headline optimal spatial search theorem on $J(V_m, k)$ ($1 \le k$) at `groverRunTime`. -/
theorem tendsto_successProb_gammaCircReal_groverRunTime {k : ℕ} (hk : 1 ≤ k) {V : ℕ → Type u}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k (gammaCircReal k (1 / Real.sqrt (Fintype.card (V m))))
      (w m) (groverRunTime (V m) k)) atTop (𝓝 1) := tendsto_successProb_of_gamma hk
  (isBigO_sub_self _ _) (tendsto_groverRunTimeNat_div_runTimeNat k) hcard w
/-- Canonical $k$-element subset $\{0, \dots, k - 1\}$ of `Fin n` whenever $k \le n$. -/
def finJohnsonVertex {n k : ℕ} (hkn : k ≤ n) : JohnsonVertex (Fin n) k :=
  ⟨Finset.univ.map ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩, by simp⟩
theorem finJohnsonVertex_def {n k : ℕ} (hkn : k ≤ n) : finJohnsonVertex hkn =
    ⟨Finset.univ.map ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩, by simp⟩ := by rfl
private lemma isLittleO_fin_of_tendsto_div {k : ℕ} (hk : 1 ≤ k) {t_seq : ℕ → ℝ}
    (ht : Tendsto (fun n ↦ t_seq n / runTimeNat n k) atTop (𝓝 1))
    (w : ∀ n : ℕ, k ≤ n → JohnsonVertex (Fin n) k) : (fun n : ℕ ↦ if hkn : k ≤ n then
      successProb (Fin n) k (gammaCircReal k (1 / Real.sqrt n)) (w n hkn) (t_seq n) - 1
      else 0) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff ℝ, Metric.tendsto_nhds]; intro δ hδ; obtain ⟨N₀, hN₀⟩ :=
    exists_card_le_forall_successProb_of_gamma.{0} hk (isBigO_sub_self _ _) ht hδ
  filter_upwards [eventually_ge_atTop (max N₀ k)] with n hn
  have hkn : k ≤ n := (le_max_right N₀ k).trans hn; simpa [hkn, Real.dist_eq] using
    (hN₀ (V := Fin n) (by simpa using (le_max_left N₀ k).trans hn) (w n hkn)).2
/-- Landau $1 + o(1)$ asymptotic on $J(\mathrm{Fin}\,n, k)$ ($1 \le k$) at `runTimeNat n k`. -/
theorem isLittleO_successProb_fin_gammaCircReal_runTimeNat_sub_one {k : ℕ} (hk : 1 ≤ k)
    (w : ∀ n : ℕ, k ≤ n → JohnsonVertex (Fin n) k) : (fun n : ℕ ↦ if hkn : k ≤ n then
      successProb (Fin n) k (gammaCircReal k (1 / Real.sqrt n)) (w n hkn) (runTimeNat n k) - 1
      else 0) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  isLittleO_fin_of_tendsto_div hk (tendsto_runTimeNat_div_self k) w
/-- Landau $1 + o(1)$ asymptotic on $J(\mathrm{Fin}\,n, k)$ ($1 \le k$) at `groverRunTime`. -/
theorem isLittleO_successProb_fin_gammaCircReal_groverRunTime_sub_one {k : ℕ} (hk : 1 ≤ k)
    (w : ∀ n : ℕ, k ≤ n → JohnsonVertex (Fin n) k) : (fun n : ℕ ↦ if hkn : k ≤ n then
      successProb (Fin n) k (gammaCircReal k (1 / Real.sqrt n)) (w n hkn)
        (groverRunTime (Fin n) k) - 1 else 0) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  simpa only [groverRunTime_def, Fintype.card_fin] using
    isLittleO_fin_of_tendsto_div hk (tendsto_groverRunTimeNat_div_runTimeNat k) w
/-- On the singleton Johnson graph $J(V, 0)$, `successProb` equals $1$ identically. -/
@[simp] theorem successProb_zero_eq_one (V : Type*) [Fintype V] [DecidableEq V] (γ : ℝ)
    (w : JohnsonVertex V 0) (t : ℝ) : successProb V 0 γ w t = 1 := by
  have hsq : ‖searchState V 0 γ w t‖ ^ 2 = 1 := by
    rw [norm_searchState (Nat.zero_le (Fintype.card V)) γ w t, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single w] at hsq
  · rwa [successProb_eq_norm_apply_sq]
  · exact fun v _ hvw ↦ absurd (Subtype.ext ((Finset.card_eq_zero.mp v.2).trans
      (Finset.card_eq_zero.mp w.2).symm)) hvw
  · exact fun h ↦ absurd (Finset.mem_univ w) h
/-- Optimal coupling equal to $1$ for $k = 0$ and $\gamma^\circ(1 / \sqrt{n})$ for $k \ge 1$. -/
def optimalCoupling (n k : ℕ) : ℝ := if k = 0 then 1 else gammaCircReal k (1 / Real.sqrt n)
theorem optimalCoupling_def (n k : ℕ) :
    optimalCoupling n k = if k = 0 then 1 else gammaCircReal k (1 / Real.sqrt n) := by rfl
/-- Strict positivity $0 < \gamma_{\mathrm{opt}}(n, k)$ whenever $2k \le n$. -/
theorem optimalCoupling_pos {n k : ℕ} (h2k : 2 * k ≤ n) : 0 < optimalCoupling n k := by
  rw [optimalCoupling_def]; by_cases hk0 : k = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte]
    exact (etaCircReal_and_gammaCircReal_one_div_sqrt (Nat.pos_of_ne_zero hk0) h2k).2.1
/-- Unrestricted optimal spatial search theorem at `runTimeNat` for every $k \in \mathbb{N}$. -/
theorem tendsto_successProb_optimalCoupling_runTimeNat (k : ℕ) {V : ℕ → Type u}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k (optimalCoupling (Fintype.card (V m)) k) (w m)
      (runTimeNat (Fintype.card (V m)) k)) atTop (𝓝 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp only [optimalCoupling_def, hk0, ↓reduceIte]
    exact tendsto_successProb_gammaCircReal_runTimeNat (Nat.pos_of_ne_zero hk0) hcard w
/-- Unrestricted headline spatial search at `groverRunTime` for every $k \in \mathbb{N}$. -/
theorem tendsto_successProb_optimalCoupling_groverRunTime (k : ℕ) {V : ℕ → Type u}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (hcard : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) (w : ∀ m, JohnsonVertex (V m) k) :
    Tendsto (fun m ↦ successProb (V m) k (optimalCoupling (Fintype.card (V m)) k) (w m)
      (groverRunTime (V m) k)) atTop (𝓝 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp only [optimalCoupling_def, hk0, ↓reduceIte]
    exact tendsto_successProb_gammaCircReal_groverRunTime (Nat.pos_of_ne_zero hk0) hcard w
end Papers.arxiv_2108_01992

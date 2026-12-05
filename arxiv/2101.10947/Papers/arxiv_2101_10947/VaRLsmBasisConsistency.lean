module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hampus Engsner, "Least Squares Monte Carlo
   applied to Dynamic Monetary Utility Functions", arXiv:2101.10947 (v1),
   https://arxiv.org/abs/2101.10947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10947.VaRConvergence

/-!
# Basis-Expansion LSM Consistency for Value-at-Risk (`arXiv:2101.10947v1`, Section 3.2)

This module formalizes Lemma 7 (`\label{lem:noname2}`) of Section 3.2 of Hampus Engsner,
*Least Squares Monte Carlo applied to Dynamic Monetary Utility Functions* (`arXiv:2101.10947v1`),
establishing $L^2(\mathbb{P})$ convergence (`tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue`)
and almost-sure $\mathcal{H}_0$-conditional $L^2$-norm convergence
(`tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue_ae`) of the idealized (infinite-sample)
least-squares Monte Carlo value function $\widehat{V}_{N,t,\alpha}(L)$ to the true recursive
dynamic value $V_{t,\alpha}(L)$ as the basis dimension $N \to \infty$ under almost-sure quantile
continuity of the limit random variable at $u = \alpha$.

## Main declarations

* `Papers.«arxiv-2101.10947».tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue`
* `Papers.«arxiv-2101.10947».tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue_ae`
* `Papers.«arxiv-2101.10947».tendsto_condL2Norm_idealLsmValue_var_const_init`

## Source correspondence

Source file: `HampusEngsner_20210412.tex` (`arXiv:2101.10947v1`):

* `\label{lem:noname2}` (Section 3.2, lines 446–459; proof in Section 6, lines 956–980):
  `tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue`,
  `tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue_ae`,
  `tendsto_condL2Norm_idealLsmValue_var_const_init`.

## Formalization notes

See `Papers/arxiv-2101.10947/README.md` (`## Formalization Notes`) regarding the continuity
assumption on the limit value $V_{t+1,\alpha}(L)$ rather than the finite-$N$ projection
$\widehat{V}_{N,t+1,\alpha}(L)$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2101_10947

section PrivateVaRBasisHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma integrable_sq_of_memLp_two_basis {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ (Z ω) ^ 2) P := by
  simpa [Real.norm_eq_abs, sq_abs] using hZ.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma memLp_finset_sum_basis {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : MemLp (f a) 2 P := hf a (Finset.mem_insert_self a s)
    have h2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

private lemma condL2Norm_ae_eq_const_of_inCondL2_basis {P : Measure Ω} [IsProbabilityMeasure P]
    {mG mH0 : MeasurableSpace Ω} (hmH0 : mH0 ≤ m0) (hindep : Indep mG mH0 P)
    {Z : Ω → ℝ} (hZ : InCondL2 P mG Z) :
    condL2Norm P mH0 Z =ᵐ[P] fun _ ↦ Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
  let g : Ω → ℝ := hZ.1.mk Z
  have hg_sm : StronglyMeasurable[mG] g := hZ.1.stronglyMeasurable_mk
  have hZg : Z =ᵐ[P] g := hZ.1.ae_eq_mk
  have hg_L2 : MemLp g 2 P := hZ.2.ae_eq hZg
  have hind_g : Indep mH0 (MeasurableSpace.comap g inferInstance) P :=
    fun t1 t2 ht1 ⟨u, hu, htu⟩ ↦ hindep.symm t1 t2 ht1 (htu ▸ hg_sm.measurable hu)
  have hconst_g := condL2Norm_ae_eq_const_of_indep hmH0 hg_L2 hind_g
  have hsq_ae : (fun ω ↦ (Z ω) ^ 2) =ᵐ[P] fun ω ↦ (g ω) ^ 2 :=
    hZg.mono fun ω hω ↦ by dsimp only; rw [hω]
  have hce_ae : P[fun ω ↦ (Z ω) ^ 2 | mH0] =ᵐ[P] P[fun ω ↦ (g ω) ^ 2 | mH0] :=
    condExp_congr_ae hsq_ae
  have hint_eq : ∫ ω, (g ω) ^ 2 ∂P = ∫ ω, (Z ω) ^ 2 ∂P :=
    integral_congr_ae hsq_ae.symm
  filter_upwards [hce_ae, hconst_g] with ω h1 h2
  rw [condL2Norm_apply, h1, ← condL2Norm_apply, h2, hint_eq]

private lemma basisVec_castSucc_var {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (M : ℕ)
    (s : Fin d → ℝ) (j : Fin (M + 1)) :
    basisVec Φt (M + 1) s j.castSucc = basisVec Φt M s j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    change basisVec Φt (M + 1) s i.castSucc.succ = basisVec Φt M s i.succ
    simp [basisVec_succ]

private lemma linComb_basisVec_nested_var {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    {N0 N : ℕ} (hN : N0 ≤ N) (γ0 : Fin (N0 + 1) → ℝ) (s : Fin d → ℝ) :
    (∑ j : Fin (N + 1),
      (if h : j.val < N0 + 1 then γ0 ⟨j.val, h⟩ else 0) * basisVec Φt N s j) =
      ∑ j : Fin (N0 + 1), γ0 j * basisVec Φt N0 s j := by
  induction N, hN using Nat.le_induction with
  | base =>
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [j.isLt, ↓reduceDIte, Fin.eta]
  | succ m hle ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last (m + 1)).val < N0 + 1) := by
      simp only [Fin.val_last]
      omega
    simp only [hlast, ↓reduceDIte, zero_mul, add_zero]
    rw [← ih]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_castSucc, basisVec_castSucc_var]

private lemma idealGramMatrix_zero_var {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) :
    idealGramMatrix P Φt St 0 = 1 := by
  ext j k
  fin_cases j
  fin_cases k
  simp [idealGramMatrix_apply, basisVec_zero]

private lemma idealProjection_zero_var {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (Z : Ω → ℝ) (ω : Ω) :
    idealProjection P Φt St 0 Z ω = ∫ ω', Z ω' ∂P := by
  simp [idealProjection_apply, idealBeta_def, idealGramMatrix_zero_var, idealCrossVec_apply,
    basisVec_zero]

private lemma ae_eq_const_of_inCondL2_bot_var {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : InCondL2 P ⊥ Z) : ∃ c : ℝ, Z =ᵐ[P] fun _ ↦ c := by
  let g : Ω → ℝ := hZ.1.mk Z
  have hg_sm : StronglyMeasurable[⊥] g := hZ.1.stronglyMeasurable_mk
  have hZg : Z =ᵐ[P] g := hZ.1.ae_eq_mk
  have ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
    rw [measure_univ] at h0
    exact one_ne_zero h0
  have hms : @MeasurableSet Ω ⊥ (g ⁻¹' {g ω₀}) :=
    hg_sm.measurable (measurableSet_singleton (g ω₀))
  have huniv : g ⁻¹' {g ω₀} = Set.univ := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hms with h0 | h1
    · exfalso
      have hmem : ω₀ ∈ g ⁻¹' {g ω₀} := rfl
      rw [h0] at hmem
      exact hmem
    · exact h1
  refine ⟨g ω₀, hZg.mono fun ω hω ↦ ?_⟩
  have hmem : ω ∈ g ⁻¹' {g ω₀} := huniv.symm ▸ Set.mem_univ ω
  exact hω.trans hmem

private lemma sq_integral_le_integral_sq_var {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  let c : ℝ := ∫ ω, f ω ∂P
  have hf1 : Integrable f P := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P := integrable_sq_of_memLp_two_basis hf
  have hvar : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω) ^ 2 - 2 * c * f ω + c ^ 2 := by
    ext ω; ring
  have hint12 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * c * f ω) P :=
    hf2.sub (hf1.const_mul (2 * c))
  rw [hexp, integral_add hint12 (integrable_const (c ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const] at hvar
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hvar
  dsimp [c] at hvar
  nlinarith

private lemma inCondL2_idealProjection_var {P : Measure Ω} {d : ℕ} {mF : MeasurableSpace Ω}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (N : ℕ) (Z : Ω → ℝ)
    (hbasis : ∀ j : Fin (N + 1), InCondL2 P mF (fun ω ↦ basisVec Φt N (St ω) j)) :
    InCondL2 P mF (idealProjection P Φt St N Z) := by
  refine ⟨?_, memLp_finset_sum_basis Finset.univ fun j _ ↦ (hbasis j).2.const_mul _⟩
  have heq_proj : idealProjection P Φt St N Z =
      fun ω ↦ ∑ j : Fin (N + 1), idealBeta P Φt St N Z j * basisVec Φt N (St ω) j := by
    ext ω; exact idealProjection_apply _ _ _ _ _ ω
  rw [heq_proj]
  have hsum_asm : ∀ s : Finset (Fin (N + 1)),
      AEStronglyMeasurable[mF]
        (fun ω ↦ ∑ j ∈ s, idealBeta P Φt St N Z j * basisVec Φt N (St ω) j) P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | @insert a s ha ih =>
      have hstep : (fun ω ↦ ∑ j ∈ insert a s,
            idealBeta P Φt St N Z j * basisVec Φt N (St ω) j) =
          (fun ω ↦ idealBeta P Φt St N Z a * basisVec Φt N (St ω) a) +
          (fun ω ↦ ∑ j ∈ s, idealBeta P Φt St N Z j * basisVec Φt N (St ω) j) := by
        ext ω; simp [Finset.sum_insert ha]
      rw [hstep]
      exact ((hbasis a).1.const_mul _).add ih
  exact hsum_asm Finset.univ

private lemma tendsto_integral_sq_idealProjection_var_step {P : Measure Ω} {d : ℕ}
    {mF : MeasurableSpace Ω}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ)
    (hbasis_L2 : ∀ (N : ℕ) (j : Fin (N + 1)), InCondL2 P mF (fun ω ↦ basisVec Φt N (St ω) j))
    (hgram_pos : ∀ N : ℕ, (idealGramMatrix P Φt St N).PosDef)
    (hdense : ∀ {Z : Ω → ℝ}, InCondL2 P mF Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec Φt N (St ω) j) ^ 2 ∂P < ε)
    {Y : Ω → ℝ} {Yn : ℕ → Ω → ℝ}
    (hY_in : InCondL2 P mF Y) (hYn_L2 : ∀ N : ℕ, MemLp (Yn N) 2 P)
    (hφ_L2_conv : Tendsto (fun N : ℕ ↦ ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (idealProjection P Φt St N (Yn N) ω - Y ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, γ0, hγ0⟩ := hdense hY_in (ε / 8) (by linarith)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hφ_L2_conv (ε / 16) (by linarith)
  refine ⟨max N0 N1, fun N hN ↦ ?_⟩
  let γ : Fin (N + 1) → ℝ := fun j ↦ if h : j.val < N0 + 1 then γ0 ⟨j.val, h⟩ else 0
  have hγ : ∀ ω : Ω,
      (∑ j : Fin (N + 1), γ j * basisVec Φt N (St ω) j) =
        ∑ j : Fin (N0 + 1), γ0 j * basisVec Φt N0 (St ω) j :=
    fun ω ↦ linComb_basisVec_nested_var Φt (le_of_max_le_left hN) γ0 (St ω)
  let Phat : Ω → ℝ := idealProjection P Φt St N (Yn N)
  let B : Ω → ℝ := fun ω ↦ ∑ j : Fin (N + 1), γ j * basisVec Φt N (St ω) j
  have hY_L2 : MemLp Y 2 P := hY_in.2
  have hB_L2 : MemLp B 2 P :=
    memLp_finset_sum_basis Finset.univ fun j _ ↦ (hbasis_L2 N j).2.const_mul (γ j)
  have hPhat_L2 : MemLp Phat 2 P := (inCondL2_idealProjection_var Φt St N (Yn N) (hbasis_L2 N)).2
  have hproj_opt : ∫ ω, (Yn N ω - Phat ω) ^ 2 ∂P ≤ ∫ ω, (Yn N ω - B ω) ^ 2 ∂P :=
    integral_sq_sub_idealProjection_le (P := P) (Φt := Φt) (St := St) (N := N)
      (fun j ↦ (hbasis_L2 N j).2) (hYn_L2 N) (hgram_pos N) γ
  have hYn_B : ∫ ω, (Yn N ω - B ω) ^ 2 ∂P ≤
      2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P + 2 * ∫ ω, (Y ω - B ω) ^ 2 ∂P := by
    have hpt : (fun ω ↦ (Yn N ω - B ω) ^ 2) ≤
        fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2 + 2 * (Y ω - B ω) ^ 2 := fun ω ↦ by
      dsimp only; nlinarith [sq_nonneg ((Yn N ω - Y ω) - (Y ω - B ω))]
    calc ∫ ω, (Yn N ω - B ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Yn N ω - Y ω) ^ 2 + 2 * (Y ω - B ω) ^ 2) ∂P :=
          integral_mono (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hB_L2))
            (((integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2).add
             ((integrable_sq_of_memLp_two_basis (hY_L2.sub hB_L2)).const_mul 2)) hpt
      _ = 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P + 2 * ∫ ω, (Y ω - B ω) ^ 2 ∂P := by
          have hint1 : Integrable (fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2) P :=
            (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2
          have hint2 : Integrable (fun ω ↦ 2 * (Y ω - B ω) ^ 2) P :=
            (integrable_sq_of_memLp_two_basis (hY_L2.sub hB_L2)).const_mul 2
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have hPhat_Y : ∫ ω, (Phat ω - Y ω) ^ 2 ∂P ≤
      2 * ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P + 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P := by
    have hpt : (fun ω ↦ (Phat ω - Y ω) ^ 2) ≤
        fun ω ↦ 2 * (Phat ω - Yn N ω) ^ 2 + 2 * (Yn N ω - Y ω) ^ 2 := fun ω ↦ by
      dsimp only; nlinarith [sq_nonneg ((Phat ω - Yn N ω) - (Yn N ω - Y ω))]
    calc ∫ ω, (Phat ω - Y ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Phat ω - Yn N ω) ^ 2 + 2 * (Yn N ω - Y ω) ^ 2) ∂P :=
          integral_mono (integrable_sq_of_memLp_two_basis (hPhat_L2.sub hY_L2))
            (((integrable_sq_of_memLp_two_basis (hPhat_L2.sub (hYn_L2 N))).const_mul 2).add
             ((integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2)) hpt
      _ = 2 * ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P + 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P := by
          have hint1 : Integrable (fun ω ↦ 2 * (Phat ω - Yn N ω) ^ 2) P :=
            (integrable_sq_of_memLp_two_basis (hPhat_L2.sub (hYn_L2 N))).const_mul 2
          have hint2 : Integrable (fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2) P :=
            (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have hYn_Y_lt : ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P < ε / 16 := by
    have h1 := hN1 N (le_of_max_le_right hN)
    have hnonneg : 0 ≤ ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
    have hsymm : ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P = ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P := by
      congr 1; ext ω; simp only [Pi.sub_apply]; ring
    linarith
  have hY_B_lt : ∫ ω, (Y ω - B ω) ^ 2 ∂P < ε / 8 := by
    have heqB : ∀ ω, B ω = ∑ j : Fin (N0 + 1), γ0 j * basisVec Φt N0 (St ω) j := hγ
    simpa only [heqB] using hγ0
  have hPhat_Yn_eq : ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P = ∫ ω, (Yn N ω - Phat ω) ^ 2 ∂P := by
    congr 1; ext ω; ring
  have htotal : ∫ ω, (Phat ω - Y ω) ^ 2 ∂P < ε := lt_of_le_of_lt hPhat_Y (by linarith)
  have hnonneg_tot : 0 ≤ ∫ ω, (Phat ω - Y ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_tot]
  exact htotal

end PrivateVaRBasisHelpers

section VaRLsmBasisConsistency

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Lemma 7 (`\label{lem:noname2}`)**: for the conditional Value-at-Risk cost-of-capital
operator $\phi_{t,\alpha}$ (`condCostOfCapitalVaR`), if $\bigcup_{N \in \mathbb{N}}
\mathcal{B}_{t,N}$ is $L^2(\mathbb{P})$-dense in $L^2(\mathcal{F}_t)$ and
$u \mapsto \mathrm{VaR}_{t,u}(-(L_{t+1} + V_{t+1,\alpha}(L)))$ is a.s. continuous at $u = \alpha$
for each $t \in \{0, \dots, T-1\}$, then
$$\lim_{N\to\infty} \big\|\widehat{V}_{N,t,\alpha}(L) - V_{t,\alpha}(L)\big\|_2 = 0.$$ -/
theorem tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T d : ℕ} {F H : Fin (T + 1) → MeasurableSpace Ω}
    (hFH : ∀ t, F t ≤ H t) (hH : ∀ t, H t ≤ m0)
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (η : Fin T → ℝ) (hη : ∀ t, 0 ≤ η t) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (L : Fin T → Ω → ℝ) (hL : ∀ t : Fin T, InCondL2 P (F t.succ) (L t))
    (hφ_markov : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.succ) Z →
      InCondL2 P (F t.castSucc) (condCostOfCapitalVaR P (H t.castSucc) (η t) α Z))
    (hcont : ∀ t : Fin T, ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P (H t.castSucc)
          (-(L t + timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t.succ))
          u ω) α)
    (hbasis_L2 : ∀ (t : Fin T) (N : ℕ) (j : Fin (N + 1)),
      InCondL2 P (F t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j))
    (hgram_pos : ∀ (t : Fin T) (N : ℕ),
      (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef)
    (hdense : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.castSucc) Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) ^ 2 ∂P < ε) :
    ∀ t : Fin (T + 1),
      InCondL2 P (F t)
        (timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t) ∧
      (∀ N : ℕ, InCondL2 P (F t)
        (idealLsmValue P Φ S (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L N t)) ∧
      Tendsto (fun N : ℕ ↦
        ∫ ω, (idealLsmValue P Φ S (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L N t ω -
          timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
  let φ : Fin T → (Ω → ℝ) → (Ω → ℝ) :=
    fun s Z ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α Z
  intro t
  induction t using Fin.reverseInduction with
  | last =>
    rw [timePhiValue_terminal]
    refine ⟨inCondL2_zero P (F (Fin.last T)), fun N ↦ ?_, ?_⟩
    · rw [idealLsmValue_terminal]
      exact inCondL2_zero P (F (Fin.last T))
    · simp [idealLsmValue_terminal]
  | cast t ih =>
    obtain ⟨hV_F, hVhat_F, htend_next⟩ := ih
    have hV_step : InCondL2 P (F t.castSucc) (timePhiValue φ L t.castSucc) := by
      rw [timePhiValue_step]
      exact hφ_markov t ((hL t).add hV_F)
    have hVhat_step :
        ∀ N : ℕ, InCondL2 P (F t.castSucc) (idealLsmValue P Φ S φ L N t.castSucc) := by
      intro N
      rw [idealLsmValue_step]
      refine ⟨?_, memLp_finset_sum_basis Finset.univ fun j _ ↦ (hbasis_L2 t N j).2.const_mul _⟩
      have heq_proj :
          idealProjection P (Φ t) (S t.castSucc) N (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) =
            fun ω ↦ ∑ j : Fin (N + 1),
              idealBeta P (Φ t) (S t.castSucc) N (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) j *
                basisVec (Φ t) N (S t.castSucc ω) j := by
        ext ω; exact idealProjection_apply _ _ _ _ _ ω
      rw [heq_proj]
      have hsum_asm : ∀ s : Finset (Fin (N + 1)),
          AEStronglyMeasurable[F t.castSucc] (fun ω ↦ ∑ j ∈ s,
            idealBeta P (Φ t) (S t.castSucc) N (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) j *
              basisVec (Φ t) N (S t.castSucc ω) j) P := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [aestronglyMeasurable_const]
        | @insert a s ha ih =>
          have hstep : (fun ω ↦ ∑ j ∈ insert a s,
              idealBeta P (Φ t) (S t.castSucc) N (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) j *
                basisVec (Φ t) N (S t.castSucc ω) j) =
              (fun ω ↦ idealBeta P (Φ t) (S t.castSucc) N
                (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) a *
                basisVec (Φ t) N (S t.castSucc ω) a) +
              (fun ω ↦ ∑ j ∈ s, idealBeta P (Φ t) (S t.castSucc) N
                (φ t (L t + idealLsmValue P Φ S φ L N t.succ)) j *
                basisVec (Φ t) N (S t.castSucc ω) j) := by
            ext ω; simp [Finset.sum_insert ha]
          rw [hstep]
          exact ((hbasis_L2 t N a).1.const_mul _).add ih
      exact hsum_asm Finset.univ
    refine ⟨hV_step, hVhat_step, ?_⟩
    let X : Ω → ℝ := L t + timePhiValue φ L t.succ
    let Xn : ℕ → Ω → ℝ := fun N ↦ L t + idealLsmValue P Φ S φ L N t.succ
    let Y : Ω → ℝ := φ t X
    let Yn : ℕ → Ω → ℝ := fun N ↦ φ t (Xn N)
    have hX_F : InCondL2 P (F t.succ) X := (hL t).add hV_F
    have hX_H : InCondL2 P (H t.succ) X := ⟨hX_F.1.mono (hFH t.succ), hX_F.2⟩
    have hXn_F : ∀ N : ℕ, InCondL2 P (F t.succ) (Xn N) := fun N ↦ (hL t).add (hVhat_F N)
    have hY_F : InCondL2 P (F t.castSucc) Y := hφ_markov t hX_F
    have hYn_F : ∀ N : ℕ, InCondL2 P (F t.castSucc) (Yn N) := fun N ↦ hφ_markov t (hXn_F N)
    have hX_L2 : MemLp X 2 P := hX_H.2
    have hXn_L2 : ∀ N : ℕ, MemLp (Xn N) 2 P := fun N ↦ (hXn_F N).2
    have hY_L2 : MemLp Y 2 P := hY_F.2
    have hYn_L2 : ∀ N : ℕ, MemLp (Yn N) 2 P := fun N ↦ (hYn_F N).2
    have hXn_tend : Tendsto (fun N : ℕ ↦ ∫ ω, (Xn N ω - X ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have heq_diff : ∀ N : ℕ,
          (∫ ω, (Xn N ω - X ω) ^ 2 ∂P) =
            ∫ ω, (idealLsmValue P Φ S φ L N t.succ ω - timePhiValue φ L t.succ ω) ^ 2 ∂P := by
        intro N
        congr 1; ext ω
        simp only [X, Xn, Pi.add_apply]
        ring
      simp_rw [heq_diff]
      exact htend_next
    have hYn_tend : Tendsto (fun N : ℕ ↦ ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have hconv_raw := condCostOfCapitalVaR_tendsto_L2 P (hH t.castSucc) (hη t)
        hX_L2 hXn_L2 hXn_tend hα (hcont t)
      convert hconv_raw using 3 with N
      ext ω
      dsimp only [Y, Yn, φ, Pi.sub_apply]
      ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, γ0, hγ0⟩ := hdense t hY_F (ε / 8) (by linarith)
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hYn_tend (ε / 16) (by linarith)
    refine ⟨max N0 N1, fun N hN ↦ ?_⟩
    let γ : Fin (N + 1) → ℝ := fun j ↦ if h : j.val < N0 + 1 then γ0 ⟨j.val, h⟩ else 0
    have hγ : ∀ ω : Ω,
        (∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) =
          ∑ j : Fin (N0 + 1), γ0 j * basisVec (Φ t) N0 (S t.castSucc ω) j :=
      fun ω ↦ linComb_basisVec_nested_var (Φ t) (le_of_max_le_left hN) γ0 (S t.castSucc ω)
    let Phat : Ω → ℝ := idealProjection P (Φ t) (S t.castSucc) N (Yn N)
    let B : Ω → ℝ := fun ω ↦ ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j
    have hB_L2 : MemLp B 2 P :=
      memLp_finset_sum_basis Finset.univ fun j _ ↦ (hbasis_L2 t N j).2.const_mul (γ j)
    have hPhat_L2 : MemLp Phat 2 P := by
      have heq_p : Phat = fun ω ↦ ∑ j : Fin (N + 1),
          idealBeta P (Φ t) (S t.castSucc) N (Yn N) j * basisVec (Φ t) N (S t.castSucc ω) j := by
        ext ω; exact idealProjection_apply _ _ _ _ _ ω
      rw [heq_p]
      exact memLp_finset_sum_basis Finset.univ fun j _ ↦ (hbasis_L2 t N j).2.const_mul _
    have hproj_opt : ∫ ω, (Yn N ω - Phat ω) ^ 2 ∂P ≤ ∫ ω, (Yn N ω - B ω) ^ 2 ∂P :=
      integral_sq_sub_idealProjection_le (P := P) (Φt := Φ t) (St := S t.castSucc) (N := N)
        (fun j ↦ (hbasis_L2 t N j).2) (hYn_L2 N) (hgram_pos t N) γ
    have hYn_B : ∫ ω, (Yn N ω - B ω) ^ 2 ∂P ≤
        2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P + 2 * ∫ ω, (Y ω - B ω) ^ 2 ∂P := by
      have hpt : (fun ω ↦ (Yn N ω - B ω) ^ 2) ≤
          fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2 + 2 * (Y ω - B ω) ^ 2 := by
        intro ω; dsimp only; nlinarith [sq_nonneg ((Yn N ω - Y ω) - (Y ω - B ω))]
      calc ∫ ω, (Yn N ω - B ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * (Yn N ω - Y ω) ^ 2 + 2 * (Y ω - B ω) ^ 2) ∂P :=
            integral_mono (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hB_L2))
              (((integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2).add
               ((integrable_sq_of_memLp_two_basis (hY_L2.sub hB_L2)).const_mul 2)) hpt
        _ = 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P + 2 * ∫ ω, (Y ω - B ω) ^ 2 ∂P := by
            have hint1 : Integrable (fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2) P :=
              (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2
            have hint2 : Integrable (fun ω ↦ 2 * (Y ω - B ω) ^ 2) P :=
              (integrable_sq_of_memLp_two_basis (hY_L2.sub hB_L2)).const_mul 2
            rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
    have hPhat_Y : ∫ ω, (Phat ω - Y ω) ^ 2 ∂P ≤
        2 * ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P + 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P := by
      have hpt : (fun ω ↦ (Phat ω - Y ω) ^ 2) ≤
          fun ω ↦ 2 * (Phat ω - Yn N ω) ^ 2 + 2 * (Yn N ω - Y ω) ^ 2 := by
        intro ω; dsimp only; nlinarith [sq_nonneg ((Phat ω - Yn N ω) - (Yn N ω - Y ω))]
      calc ∫ ω, (Phat ω - Y ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * (Phat ω - Yn N ω) ^ 2 + 2 * (Yn N ω - Y ω) ^ 2) ∂P :=
            integral_mono (integrable_sq_of_memLp_two_basis (hPhat_L2.sub hY_L2))
              (((integrable_sq_of_memLp_two_basis (hPhat_L2.sub (hYn_L2 N))).const_mul 2).add
               ((integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2)) hpt
        _ = 2 * ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P + 2 * ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P := by
            have hint1 : Integrable (fun ω ↦ 2 * (Phat ω - Yn N ω) ^ 2) P :=
              (integrable_sq_of_memLp_two_basis (hPhat_L2.sub (hYn_L2 N))).const_mul 2
            have hint2 : Integrable (fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2) P :=
              (integrable_sq_of_memLp_two_basis ((hYn_L2 N).sub hY_L2)).const_mul 2
            rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
    have hYn_Y_lt : ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P < ε / 16 := by
      have h1 := hN1 N (le_of_max_le_right hN)
      have hnonneg : 0 ≤ ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
      have hsymm : ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P = ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P := by
        congr 1; ext ω; simp only [Pi.sub_apply]; ring
      linarith
    have hY_B_lt : ∫ ω, (Y ω - B ω) ^ 2 ∂P < ε / 8 := by
      have heqB : ∀ ω, B ω = ∑ j : Fin (N0 + 1), γ0 j * basisVec (Φ t) N0 (S t.castSucc ω) j := hγ
      simpa only [Y, X, timePhiValue_step, heqB] using hγ0
    have hPhat_Yn_eq : ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P = ∫ ω, (Yn N ω - Phat ω) ^ 2 ∂P := by
      congr 1; ext ω; ring
    have htotal : ∫ ω, (idealLsmValue P Φ S φ L N t.castSucc ω -
        timePhiValue φ L t.castSucc ω) ^ 2 ∂P < ε := by
      rw [idealLsmValue_step, timePhiValue_step]
      exact lt_of_le_of_lt hPhat_Y (by linarith)
    have hnonneg_tot : 0 ≤ ∫ ω, (idealLsmValue P Φ S φ L N t.castSucc ω -
        timePhiValue φ L t.castSucc ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_tot]
    exact htotal

/-- **Lemma 7 (`\label{lem:noname2}`, almost-sure $\mathcal{H}_0$-conditional $L^2$-norm form)**:
under the hypotheses of `tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue` together with
independence of `F t` from `mH0`, for every time step `t`, the $\mathcal{H}_0$-conditional
$L^2$-norm `‖\widehat{V}_{N,t,\alpha}(L) - V_{t,\alpha}(L)‖_2` converges to `0` almost surely as
`N → ∞`. -/
theorem tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue_ae {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T d : ℕ} {F H : Fin (T + 1) → MeasurableSpace Ω} {mH0 : MeasurableSpace Ω}
    (hFH : ∀ t, F t ≤ H t) (hH : ∀ t, H t ≤ m0) (hmH0 : mH0 ≤ m0)
    (hindep_FH0 : ∀ t, Indep (F t) mH0 P)
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (η : Fin T → ℝ) (hη : ∀ t, 0 ≤ η t) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (L : Fin T → Ω → ℝ) (hL : ∀ t : Fin T, InCondL2 P (F t.succ) (L t))
    (hφ_markov : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.succ) Z →
      InCondL2 P (F t.castSucc) (condCostOfCapitalVaR P (H t.castSucc) (η t) α Z))
    (hcont : ∀ t : Fin T, ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P (H t.castSucc)
          (-(L t + timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t.succ))
          u ω) α)
    (hbasis_L2 : ∀ (t : Fin T) (N : ℕ) (j : Fin (N + 1)),
      InCondL2 P (F t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j))
    (hgram_pos : ∀ (t : Fin T) (N : ℕ),
      (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef)
    (hdense : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.castSucc) Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) ^ 2 ∂P < ε) :
    ∀ t : Fin (T + 1),
      ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ ↦
          condL2Norm P mH0
            (idealLsmValue P Φ S (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L N t -
              timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t) ω)
          atTop (𝓝 0) := by
  intro t
  obtain ⟨hV, hVhat, htend⟩ := tendsto_condL2Norm_idealLsmValue_var_sub_timePhiValue
    hFH hH Φ S η hη hα L hL hφ_markov hcont hbasis_L2 hgram_pos hdense t
  let φ : Fin T → (Ω → ℝ) → (Ω → ℝ) :=
    fun s Z ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α Z
  have hconst : ∀ N : ℕ,
      condL2Norm P mH0 (idealLsmValue P Φ S φ L N t - timePhiValue φ L t) =ᵐ[P]
        fun _ ↦ Real.sqrt (∫ ω, (idealLsmValue P Φ S φ L N t ω - timePhiValue φ L t ω) ^ 2 ∂P) :=
    fun N ↦ condL2Norm_ae_eq_const_of_inCondL2_basis hmH0 (hindep_FH0 t) ((hVhat N).sub hV)
  have hlim :
      Tendsto
        (fun N : ℕ ↦ Real.sqrt (∫ ω, (idealLsmValue P Φ S φ L N t ω - timePhiValue φ L t ω) ^ 2 ∂P))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp htend
  filter_upwards [ae_all_iff.mpr hconst] with ω hω
  simpa only [φ, hω] using hlim

/-- **Lemma 7 (`\label{lem:noname2}`, constant-$S_0$ / $\mathcal{F}_0 = \{\emptyset, \Omega\}$
case)**: when `F 0 = ⊥` (so `S_0` is deterministic and Gram invertibility and basis density are
only needed for `1 ≤ t`), projecting onto `span {1}` at `t = 0` and onto `N` basis functions for
`1 ≤ t` via `idealLsmValueConstInit` yields $L^2(\mathbb{P})$ convergence at every time step
`t : Fin (T + 1)`. -/
theorem tendsto_condL2Norm_idealLsmValue_var_const_init {P : Measure Ω} [IsProbabilityMeasure P]
    {T d : ℕ} {F H : Fin (T + 1) → MeasurableSpace Ω}
    (hFH : ∀ t, F t ≤ H t) (hH : ∀ t, H t ≤ m0) (hF0_bot : F 0 = ⊥)
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (η : Fin T → ℝ) (hη : ∀ t, 0 ≤ η t) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (L : Fin T → Ω → ℝ) (hL : ∀ t : Fin T, InCondL2 P (F t.succ) (L t))
    (hφ_markov : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.succ) Z →
      InCondL2 P (F t.castSucc) (condCostOfCapitalVaR P (H t.castSucc) (η t) α Z))
    (hcont : ∀ t : Fin T, ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P (H t.castSucc)
          (-(L t + timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t.succ))
          u ω) α)
    (hbasis_L2 : ∀ (t : Fin T) (N : ℕ) (j : Fin (N + 1)), 1 ≤ t.val →
      InCondL2 P (F t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j))
    (hgram_pos : ∀ (t : Fin T) (N : ℕ), 1 ≤ t.val →
      (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef)
    (hdense : ∀ (t : Fin T), 1 ≤ t.val → ∀ {Z : Ω → ℝ}, InCondL2 P (F t.castSucc) Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) ^ 2 ∂P < ε) :
    ∀ t : Fin (T + 1),
      InCondL2 P (F t)
        (timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t) ∧
      (∀ N : ℕ, InCondL2 P (F t)
        (idealLsmValueConstInit P Φ S
          (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L N t)) ∧
      Tendsto (fun N : ℕ ↦
        ∫ ω, (idealLsmValueConstInit P Φ S
          (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L N t ω -
          timePhiValue (fun s ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α) L t ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
  let φ : Fin T → (Ω → ℝ) → (Ω → ℝ) :=
    fun s Z ↦ condCostOfCapitalVaR P (H s.castSucc) (η s) α Z
  intro t
  induction t using Fin.reverseInduction with
  | last =>
    rw [timePhiValue_terminal]
    refine ⟨inCondL2_zero P (F (Fin.last T)), fun N ↦ ?_, ?_⟩
    · rw [idealLsmValueConstInit_terminal]
      exact inCondL2_zero P (F (Fin.last T))
    · simp [idealLsmValueConstInit_terminal]
  | cast t ih =>
    obtain ⟨hV_F, hVhat_F, htend_next⟩ := ih
    have hV_step : InCondL2 P (F t.castSucc) (timePhiValue φ L t.castSucc) := by
      rw [timePhiValue_step]
      exact hφ_markov t ((hL t).add hV_F)
    let X : Ω → ℝ := L t + timePhiValue φ L t.succ
    let Xn : ℕ → Ω → ℝ := fun N ↦ L t + idealLsmValueConstInit P Φ S φ L N t.succ
    let Y : Ω → ℝ := φ t X
    let Yn : ℕ → Ω → ℝ := fun N ↦ φ t (Xn N)
    have hX_F : InCondL2 P (F t.succ) X := (hL t).add hV_F
    have hX_H : InCondL2 P (H t.succ) X := ⟨hX_F.1.mono (hFH t.succ), hX_F.2⟩
    have hXn_F : ∀ N : ℕ, InCondL2 P (F t.succ) (Xn N) := fun N ↦ (hL t).add (hVhat_F N)
    have hX_L2 : MemLp X 2 P := hX_H.2
    have hXn_L2 : ∀ N : ℕ, MemLp (Xn N) 2 P := fun N ↦ (hXn_F N).2
    have hXn_tend : Tendsto (fun N : ℕ ↦ ∫ ω, (Xn N ω - X ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have heq_diff : ∀ N : ℕ,
          (∫ ω, (Xn N ω - X ω) ^ 2 ∂P) =
            ∫ ω, (idealLsmValueConstInit P Φ S φ L N t.succ ω -
              timePhiValue φ L t.succ ω) ^ 2 ∂P := by
        intro N
        congr 1; ext ω
        simp only [X, Xn, Pi.add_apply]
        ring
      simp_rw [heq_diff]
      exact htend_next
    have hYn_tend : Tendsto (fun N : ℕ ↦ ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have hconv_raw := condCostOfCapitalVaR_tendsto_L2 P (hH t.castSucc) (hη t)
        hX_L2 hXn_L2 hXn_tend hα (hcont t)
      convert hconv_raw using 3 with N
      ext ω
      dsimp only [Y, Yn, φ, Pi.sub_apply]
      ring
    by_cases ht0 : t.val = 0
    · have hVhat_step : ∀ N : ℕ,
          InCondL2 P (F t.castSucc) (idealLsmValueConstInit P Φ S φ L N t.castSucc) := by
        intro N
        rw [idealLsmValueConstInit_step]
        simp only [ht0, ↓reduceIte]
        have hconst : idealProjection P (Φ t) (S t.castSucc) 0
            (φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ)) =
            fun _ ↦ ∫ ω', φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ) ω' ∂P := by
          ext ω; exact idealProjection_zero_var _ _ _ ω
        rw [hconst]
        exact ⟨aestronglyMeasurable_const, memLp_const _⟩
      refine ⟨hV_step, hVhat_step, ?_⟩
      have hcast0 : t.castSucc = 0 := Fin.ext (by simp [ht0])
      have hF_bot : F t.castSucc = ⊥ := by rw [hcast0, hF0_bot]
      have hV_bot : InCondL2 P ⊥ (timePhiValue φ L t.castSucc) := hF_bot ▸ hV_step
      obtain ⟨c, hc⟩ := ae_eq_const_of_inCondL2_bot_var hV_bot
      have hc_int : ∫ ω', timePhiValue φ L t.castSucc ω' ∂P = c := by
        rw [integral_congr_ae hc, integral_const]
        simp
      have hV_ae_int :
          timePhiValue φ L t.castSucc =ᵐ[P] fun _ ↦ ∫ ω', timePhiValue φ L t.castSucc ω' ∂P :=
        hc.mono fun ω hω ↦ hω.trans hc_int.symm
      have hbound : ∀ N : ℕ,
          ∫ ω, (idealLsmValueConstInit P Φ S φ L N t.castSucc ω -
              timePhiValue φ L t.castSucc ω) ^ 2 ∂P ≤
            ∫ ω, ((Y - Yn N) ω) ^ 2 ∂P := by
        intro N
        have hYn_L2 : MemLp (Yn N) 2 P := (hφ_markov t (hXn_F N)).2
        have hproj : ∀ ω, idealLsmValueConstInit P Φ S φ L N t.castSucc ω = ∫ ω', Yn N ω' ∂P := by
          intro ω
          rw [idealLsmValueConstInit_step]
          simp only [ht0, ↓reduceIte]
          exact idealProjection_zero_var _ _ _ ω
        have hY_eq : Y = timePhiValue φ L t.castSucc := (timePhiValue_step φ L t).symm
        have hae_sq :
            (fun ω ↦ (idealLsmValueConstInit P Φ S φ L N t.castSucc ω -
                timePhiValue φ L t.castSucc ω) ^ 2) =ᵐ[P]
              fun _ ↦ (∫ ω', (Y ω' - Yn N ω') ∂P) ^ 2 := by
          filter_upwards [hV_ae_int] with ω hω
          rw [hproj ω, hω, ← hY_eq,
            ← integral_sub (hYn_L2.integrable one_le_two)
              ((hY_eq ▸ hV_step.2).integrable one_le_two)]
          have hneg : (∫ ω', (Yn N ω' - Y ω') ∂P) = -∫ ω', (Y ω' - Yn N ω') ∂P := by
            rw [← integral_neg]; congr 1; ext ω'; ring
          rw [hneg, neg_sq]
        rw [integral_congr_ae hae_sq, integral_const]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        have hV_L2 : MemLp Y 2 P := hY_eq ▸ hV_step.2
        simpa only [Pi.sub_apply] using sq_integral_le_integral_sq_var (hV_L2.sub hYn_L2)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hYn_tend
        (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound
    · have ht_ge : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr ht0
      have hVhat_step : ∀ N : ℕ,
          InCondL2 P (F t.castSucc) (idealLsmValueConstInit P Φ S φ L N t.castSucc) := by
        intro N
        rw [idealLsmValueConstInit_step]
        simp only [ht0, ↓reduceIte]
        exact inCondL2_idealProjection_var (Φ t) (S t.castSucc) N _
          (fun j ↦ hbasis_L2 t N j ht_ge)
      refine ⟨hV_step, hVhat_step, ?_⟩
      have hstep_eq : ∀ N : ℕ,
          idealLsmValueConstInit P Φ S φ L N t.castSucc =
            idealProjection P (Φ t) (S t.castSucc) N (Yn N) := by
        intro N
        rw [idealLsmValueConstInit_step]
        simp only [ht0, ↓reduceIte]
        rfl
      have hY_eq : Y = timePhiValue φ L t.castSucc := (timePhiValue_step φ L t).symm
      have hY_in : InCondL2 P (F t.castSucc) Y := hφ_markov t hX_F
      have hYn_L2 : ∀ N : ℕ, MemLp (Yn N) 2 P := fun N ↦ (hφ_markov t (hXn_F N)).2
      change Tendsto (fun N : ℕ ↦
        ∫ ω, (idealLsmValueConstInit P Φ S φ L N t.castSucc ω -
          timePhiValue φ L t.castSucc ω) ^ 2 ∂P) atTop (𝓝 0)
      simp_rw [hstep_eq, ← hY_eq]
      exact tendsto_integral_sq_idealProjection_var_step (Φ t) (S t.castSucc)
        (fun N j ↦ hbasis_L2 t N j ht_ge) (fun N ↦ hgram_pos t N ht_ge)
        (hdense t ht_ge) hY_in hYn_L2 hYn_tend

end VaRLsmBasisConsistency

end Papers.arxiv_2101_10947

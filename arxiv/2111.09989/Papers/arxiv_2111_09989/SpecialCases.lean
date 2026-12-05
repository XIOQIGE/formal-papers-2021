module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989v2,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09989.Models
public import Papers.arxiv_2111_09989.ProbabilisticAO

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous and Heterogeneous Setups, Tandem Sampling, ARE, and Simulation Values

Formalizes the closed-form specializations, sampling-in-tandem analysis, asymptotic relative
efficiency (ARE) formulas, and analytical simulation values for Aristomenis Tsopelakos and
Georgios Fellouris, *Sequential anomaly detection with sampling constraints*
(`arXiv:2111.09989v2`), under standard Lean axioms.

## Main declarations

* **Homogeneous setup (Section 5.7)**: `harmAnomKL_const`, `harmNullKL_const`, `cStar_homog`,
  `cStarSharp_homog`, `homog_table1_ge`, `homog_table1_lt`, `homog_fullSamplingThreshold_eq`,
  `homog_asympEq_eq`, `homog_table2_card_eq_l`, `homog_table2_card_eq_u`,
  `homog_table2_card_eq_zero`, `homog_table2_card_eq_M`, `homog_table2_interior`,
  `homog_fullSamplingThreshold_lt`, `homog_fullSamplingThreshold_eq_M_iff`, `homog_asympEq_lt`,
  `corollary_5_3_under`, `corollary_5_3_all`.
* **Heterogeneous two-tier setup (Section 5.8)**: `heteroKL`, `heteroKL_def`, `heteroKL_apply`,
  `hetero_prefix_card_eq_l`, `hetero_prefix_interior`, `hetero_prefix_card_eq_u`,
  `hetero_fullSamplingThreshold_lt_M`, `hetero_asympEq_card_eq_l_repaired`,
  `hetero_asympEq_interior`, `hetero_asympEq_card_eq_u`.
* **Sampling in tandem and ARE (Section 6.1)**: `tandemRule`, `tandemRule_apply`,
  `tandemRule_zero`, `card_tandemRule`, `isSamplingRule_tandemRule`,
  `satisfiesCondSamplingConstraint_tandemRule`, `satisfiesSamplingConstraint_tandemRule`,
  `sampleCount_tandemRule`, `sampleCount_tandemRule_cycle`, `abs_sampleFreq_tandemRule_sub_le`,
  `summable_tandemRule_freq_dev`, `tandemRule_asymptoticallyOptimal_under`,
  `tandemRule_asymptoticallyOptimal_all`, `asympRelEff`, `asympRelEff_def`,
  `tendsto_asympRelEff`, `asympRelEff_homog_eq_ge`, `asympRelEff_homog_eq_lt`,
  `asympRelEff_homog_lt`, `asympRelEff_hetero`.
* **Simulation study analytical values (Section 7)**: `gaussianLocationProblem_homog_kl`,
  `gaussianLocationProblem_twoTier_kl`, `simHomogProblem_tandem_asymptoticallyOptimal`,
  `simHomogProblem_ARE_card_eq_one`, `simHomogProblem_ARE_interior`,
  `simHomogProblem_ARE_card_eq_six`, `simHeteroProblem_ARE_card_eq_one`,
  `simHeteroProblem_ARE_interior`, `simHeteroProblem_ARE_card_eq_six`.

## Source correspondence

* `arxiv.tex`:
  - Section 5.7 (`\label{subsec:homogeneous}`, lines 829–941): equation `(46)`, Table 1,
    equations `(48)`–`(51)`, Corollary 5.3, Table 2.
  - Section 5.8 (`\label{subsec:heterogeneous}`, lines 948–984): equations `(52)`–`(55)`.
  - Section 6.1 (`\label{subsec:tandem}`, lines 1014–1055): tandem sampling and `(56)`–`(60)`.
  - Section 7 (`\label{sec:simulations}`, lines 1114–1192): `(66)`–`(67)` and analytical AREs.

## Formalization Notes

* In Section 5.8 equation `(53)` (`\label{ao_lu22}`, `arxiv.tex:961`), for `|A| = l < M / 2` and
  `A = {1, ..., l}`, source `l + 1` belongs to `Aᶜ` and has `J_{l+1} = I`, so `J_A^* = I`, not
  `I / φ`. The leading denominator in `(53)` is therefore `I` (`hetero_asympEq_card_eq_l_repaired`).
  The ARE formula `(60)` is unaffected because the KL scale cancels in `𝒥_A(M) / 𝒥_A(K)`.
-/

public section

namespace Papers.arxiv_2111_09989

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Shared algebraic and filter helpers -/

section Helpers

private lemma min_div_one_eq_inv_max {K D : ℝ} (hK : 0 < K) (hD : 0 < D) :
    min (K / D) 1 = (max (D / K) 1)⁻¹ := by
  rcases le_total K D with h | h
  · rw [min_eq_left ((div_le_one hD).mpr h), max_eq_left ((one_le_div hK).mpr h), inv_div]
  · rw [min_eq_right ((one_le_div hD).mpr h), max_eq_right ((div_le_one hK).mpr h), inv_one]

private lemma mul_min_div_one_eq_div_max {M K D : ℝ} (hK : 0 < K) (hD : 0 < D) :
    (M / K) * min (K / D) 1 = M / max D K := by
  rcases le_total K D with h | h
  · rw [min_eq_left ((div_le_one hD).mpr h), max_eq_left h]; field_simp [hK.ne', hD.ne']
  · rw [min_eq_right ((one_le_div hD).mpr h), max_eq_right h, mul_one]

private lemma max_sub_div_eq {K a : ℝ} (hK : 0 < K) :
    max (K - a) 0 / K = max (1 - a / K) 0 := by
  rcases le_total a K with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr ((div_le_one hK).mpr h))]
    field_simp [hK.ne']
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr ((one_le_div hK).mpr h)),
      zero_div]

private lemma card_add_card_compl_real {M : ℕ} (A : Finset (Fin M)) :
    (A.card : ℝ) + (Aᶜ.card : ℝ) = (M : ℝ) := by
  have hle : A.card ≤ M := by simpa using Finset.card_le_univ A
  rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle]; ring

private lemma asympEq_div_const_one {d : ℝ} (hd : d ≠ 0) :
    AsympEq (fun p : ℝ × ℝ ↦ |Real.log p.2| / d) (fun p : ℝ × ℝ ↦ |Real.log p.1| / d)
      (asympFilter 1) := by
  have h1 : Tendsto (fun p : ℝ × ℝ ↦ |Real.log p.1| / |Real.log p.2|) (asympFilter 1) (𝓝 1) :=
    tendsto_comap.mono_left inf_le_right
  have h2 : Tendsto (fun p : ℝ × ℝ ↦ |Real.log p.2| / |Real.log p.1|) (asympFilter 1) (𝓝 1) := by
    simpa only [inv_one] using (h1.inv₀ one_ne_zero).congr fun p ↦ inv_div _ _
  rw [asympEq_def]
  exact h2.congr fun p ↦ (div_div_div_cancel_right₀ hd _ _).symm

private lemma asympEq_of_asympDenomSharp_min {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) {A : Finset (Fin prob.M)}
    {I₀ Q K : ℝ} (hlu : prob.l < prob.u) (hI0 : 0 < I₀) (hK : 0 < K) (hQ : 0 < Q)
    (hd : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A 1 K = min (K / Q) 1 * I₀)
    (hopt : AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A 1 K)
      (asympRateFilter prob.l prob.u 1)) :
    AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ (|Real.log p.1| / I₀) * max (Q / K) 1) (asympFilter 1) := by
  have hnum : ∀ p : ℝ × ℝ, asympNumer prob.l prob.u p.1 p.2 = |Real.log p.2| := fun p ↦ by
    rw [asympNumer_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne]
  rw [asympRateFilter_of_ne hlu.ne] at hopt
  simp_rw [hnum, hd] at hopt
  have hd_pos : 0 < min (K / Q) 1 * I₀ := mul_pos (lt_min (div_pos hK hQ) one_pos) hI0
  have hfn : (fun p : ℝ × ℝ ↦ |Real.log p.1| / (min (K / Q) 1 * I₀)) =
      fun p : ℝ × ℝ ↦ (|Real.log p.1| / I₀) * max (Q / K) 1 := funext fun p ↦ by
    rw [min_div_one_eq_inv_max hK hQ]
    have hmax : (0 : ℝ) < max (Q / K) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    field_simp [hI0.ne', hmax.ne']
  exact hopt.trans (hfn ▸ asympEq_div_const_one hd_pos.ne')

private lemma eventually_asympNumer_pos' (l u : ℕ) (r : ℝ) :
    ∀ᶠ p : ℝ × ℝ in asympRateFilter l u r, 0 < asympNumer l u p.1 p.2 := by
  have h1 : ∀ᶠ p : ℝ × ℝ in arbitraryAsympFilter, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    tendsto_fst (Ioo_mem_nhdsGT zero_lt_one)
  have h2 : ∀ᶠ p : ℝ × ℝ in arbitraryAsympFilter, p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    tendsto_snd (Ioo_mem_nhdsGT zero_lt_one)
  have hle : asympRateFilter l u r ≤ arbitraryAsympFilter := by
    rw [asympRateFilter_def]; split_ifs
    · exact le_rfl
    · exact asympFilter_le_arbitraryAsympFilter r
  filter_upwards [(h1.and h2).filter_mono hle] with p ⟨hp1, hp2⟩
  rw [asympNumer_def]; split_ifs
  · exact abs_pos.mpr (Real.log_neg (lt_min hp1.1 hp2.1) ((min_le_left _ _).trans_lt hp1.2)).ne
  · exact abs_pos.mpr (Real.log_neg hp2.1 hp2.2).ne

private lemma sharp_of_card_eq_l_r1 {M l u : ℕ} {I J : Fin M → ℝ} {A : Finset (Fin M)}
    {Q I₀ K : ℝ} (hlu : l < u) (hAl : A.card = l) (hKc : nullBudget J A = Q)
    (hJa : minNullKL J A = I₀) (hQpos : 0 < Q) (hQle : Q ≤ (M : ℝ)) :
    xOptSharp l u I J A 1 K = 0 ∧ yOptSharp l u I J A 1 K = min (K / Q) 1 ∧
      asympDenomSharp l u I J A 1 K = min (K / Q) 1 * I₀ ∧
      fullSamplingThresholdSharp l u I J A 1 = Q := by
  have hx : ∀ t, xOptSharp l u I J A 1 t = 0 := fun _ ↦ by
    rw [xOptSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd hAl h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr le_rfl) h]
  have hy : ∀ t, yOptSharp l u I J A 1 t = min (t / Q) 1 := fun _ ↦ by
    rw [yOptSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd hAl h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr le_rfl) h, hKc]
  refine ⟨hx K, hy K, ?_, ?_⟩
  · rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd hAl h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr le_rfl) h, hy K, hJa]
  · rw [fullSamplingThresholdSharp_def, hx M, hy M,
      min_eq_right ((one_le_div hQpos).mpr hQle), hKc]; ring

private lemma sharp_of_card_eq_u_r1 {M l u : ℕ} {I J : Fin M → ℝ} {A : Finset (Fin M)}
    {Q I₀ K : ℝ} (hlu : l < u) (hAu : A.card = u) (hKa : anomBudget I A = Q)
    (hIa : minAnomKL I A = I₀) (hQpos : 0 < Q) (hQle : Q ≤ (M : ℝ)) :
    xOptSharp l u I J A 1 K = min (K / Q) 1 ∧ yOptSharp l u I J A 1 K = 0 ∧
      asympDenomSharp l u I J A 1 K = min (K / Q) 1 * I₀ ∧
      fullSamplingThresholdSharp l u I J A 1 = Q := by
  have hx : ∀ t, xOptSharp l u I J A 1 t = min (t / Q) 1 := fun _ ↦ by
    rw [xOptSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd hAu h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr le_rfl) h, hKa]
  have hy : ∀ t, yOptSharp l u I J A 1 t = 0 := fun _ ↦ by
    rw [yOptSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd hAu h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr le_rfl) h]
  refine ⟨hx K, hy K, ?_, ?_⟩
  · rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd hAu h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr le_rfl) h, hx K, hIa, div_one]
  · rw [fullSamplingThresholdSharp_def, hx M, hy M,
      min_eq_right ((one_le_div hQpos).mpr hQle), hKa]; ring

end Helpers

/-! ### Homogeneous setup (`I_i = I₀`, `J_i = J₀`) -/

section Homogeneous

variable {M l u : ℕ} {I₀ J₀ r K : ℝ}

/-- On a nonempty subset `A`, `harmAnomKL` of a nonzero constant function equals that constant. -/
theorem harmAnomKL_const {c : ℝ} (hc : c ≠ 0) {A : Finset (Fin M)} (hA : A.Nonempty) :
    harmAnomKL (fun _ ↦ c) A = c := by
  rw [harmAnomKL_def, Finset.sum_const, nsmul_eq_mul]
  field_simp [hc, Nat.cast_ne_zero.mpr hA.card_pos.ne']

/-- On a subset `A` with nonempty complement, `harmNullKL` of a nonzero constant function equals
that constant. -/
theorem harmNullKL_const {c : ℝ} (hc : c ≠ 0) {A : Finset (Fin M)} (hAc : Aᶜ.Nonempty) :
    harmNullKL (fun _ ↦ c) A = c := by
  rw [harmNullKL_def]; exact harmAnomKL_const hc hAc

/-- In the homogeneous setup, `cStar` assigns `xOpt` to anomalous sources and `yOpt` to
non-anomalous sources. -/
theorem cStar_homog (hI : I₀ ≠ 0) (hJ : J₀ ≠ 0) (A : Finset (Fin M)) (i : Fin M) :
    cStar l u (fun _ ↦ I₀) (fun _ ↦ J₀) A r K i =
      if i ∈ A then xOpt l u (fun _ ↦ I₀) (fun _ ↦ J₀) A r K
      else yOpt l u (fun _ ↦ I₀) (fun _ ↦ J₀) A r K := by
  by_cases hi : i ∈ A
  · rw [cStar_of_mem _ _ _ _ hi, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      minAnomKL_const I₀ ⟨i, hi⟩, mul_div_cancel_right₀ _ hI]
  · rw [cStar_of_notMem _ _ _ _ hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      minNullKL_const J₀ ⟨i, Finset.mem_compl.mpr hi⟩, mul_div_cancel_right₀ _ hJ]

/-- In the homogeneous setup, `cStarSharp` assigns `xOptSharp` to anomalous sources and
`yOptSharp` to non-anomalous sources. -/
theorem cStarSharp_homog (hI : I₀ ≠ 0) (hJ : J₀ ≠ 0) (A : Finset (Fin M)) (i : Fin M) :
    cStarSharp l u (fun _ ↦ I₀) (fun _ ↦ J₀) A r K i =
      if i ∈ A then xOptSharp l u (fun _ ↦ I₀) (fun _ ↦ J₀) A r K
      else yOptSharp l u (fun _ ↦ I₀) (fun _ ↦ J₀) A r K := by
  by_cases hi : i ∈ A
  · rw [cStarSharp_of_mem _ _ _ _ hi, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      minAnomKL_const I₀ ⟨i, hi⟩, mul_div_cancel_right₀ _ hI]
  · rw [cStarSharp_of_notMem _ _ _ _ hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      minNullKL_const J₀ ⟨i, Finset.mem_compl.mpr hi⟩, mul_div_cancel_right₀ _ hJ]

private lemma homog_eq_summaries (hl0 : 0 < l) (hlM : l < M) {A : Finset (Fin M)} (hA : A.card = l)
    (hI : 0 < I₀) (hJ : 0 < J₀) :
    minAnomKL (fun _ ↦ I₀) A = I₀ ∧ minNullKL (fun _ ↦ J₀) A = J₀ ∧
      anomBudget (fun _ ↦ I₀) A = (l : ℝ) ∧ nullBudget (fun _ ↦ J₀) A = ((M - l : ℕ) : ℝ) ∧
      klRatio (fun _ ↦ I₀) (fun _ ↦ J₀) A = I₀ / J₀ := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAc_card : Aᶜ.card = M - l := by rw [Finset.card_compl, Fintype.card_fin, hA]
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨minAnomKL_const I₀ hAne, minNullKL_const J₀ hAc, by rw [anomBudget_const hI.ne' hAne, hA],
    by rw [nullBudget_const hJ.ne' hAc, hAc_card], klRatio_const I₀ J₀ hAne hAc⟩

/-- Homogeneous setup with known number of anomalies (`l = u`) in the regime
`J₀ * l ≤ (M - l) * I₀`: closed forms for `xOptSharp`, `yOptSharp`, `xOpt`, and `yOpt`. -/
theorem homog_table1_ge (hl0 : 0 < l) (hlM : l < M) {A : Finset (Fin M)} (hA : A.card = l)
    (hI : 0 < I₀) (hJ : 0 < J₀) (hreg : J₀ * (l : ℝ) ≤ ((M - l : ℕ) : ℝ) * I₀)
    (hKM : K ≤ (M : ℝ)) :
    xOptSharp l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K = min (K / (l : ℝ)) 1 ∧
      yOptSharp l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K = max (K - (l : ℝ)) 0 / ((M - l : ℕ) : ℝ) ∧
      xOpt l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K = min (K / (l : ℝ)) 1 ∧
      yOpt l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K = max (K - (l : ℝ)) 0 / ((M - l : ℕ) : ℝ) := by
  obtain ⟨_, _, hKa, hKc, hθ⟩ := homog_eq_summaries hl0 hlM hA hI hJ
  have hslope : anomBudget (fun _ ↦ I₀) A ≤
      klRatio (fun _ ↦ I₀) (fun _ ↦ J₀) A * nullBudget (fun _ ↦ J₀) A := by
    rw [hKa, hKc, hθ, div_mul_eq_mul_div, le_div_iff₀ hJ]; linarith
  have hyle : max (K - (l : ℝ)) 0 / ((M - l : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega)), Nat.cast_sub hlM.le]
    exact max_le (by linarith) (by linarith [Nat.cast_le (α := ℝ).mpr hlM.le])
  have hx : xOpt l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K = min (K / (l : ℝ)) 1 := by
    rw [xOpt_eq_of_eq_le rfl hslope, hKa]
  have hy : yOpt l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K =
      max (K - (l : ℝ)) 0 / ((M - l : ℕ) : ℝ) := by
    rw [yOpt_eq_of_eq_le rfl hslope, hKa, hKc, min_eq_left hyle]
  exact ⟨(xOptSharp_eq_xOpt_of_eq rfl).trans hx, (yOptSharp_eq_yOpt_of_eq rfl).trans hy, hx, hy⟩

/-- Homogeneous setup with known number of anomalies (`l = u`) in the regime
`(M - l) * I₀ < J₀ * l`: closed forms for `xOptSharp`, `yOptSharp`, `xOpt`, and `yOpt`. -/
theorem homog_table1_lt (hl0 : 0 < l) (hlM : l < M) {A : Finset (Fin M)} (hA : A.card = l)
    (hI : 0 < I₀) (hJ : 0 < J₀) (hreg : ((M - l : ℕ) : ℝ) * I₀ < J₀ * (l : ℝ))
    (hKM : K ≤ (M : ℝ)) :
    xOptSharp l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K =
        max (K - ((M - l : ℕ) : ℝ)) 0 / (l : ℝ) ∧
      yOptSharp l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K = min (K / ((M - l : ℕ) : ℝ)) 1 ∧
      xOpt l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K =
        max (K - ((M - l : ℕ) : ℝ)) 0 / (l : ℝ) ∧
      yOpt l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K = min (K / ((M - l : ℕ) : ℝ)) 1 := by
  obtain ⟨_, _, hKa, hKc, hθ⟩ := homog_eq_summaries hl0 hlM hA hI hJ
  have hslope : klRatio (fun _ ↦ I₀) (fun _ ↦ J₀) A * nullBudget (fun _ ↦ J₀) A <
      anomBudget (fun _ ↦ I₀) A := by
    rw [hKa, hKc, hθ, div_mul_eq_mul_div, div_lt_iff₀ hJ]; linarith
  have hxle : max (K - ((M - l : ℕ) : ℝ)) 0 / (l : ℝ) ≤ 1 := by
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl0
    rw [div_le_one hl_pos, Nat.cast_sub hlM.le]; exact max_le (by linarith) hl_pos.le
  have hx : xOpt l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K =
      max (K - ((M - l : ℕ) : ℝ)) 0 / (l : ℝ) := by
    rw [xOpt_eq_of_eq_gt rfl hslope, hKa, hKc, min_eq_left hxle]
  have hy : yOpt l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K = min (K / ((M - l : ℕ) : ℝ)) 1 := by
    rw [yOpt_eq_of_eq_gt rfl hslope, hKc]
  exact ⟨(xOptSharp_eq_xOpt_of_eq rfl).trans hx, (yOptSharp_eq_yOpt_of_eq rfl).trans hy, hx, hy⟩

private lemma homog_eq_xy_M (hl0 : 0 < l) (hlM : l < M) {A : Finset (Fin M)} (hA : A.card = l)
    (hI : 0 < I₀) (hJ : 0 < J₀) :
    xOpt l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r M = 1 ∧
      yOpt l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r M = 1 := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl0
  have hMl_pos : (0 : ℝ) < ((M - l : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (M : ℝ) - (l : ℝ) = ((M - l : ℕ) : ℝ) := (Nat.cast_sub hlM.le).symm
  rcases le_or_gt (J₀ * (l : ℝ)) (((M - l : ℕ) : ℝ) * I₀) with hreg | hreg
  · obtain ⟨_, _, hx, hy⟩ := homog_table1_ge (r := r) hl0 hlM hA hI hJ hreg le_rfl
    refine ⟨hx.trans (min_eq_right ((one_le_div hl_pos).mpr (Nat.cast_le.mpr hlM.le))), ?_⟩
    rw [hy, hsub, max_eq_left hMl_pos.le, div_self hMl_pos.ne']
  · obtain ⟨_, _, hx, hy⟩ := homog_table1_lt (r := r) hl0 hlM hA hI hJ hreg le_rfl
    refine ⟨?_, hy.trans (min_eq_right ((one_le_div hMl_pos).mpr (by rw [← hsub]; linarith)))⟩
    rw [hx, ← hsub, sub_sub_cancel, max_eq_left hl_pos.le, div_self hl_pos.ne']

/-- In the homogeneous setup with known number of anomalies (`l = u`), `Q_A = M` for every
admissible subset `A`. -/
theorem homog_fullSamplingThreshold_eq (hl0 : 0 < l) (hlM : l < M) {A : Finset (Fin M)}
    (hA : A.card = l) (hI : 0 < I₀) (hJ : 0 < J₀) :
    fullSamplingThresholdSharp l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r = (M : ℝ) ∧
      fullSamplingThreshold l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r = (M : ℝ) := by
  obtain ⟨_, _, hKa, hKc, _⟩ := homog_eq_summaries hl0 hlM hA hI hJ
  obtain ⟨hxM, hyM⟩ := homog_eq_xy_M (r := r) hl0 hlM hA hI hJ
  have hQ : fullSamplingThreshold l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r = (M : ℝ) := by
    rw [fullSamplingThreshold_def, hxM, hyM, hKa, hKc, Nat.cast_sub hlM.le]; ring
  exact ⟨by rw [fullSamplingThresholdSharp_def, xOptSharp_eq_xOpt_of_eq rfl,
    yOptSharp_eq_yOpt_of_eq rfl, ← fullSamplingThreshold_def, hQ], hQ⟩

/-- In the homogeneous setup with `l = u` and `0 < K`, the optimal expected stopping time satisfies
`𝒥_A(α, β, K) ~ |log(min α β)| / (x * I₀ + y * J₀)`. -/
theorem homog_asympEq_eq {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (hlu : prob.l = prob.u)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hI : ∀ i, prob.anomKL i = I₀)
    (hJ : ∀ i, prob.nullKL i = J₀) (hK : 0 < K) :
    AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ |Real.log (min p.1 p.2)| /
        (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * I₀ +
          yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * J₀))
      arbitraryAsympFilter := by
  obtain ⟨hl0, hlM⟩ := prob.hl_eq hlu
  have hAne : A.Nonempty := Finset.card_pos.mp (by have := hA.1; omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by
    have := hA.2; rw [Finset.card_compl, Fintype.card_fin]; omega)
  have hIa : minAnomKL prob.anomKL A = I₀ := by
    rw [show prob.anomKL = fun _ ↦ I₀ from funext hI]; exact minAnomKL_const I₀ hAne
  have hJa : minNullKL prob.nullKL A = J₀ := by
    rw [show prob.nullKL = fun _ ↦ J₀ from funext hJ]; exact minNullKL_const J₀ hAc
  have hopt := optimalExpectedTime_asympEq_sharp prob S hA (r := 1) one_pos hK
  have hx1 : xOpt prob.l prob.u prob.anomKL prob.nullKL A 1 K =
      xOpt prob.l prob.u prob.anomKL prob.nullKL A r K := by
    simp only [xOpt_def, hlu, ↓reduceIte]
  have hy1 : yOpt prob.l prob.u prob.anomKL prob.nullKL A 1 K =
      yOpt prob.l prob.u prob.anomKL prob.nullKL A r K := by
    simp only [yOpt_def, hlu, ↓reduceIte]
  rw [asympRateFilter_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h] at hopt
  simpa only [asympNumer_def, asympDenomSharp_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h,
    xOptSharp_eq_xOpt_of_eq hlu, yOptSharp_eq_yOpt_of_eq hlu, hx1, hy1, hIa, hJa] using hopt

/-- Symmetric homogeneous setup (`l < u`, `r = 1`, `I_i = J_j = I₀`), lower boundary column
`|A| = l` (covering both `l = 0` and `0 < l`). -/
theorem homog_table2_card_eq_l (hlu : l < u) (huM : u ≤ M) {A : Finset (Fin M)} (hAl : A.card = l)
    (hI : 0 < I₀) :
    xOptSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = 0 ∧
      yOptSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = min (K / ((M - l : ℕ) : ℝ)) 1 ∧
      xOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = 0 ∧
      yOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = min (K / ((M - l : ℕ) : ℝ)) 1 ∧
      asympDenomSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K =
        min (K / ((M - l : ℕ) : ℝ)) 1 * I₀ ∧
      fullSamplingThresholdSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 = ((M - l : ℕ) : ℝ) := by
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  have hKc : nullBudget (fun _ ↦ I₀) A = ((M - l : ℕ) : ℝ) := by
    rw [nullBudget_const hI.ne' hAc, Finset.card_compl, Fintype.card_fin, hAl]
  obtain ⟨hxS, hyS, hd, hQ⟩ := sharp_of_card_eq_l_r1 (I := fun _ ↦ I₀) (K := K) hlu hAl hKc
    (minNullKL_const I₀ hAc) (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.sub_le M l))
  exact ⟨hxS, hyS, xOpt_eq_of_card_eq_l_le hlu hAl (Or.inr le_rfl),
    by rw [yOpt_eq_of_card_eq_l_le hlu hAl (Or.inr le_rfl), hKc], hd, hQ⟩

/-- Symmetric homogeneous setup (`l < u`, `r = 1`, `I_i = J_j = I₀`), upper boundary column
`|A| = u` (covering both `u < M` and `u = M`). -/
theorem homog_table2_card_eq_u (hlu : l < u) (huM : u ≤ M) {A : Finset (Fin M)} (hAu : A.card = u)
    (hI : 0 < I₀) :
    xOptSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = min (K / (u : ℝ)) 1 ∧
      yOptSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = 0 ∧
      xOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = min (K / (u : ℝ)) 1 ∧
      yOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = 0 ∧
      asympDenomSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = min (K / (u : ℝ)) 1 * I₀ ∧
      fullSamplingThresholdSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 = (u : ℝ) := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hKa : anomBudget (fun _ ↦ I₀) A = (u : ℝ) := by rw [anomBudget_const hI.ne' hAne, hAu]
  obtain ⟨hxS, hyS, hd, hQ⟩ := sharp_of_card_eq_u_r1 (J := fun _ ↦ I₀) (K := K) hlu hAu hKa
    (minAnomKL_const I₀ hAne) (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr huM)
  exact ⟨hxS, hyS, by rw [xOpt_eq_of_card_eq_u_ge hlu hAu (Or.inr le_rfl), hKa],
    yOpt_eq_of_card_eq_u_ge hlu hAu (Or.inr le_rfl), hd, hQ⟩

/-- Symmetric homogeneous setup (`l < u`, `r = 1`, `I_i = J_j = I₀`), column `|A| = l = 0`. -/
theorem homog_table2_card_eq_zero (hlu : l < u) (huM : u ≤ M) (hl0 : l = 0)
    {A : Finset (Fin M)} (hA : A.card = 0) (hI : 0 < I₀) (hKM : K ≤ (M : ℝ)) :
    xOptSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = 0 ∧
      yOptSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = K / (M : ℝ) ∧
      xOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = 0 ∧
      yOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = K / (M : ℝ) ∧
      asympDenomSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = (K / (M : ℝ)) * I₀ ∧
      fullSamplingThresholdSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 = (M : ℝ) := by
  have hmin : min (K / (M : ℝ)) 1 = K / (M : ℝ) :=
    min_eq_left ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr hKM)
  simpa [hl0, hmin] using homog_table2_card_eq_l hlu huM (hA.trans hl0.symm) hI (K := K)

/-- Symmetric homogeneous setup (`l < u`, `r = 1`, `I_i = J_j = I₀`), column `|A| = u = M`. -/
theorem homog_table2_card_eq_M (hlu : l < u) (huM : u = M) {A : Finset (Fin M)} (hA : A.card = M)
    (hI : 0 < I₀) (hKM : K ≤ (M : ℝ)) :
    xOptSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = K / (M : ℝ) ∧
      yOptSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = 0 ∧
      xOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = K / (M : ℝ) ∧
      yOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = 0 ∧
      asympDenomSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = (K / (M : ℝ)) * I₀ ∧
      fullSamplingThresholdSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 = (M : ℝ) := by
  have hmin : min (K / (M : ℝ)) 1 = K / (M : ℝ) :=
    min_eq_left ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr hKM)
  simpa [huM, hmin] using homog_table2_card_eq_u hlu huM.le (hA.trans huM.symm) hI (K := K)

/-- Symmetric homogeneous setup (`l < u`, `r = 1`, `I_i = J_j = I₀`), interior column
`l < |A| < u`. -/
theorem homog_table2_interior (huM : u ≤ M) {A : Finset (Fin M)} (hlA : l < A.card)
    (hAu : A.card < u) (hI : 0 < I₀) (hKM : K ≤ (M : ℝ)) :
    xOptSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = K / (M : ℝ) ∧
      yOptSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = K / (M : ℝ) ∧
      xOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = K / (M : ℝ) ∧
      yOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = K / (M : ℝ) ∧
      asympDenomSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K = (K / (M : ℝ)) * I₀ ∧
      fullSamplingThresholdSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 = (M : ℝ) := by
  have hlu : l < u := hlA.trans hAu
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  have hKa := anomBudget_const (M := M) hI.ne' hAne
  have hKc := nullBudget_const (M := M) hI.ne' hAc
  have hθ : klRatio (fun _ ↦ I₀) (fun _ ↦ I₀) A = 1 := by
    rw [klRatio_const I₀ I₀ hAne hAc, div_self hI.ne']
  have hsum := card_add_card_compl_real A
  have hx_all : ∀ t, xOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 t = min (t / (M : ℝ)) 1 := fun _ ↦ by
    rw [xOpt_eq_of_lt_lt hlu hlA hAu, hKa, hKc, hθ, div_one, one_mul, hsum, min_assoc, min_self]
  have hy_all : ∀ t, yOpt l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 t = min (t / (M : ℝ)) 1 := fun _ ↦ by
    rw [yOpt_eq_of_lt_lt hlu hlA hAu, hKa, hKc, hθ, div_one, one_mul, add_comm, hsum, min_assoc,
      min_self]
  have hmin : min (K / (M : ℝ)) 1 = K / (M : ℝ) := min_eq_left ((div_le_one hMpos).mpr hKM)
  have hxS := fun t : ℝ ↦ xOptSharp_eq_xOpt_of_lt_lt (I := fun _ ↦ I₀) (J := fun _ ↦ I₀)
    (A := A) (r := 1) (K := t) hlu hlA hAu
  have hyS := fun t : ℝ ↦ yOptSharp_eq_yOpt_of_lt_lt (I := fun _ ↦ I₀) (J := fun _ ↦ I₀)
    (A := A) (r := 1) (K := t) hlu hlA hAu
  refine ⟨(hxS K).trans ((hx_all K).trans hmin), (hyS K).trans ((hy_all K).trans hmin),
    (hx_all K).trans hmin, (hy_all K).trans hmin, ?_, ?_⟩
  · rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlA, hAu⟩ h, hyS K, hy_all K, hmin,
      minNullKL_const I₀ hAc]
  · rw [fullSamplingThresholdSharp_def, hxS M, hyS M, hx_all M, hy_all M, div_self hMpos.ne',
      min_self, hKa, hKc]; linarith

/-- Closed-form full-sampling threshold `Q_A` in the symmetric homogeneous setup (`l < u`, `r = 1`,
`I_i = J_j = I₀`). -/
theorem homog_fullSamplingThreshold_lt (hlu : l < u) (huM : u ≤ M) {A : Finset (Fin M)}
    (hlA : l ≤ A.card) (hAu : A.card ≤ u) (hI : 0 < I₀) :
    fullSamplingThresholdSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 =
      if A.card = l then ((M - l : ℕ) : ℝ)
      else if A.card = u then (u : ℝ)
      else (M : ℝ) := by
  by_cases hAl : A.card = l
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hAl h]
    exact (homog_table2_card_eq_l hlu huM hAl hI (K := M)).2.2.2.2.2
  · by_cases hAu' : A.card = u
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAl, ite_eq_left_iff.mpr fun h ↦ absurd hAu' h]
      exact (homog_table2_card_eq_u hlu huM hAu' hI (K := M)).2.2.2.2.2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAl, ite_eq_right_iff.mpr fun h ↦ absurd h hAu']
      exact (homog_table2_interior huM (by omega) (by omega) hI le_rfl).2.2.2.2.2

/-- In the symmetric homogeneous setup (`l < u`, `r = 1`, `I_i = J_j = I₀`), `Q_A = M` holds if and
only if `l < |A| < u`, or `|A| = l = 0`, or `|A| = u = M`. -/
theorem homog_fullSamplingThreshold_eq_M_iff (hlu : l < u) (huM : u ≤ M) {A : Finset (Fin M)}
    (hlA : l ≤ A.card) (hAu : A.card ≤ u) (hI : 0 < I₀) :
    fullSamplingThresholdSharp l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 = (M : ℝ) ↔
      (l < A.card ∧ A.card < u) ∨ (A.card = l ∧ l = 0) ∨ (A.card = u ∧ u = M) := by
  rw [homog_fullSamplingThreshold_lt hlu huM hlA hAu hI]
  split_ifs with hAl hAu'
  · refine ⟨fun h ↦ Or.inr (Or.inl ⟨hAl, by have := Nat.cast_injective h; omega⟩), ?_⟩
    rintro (⟨_, _⟩ | ⟨_, hl0⟩ | ⟨_, _⟩) <;> [omega; simp [hl0]; omega]
  · refine ⟨fun h ↦ Or.inr (Or.inr ⟨hAu', Nat.cast_injective h⟩), ?_⟩
    rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, huM'⟩) <;> [omega; omega; simp [huM']]
  · exact ⟨fun _ ↦ Or.inl ⟨by omega, by omega⟩, fun _ ↦ rfl⟩

/-- Optimal first-order asymptotics in the symmetric homogeneous setup (`l < u`, `r = 1`,
`I_i = J_j = I₀`, `0 < K ≤ M`), expressed in terms of `|log α|`. -/
theorem homog_asympEq_lt {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (hlu : prob.l < prob.u)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hI : ∀ i, prob.anomKL i = I₀)
    (hJ : ∀ i, prob.nullKL i = I₀) (hI0 : 0 < I₀) (hK : 0 < K) (hKM : K ≤ (prob.M : ℝ)) :
    AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ (|Real.log p.1| / I₀) *
        if A.card = prob.l then max (((prob.M - prob.l : ℕ) : ℝ) / K) 1
        else if A.card = prob.u then max ((prob.u : ℝ) / K) 1
        else (prob.M : ℝ) / K)
      (asympFilter 1) := by
  have hopt := optimalExpectedTime_asympEq_sharp prob S hA (r := 1) one_pos hK
  have hIeq : prob.anomKL = fun _ ↦ I₀ := funext hI
  have hJeq : prob.nullKL = fun _ ↦ I₀ := funext hJ
  by_cases hAl : A.card = prob.l
  · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hAl h]
    exact asympEq_of_asympDenomSharp_min prob S hlu hI0 hK
      (Nat.cast_pos.mpr (by have := prob.hu_le; omega))
      (by rw [hIeq, hJeq]; exact (homog_table2_card_eq_l hlu prob.hu_le hAl hI0).2.2.2.2.1) hopt
  · by_cases hAu : A.card = prob.u
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAl, ite_eq_left_iff.mpr fun h ↦ absurd hAu h]
      exact asympEq_of_asympDenomSharp_min prob S hlu hI0 hK (Nat.cast_pos.mpr (by omega))
        (by rw [hIeq, hJeq]; exact (homog_table2_card_eq_u hlu prob.hu_le hAu hI0).2.2.2.2.1) hopt
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAl, ite_eq_right_iff.mpr fun h ↦ absurd h hAu]
      have hMpos : (0 : ℝ) < (prob.M : ℝ) := Nat.cast_pos.mpr prob.pos_M
      simpa only [max_eq_left ((one_le_div hK).mpr hKM)] using
        asympEq_of_asympDenomSharp_min prob S hlu hI0 hK hMpos
          (by rw [hIeq, hJeq, min_eq_left ((div_le_one hMpos).mpr hKM)]
              exact (homog_table2_interior prob.hu_le (by have := hA.1; omega)
                (by have := hA.2; omega) hI0 hKM).2.2.2.2.1) hopt

/-- Uniform-frequency asymptotic optimality criterion under `P_A`: in the symmetric homogeneous
setup (`l < u`, `r = 1`, `I_i = J_j = I₀`), if `R` satisfies the sampling constraint for `T^R` and
deviations `|π_i^R(n) - K / M| > ε` have summable `P_A`-probabilities for every `i` and `ε > 0`,
then `T^R` is asymptotically optimal under `P_A` whenever `l < |A| < u`, `|A| = l = 0`, or
`|A| = u = M`. -/
theorem corollary_5_3_under {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R) (hlu : prob.l < prob.u)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hI : ∀ i, prob.anomKL i = I₀)
    (hJ : ∀ i, prob.nullKL i = I₀) (hI0 : 0 < I₀) (hK : 0 < K) (hKM : K ≤ (prob.M : ℝ))
    (hcase : (prob.l < A.card ∧ A.card < prob.u) ∨ (A.card = prob.l ∧ prob.l = 0) ∨
      (A.card = prob.u ∧ prob.u = prob.M))
    (hsamp : ∀ᶠ p in asympFilter 1,
      SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) K)
    (hdev : ∀ i : Fin prob.M, ∀ ε > (0 : ℝ),
      Summable (fun n ↦ (S.meas A).real {ω | |sampleFreq R i n ω - K / (prob.M : ℝ)| > ε})) :
    IsAsymptoticallyOptimalUnder prob S (paperStoppingRule prob S R) K 1 A := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hcstar : ∀ i : Fin prob.M,
      cStarSharp prob.l prob.u prob.anomKL prob.nullKL A 1 K i = K / (prob.M : ℝ) := fun i ↦ by
    rw [show prob.anomKL = fun _ ↦ I₀ from funext hI, show prob.nullKL = fun _ ↦ I₀ from funext hJ,
      cStarSharp_homog hI0.ne' hI0.ne']
    rcases hcase with ⟨hlA, hAu⟩ | ⟨hAl, hl0⟩ | ⟨hAu, huM⟩
    · obtain ⟨hx, hy, _⟩ := homog_table2_interior prob.hu_le hlA hAu hI0 hKM
      split_ifs <;> assumption
    · have hA0 : A.card = 0 := hAl.trans hl0
      have hni : i ∉ A := by rw [Finset.card_eq_zero.mp hA0]; exact Finset.notMem_empty i
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hni]
      exact (homog_table2_card_eq_zero hlu prob.hu_le hl0 hA0 hI0 hKM).2.1
    · have hAM : A.card = prob.M := hAu.trans huM
      have hiA : i ∈ A := by
        rw [Finset.eq_univ_of_card A (by simpa using hAM)]; exact Finset.mem_univ i
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hiA h]
      exact (homog_table2_card_eq_M hlu huM hAM hI0 hKM).1
  refine theorem_5_2_sharp prob S hR hA one_pos hK
    (by simpa [asympRateFilter_of_ne hlu.ne] using hsamp) fun i _ ρ hρ ↦ ?_
  rw [hcstar i] at hρ
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦
    measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)) (hdev i _ (sub_pos.mpr hρ.2))
  rw [Set.mem_ofPred_eq] at hω ⊢; rw [abs_of_neg (by linarith [hρ.2])]; linarith [hρ.2]

/-- When `l = 0` and `u = M` in the symmetric homogeneous setup (`r = 1`, `I_i = J_j = I₀`), the
uniform-frequency summability criterion implies asymptotic optimality simultaneously under every
subset `A`. -/
theorem corollary_5_3_all {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    (hl0 : prob.l = 0) (huM : prob.u = prob.M) (hI : ∀ i, prob.anomKL i = I₀)
    (hJ : ∀ i, prob.nullKL i = I₀) (hI0 : 0 < I₀) (hK : 0 < K) (hKM : K ≤ (prob.M : ℝ))
    (hsamp : ∀ᶠ p in asympFilter 1,
      SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) K)
    (hdev : ∀ A ∈ prob.admissibleSets, ∀ i : Fin prob.M, ∀ ε > (0 : ℝ),
      Summable (fun n ↦ (S.meas A).real {ω | |sampleFreq R i n ω - K / (prob.M : ℝ)| > ε})) :
    IsAsymptoticallyOptimal prob S (paperStoppingRule prob S R) K 1 :=
  fun A hA ↦ corollary_5_3_under prob S hR (by have := prob.pos_M; omega) hA hI hJ hI0 hK hKM
    (by have := hA.1; have := hA.2; omega) hsamp (hdev A hA)

end Homogeneous

/-! ### Heterogeneous two-tier setup (`I_i = J_i = I₀` on the first half, `I₀ / φ` on the second) -/

section Heterogeneous

/-- Two-tier symmetric KL profile on `Fin M`: equals `I₀` on indices `i < M / 2` and `I₀ / φ` on
indices `i ≥ M / 2`. -/
noncomputable def heteroKL (M : ℕ) (I₀ φ : ℝ) (i : Fin M) : ℝ :=
  if i.val < M / 2 then I₀ else I₀ / φ

/-- Definitional unfolding of `heteroKL`. -/
theorem heteroKL_def (M : ℕ) (I₀ φ : ℝ) :
    heteroKL M I₀ φ = fun i ↦ if i.val < M / 2 then I₀ else I₀ / φ := by rfl

@[simp]
theorem heteroKL_apply (M : ℕ) (I₀ φ : ℝ) (i : Fin M) :
    heteroKL M I₀ φ i = if i.val < M / 2 then I₀ else I₀ / φ := by rfl

private lemma heteroKL_le {I₀ φ : ℝ} (hI : 0 < I₀) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) :
    I₀ ≤ I₀ / φ := by rw [le_div_iff₀ hφ0]; nlinarith

private lemma half_cast_of_even {M : ℕ} (hM : 2 * (M / 2) = M) :
    ((M / 2 : ℕ) : ℝ) = (M : ℝ) / 2 := by
  have h : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hM
  linarith

private lemma sum_prefixSet_hetero {M k : ℕ} (hkM : k ≤ M) (a b : ℝ) :
    ∑ i ∈ prefixSet M k, (if i.val < M / 2 then a else b) =
      ((min k (M / 2) : ℕ) : ℝ) * a + ((k - min k (M / 2) : ℕ) : ℝ) * b := by
  classical
  have hsub : prefixSet M (min k (M / 2)) ⊆ prefixSet M k := fun i hi ↦ by
    simp only [mem_prefixSet_iff] at hi ⊢; exact lt_of_lt_of_le hi (min_le_left _ _)
  rw [← Finset.sum_sdiff hsub, add_comm]
  congr 1
  · rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun hnot ↦
        absurd (lt_of_lt_of_le (mem_prefixSet_iff.mp hi) (min_le_right _ _)) hnot,
      Finset.sum_const, nsmul_eq_mul, card_prefixSet ((min_le_left _ _).trans hkM)]
  · rw [Finset.sum_congr rfl fun i hi ↦ by
        simp only [Finset.mem_sdiff, mem_prefixSet_iff, not_lt, lt_min_iff, not_and] at hi
        exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (hi.2 hi.1)),
      Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub, card_prefixSet hkM,
      card_prefixSet ((min_le_left _ _).trans hkM)]

private lemma sum_compl_prefixSet_hetero {M k : ℕ} (hkM : k ≤ M) (a b : ℝ) :
    ∑ i ∈ (prefixSet M k)ᶜ, (if i.val < M / 2 then a else b) =
      ((max k (M / 2) - k : ℕ) : ℝ) * a + ((M - max k (M / 2) : ℕ) : ℝ) * b := by
  have hmM : M / 2 ≤ M := Nat.div_le_self M 2
  have hadd : ∑ i ∈ prefixSet M k, (if i.val < M / 2 then a else b) +
      ∑ i ∈ (prefixSet M k)ᶜ, (if i.val < M / 2 then a else b) =
      ∑ i ∈ prefixSet M M, (if i.val < M / 2 then a else b) := by
    rw [show prefixSet M M = Finset.univ by ext i; simp]; exact Finset.sum_add_sum_compl _ _
  have hfull := sum_prefixSet_hetero (M := M) (k := M) le_rfl a b
  have hpref := sum_prefixSet_hetero (M := M) (k := k) hkM a b
  rw [min_eq_right hmM] at hfull
  have h1 : ((M / 2 : ℕ) : ℝ) - ((min k (M / 2) : ℕ) : ℝ) = ((max k (M / 2) - k : ℕ) : ℝ) := by
    rcases le_total k (M / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, Nat.cast_sub h]
    · rw [min_eq_right h, max_eq_left h, Nat.sub_self, Nat.cast_zero, sub_self]
  have h2 : ((M - M / 2 : ℕ) : ℝ) - ((k - min k (M / 2) : ℕ) : ℝ) =
      ((M - max k (M / 2) : ℕ) : ℝ) := by
    rcases le_total k (M / 2) with h | h
    · rw [min_eq_left h, max_eq_right h, Nat.sub_self, Nat.cast_zero, sub_zero]
    · rw [min_eq_right h, max_eq_left h, Nat.cast_sub hmM, Nat.cast_sub h, Nat.cast_sub hkM]; ring
  rw [← h1, ← h2] at *; linarith

private lemma hetero_minAnomKL {M k : ℕ} {I₀ φ : ℝ} (hI : 0 < I₀) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1)
    (hk1 : 1 ≤ k) (hm1 : 1 ≤ M / 2) :
    minAnomKL (heteroKL M I₀ φ) (prefixSet M k) = I₀ := by
  have h0 : (⟨0, by omega⟩ : Fin M) ∈ prefixSet M k := by rw [mem_prefixSet_iff]; exact hk1
  rw [minAnomKL_of_nonempty _ _ ⟨⟨0, by omega⟩, h0⟩]
  refine le_antisymm ((Finset.inf'_le _ h0).trans_eq ?_) (Finset.le_inf' _ _ fun i _ ↦ ?_)
  · rw [heteroKL_apply]; dsimp; exact ite_eq_left_iff.mpr fun h ↦ by omega
  · rw [heteroKL_apply]; split_ifs <;> first | exact le_rfl | exact heteroKL_le hI hφ0 hφ1

private lemma hetero_minNullKL_lt {M k : ℕ} {I₀ φ : ℝ} (hI : 0 < I₀) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1)
    (hkm : k < M / 2) :
    minNullKL (heteroKL M I₀ φ) (prefixSet M k) = I₀ := by
  have hkM : k < M := lt_of_lt_of_le hkm (Nat.div_le_self M 2)
  have hk : (⟨k, hkM⟩ : Fin M) ∈ (prefixSet M k)ᶜ := by
    rw [Finset.mem_compl, mem_prefixSet_iff]; simp
  rw [minNullKL_def, minAnomKL_of_nonempty _ _ ⟨⟨k, hkM⟩, hk⟩]
  refine le_antisymm ((Finset.inf'_le _ hk).trans_eq ?_) (Finset.le_inf' _ _ fun i _ ↦ ?_)
  · rw [heteroKL_apply, ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
  · rw [heteroKL_apply]; split_ifs <;> first | exact le_rfl | exact heteroKL_le hI hφ0 hφ1

private lemma hetero_minNullKL_ge {M k : ℕ} {I₀ φ : ℝ} (hmk : M / 2 ≤ k) (hkM : k < M) :
    minNullKL (heteroKL M I₀ φ) (prefixSet M k) = I₀ / φ := by
  have hk : (⟨k, hkM⟩ : Fin M) ∈ (prefixSet M k)ᶜ := by
    rw [Finset.mem_compl, mem_prefixSet_iff]; simp
  rw [minNullKL_def, minAnomKL_of_nonempty _ _ ⟨⟨k, hkM⟩, hk⟩]
  refine le_antisymm ((Finset.inf'_le _ hk).trans_eq ?_) (Finset.le_inf' _ _ fun i hi ↦ ?_)
  · rw [heteroKL_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hmk)]
  · simp only [Finset.mem_compl, mem_prefixSet_iff, not_lt] at hi
    rw [heteroKL_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hmk.trans hi))]

private lemma hetero_div_term {M : ℕ} {I₀ φ : ℝ} (hI : 0 < I₀) (i : Fin M) :
    I₀ / heteroKL M I₀ φ i = if i.val < M / 2 then (1 : ℝ) else φ := by
  rw [heteroKL_apply]; split_ifs
  · exact div_self hI.ne'
  · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hI.ne']

private lemma hetero_anomBudget {M k : ℕ} {I₀ φ : ℝ} (hI : 0 < I₀) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1)
    (hk1 : 1 ≤ k) (hkM : k ≤ M) (hm1 : 1 ≤ M / 2) :
    anomBudget (heteroKL M I₀ φ) (prefixSet M k) =
      ((min k (M / 2) : ℕ) : ℝ) + ((k - min k (M / 2) : ℕ) : ℝ) * φ := by
  rw [anomBudget_def, hetero_minAnomKL hI hφ0 hφ1 hk1 hm1]
  simp_rw [hetero_div_term hI, sum_prefixSet_hetero hkM (1 : ℝ) φ, mul_one]

private lemma hetero_nullBudget_lt {M k : ℕ} {I₀ φ : ℝ} (hM : 2 * (M / 2) = M)
    (hI : 0 < I₀) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hkm : k < M / 2) :
    nullBudget (heteroKL M I₀ φ) (prefixSet M k) = (φ + 1) * (M : ℝ) / 2 - (k : ℝ) := by
  rw [nullBudget_def, anomBudget_def, ← minNullKL_def, hetero_minNullKL_lt hI hφ0 hφ1 hkm]
  simp_rw [hetero_div_term hI, sum_compl_prefixSet_hetero (hkm.le.trans (Nat.div_le_self M 2))
    (1 : ℝ) φ, max_eq_right hkm.le, mul_one]
  rw [Nat.cast_sub hkm.le, Nat.cast_sub (Nat.div_le_self M 2), half_cast_of_even hM]; ring

private lemma hetero_nullBudget_ge {M k : ℕ} {I₀ φ : ℝ} (hI : 0 < I₀) (hφ0 : 0 < φ)
    (hmk : M / 2 ≤ k) (hkM : k < M) :
    nullBudget (heteroKL M I₀ φ) (prefixSet M k) = (M : ℝ) - (k : ℝ) := by
  rw [nullBudget_def, anomBudget_def, ← minNullKL_def, hetero_minNullKL_ge hmk hkM,
    Finset.sum_congr rfl fun i hi ↦ by
      simp only [Finset.mem_compl, mem_prefixSet_iff, not_lt] at hi
      rw [heteroKL_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hmk.trans hi)),
        div_self (div_pos hI hφ0).ne'],
    Finset.sum_const, nsmul_eq_mul, mul_one, card_compl_prefixSet hkM.le, Nat.cast_sub hkM.le]

/-- Two-tier heterogeneous setup at the lower boundary `A = prefixSet M l` (`l < M / 2 < u`,
`r = 1`): exact closed forms for `xOptSharp`, `yOptSharp`, `asympDenomSharp`, and
`fullSamplingThresholdSharp`. Note that `minNullKL = I₀` (not `I₀ / φ`), since `l < M / 2`. -/
theorem hetero_prefix_card_eq_l {M l u : ℕ} {I₀ φ K : ℝ} (hM : 2 * (M / 2) = M)
    (hlm : l < M / 2) (hmu : M / 2 < u) (hI : 0 < I₀) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) :
    let I := heteroKL M I₀ φ
    let A := prefixSet M l
    let Q := (φ + 1) * (M : ℝ) / 2 - (l : ℝ)
    xOptSharp l u I I A 1 K = 0 ∧ yOptSharp l u I I A 1 K = min (K / Q) 1 ∧
      asympDenomSharp l u I I A 1 K = min (K / Q) 1 * I₀ ∧
      fullSamplingThresholdSharp l u I I A 1 = Q := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlm' : (l : ℝ) < (M : ℝ) / 2 := by rw [← half_cast_of_even hM]; exact_mod_cast hlm
  exact sharp_of_card_eq_l_r1 (hlm.trans hmu) (card_prefixSet (hlm.le.trans (Nat.div_le_self M 2)))
    (hetero_nullBudget_lt hM hI hφ0 hφ1 hlm) (hetero_minNullKL_lt hI hφ0 hφ1 hlm)
    (by nlinarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) l])

/-- Two-tier heterogeneous setup in the interior regime `A = prefixSet M k` with `l < k < u`
(`l < M / 2 < u`, `r = 1`): exact closed forms for `xOptSharp`, `yOptSharp`, `asympDenomSharp`, and
`fullSamplingThresholdSharp`. -/
theorem hetero_prefix_interior {M l u k : ℕ} {I₀ φ K : ℝ} (hM : 2 * (M / 2) = M)
    (hlm : l < M / 2) (hmu : M / 2 < u) (huM : u ≤ M) (hlk : l < k) (hku : k < u)
    (hI : 0 < I₀) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) :
    let I := heteroKL M I₀ φ
    let A := prefixSet M k
    let Q := (φ + 1) * (M : ℝ) / 2
    xOptSharp l u I I A 1 K = min (K / Q) 1 ∧
      yOptSharp l u I I A 1 K = (if k < M / 2 then 1 else φ) * min (K / Q) 1 ∧
      asympDenomSharp l u I I A 1 K = min (K / Q) 1 * I₀ ∧
      fullSamplingThresholdSharp l u I I A 1 = Q := by
  intro I A Q
  have hlu : l < u := hlm.trans hmu; have hkM : k < M := lt_of_lt_of_le hku huM
  have hmid : l < A.card ∧ A.card < u := by rw [card_prefixSet hkM.le]; omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hQ_le : Q ≤ (M : ℝ) := by dsimp only [Q]; nlinarith
  have hIa := hetero_minAnomKL (M := M) (k := k) hI hφ0 hφ1 (by omega) (by omega)
  have hKa := hetero_anomBudget (M := M) (k := k) hI hφ0 hφ1 (by omega) hkM.le (by omega)
  have hxS := fun t : ℝ ↦ xOptSharp_eq_xOpt_of_lt_lt (I := I) (J := I) (A := A) (r := 1) (K := t)
    hlu hmid.1 hmid.2
  have hyS := fun t : ℝ ↦ yOptSharp_eq_yOpt_of_lt_lt (I := I) (J := I) (A := A) (r := 1) (K := t)
    hlu hmid.1 hmid.2
  by_cases hkm : k < M / 2
  · have hJa := hetero_minNullKL_lt (M := M) (k := k) hI hφ0 hφ1 hkm
    have hKc := hetero_nullBudget_lt (M := M) (k := k) hM hI hφ0 hφ1 hkm
    have hKa' : anomBudget I A = (k : ℝ) := by
      rw [hKa, min_eq_left hkm.le, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    have hθ : klRatio I I A = 1 := by rw [klRatio_def, hIa, hJa, div_self hI.ne']
    have hx : ∀ t, xOptSharp l u I I A 1 t = min (t / Q) 1 := fun t ↦ by
      rw [hxS t, xOpt_eq_of_lt_lt hlu hmid.1 hmid.2,
        show anomBudget I A + (klRatio I I A / 1) * nullBudget I A = Q by rw [hKa', hKc, hθ]; ring,
        hθ, div_one, min_assoc, min_self]
    have hy : ∀ t, yOptSharp l u I I A 1 t = min (t / Q) 1 := fun t ↦ by
      rw [hyS t, yOpt_eq_of_lt_lt hlu hmid.1 hmid.2,
        show nullBudget I A + (1 / klRatio I I A) * anomBudget I A = Q by rw [hKa', hKc, hθ]; ring,
        hθ, div_one, min_assoc, min_self]
    refine ⟨hx K, by rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h, one_mul, hy K], ?_, ?_⟩
    · rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
        ite_eq_left_iff.mpr fun h ↦ absurd hmid h, hy K, hJa]
    · rw [fullSamplingThresholdSharp_def, hx M, hy M,
        min_eq_right ((one_le_div hQ_pos).mpr hQ_le), hKa', hKc]; ring
  · have hmk : M / 2 ≤ k := not_lt.mp hkm
    have hJa := hetero_minNullKL_ge (M := M) (k := k) (I₀ := I₀) (φ := φ) hmk hkM
    have hKc := hetero_nullBudget_ge (M := M) (k := k) hI hφ0 hmk hkM
    have hKa' : anomBudget I A = (M : ℝ) / 2 + ((k : ℝ) - (M : ℝ) / 2) * φ := by
      rw [hKa, min_eq_right hmk, Nat.cast_sub hmk, half_cast_of_even hM]
    have hθ : klRatio I I A = φ := by
      rw [klRatio_def, hIa, hJa, div_div_eq_mul_div, mul_div_cancel_left₀ _ hI.ne']
    have hx : ∀ t, xOptSharp l u I I A 1 t = min (t / Q) 1 := fun t ↦ by
      rw [hxS t, xOpt_eq_of_lt_lt hlu hmid.1 hmid.2,
        show anomBudget I A + (klRatio I I A / 1) * nullBudget I A = Q by
          rw [hKa', hKc, hθ]; dsimp only [Q]; ring,
        hθ, min_assoc, min_eq_right ((one_le_div hφ0).mpr hφ1)]
    have hy : ∀ t, yOptSharp l u I I A 1 t = φ * min (t / Q) 1 := fun t ↦ by
      rw [hyS t, yOpt_eq_of_lt_lt hlu hmid.1 hmid.2,
        show nullBudget I A + (1 / klRatio I I A) * anomBudget I A = Q / φ by
          rw [hKa', hKc, hθ]; dsimp only [Q]; field_simp [hφ0.ne']; ring,
        hθ, div_one, min_assoc, min_eq_left hφ1, mul_min_of_nonneg _ _ hφ0.le, mul_one]
      congr 1; field_simp [hφ0.ne', hQ_pos.ne']
    refine ⟨hx K, by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm, hy K], ?_, ?_⟩
    · rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
        ite_eq_left_iff.mpr fun h ↦ absurd hmid h, hy K, hJa]; field_simp [hφ0.ne']
    · rw [fullSamplingThresholdSharp_def, hx M, hy M,
        min_eq_right ((one_le_div hQ_pos).mpr hQ_le), mul_one, hKa', hKc]; dsimp only [Q]; ring

/-- Two-tier heterogeneous setup at the upper boundary `A = prefixSet M u` (`l < M / 2 < u ≤ M`,
`r = 1`): exact closed forms for `xOptSharp`, `yOptSharp`, `asympDenomSharp`, and
`fullSamplingThresholdSharp`. -/
theorem hetero_prefix_card_eq_u {M l u : ℕ} {I₀ φ K : ℝ} (hM : 2 * (M / 2) = M)
    (hlm : l < M / 2) (hmu : M / 2 < u) (huM : u ≤ M) (hI : 0 < I₀) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) :
    let I := heteroKL M I₀ φ
    let A := prefixSet M u
    let Q := (1 - φ) * ((M : ℝ) / 2) + φ * (u : ℝ)
    xOptSharp l u I I A 1 K = min (K / Q) 1 ∧ yOptSharp l u I I A 1 K = 0 ∧
      asympDenomSharp l u I I A 1 K = min (K / Q) 1 * I₀ ∧
      fullSamplingThresholdSharp l u I I A 1 = Q := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hupos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have huM' : (u : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr huM
  exact sharp_of_card_eq_u_r1 (hlm.trans hmu) (card_prefixSet huM)
    (by rw [hetero_anomBudget hI hφ0 hφ1 (by omega) huM (by omega), min_eq_right hmu.le,
      Nat.cast_sub hmu.le, half_cast_of_even hM]; ring)
    (hetero_minAnomKL hI hφ0 hφ1 (by omega) (by omega)) (by nlinarith) (by nlinarith)

/-- In the two-tier heterogeneous setup with `φ < 1`, the full-sampling threshold `Q_A` is
strictly less than `M` for every prefix subset `A = prefixSet M k` with `l ≤ k ≤ u`. -/
theorem hetero_fullSamplingThreshold_lt_M {M l u k : ℕ} {I₀ φ : ℝ} (hM : 2 * (M / 2) = M)
    (hlm : l < M / 2) (hmu : M / 2 < u) (huM : u ≤ M) (hlk : l ≤ k) (hku : k ≤ u)
    (hI : 0 < I₀) (hφ0 : 0 < φ) (hφlt : φ < 1) :
    fullSamplingThresholdSharp l u (heteroKL M I₀ φ) (heteroKL M I₀ φ) (prefixSet M k) 1 <
      (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hkl : k = l
  · subst hkl; rw [(hetero_prefix_card_eq_l hM hlm hmu hI hφ0 hφlt.le (K := M)).2.2.2]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · by_cases hku' : k = u
    · subst hku'; rw [(hetero_prefix_card_eq_u hM hlm hmu huM hI hφ0 hφlt.le (K := M)).2.2.2]
      have huM' : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr huM; nlinarith
    · rw [(hetero_prefix_interior hM hlm hmu huM (by omega) (by omega) hI hφ0 hφlt.le
        (K := M)).2.2.2]; nlinarith

/-- Repaired first-order asymptotics in the two-tier heterogeneous setup for `A = prefixSet M l`
(`|A| = l < M / 2 < u`, `r = 1`), with leading denominator `I₀` (correcting the `I₀ / φ` factor in
the source text). -/
theorem hetero_asympEq_card_eq_l_repaired {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) {I₀ φ K : ℝ}
    (hM : 2 * (prob.M / 2) = prob.M) (hlm : prob.l < prob.M / 2) (hmu : prob.M / 2 < prob.u)
    (hI : ∀ i, prob.anomKL i = heteroKL prob.M I₀ φ i)
    (hJ : ∀ i, prob.nullKL i = heteroKL prob.M I₀ φ i) (hI0 : 0 < I₀) (hφ0 : 0 < φ)
    (hφ1 : φ ≤ 1) (hK : 0 < K) :
    AsympEq (fun p ↦ optimalExpectedTime prob S (prefixSet prob.M prob.l) p.1 p.2 K)
      (fun p ↦ (|Real.log p.1| / I₀) *
        max (((φ + 1) * (prob.M : ℝ) / 2 - (prob.l : ℝ)) / K) 1)
      (asympFilter 1) := by
  have hA : prefixSet prob.M prob.l ∈ prob.admissibleSets := by
    rw [AnomalyProblem.mem_admissibleSets_iff,
      card_prefixSet (hlm.le.trans (Nat.div_le_self prob.M 2))]
    exact ⟨le_rfl, (hlm.trans hmu).le⟩
  have hopt := optimalExpectedTime_asympEq_sharp prob S hA (r := 1) one_pos hK
  have hlm' : (prob.l : ℝ) < (prob.M : ℝ) / 2 := by rw [← half_cast_of_even hM]; exact_mod_cast hlm
  have hMpos : (0 : ℝ) < (prob.M : ℝ) := Nat.cast_pos.mpr prob.pos_M
  exact asympEq_of_asympDenomSharp_min prob S (hlm.trans hmu) hI0 hK (by nlinarith)
    (by rw [show prob.anomKL = heteroKL prob.M I₀ φ from funext hI,
          show prob.nullKL = heteroKL prob.M I₀ φ from funext hJ]
        exact (hetero_prefix_card_eq_l hM hlm hmu hI0 hφ0 hφ1).2.2.1) hopt

/-- First-order asymptotics in the two-tier heterogeneous setup for interior prefix subsets
`A = prefixSet M k` with `l < k < u` (`l < M / 2 < u`, `r = 1`). -/
theorem hetero_asympEq_interior {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) {k : ℕ} {I₀ φ K : ℝ}
    (hM : 2 * (prob.M / 2) = prob.M) (hlm : prob.l < prob.M / 2) (hmu : prob.M / 2 < prob.u)
    (hlk : prob.l < k) (hku : k < prob.u)
    (hI : ∀ i, prob.anomKL i = heteroKL prob.M I₀ φ i)
    (hJ : ∀ i, prob.nullKL i = heteroKL prob.M I₀ φ i) (hI0 : 0 < I₀) (hφ0 : 0 < φ)
    (hφ1 : φ ≤ 1) (hK : 0 < K) :
    AsympEq (fun p ↦ optimalExpectedTime prob S (prefixSet prob.M k) p.1 p.2 K)
      (fun p ↦ (|Real.log p.1| / I₀) * max (((φ + 1) * (prob.M : ℝ) / 2) / K) 1)
      (asympFilter 1) := by
  have hA : prefixSet prob.M k ∈ prob.admissibleSets := by
    rw [AnomalyProblem.mem_admissibleSets_iff, card_prefixSet (hku.le.trans prob.hu_le)]
    exact ⟨hlk.le, hku.le⟩
  have hopt := optimalExpectedTime_asympEq_sharp prob S hA (r := 1) one_pos hK
  have hMpos : (0 : ℝ) < (prob.M : ℝ) := Nat.cast_pos.mpr prob.pos_M
  exact asympEq_of_asympDenomSharp_min prob S (hlm.trans hmu) hI0 hK (by positivity)
    (by rw [show prob.anomKL = heteroKL prob.M I₀ φ from funext hI,
          show prob.nullKL = heteroKL prob.M I₀ φ from funext hJ]
        exact (hetero_prefix_interior hM hlm hmu prob.hu_le hlk hku hI0 hφ0 hφ1).2.2.1) hopt

/-- First-order asymptotics in the two-tier heterogeneous setup for `A = prefixSet M u`
(`l < M / 2 < u ≤ M`, `r = 1`). -/
theorem hetero_asympEq_card_eq_u {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) {I₀ φ K : ℝ}
    (hM : 2 * (prob.M / 2) = prob.M) (hlm : prob.l < prob.M / 2) (hmu : prob.M / 2 < prob.u)
    (hI : ∀ i, prob.anomKL i = heteroKL prob.M I₀ φ i)
    (hJ : ∀ i, prob.nullKL i = heteroKL prob.M I₀ φ i) (hI0 : 0 < I₀) (hφ0 : 0 < φ)
    (hφ1 : φ ≤ 1) (hK : 0 < K) :
    AsympEq (fun p ↦ optimalExpectedTime prob S (prefixSet prob.M prob.u) p.1 p.2 K)
      (fun p ↦ (|Real.log p.1| / I₀) *
        max (((1 - φ) * ((prob.M : ℝ) / 2) + φ * (prob.u : ℝ)) / K) 1)
      (asympFilter 1) := by
  have hA : prefixSet prob.M prob.u ∈ prob.admissibleSets := by
    rw [AnomalyProblem.mem_admissibleSets_iff, card_prefixSet prob.hu_le]
    exact ⟨(hlm.trans hmu).le, le_rfl⟩
  have hopt := optimalExpectedTime_asympEq_sharp prob S hA (r := 1) one_pos hK
  have hMpos : (0 : ℝ) < (prob.M : ℝ) := Nat.cast_pos.mpr prob.pos_M
  have hupos : (0 : ℝ) < (prob.u : ℝ) := Nat.cast_pos.mpr (by omega)
  exact asympEq_of_asympDenomSharp_min prob S (hlm.trans hmu) hI0 hK (by nlinarith)
    (by rw [show prob.anomKL = heteroKL prob.M I₀ φ from funext hI,
          show prob.nullKL = heteroKL prob.M I₀ φ from funext hJ]
        exact (hetero_prefix_card_eq_u hM hlm hmu prob.hu_le hI0 hφ0 hφ1).2.2.1) hopt

end Heterogeneous

/-! ### Sampling in tandem and asymptotic relative efficiency (ARE) -/

section TandemAndARE

private lemma tandemIndex_injective {M K : ℕ} (hM : 0 < M) (hKM : K ≤ M) (a : ℕ) :
    Function.Injective (fun j : Fin K ↦ (⟨(a + j.val) % M, Nat.mod_lt _ hM⟩ : Fin M)) := by
  intro j₁ j₂ h
  have hmod : (a + j₁.val) % M = (a + j₂.val) % M := congrArg Fin.val h
  have hq : ∀ x y : ℕ, x ≤ y → y < K → (a + x) % M = (a + y) % M → x = y := fun x y hxy hy hm ↦ by
    have hdvd : M ∣ (a + y) - (a + x) := (Nat.modEq_iff_dvd' (Nat.add_le_add_left hxy a)).mp hm
    rw [show (a + y) - (a + x) = y - x by omega] at hdvd
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega
  exact Fin.ext <| (le_total j₁.val j₂.val).elim (fun hle ↦ hq _ _ hle j₂.isLt hmod)
    (fun hle ↦ (hq _ _ hle j₁.isLt hmod.symm).symm)

/-- Deterministic tandem sampling rule: at each step `n ≥ 1`, samples the `K` sources
`((n - 1) * K + j) % M` for `j = 0, ..., K - 1` cyclically, and `∅` at `n = 0`. -/
def tandemRule {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊) (Ω : Type*)
    (K : ℕ) (hKM : K ≤ prob.M) : ℕ → Ω → Finset (Fin prob.M) :=
  fun n _ ↦
    if n = 0 then ∅
    else (Finset.univ : Finset (Fin K)).map
      ⟨fun j ↦ ⟨((n - 1) * K + j.val) % prob.M, Nat.mod_lt _ prob.pos_M⟩,
        tandemIndex_injective prob.pos_M hKM ((n - 1) * K)⟩

/-- Explicit image characterization of `tandemRule`. -/
theorem tandemRule_apply {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊) (Ω : Type*)
    (K : ℕ) (hKM : K ≤ prob.M) (n : ℕ) (ω : Ω) :
    tandemRule prob Ω K hKM n ω =
      if n = 0 then ∅
      else (Finset.univ : Finset (Fin K)).image
        fun j ↦ ⟨((n - 1) * K + j.val) % prob.M, Nat.mod_lt _ prob.pos_M⟩ := by
  dsimp only [tandemRule]; split_ifs <;> simp [Finset.map_eq_image]

@[simp]
theorem tandemRule_zero {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊) (Ω : Type*)
    (K : ℕ) (hKM : K ≤ prob.M) (ω : Ω) :
    tandemRule prob Ω K hKM 0 ω = ∅ := by
  rw [tandemRule_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- At every step `n ≥ 1`, `tandemRule` samples exactly `K` distinct sources. -/
@[simp]
theorem card_tandemRule {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊) (Ω : Type*)
    (K : ℕ) (hKM : K ≤ prob.M) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (tandemRule prob Ω K hKM n ω).card = K := by
  dsimp only [tandemRule]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, Finset.card_map, Finset.card_fin]

/-- `tandemRule` is a valid (deterministic) sampling rule. -/
theorem isSamplingRule_tandemRule {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (K : ℕ) (hKM : K ≤ prob.M) :
    IsSamplingRule prob S (tandemRule prob Ω K hKM) :=
  fun _ ↦ measurable_const

/-- `tandemRule` satisfies the conditional sampling budget constraint for every stopping time. -/
theorem satisfiesCondSamplingConstraint_tandemRule {𝕊 Ω : Type*} [MeasurableSpace 𝕊]
    [MeasurableSpace Ω] (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (K : ℕ)
    (hKM : K ≤ prob.M) (T : Ω → WithTop ℕ) :
    SatisfiesCondSamplingConstraint prob S (tandemRule prob Ω K hKM) T (K : ℝ) := by
  intro A hA n
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hcard : (fun ω' : Ω ↦ ((tandemRule prob Ω K hKM (n + 1) ω').card : ℝ)) =
      fun _ ↦ (K : ℝ) := funext fun ω' ↦ by
    rw [card_tandemRule prob Ω K hKM (Nat.le_add_left 1 n) ω']
  rw [hcard,
    condExp_const (samplingSigma_le prob S (isSamplingRule_tandemRule prob S K hKM) n) (K : ℝ)]
  exact Filter.Eventually.of_forall fun _ _ ↦ le_rfl

/-- `tandemRule` satisfies the sampling budget constraint for every valid stopping rule. -/
theorem satisfiesSamplingConstraint_tandemRule {𝕊 Ω : Type*} [MeasurableSpace 𝕊]
    [MeasurableSpace Ω] (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (K : ℕ)
    (hKM : K ≤ prob.M) {T : Ω → WithTop ℕ}
    (hT : IsStoppingRule prob S (tandemRule prob Ω K hKM)
      (isSamplingRule_tandemRule prob S K hKM) T) :
    SatisfiesSamplingConstraint prob S (tandemRule prob Ω K hKM) T (K : ℝ) :=
  satisfiesSamplingConstraint_of_cond prob S (isSamplingRule_tandemRule prob S K hKM) hT
    (satisfiesCondSamplingConstraint_tandemRule prob S K hKM T)

private lemma card_filter_range_mod_eq {M : ℕ} (hM : 0 < M) (N : ℕ) (i : Fin M) :
    ((Finset.range N).filter fun u ↦ u % M = i.val).card =
      N / M + if i.val < N % M then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : N ∉ (Finset.range N).filter fun u ↦ u % M = i.val := by simp
    have hsplit : N + 1 = M * (N / M) + (N % M + 1) := by have := Nat.div_add_mod N M; omega
    have hdiv_s : (N + 1) / M = N / M + (N % M + 1) / M := by rw [hsplit, Nat.mul_add_div hM]
    have hmod_s : (N + 1) % M = (N % M + 1) % M := by rw [hsplit, Nat.mul_add_mod]
    have hlt := Nat.mod_lt N hM; have hi := i.isLt
    by_cases hwrap : N % M + 1 < M
    · rw [hdiv_s, Nat.div_eq_of_lt hwrap, add_zero, hmod_s, Nat.mod_eq_of_lt hwrap]
      split_ifs <;> simp only [Finset.card_insert_of_notMem hnot, ih] <;> split_ifs <;> omega
    · have heqM : N % M + 1 = M := by omega
      rw [hdiv_s, heqM, Nat.div_self hM, hmod_s, heqM, Nat.mod_self]
      split_ifs <;> simp only [Finset.card_insert_of_notMem hnot, ih] <;> split_ifs <;> omega

private lemma tandemRule_indicator_eq_sum {𝕊 : Type*} [MeasurableSpace 𝕊]
    (prob : AnomalyProblem 𝕊) (Ω : Type*) (K : ℕ) (hKM : K ≤ prob.M) (i : Fin prob.M) (t : ℕ)
    (ω : Ω) :
    (if i ∈ tandemRule prob Ω K hKM (t + 1) ω then (1 : ℕ) else 0) =
      ∑ j : Fin K, if (t * K + j.val) % prob.M = i.val then 1 else 0 := by
  by_cases hi : i ∈ tandemRule prob Ω K hKM (t + 1) ω
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    rw [tandemRule_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _),
      Finset.mem_image] at hi
    obtain ⟨j₀, _, hj₀⟩ := hi
    have hval : (t * K + j₀.val) % prob.M = i.val := by simpa using congrArg Fin.val hj₀
    symm; rw [Finset.sum_eq_single j₀]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd hval h
    · exact fun j _ hjne ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim <|
        hjne <| tandemIndex_injective prob.pos_M hKM (t * K) (Fin.ext (heq.trans hval.symm))
    · exact fun hnot ↦ absurd (Finset.mem_univ j₀) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    refine (Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hi ?_)).symm
    rw [tandemRule_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _),
      Finset.mem_image]
    exact ⟨j, Finset.mem_univ j, Fin.ext (by simpa using heq)⟩

/-- Exact cumulative sample count for `tandemRule`: after `n` steps, source `i` has been sampled
`(n * K) / M + (if i < (n * K) % M then 1 else 0)` times. -/
theorem sampleCount_tandemRule {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊)
    (Ω : Type*) (K : ℕ) (hKM : K ≤ prob.M) (i : Fin prob.M) (n : ℕ) (ω : Ω) :
    sampleCount (tandemRule prob Ω K hKM) i n ω =
      (n * K) / prob.M + if i.val < (n * K) % prob.M then 1 else 0 := by
  rw [← card_filter_range_mod_eq prob.pos_M (n * K) i]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sampleCount_succ, ih, tandemRule_indicator_eq_sum prob Ω K hKM i n ω]
    simp_rw [Finset.card_filter]; rw [Nat.succ_mul, Finset.sum_range_add]; congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if (n * K + j) % prob.M = i.val then 1 else 0) K]

/-- Over `m` complete cycles (`n = m * M` steps), `tandemRule` samples every source `i` exactly
`m * K` times. -/
theorem sampleCount_tandemRule_cycle {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊)
    (Ω : Type*) (K : ℕ) (hKM : K ≤ prob.M) (i : Fin prob.M) (m : ℕ) (ω : Ω) :
    sampleCount (tandemRule prob Ω K hKM) i (m * prob.M) ω = m * K := by
  rw [sampleCount_tandemRule, show m * prob.M * K = (m * K) * prob.M by ring,
    Nat.mul_div_cancel _ prob.pos_M, Nat.mul_mod_left]; simp

/-- Uniform deterministic rate of convergence for `tandemRule`: for every step `n ≥ 1`, source `i`,
and sample path `ω`, `|π_i(n) - K / M| ≤ 1 / n`. -/
theorem abs_sampleFreq_tandemRule_sub_le {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊)
    (Ω : Type*) (K : ℕ) (hKM : K ≤ prob.M) (i : Fin prob.M) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    |sampleFreq (tandemRule prob Ω K hKM) i n ω - (K : ℝ) / (prob.M : ℝ)| ≤ 1 / (n : ℝ) := by
  have hMpos : (0 : ℝ) < (prob.M : ℝ) := Nat.cast_pos.mpr prob.pos_M
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [sampleFreq_def, sampleCount_tandemRule]
  set q : ℕ := (n * K) / prob.M; set r : ℕ := (n * K) % prob.M
  have hdmR : (q : ℝ) * (prob.M : ℝ) + (r : ℝ) = (n : ℝ) * (K : ℝ) := by
    exact_mod_cast (mul_comm prob.M q ▸ Nat.div_add_mod (n * K) prob.M)
  have hrM : (r : ℝ) < (prob.M : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt (n * K) prob.pos_M)
  have hq_le : (q : ℝ) ≤ (n : ℝ) * (K : ℝ) / (prob.M : ℝ) := by
    rw [le_div_iff₀ hMpos]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hlt_q1 : (n : ℝ) * (K : ℝ) / (prob.M : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hMpos]; linarith
  have hdiff : |((q + if i.val < r then 1 else 0 : ℕ) : ℝ) -
      (n : ℝ) * (K : ℝ) / (prob.M : ℝ)| ≤ 1 := by
    split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  rw [show ((q + if i.val < r then 1 else 0 : ℕ) : ℝ) / (n : ℝ) - (K : ℝ) / (prob.M : ℝ) =
      (((q + if i.val < r then 1 else 0 : ℕ) : ℝ) - (n : ℝ) * (K : ℝ) / (prob.M : ℝ)) / (n : ℝ)
      by field_simp [hn_pos.ne', hMpos.ne'], abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right hdiff hn_pos.le

/-- Empirical frequency deviations `|π_i(n) - K / M| > ε` for `tandemRule` vanish for all
sufficiently large `n` and are therefore trivially summable under every measure. -/
theorem summable_tandemRule_freq_dev {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (μ : Measure Ω) (K : ℕ) (hKM : K ≤ prob.M) (i : Fin prob.M)
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n ↦ μ.real
      {ω | |sampleFreq (tandemRule prob Ω K hKM) i n ω - (K : ℝ) / (prob.M : ℝ)| > ε}) := by
  refine summable_of_ne_finset_zero (s := Finset.range (Nat.floor (1 / ε) + 2)) fun n hn ↦ ?_
  have hNle : Nat.floor (1 / ε) + 2 ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
  have hn1 : 1 ≤ n := by omega
  have hinv_lt : 1 / (n : ℝ) < ε := by
    have hfl := Nat.lt_floor_add_one (1 / ε)
    have hle : ((Nat.floor (1 / ε) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hle
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn1)]
    linarith [(div_lt_iff₀ hε).mp (by linarith : 1 / ε < (n : ℝ))]
  have hemp : {ω : Ω |
      |sampleFreq (tandemRule prob Ω K hKM) i n ω - (K : ℝ) / (prob.M : ℝ)| > ε} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (abs_sampleFreq_tandemRule_sub_le prob Ω K hKM i hn1 ω).trans hinv_lt.le
  rw [hemp, measureReal_empty]

/-- In the symmetric homogeneous setup (`l < u`, `r = 1`, `I_i = J_j = I₀`), `tandemRule` with
integer budget `1 ≤ K ≤ M` is asymptotically optimal under `P_A` whenever `l < |A| < u`,
`|A| = l = 0`, or `|A| = u = M`. -/
theorem tandemRule_asymptoticallyOptimal_under {𝕊 Ω : Type*} [MeasurableSpace 𝕊]
    [MeasurableSpace Ω] (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {I₀ : ℝ} (hI : ∀ i, prob.anomKL i = I₀) (hJ : ∀ i, prob.nullKL i = I₀) (hI0 : 0 < I₀)
    {K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ prob.M)
    (hcase : (prob.l < A.card ∧ A.card < prob.u) ∨ (A.card = prob.l ∧ prob.l = 0) ∨
      (A.card = prob.u ∧ prob.u = prob.M)) :
    IsAsymptoticallyOptimalUnder prob S
      (paperStoppingRule prob S (tandemRule prob Ω K hKM)) (K : ℝ) 1 A :=
  corollary_5_3_under prob S (isSamplingRule_tandemRule prob S K hKM) hlu hA hI hJ hI0
    (Nat.cast_pos.mpr hK) (Nat.cast_le.mpr hKM) hcase
    (Filter.Eventually.of_forall fun p ↦ satisfiesSamplingConstraint_tandemRule prob S K hKM
      (isStoppingRule_paperStoppingRule prob S (isSamplingRule_tandemRule prob S K hKM) p.1 p.2))
    (fun i _ hε ↦ summable_tandemRule_freq_dev prob (S.meas A) K hKM i hε)

/-- When `l = 0` and `u = M` in the symmetric homogeneous setup (`r = 1`, `I_i = J_j = I₀`),
`tandemRule` with integer budget `1 ≤ K ≤ M` is asymptotically optimal under every subset `A`. -/
theorem tandemRule_asymptoticallyOptimal_all {𝕊 Ω : Type*} [MeasurableSpace 𝕊]
    [MeasurableSpace Ω] (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hl0 : prob.l = 0) (huM : prob.u = prob.M) {I₀ : ℝ}
    (hI : ∀ i, prob.anomKL i = I₀) (hJ : ∀ i, prob.nullKL i = I₀) (hI0 : 0 < I₀)
    {K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ prob.M) :
    IsAsymptoticallyOptimal prob S
      (paperStoppingRule prob S (tandemRule prob Ω K hKM)) (K : ℝ) 1 :=
  corollary_5_3_all prob S (isSamplingRule_tandemRule prob S K hKM) hl0 huM hI hJ hI0
    (Nat.cast_pos.mpr hK) (Nat.cast_le.mpr hKM)
    (Filter.Eventually.of_forall fun p ↦ satisfiesSamplingConstraint_tandemRule prob S K hKM
      (isStoppingRule_paperStoppingRule prob S (isSamplingRule_tandemRule prob S K hKM) p.1 p.2))
    (fun A _ i _ hε ↦ summable_tandemRule_freq_dev prob (S.meas A) K hKM i hε)

/-- Analytical asymptotic relative efficiency of tandem sampling relative to the optimal budget-`K`
procedure: `(M / K) * (asympDenomSharp ... K / asympDenomSharp ... M)`. -/
noncomputable def asympRelEff (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) : ℝ :=
  ((M : ℝ) / K) * (asympDenomSharp l u I J A r K / asympDenomSharp l u I J A r M)

/-- Definitional unfolding of `asympRelEff`. -/
theorem asympRelEff_def (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M)) (r K : ℝ) :
    asympRelEff l u I J A r K =
      ((M : ℝ) / K) * (asympDenomSharp l u I J A r K / asympDenomSharp l u I J A r M) := by rfl

/-- Limit characterization of `asympRelEff`: for every admissible `A`, `r > 0`, and `K > 0`,
`(M / K) * (𝒥_A(α, β, M) / 𝒥_A(α, β, K)) → asympRelEff` along `asympRateFilter`. -/
theorem tendsto_asympRelEff {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    Tendsto (fun p ↦ ((prob.M : ℝ) / K) *
        (optimalExpectedTime prob S A p.1 p.2 prob.M /
          optimalExpectedTime prob S A p.1 p.2 K))
      (asympRateFilter prob.l prob.u r)
      (𝓝 (asympRelEff prob.l prob.u prob.anomKL prob.nullKL A r K)) := by
  have heqK := optimalExpectedTime_asympEq_sharp prob S hA hr hK
  have heqM := optimalExpectedTime_asympEq_sharp prob S hA hr (Nat.cast_pos.mpr prob.pos_M)
  have hdK := asympDenomSharp_pos prob hA hr hK
  have hdM := asympDenomSharp_pos prob hA hr (Nat.cast_pos.mpr prob.pos_M)
  have hlim := ((tendsto_const_nhds (x := (prob.M : ℝ) / K)).mul
    (heqM.div heqK one_ne_zero)).mul
      (tendsto_const_nhds (x := asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r prob.M))
  rw [show ((prob.M : ℝ) / K) * (1 / 1) *
      (asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r prob.M) =
      asympRelEff prob.l prob.u prob.anomKL prob.nullKL A r K by rw [asympRelEff_def]; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_asympNumer_pos' prob.l prob.u r,
    heqK (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with p hnum hKpos
  have hJne : optimalExpectedTime prob S A p.1 p.2 K ≠ 0 := fun h0 ↦ by
    simp only [Set.mem_preimage, Set.mem_Ioi, h0, zero_div] at hKpos; exact lt_irrefl 0 hKpos
  dsimp only [Pi.div_apply]; field_simp [hnum.ne', hdK.ne', hdM.ne', hJne, hK.ne']

private lemma asympRelEff_of_denom_min {M l u : ℕ} {I J : Fin M → ℝ} {A : Finset (Fin M)}
    {r K Q I₀ : ℝ} (hI : 0 < I₀) (hK : 0 < K) (hQpos : 0 < Q) (hQle : Q ≤ (M : ℝ))
    (hdK : asympDenomSharp l u I J A r K = min (K / Q) 1 * I₀)
    (hdM : asympDenomSharp l u I J A r M = min ((M : ℝ) / Q) 1 * I₀) :
    asympRelEff l u I J A r K = (M : ℝ) / max Q K := by
  rw [asympRelEff_def, hdK, hdM, min_eq_right ((one_le_div hQpos).mpr hQle), one_mul,
    mul_div_cancel_right₀ _ hI.ne']
  exact mul_min_div_one_eq_div_max hK hQpos

private lemma asympRelEff_homog_eq_aux {M a b I₀ J₀ K : ℝ} (hM : 0 < M) (ha : 0 < a) (hb : 0 < b)
    (hI : 0 < I₀) (hJ : 0 < J₀) (hK : 0 < K) :
    (M / K) * ((min (K / a) 1 * I₀ + (max (K - a) 0 / b) * J₀) / (I₀ + J₀)) =
      ((I₀ / J₀) / (1 + I₀ / J₀)) * (M / max a K) +
        (1 / (1 + I₀ / J₀)) * (max (1 - a / K) 0 / (b / M)) := by
  have hIJ : I₀ + J₀ ≠ 0 := (add_pos hI hJ).ne'
  have h1θ : 1 + I₀ / J₀ ≠ 0 := by positivity
  rw [show (M / K) * ((min (K / a) 1 * I₀ + (max (K - a) 0 / b) * J₀) / (I₀ + J₀)) =
      (I₀ / (I₀ + J₀)) * ((M / K) * min (K / a) 1) +
        (J₀ / (I₀ + J₀)) * ((M / K) * (max (K - a) 0 / b)) by ring,
    show I₀ / (I₀ + J₀) = (I₀ / J₀) / (1 + I₀ / J₀) by field_simp [hJ.ne', hIJ, h1θ]; ring,
    show J₀ / (I₀ + J₀) = 1 / (1 + I₀ / J₀) by field_simp [hJ.ne', hIJ, h1θ]; ring,
    mul_min_div_one_eq_div_max hK ha,
    show (M / K) * (max (K - a) 0 / b) = max (1 - a / K) 0 / (b / M) by
      rw [← max_sub_div_eq hK]; field_simp [hK.ne', hM.ne', hb.ne']]

private lemma homog_eq_denom_M {M l : ℕ} {I₀ J₀ r : ℝ} (hl0 : 0 < l) (hlM : l < M)
    {A : Finset (Fin M)} (hA : A.card = l) (hI : 0 < I₀) (hJ : 0 < J₀) :
    asympDenomSharp l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r M = I₀ + J₀ := by
  obtain ⟨hIa, hJa, _⟩ := homog_eq_summaries hl0 hlM hA hI hJ
  obtain ⟨hxM, hyM⟩ := homog_eq_xy_M (r := r) hl0 hlM hA hI hJ
  rw [asympDenomSharp_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    xOptSharp_eq_xOpt_of_eq rfl, yOptSharp_eq_yOpt_of_eq rfl, hxM, hyM, hIa, hJa]; ring

/-- Closed-form ARE in the homogeneous setup with known number of anomalies (`l = u`) when
`θ = I₀ / J₀ ≥ l / (M - l)`. -/
theorem asympRelEff_homog_eq_ge {M l : ℕ} {I₀ J₀ r K : ℝ} (hl0 : 0 < l) (hlM : l < M)
    {A : Finset (Fin M)} (hA : A.card = l) (hI : 0 < I₀) (hJ : 0 < J₀) (hK : 0 < K)
    (hKM : K ≤ (M : ℝ)) (hreg : J₀ * (l : ℝ) ≤ ((M - l : ℕ) : ℝ) * I₀) :
    let θ := I₀ / J₀
    asympRelEff l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K =
      (θ / (1 + θ)) * ((M : ℝ) / max (l : ℝ) K) +
        (1 / (1 + θ)) * (max (1 - (l : ℝ) / K) 0 / (1 - (l : ℝ) / (M : ℝ))) := by
  intro θ
  obtain ⟨hIa, hJa, _⟩ := homog_eq_summaries hl0 hlM hA hI hJ
  obtain ⟨hxK, hyK, _⟩ := homog_table1_ge (r := r) hl0 hlM hA hI hJ hreg hKM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [asympRelEff_def, asympDenomSharp_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hxK, hyK,
    hIa, hJa, homog_eq_denom_M hl0 hlM hA hI hJ,
    show 1 - (l : ℝ) / (M : ℝ) = ((M - l : ℕ) : ℝ) / (M : ℝ) by
      rw [Nat.cast_sub hlM.le]; field_simp [hM_pos.ne']]
  exact asympRelEff_homog_eq_aux hM_pos (Nat.cast_pos.mpr hl0) (Nat.cast_pos.mpr (by omega))
    hI hJ hK

/-- Closed-form ARE in the homogeneous setup with known number of anomalies (`l = u`) when
`θ = I₀ / J₀ < l / (M - l)`. -/
theorem asympRelEff_homog_eq_lt {M l : ℕ} {I₀ J₀ r K : ℝ} (hl0 : 0 < l) (hlM : l < M)
    {A : Finset (Fin M)} (hA : A.card = l) (hI : 0 < I₀) (hJ : 0 < J₀) (hK : 0 < K)
    (hKM : K ≤ (M : ℝ)) (hreg : ((M - l : ℕ) : ℝ) * I₀ < J₀ * (l : ℝ)) :
    let θ := I₀ / J₀
    asympRelEff l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K =
      (1 / (1 + θ)) * ((M : ℝ) / max ((M - l : ℕ) : ℝ) K) +
        (θ / (1 + θ)) * (max (1 - ((M - l : ℕ) : ℝ) / K) 0 / ((l : ℝ) / (M : ℝ))) := by
  intro θ
  obtain ⟨hIa, hJa, _⟩ := homog_eq_summaries hl0 hlM hA hI hJ
  obtain ⟨hxK, hyK, _⟩ := homog_table1_lt (r := r) hl0 hlM hA hI hJ hreg hKM
  have h1θ : 1 + θ ≠ 0 := by dsimp only [θ]; positivity
  have h1inv : 1 + J₀ / I₀ ≠ 0 := by positivity
  rw [show asympRelEff l l (fun _ ↦ I₀) (fun _ ↦ J₀) A r K =
      ((M : ℝ) / K) * ((min (K / ((M - l : ℕ) : ℝ)) 1 * J₀ +
        (max (K - ((M - l : ℕ) : ℝ)) 0 / (l : ℝ)) * I₀) / (J₀ + I₀)) by
      rw [asympRelEff_def, asympDenomSharp_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hxK, hyK,
        hIa, hJa, homog_eq_denom_M hl0 hlM hA hI hJ]; ring,
    asympRelEff_homog_eq_aux (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr hl0) hJ hI hK,
    show (J₀ / I₀) / (1 + J₀ / I₀) = 1 / (1 + θ) by
      dsimp only [θ]; field_simp [hI.ne', hJ.ne', h1θ, h1inv]; ring,
    show 1 / (1 + J₀ / I₀) = θ / (1 + θ) by
      dsimp only [θ]; field_simp [hI.ne', hJ.ne', h1θ, h1inv]; ring]

/-- Closed-form ARE in the symmetric homogeneous setup (`l < u`, `r = 1`, `I_i = J_j = I₀`,
`0 < K ≤ M`). -/
theorem asympRelEff_homog_lt {M l u : ℕ} {I₀ K : ℝ} (hlu : l < u) (huM : u ≤ M)
    {A : Finset (Fin M)} (hlA : l ≤ A.card) (hAu : A.card ≤ u) (hI : 0 < I₀)
    (hK : 0 < K) (hKM : K ≤ (M : ℝ)) :
    asympRelEff l u (fun _ ↦ I₀) (fun _ ↦ I₀) A 1 K =
      if A.card = l then (M : ℝ) / max ((M - l : ℕ) : ℝ) K
      else if A.card = u then (M : ℝ) / max (u : ℝ) K
      else 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hAl : A.card = l
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hAl h]
    exact asympRelEff_of_denom_min hI hK (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr (Nat.sub_le M l))
      (homog_table2_card_eq_l hlu huM hAl hI).2.2.2.2.1
      (homog_table2_card_eq_l hlu huM hAl hI).2.2.2.2.1
  · by_cases hAu' : A.card = u
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAl, ite_eq_left_iff.mpr fun h ↦ absurd hAu' h]
      exact asympRelEff_of_denom_min hI hK (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr huM)
        (homog_table2_card_eq_u hlu huM hAu' hI).2.2.2.2.1
        (homog_table2_card_eq_u hlu huM hAu' hI).2.2.2.2.1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hAl, ite_eq_right_iff.mpr fun h ↦ absurd h hAu',
        asympRelEff_def,
        (homog_table2_interior huM (by omega) (by omega) hI hKM).2.2.2.2.1,
        (homog_table2_interior huM (by omega) (by omega) hI le_rfl).2.2.2.2.1,
        div_self hMpos.ne', one_mul, mul_div_cancel_right₀ _ hI.ne']
      field_simp [hK.ne', hMpos.ne']

/-- Closed-form ARE in the two-tier heterogeneous setup (`M` even, `l < M / 2 < u ≤ M`, `r = 1`,
`φ ∈ (0, 1]`, `A = prefixSet M k`, `0 < K`). -/
theorem asympRelEff_hetero {M l u k : ℕ} {I₀ φ K : ℝ} (hM : 2 * (M / 2) = M)
    (hlm : l < M / 2) (hmu : M / 2 < u) (huM : u ≤ M) (hlk : l ≤ k) (hku : k ≤ u)
    (hI : 0 < I₀) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hK : 0 < K) :
    asympRelEff l u (heteroKL M I₀ φ) (heteroKL M I₀ φ) (prefixSet M k) 1 K =
      if k = l then (M : ℝ) / max ((φ + 1) * (M : ℝ) / 2 - (l : ℝ)) K
      else if k = u then (M : ℝ) / max ((1 - φ) * ((M : ℝ) / 2) + φ * (u : ℝ)) K
      else (M : ℝ) / max ((φ + 1) * (M : ℝ) / 2) K := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hkl : k = l
  · subst hkl; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hkm' : (k : ℝ) < (M : ℝ) / 2 := by rw [← half_cast_of_even hM]; exact_mod_cast hlm
    exact asympRelEff_of_denom_min hI hK (by nlinarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      (hetero_prefix_card_eq_l hM hlm hmu hI hφ0 hφ1).2.2.1
      (hetero_prefix_card_eq_l hM hlm hmu hI hφ0 hφ1).2.2.1
  · by_cases hku' : k = u
    · subst hku'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkM' : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr huM
      exact asympRelEff_of_denom_min hI hK (by nlinarith) (by nlinarith)
        (hetero_prefix_card_eq_u hM hlm hmu huM hI hφ0 hφ1).2.2.1
        (hetero_prefix_card_eq_u hM hlm hmu huM hI hφ0 hφ1).2.2.1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl, ite_eq_right_iff.mpr fun h ↦ absurd h hku']
      exact asympRelEff_of_denom_min hI hK (by positivity) (by nlinarith)
        (hetero_prefix_interior hM hlm hmu huM (by omega) (by omega) hI hφ0 hφ1).2.2.1
        (hetero_prefix_interior hM hlm hmu huM (by omega) (by omega) hI hφ0 hφ1).2.2.1

end TandemAndARE

/-! ### Simulation study analytical connections and rational ARE values -/

section SimulationStudy

/-- A homogeneous Gaussian location problem with common nonzero shift `μ` has constant symmetric
KL divergences `I_i = J_i = μ ^ 2 / 2`. -/
theorem gaussianLocationProblem_homog_kl {M l u : ℕ} (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (μ : ℝ) (hμ : μ ≠ 0) (i : Fin M) :
    (gaussianLocationProblem hl_le hu_le hl_eq (fun _ ↦ μ) (fun _ ↦ hμ)).anomKL i = μ ^ 2 / 2 ∧
      (gaussianLocationProblem hl_le hu_le hl_eq (fun _ ↦ μ) (fun _ ↦ hμ)).nullKL i =
        μ ^ 2 / 2 :=
  ⟨gaussianLocationProblem_anomKL hl_le hu_le hl_eq (fun _ ↦ μ) (fun _ ↦ hμ) i,
    gaussianLocationProblem_nullKL hl_le hu_le hl_eq (fun _ ↦ μ) (fun _ ↦ hμ) i⟩

/-- A two-tier Gaussian location problem with shifts `μ` on `i < M / 2` and `2 * μ` on `i ≥ M / 2`
realizes `heteroKL M (μ ^ 2 / 2) (1 / 4)`. -/
theorem gaussianLocationProblem_twoTier_kl {M l u : ℕ} (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (μ : ℝ) (hμ : μ ≠ 0) (i : Fin M) :
    let shift : Fin M → ℝ := fun j ↦ if j.val < M / 2 then μ else 2 * μ
    have hshift : ∀ j, shift j ≠ 0 := fun j ↦ by
      dsimp only [shift]; split_ifs <;> simp [hμ]
    (gaussianLocationProblem hl_le hu_le hl_eq shift hshift).anomKL i =
        heteroKL M (μ ^ 2 / 2) (1 / 4) i ∧
      (gaussianLocationProblem hl_le hu_le hl_eq shift hshift).nullKL i =
        heteroKL M (μ ^ 2 / 2) (1 / 4) i := by
  intro shift hshift; constructor
  · rw [gaussianLocationProblem_anomKL, heteroKL_apply]; dsimp only [shift]; split_ifs <;> ring
  · rw [gaussianLocationProblem_nullKL, heteroKL_apply]; dsimp only [shift]; split_ifs <;> ring

/-- In the homogeneous Gaussian simulation setup (`M = 10`, `l = 1`, `u = 6`, `K = 5`, `r = 1`),
sampling in tandem is asymptotically optimal under `P_A` whenever `1 < |A| < 6`. -/
theorem simHomogProblem_tandem_asymptoticallyOptimal {Ω : Type*} [MeasurableSpace Ω]
    (S : AnomalySpace simHomogProblem Ω) {A : Finset (Fin simHomogProblem.M)}
    (hlA : 1 < A.card) (hAu : A.card < 6) :
    IsAsymptoticallyOptimalUnder simHomogProblem S
      (paperStoppingRule simHomogProblem S (tandemRule simHomogProblem Ω 5 (by decide)))
      5 1 A := by
  have hA : A ∈ simHomogProblem.admissibleSets := ⟨by simpa using hlA.le, by simpa using hAu.le⟩
  simpa using tandemRule_asymptoticallyOptimal_under simHomogProblem S (by decide) hA
    simHomogProblem_anomKL simHomogProblem_nullKL (by norm_num) (K := 5) (by omega) (by decide)
    (Or.inl ⟨hlA, hAu⟩)

private lemma simHomogProblem_ARE_formula {A : Finset (Fin simHomogProblem.M)}
    (hlA : 1 ≤ A.card) (hAu : A.card ≤ 6) :
    asympRelEff 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 =
      if A.card = 1 then (10 : ℝ) / max ((10 - 1 : ℕ) : ℝ) 5
      else if A.card = 6 then (10 : ℝ) / max (6 : ℝ) 5 else 1 := by
  rw [show simHomogProblem.anomKL = fun _ ↦ (1 / 8 : ℝ) from funext simHomogProblem_anomKL,
    show simHomogProblem.nullKL = fun _ ↦ (1 / 8 : ℝ) from funext simHomogProblem_nullKL,
    asympRelEff_homog_lt (by omega) (by decide) hlA hAu (by norm_num) (by norm_num) (by norm_num)]
  simp only [simHomogProblem_M]; norm_num

/-- Analytical ARE for the homogeneous Gaussian simulation setup (`M = 10`, `K = 5`, `l = 1`,
`u = 6`, `r = 1`) at `|A| = 1`: `ARE = 10 / 9`. -/
theorem simHomogProblem_ARE_card_eq_one {A : Finset (Fin simHomogProblem.M)}
    (hcard : A.card = 1) :
    asympRelEff 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 10 / 9 := by
  rw [simHomogProblem_ARE_formula (by omega) (by omega), hcard]; norm_num

/-- Analytical ARE for the homogeneous Gaussian simulation setup (`M = 10`, `K = 5`, `l = 1`,
`u = 6`, `r = 1`) in the interior `1 < |A| < 6`: `ARE = 1`. -/
theorem simHomogProblem_ARE_interior {A : Finset (Fin simHomogProblem.M)}
    (hlA : 1 < A.card) (hAu : A.card < 6) :
    asympRelEff 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 1 := by
  rw [simHomogProblem_ARE_formula hlA.le hAu.le,
    ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Analytical ARE for the homogeneous Gaussian simulation setup (`M = 10`, `K = 5`, `l = 1`,
`u = 6`, `r = 1`) at `|A| = 6`: `ARE = 10 / 6 = 5 / 3`. -/
theorem simHomogProblem_ARE_card_eq_six {A : Finset (Fin simHomogProblem.M)}
    (hcard : A.card = 6) :
    asympRelEff 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 3 := by
  rw [simHomogProblem_ARE_formula (by omega) (by omega), hcard]; norm_num

private lemma simHeteroProblem_ARE_formula {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    asympRelEff 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL
      (prefixSet simHeteroProblem.M k) 1 5 =
      if k = 1 then (10 : ℝ) / max (((1 / 4 : ℝ) + 1) * 10 / 2 - 1) 5
      else if k = 6 then (10 : ℝ) / max ((1 - (1 / 4 : ℝ)) * (10 / 2) + (1 / 4) * 6) 5
      else (10 : ℝ) / max (((1 / 4 : ℝ) + 1) * 10 / 2) 5 := by
  have hkl : simHeteroProblem.anomKL = heteroKL simHeteroProblem.M (1 / 8) (1 / 4) ∧
      simHeteroProblem.nullKL = heteroKL simHeteroProblem.M (1 / 8) (1 / 4) := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
      first | rw [simHeteroProblem_anomKL, heteroKL_apply]
            | rw [simHeteroProblem_nullKL, heteroKL_apply]
    all_goals
      change (if i.val < 5 then (1 / 8 : ℝ) else 1 / 2) =
        if i.val < 10 / 2 then 1 / 8 else (1 / 8 : ℝ) / (1 / 4)
      split_ifs <;> norm_num
  rw [hkl.1, hkl.2, asympRelEff_hetero (by decide) (by decide) (by decide) (by decide) hk1 hk6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), simHeteroProblem_M]; norm_num

/-- Analytical ARE for the heterogeneous Gaussian simulation setup (`M = 10`, `K = 5`, `l = 1`,
`u = 6`, `φ = 1 / 4`, `r = 1`) at `A = prefixSet 10 1`: `ARE = 10 / (21 / 4) = 40 / 21`. -/
theorem simHeteroProblem_ARE_card_eq_one :
    asympRelEff 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL
      (prefixSet simHeteroProblem.M 1) 1 5 = 40 / 21 := by
  rw [simHeteroProblem_ARE_formula le_rfl (by omega)]; norm_num

/-- Analytical ARE for the heterogeneous Gaussian simulation setup (`M = 10`, `K = 5`, `l = 1`,
`u = 6`, `φ = 1 / 4`, `r = 1`) at `A = prefixSet 10 k` with `1 < k < 6`:
`ARE = 10 / (25 / 4) = 8 / 5`. -/
theorem simHeteroProblem_ARE_interior {k : ℕ} (hk1 : 1 < k) (hk6 : k < 6) :
    asympRelEff 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL
      (prefixSet simHeteroProblem.M k) 1 5 = 8 / 5 := by
  rw [simHeteroProblem_ARE_formula hk1.le hk6.le,
    ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]; norm_num

/-- Analytical ARE for the heterogeneous Gaussian simulation setup (`M = 10`, `K = 5`, `l = 1`,
`u = 6`, `φ = 1 / 4`, `r = 1`) at `A = prefixSet 10 6`: `ARE = 10 / (21 / 4) = 40 / 21`. -/
theorem simHeteroProblem_ARE_card_eq_six :
    asympRelEff 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL
      (prefixSet simHeteroProblem.M 6) 1 5 = 40 / 21 := by
  rw [simHeteroProblem_ARE_formula (by omega) le_rfl]; norm_num

end SimulationStudy

end Papers.arxiv_2111_09989

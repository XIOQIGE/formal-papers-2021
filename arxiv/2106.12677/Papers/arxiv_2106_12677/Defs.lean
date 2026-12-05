module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Coarse Structural Nested Mean Models: Setting, Assumptions, and Estimating Functions

Foundational definitions for Judith J. Lok, *Optimal estimation of coarse structural nested mean
models with application to initiating ART in HIV infected patients* (`arXiv:2106.12677`):

1. Generic conditional-expectation tools: lifting conditional independence from indicators to
   arbitrary integrable observables (`condExp_sup_eq_of_condIndep`), and event-restricted
   conditional expectations `condExpOn E m P f := (P.restrict E)[f | m]` together with their
   equivalence on history atoms (`indicator_condExpOn_ae_eq`).
2. Longitudinal causal setting (§2): `CoarseSNMMProcess` over discrete visit times `0, ..., K + 1`,
   histories `histL`, `sigmaL`, `sigmaABefore`, `sigmaG`, `sigmaH`, and initiation time `initTime`.
3. Coarse SNMM (`coarseSNMMFn`, Def. `\ref{gamma}`), parametric models (`IsCorrectSNMMModel`,
   Assumption `\ref{model}`), propensity score `propensityTrue`, `exART3Gamma`, and `exART8Gamma`.
4. Identifying assumptions (§4, §9): `IsNoUnmeasuredConfounding` (Assumption `\ref{intconf}`),
   `IsConsistent` (Assumption `\ref{cons}`), and `HasRestrictedWindow`
   (Assumption `\ref{modelappl}`).
5. Blipped-down mimicking outcomes `mimickingH` / `mimickingHParam` (Def. `\ref{Hdef}`), treated
   time count `treatedCount` (`Tr(m, k)`), estimating functions `estFnG`, `estFnGStar`,
   `estFnGStarModel` (Def. `\ref{Gstar}`), IPCW weights `ipcwWeight`, and 1-year window variants.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology

namespace Papers.arxiv_2106_12677

/-! ### 1. Generic Conditional Expectation and Event-Conditioning Tools -/

section CondExpTools

/-- Real indicator of a Boolean value (`true ↦ 1`, `false ↦ 0`). -/
def boolInd (b : Bool) : ℝ := if b then 1 else 0

lemma boolInd_def (b : Bool) : boolInd b = if b then 1 else 0 := rfl
@[simp] lemma boolInd_true : boolInd true = 1 := rfl
@[simp] lemma boolInd_false : boolInd false = 0 := rfl

lemma boolInd_sq (b : Bool) : boolInd b ^ 2 = boolInd b := by cases b <;> norm_num
lemma boolInd_mul_self (b : Bool) : boolInd b * boolInd b = boolInd b := by cases b <;> norm_num

lemma boolInd_sub_sq (b : Bool) (p : ℝ) :
    (boolInd b - p) ^ 2 = (1 - 2 * p) * boolInd b + p ^ 2 := by
  cases b <;> simp [boolInd]; ring

lemma measurable_boolInd {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Bool} (hA : Measurable A) :
    Measurable (fun ω ↦ boolInd (A ω)) := by
  have heq : (fun ω ↦ boolInd (A ω)) = {ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; cases h : A ω <;> simp [boolInd, h]
  rw [heq]
  exact measurable_const.indicator (hA (measurableSet_singleton true))

lemma ae_all_finset {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : α → Ω → Prop}
    (s : Finset α) (hp : ∀ a ∈ s, ∀ᵐ ω ∂μ, p a ω) : ∀ᵐ ω ∂μ, ∀ a ∈ s, p a ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
  | @insert a t _ ih =>
    filter_upwards [hp a (Finset.mem_insert_self a t),
      ih fun b hb ↦ hp b (Finset.mem_insert_of_mem hb)] with ω ha ht b hb
    rcases Finset.mem_insert.mp hb with rfl | hmem
    · exact ha
    · exact ht b hmem

private lemma exists_seq_simple_approx {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) :
    ∃ (s : ℕ → Ω → ℝ) (vals : ℕ → Finset ℝ) (pre : ℕ → ℝ → Set Ω),
      (∀ n, s n = ∑ c ∈ vals n, fun ω ↦ c * (pre n c).indicator (fun _ ↦ (1 : ℝ)) ω) ∧
      (∀ n c, c ∈ vals n → MeasurableSet (pre n c)) ∧
      (∀ n, Measurable (s n)) ∧
      (∀ n ω, ‖s n ω‖ ≤ 2 * ‖f ω‖) ∧
      (∀ ω, Tendsto (fun n ↦ s n ω) atTop (𝓝 (f ω))) := by
  let g : ℕ → SimpleFunc Ω ℝ := SimpleFunc.approxOn f hf Set.univ 0 (Set.mem_univ 0)
  refine ⟨fun n ↦ ⇑(g n), fun n ↦ (g n).range, fun n c ↦ g n ⁻¹' {c},
    fun n ↦ ?_, fun n c _ ↦ (g n).measurableSet_preimage {c}, fun n ↦ (g n).measurable,
    fun n ω ↦ ?_, fun ω ↦ ?_⟩
  · ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (g n ω)]
    · simp
    · intro b _ hne
      simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro hnot
      exact absurd (SimpleFunc.mem_range_self (g n) ω) hnot
  · simpa only [two_mul] using SimpleFunc.norm_approxOn_zero_le hf (Set.mem_univ (0 : ℝ)) ω n
  · exact SimpleFunc.tendsto_approxOn hf (Set.mem_univ (0 : ℝ)) (by simp : f ω ∈ closure Set.univ)

/-- Lift conditional independence `CondIndep mG mF mH` from indicators (via `TauCeti`) to any
`mH`-measurable integrable real random variable `f` on a finite measure space. -/
theorem condExp_sup_eq_of_condIndep {Ω : Type*} {mF mG mH mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ) {f : Ω → ℝ}
    (hf_m : Measurable[mH] f) (hf_int : Integrable f μ) :
    μ[f | mF ⊔ mG] =ᵐ[μ] μ[f | mG] := by
  obtain ⟨s, vals, pre, hsum_fn, hpre_meas, hs_meas, hs_bd, hs_lim⟩ :=
    @exists_seq_simple_approx Ω mH f hf_m
  have hs_eq : ∀ n : ℕ, μ[s n | mF ⊔ mG] =ᵐ[μ] μ[s n | mG] := by
    intro n
    have hterm_int : ∀ c ∈ vals n,
        Integrable (fun ω ↦ c * (pre n c).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
      intro c hc
      exact ((integrable_const (1 : ℝ)).indicator (hmH _ (hpre_meas n c hc))).const_mul c
    have hci_term : ∀ c ∈ vals n,
        μ[fun ω ↦ c * (pre n c).indicator (fun _ ↦ (1 : ℝ)) ω | mF ⊔ mG] =ᵐ[μ]
          μ[fun ω ↦ c * (pre n c).indicator (fun _ ↦ (1 : ℝ)) ω | mG] := by
      intro c hc
      have h1 := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmF hmG hmH hCI
        (hpre_meas n c hc)
      filter_upwards [condExp_smul c ((pre n c).indicator (fun _ ↦ (1 : ℝ))) (mF ⊔ mG),
        condExp_smul c ((pre n c).indicator (fun _ ↦ (1 : ℝ))) mG, h1] with ω ha hb hc'
      change μ[c • (pre n c).indicator (fun _ ↦ (1 : ℝ)) | mF ⊔ mG] ω =
        μ[c • (pre n c).indicator (fun _ ↦ (1 : ℝ)) | mG] ω
      rw [ha, hb, Pi.smul_apply, Pi.smul_apply, hc']
    have hlhs := condExp_finsetSum (s := vals n)
      (f := fun c ω ↦ c * (pre n c).indicator (fun _ ↦ (1 : ℝ)) ω) hterm_int (mF ⊔ mG)
    have hrhs := condExp_finsetSum (s := vals n)
      (f := fun c ω ↦ c * (pre n c).indicator (fun _ ↦ (1 : ℝ)) ω) hterm_int mG
    rw [hsum_fn n]
    filter_upwards [hlhs, hrhs, ae_all_finset (vals n) hci_term] with ω hL hR hall
    rw [hL, hR]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun c hc ↦ hall c hc
  have hsn_int (n : ℕ) : Integrable (s n) μ := by
    have hmeas : AEStronglyMeasurable (s n) μ :=
      ((hs_meas n).mono hmH le_rfl).aestronglyMeasurable
    exact (hf_int.norm.const_mul 2).mono' hmeas (Eventually.of_forall fun ω ↦ hs_bd n ω)
  have hl1 : Tendsto (fun n ↦ eLpNorm (f - s n) 1 μ) atTop (𝓝 0) := by
    have hsub_tend : Tendsto (fun n ↦ ∫ ω, ‖f ω - s n ω‖ ∂μ) atTop (𝓝 0) := by
      have hdom : ∀ n, ∀ᵐ ω ∂μ, ‖‖f ω - s n ω‖‖ ≤ 3 * ‖f ω‖ := fun n ↦
        Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖f ω - s n ω‖ ≤ ‖f ω‖ + ‖s n ω‖ := norm_sub_le _ _
            _ ≤ ‖f ω‖ + 2 * ‖f ω‖ := by linarith [hs_bd n ω]
            _ = 3 * ‖f ω‖ := by ring
      have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ‖f ω - s n ω‖) atTop (𝓝 0) :=
        Eventually.of_forall fun ω ↦ by
          simpa [sub_self, norm_zero] using
            ((tendsto_const_nhds (x := f ω)).sub (hs_lim ω)).norm
      have hm_n : ∀ n, AEStronglyMeasurable (fun ω ↦ ‖f ω - s n ω‖) μ := fun n ↦
        ((hf_m.mono hmH le_rfl).sub ((hs_meas n).mono hmH le_rfl)).norm.aestronglyMeasurable
      simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ 3 * ‖f ω‖) hm_n
        (hf_int.norm.const_mul 3) hdom hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hsub_tend) (fun _ ↦ bot_le) fun n ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hf_int.sub (hsn_int n)).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hf_int.sub (hsn_int n))]
    rfl
  have hl1_fg : Tendsto (fun n ↦ eLpNorm (μ[f | mF ⊔ mG] - μ[s n | mF ⊔ mG]) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1 (fun _ ↦ bot_le) fun n ↦ by
      refine (eLpNorm_congr_ae (condExp_sub hf_int (hsn_int n) (mF ⊔ mG)).symm).trans_le ?_
      exact eLpNorm_condExp_le_eLpNorm (m := mF ⊔ mG) (f - s n) le_rfl
  have hl1_g : Tendsto (fun n ↦ eLpNorm (μ[f | mG] - μ[s n | mG]) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1 (fun _ ↦ bot_le) fun n ↦ by
      refine (eLpNorm_congr_ae (condExp_sub hf_int (hsn_int n) mG).symm).trans_le ?_
      exact eLpNorm_condExp_le_eLpNorm (m := mG) (f - s n) le_rfl
  have hzero : eLpNorm (μ[f | mF ⊔ mG] - μ[f | mG]) 1 μ = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using hl1_fg.add hl1_g) fun n ↦ ?_) bot_le
    calc eLpNorm (μ[f | mF ⊔ mG] - μ[f | mG]) 1 μ
        = eLpNorm ((μ[f | mF ⊔ mG] - μ[s n | mF ⊔ mG]) +
            (μ[s n | mG] - μ[f | mG])) 1 μ := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [hs_eq n] with ω hω
          simp only [Pi.add_apply, Pi.sub_apply]
          rw [hω]; ring
      _ ≤ eLpNorm (μ[f | mF ⊔ mG] - μ[s n | mF ⊔ mG]) 1 μ +
            eLpNorm (μ[s n | mG] - μ[f | mG]) 1 μ :=
          eLpNorm_add_le le_rfl
      _ = eLpNorm (μ[f | mF ⊔ mG] - μ[s n | mF ⊔ mG]) 1 μ +
            eLpNorm (μ[f | mG] - μ[s n | mG]) 1 μ := by
          congr 1; rw [← neg_sub (μ[f | mG]), eLpNorm_neg]
  filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp hzero] with ω hω
  exact sub_eq_zero.mp hω

/-- Event-restricted conditional expectation `E[f | m, E] := (P.restrict E)[f | m]`. -/
def condExpOn {Ω : Type*} {mΩ : MeasurableSpace Ω} (E : Set Ω) (m : MeasurableSpace Ω)
    (P : Measure[mΩ] Ω) (f : Ω → ℝ) : Ω → ℝ :=
  (P.restrict E)[f | m]

lemma condExpOn_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (E : Set Ω) (m : MeasurableSpace Ω)
    (P : Measure[mΩ] Ω) (f : Ω → ℝ) : condExpOn E m P f = (P.restrict E)[f | m] := rfl

lemma stronglyMeasurable_condExpOn {Ω : Type*} {mΩ : MeasurableSpace Ω} (E : Set Ω)
    (m : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (f : Ω → ℝ) :
    StronglyMeasurable[m] (condExpOn E m P f) :=
  stronglyMeasurable_condExp

lemma measurable_condExpOn {Ω : Type*} {mΩ : MeasurableSpace Ω} (E : Set Ω)
    (m : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (f : Ω → ℝ) :
    Measurable[m] (condExpOn E m P f) :=
  stronglyMeasurable_condExp.measurable

lemma condExpOn_congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Set Ω}
    {m : MeasurableSpace Ω} {P : Measure[mΩ] Ω} {f g : Ω → ℝ} (h : f =ᵐ[P.restrict E] g) :
    condExpOn E m P f =ᵐ[P.restrict E] condExpOn E m P g :=
  condExp_congr_ae h

/-- If a generator family `X i` is constant on `E` for each `i ∈ s`, then every measurable set
in `⨆ i ∈ s, comap (X i)` intersects `E` in either `∅` or `E`. -/
theorem atom_of_const_on_iSup {Ω ι α : Type*} [mα : MeasurableSpace α] {X : ι → Ω → α}
    (s : Finset ι) {E : Set Ω}
    (hconst : ∀ i ∈ s, ∀ ω₁ ∈ E, ∀ ω₂ ∈ E, X i ω₁ = X i ω₂)
    {B : Set Ω} (hB : MeasurableSet[⨆ i ∈ s, MeasurableSpace.comap (X i) mα] B) :
    B ∩ E = ∅ ∨ B ∩ E = E := by
  let C : MeasurableSpace Ω :=
    { MeasurableSet' := fun A ↦ A ∩ E = ∅ ∨ A ∩ E = E
      measurableSet_empty := Or.inl (Set.empty_inter E)
      measurableSet_compl := by
        rintro A (h0 | h1)
        · right
          ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff]
          constructor
          · exact fun h ↦ h.2
          · intro hωE
            have hnot : ω ∉ A ∩ E := by rw [h0]; exact id
            exact ⟨fun hA ↦ hnot ⟨hA, hωE⟩, hωE⟩
        · left
          ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hnot hωE
          have hmem : ω ∈ A ∩ E := by rw [h1]; exact hωE
          exact hnot hmem.1
      measurableSet_iUnion := by
        intro f hf
        by_cases hex : ∃ n, f n ∩ E = E
        · right
          obtain ⟨n₀, hn₀⟩ := hex
          ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion]
          constructor
          · exact fun h ↦ h.2
          · intro hωE
            have hmem : ω ∈ f n₀ ∩ E := by rw [hn₀]; exact hωE
            exact ⟨⟨n₀, hmem.1⟩, hωE⟩
        · left
          push Not at hex
          ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false,
            iff_false, not_and]
          rintro ⟨n, hn⟩ hωE
          rcases hf n with h0 | h1
          · have hmem : ω ∈ f n ∩ E := ⟨hn, hωE⟩
            rw [h0] at hmem; exact hmem
          · exact hex n h1 }
  have hle : (⨆ i ∈ s, MeasurableSpace.comap (X i) mα) ≤ C := by
    refine iSup₂_le fun i hi B ⟨U, _, hBU⟩ ↦ ?_
    change B ∩ E = ∅ ∨ B ∩ E = E
    rw [← hBU]
    by_cases hex : ∃ ω₀ ∈ E, X i ω₀ ∈ U
    · right
      obtain ⟨ω₀, hω₀, hU⟩ := hex
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h ↦ h.2, fun hωE ↦ ⟨(hconst i hi ω hωE ω₀ hω₀).symm ▸ hU, hωE⟩⟩
    · left
      push Not at hex
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun hU hωE ↦ hex ω hωE hU
  exact hle B hB

private lemma exists_inter_eq_of_sup_on_event {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω)
    {E : Set Ω} (hE_atom : ∀ B, MeasurableSet[m₂] B → B ∩ E = ∅ ∨ B ∩ E = E)
    {s : Set Ω} (hs : MeasurableSet[m₁ ⊔ m₂] s) :
    ∃ t : Set Ω, MeasurableSet[m₁] t ∧ s ∩ E = t ∩ E := by
  let C : MeasurableSpace Ω :=
    { MeasurableSet' := fun A ↦ ∃ t, MeasurableSet[m₁] t ∧ A ∩ E = t ∩ E
      measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m₁, by simp⟩
      measurableSet_compl := by
        rintro A ⟨t, ht, hAt⟩
        refine ⟨tᶜ, ht.compl, ?_⟩
        ext ω
        have hmem := (Set.ext_iff.mp hAt) ω
        simp only [Set.mem_inter_iff, Set.mem_compl_iff] at hmem ⊢
        tauto
      measurableSet_iUnion := by
        intro f hf
        choose t ht hft using hf
        refine ⟨⋃ n, t n, MeasurableSet.iUnion ht, ?_⟩
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨n, hn⟩, hωE⟩
          have hmem := (Set.ext_iff.mp (hft n) ω).mp ⟨hn, hωE⟩
          exact ⟨⟨n, hmem.1⟩, hωE⟩
        · rintro ⟨⟨n, hn⟩, hωE⟩
          have hmem := (Set.ext_iff.mp (hft n) ω).mpr ⟨hn, hωE⟩
          exact ⟨⟨n, hmem.1⟩, hωE⟩ }
  have hm₁C : m₁ ≤ C := fun A hA ↦ ⟨A, hA, rfl⟩
  have hm₂C : m₂ ≤ C := by
    intro B hB
    rcases hE_atom B hB with h0 | h1
    · exact ⟨∅, @MeasurableSet.empty Ω m₁, by simpa using h0⟩
    · exact ⟨Set.univ, @MeasurableSet.univ Ω m₁, by simpa using h1⟩
  exact (sup_le hm₁C hm₂C) s hs

/-- On an atom event `E ∈ m₂` on which every `m₂`-measurable set restricts to `∅` or `E`,
the event-restricted conditional expectation `(P.restrict E)[f | m₁]` agrees a.e. on `E`
with `P[f | m₁ ⊔ m₂]`. -/
theorem indicator_condExpOn_ae_eq {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {E : Set Ω} (hEm₂ : MeasurableSet[m₂] E)
    (hE_atom : ∀ B, MeasurableSet[m₂] B → B ∩ E = ∅ ∨ B ∩ E = E)
    {f : Ω → ℝ} (hf : Integrable f P) :
    E.indicator (condExpOn E m₁ P f) =ᵐ[P] E.indicator (P[f | m₁ ⊔ m₂]) := by
  have hm12 : m₁ ⊔ m₂ ≤ mΩ := sup_le hm₁ hm₂
  have hEm12 : MeasurableSet[m₁ ⊔ m₂] E := (le_sup_right : m₂ ≤ m₁ ⊔ m₂) E hEm₂
  have hEmΩ : MeasurableSet[mΩ] E := hm₂ E hEm₂
  have hL_meas : AEStronglyMeasurable[m₁ ⊔ m₂] (E.indicator (condExpOn E m₁ P f)) P :=
    ((stronglyMeasurable_condExpOn E m₁ P f).mono le_sup_left).indicator hEm12
      |>.aestronglyMeasurable
  have hR_meas : AEStronglyMeasurable[m₁ ⊔ m₂] (E.indicator (P[f | m₁ ⊔ m₂])) P :=
    (stronglyMeasurable_condExp.indicator hEm12).aestronglyMeasurable
  have hL_int : Integrable (E.indicator (condExpOn E m₁ P f)) P := by
    rw [integrable_indicator_iff hEmΩ]
    exact (integrable_condExp : Integrable ((P.restrict E)[f | m₁]) (P.restrict E))
  have hR_int : Integrable (E.indicator (P[f | m₁ ⊔ m₂])) P :=
    integrable_condExp.indicator hEmΩ
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm12
    (fun s _ _ ↦ hL_int.integrableOn) (fun s _ _ ↦ hR_int.integrableOn)
    (fun s hs _ ↦ ?_) hL_meas hR_meas
  obtain ⟨t, ht, hst⟩ := exists_inter_eq_of_sup_on_event m₁ m₂ hE_atom hs
  have hL : ∫ ω in s, E.indicator (condExpOn E m₁ P f) ω ∂P =
      ∫ ω in s ∩ E, f ω ∂P := by
    rw [setIntegral_indicator hEmΩ, hst, ← Measure.restrict_restrict (hm₁ t ht)]
    change ∫ ω in t, (P.restrict E)[f | m₁] ω ∂(P.restrict E) = _
    rw [setIntegral_condExp hm₁ hf.integrableOn ht,
      Measure.restrict_restrict (hm₁ t ht), ← hst]
  have hR : ∫ ω in s, E.indicator (P[f | m₁ ⊔ m₂]) ω ∂P =
      ∫ ω in s ∩ E, f ω ∂P := by
    rw [setIntegral_indicator hEmΩ,
      setIntegral_condExp hm12 hf (@MeasurableSet.inter Ω (m₁ ⊔ m₂) s E hs hEm12)]
  rw [hL, hR]

end CondExpTools

/-! ### 2. Longitudinal Coarse SNMM System (§2, §3, §4, §5) -/

section LongitudinalSystem

/-- Longitudinal observational and counterfactual stochastic process on visits `0, ..., K + 1`
(Lok 2021, `arXiv:2106.12677`, §2). `outcomeOfCov` extracts `Y_k` from `L_k`, and `A_k` is a
monotone binary treatment initiation process on `0, ..., K`. -/
structure CoarseSNMMProcess (K : ℕ) (Ω Cov : Type*) [MeasurableSpace Ω]
    [MeasurableSpace Cov] where
  /-- Time-varying covariate vector `L_k` at visit `k`. -/
  L : ℕ → Ω → Cov
  /-- Extraction of outcome `Y_k` from covariate vector `L_k`. -/
  outcomeOfCov : Cov → ℝ
  /-- Monotone binary treatment indicator `A_k ∈ {false, true}` at visit `k ≤ K`. -/
  A : ℕ → Ω → Bool
  /-- Counterfactual covariate history under "no treatment" `L_k^{(∅)}`. -/
  L0 : ℕ → Ω → Cov
  /-- Counterfactual outcome under "no treatment" `Y_k^{(∅)}`. -/
  Y0 : ℕ → Ω → ℝ
  /-- Counterfactual outcome `Y_k^{(m)}` under treatment initiation at time `m`. -/
  Ym : ℕ → ℕ → Ω → ℝ
  measurable_L : ∀ k, Measurable (L k)
  measurable_outcomeOfCov : Measurable outcomeOfCov
  measurable_A : ∀ k, Measurable (A k)
  measurable_L0 : ∀ k, Measurable (L0 k)
  measurable_Y0 : ∀ k, Measurable (Y0 k)
  measurable_Ym : ∀ m k, Measurable (Ym m k)
  monotone_A : ∀ k < K, ∀ ω, A k ω = true → A (k + 1) ω = true

namespace CoarseSNMMProcess

variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Observed outcome `Y_k` at visit `k` (contained in `L_k`). -/
def Y (k : ℕ) (ω : Ω) : ℝ := sys.outcomeOfCov (sys.L k ω)

lemma measurable_Y (k : ℕ) : Measurable (sys.Y k) :=
  sys.measurable_outcomeOfCov.comp (sys.measurable_L k)

/-- Treatment initiation time `T` (`K + 1` if treatment was never initiated on `0..K`). -/
def initTime (ω : Ω) : ℕ :=
  ∑ m ∈ Finset.range (K + 1), if sys.A m ω then 0 else 1

/-- Number of treated visits `Tr(m, k)` between times `m` and `k` (`∑_{j=m}^{k-1} A_j`). -/
def treatedCount (m k : ℕ) (ω : Ω) : ℕ :=
  ∑ j ∈ Finset.Ico m k, if sys.A j ω then 1 else 0

/-- Event `{A_0 = 0, ..., A_{m-1} = 0}` (`overlineAZero 0 = Set.univ`). -/
def overlineAZero (m : ℕ) : Set Ω := {ω | ∀ j < m, sys.A j ω = false}

/-- Event `{T = m}` where treatment was initiated at time `m`. -/
def initTimeEq (m : ℕ) : Set Ω := {ω | sys.initTime ω = m}

lemma initTimeEq_def (m : ℕ) : sys.initTimeEq m = {ω | sys.initTime ω = m} := rfl

@[simp]
lemma mem_initTimeEq {m : ℕ} {ω : Ω} : ω ∈ sys.initTimeEq m ↔ sys.initTime ω = m := Iff.rfl

/-- Observed covariate history `\overline{L}_m = (L_0, ..., L_m)`. -/
def histL (m : ℕ) (ω : Ω) : Fin (m + 1) → Cov := fun j ↦ sys.L j ω

/-- Counterfactual covariate history `\overline{L}_m^{(∅)} = (L_0^{(∅)}, ..., L_m^{(∅)})`. -/
def histL0 (m : ℕ) (ω : Ω) : Fin (m + 1) → Cov := fun j ↦ sys.L0 j ω

lemma measurable_histL (m : ℕ) : Measurable (sys.histL m) :=
  measurable_pi_iff.mpr fun j ↦ sys.measurable_L j

lemma measurable_histL0 (m : ℕ) : Measurable (sys.histL0 m) :=
  measurable_pi_iff.mpr fun j ↦ sys.measurable_L0 j

/-- Sub-σ-algebra `σ(\overline{L}_m)` generated by observed covariates up to time `m`. -/
@[instance_reducible]
def sigmaL (m : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (sys.histL m) inferInstance

/-- Sub-σ-algebra `σ(\overline{L}_m^{(∅)})` generated by untreated covariates up to `m`. -/
@[instance_reducible]
def sigmaL0 (m : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (sys.histL0 m) inferInstance

/-- Sub-σ-algebra `σ(\overline{A}_{m-1})` generated by treatments before time `m`
(`⊥` if `m = 0`). -/
@[instance_reducible]
def sigmaABefore (m : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Finset.range m, MeasurableSpace.comap (sys.A j) inferInstance

/-- Sub-σ-algebra `σ(\overline{L}_m, \overline{A}_{m-1})`. -/
@[instance_reducible]
def sigmaG (m : ℕ) : MeasurableSpace Ω := sys.sigmaL m ⊔ sys.sigmaABefore m

lemma sigmaG_def (m : ℕ) : sys.sigmaG m = sys.sigmaL m ⊔ sys.sigmaABefore m := rfl

/-- Sub-σ-algebra `σ(\overline{L}_m, \overline{A}_m)`. -/
@[instance_reducible]
def sigmaH (m : ℕ) : MeasurableSpace Ω := sys.sigmaL m ⊔ sys.sigmaABefore (m + 1)

lemma sigmaH_def (m : ℕ) : sys.sigmaH m = sys.sigmaL m ⊔ sys.sigmaABefore (m + 1) := rfl

lemma sigmaL_le (m : ℕ) : sys.sigmaL m ≤ ‹MeasurableSpace Ω› :=
  (sys.measurable_histL m).comap_le

lemma sigmaL0_le (m : ℕ) : sys.sigmaL0 m ≤ ‹MeasurableSpace Ω› :=
  (sys.measurable_histL0 m).comap_le

lemma sigmaABefore_le (m : ℕ) : sys.sigmaABefore m ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun j _ ↦ (sys.measurable_A j).comap_le

lemma sigmaG_le (m : ℕ) : sys.sigmaG m ≤ ‹MeasurableSpace Ω› :=
  sup_le (sys.sigmaL_le m) (sys.sigmaABefore_le m)

lemma sigmaH_le (m : ℕ) : sys.sigmaH m ≤ ‹MeasurableSpace Ω› :=
  sup_le (sys.sigmaL_le m) (sys.sigmaABefore_le (m + 1))

lemma sigmaL_mono {m n : ℕ} (hmn : m ≤ n) : sys.sigmaL m ≤ sys.sigmaL n := by
  let proj : (Fin (n + 1) → Cov) → (Fin (m + 1) → Cov) :=
    fun v j ↦ v ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.add_le_add_right hmn 1)⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hcomp : sys.histL m = proj ∘ sys.histL n := by
    ext ω j; simp [proj, histL]
  rw [sigmaL, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

lemma sigmaABefore_mono {m n : ℕ} (hmn : m ≤ n) :
    sys.sigmaABefore m ≤ sys.sigmaABefore n :=
  iSup₂_le fun j hj ↦
    le_iSup₂_of_le j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hmn)) le_rfl

lemma sigmaG_mono {m n : ℕ} (hmn : m ≤ n) : sys.sigmaG m ≤ sys.sigmaG n :=
  sup_le_sup (sys.sigmaL_mono hmn) (sys.sigmaABefore_mono hmn)

lemma sigmaG_le_sigmaH (m : ℕ) : sys.sigmaG m ≤ sys.sigmaH m :=
  sup_le_sup_left (sys.sigmaABefore_mono (Nat.le_succ m)) (sys.sigmaL m)

lemma sigmaH_le_sigmaG_succ (m : ℕ) : sys.sigmaH m ≤ sys.sigmaG (m + 1) :=
  sup_le_sup_right (sys.sigmaL_mono (Nat.le_succ m)) (sys.sigmaABefore (m + 1))

lemma sigmaH_eq_comap_A_sup_sigmaG (m : ℕ) :
    sys.sigmaH m = MeasurableSpace.comap (sys.A m) inferInstance ⊔ sys.sigmaG m := by
  have hAB : sys.sigmaABefore (m + 1) =
      MeasurableSpace.comap (sys.A m) inferInstance ⊔ sys.sigmaABefore m := by
    refine le_antisymm ?_ (sup_le (le_iSup₂_of_le m (Finset.self_mem_range_succ m) le_rfl)
      (sys.sigmaABefore_mono (Nat.le_succ m)))
    refine iSup₂_le fun j hj ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
    · exact le_sup_of_le_right (le_iSup₂_of_le j (Finset.mem_range.mpr hlt) le_rfl)
    · exact le_sup_left
  calc sys.sigmaH m = sys.sigmaL m ⊔ (MeasurableSpace.comap (sys.A m) inferInstance ⊔
          sys.sigmaABefore m) := by rw [sigmaH, hAB]
    _ = MeasurableSpace.comap (sys.A m) inferInstance ⊔ sys.sigmaG m := by
        rw [sigmaG]; exact sup_left_comm _ _ _

lemma measurable_L_sigmaL {j m : ℕ} (hjm : j ≤ m) :
    Measurable[sys.sigmaL m] (sys.L j) := by
  have heq : sys.L j =
      (fun v : Fin (m + 1) → Cov ↦ v ⟨j, Nat.lt_succ_of_le hjm⟩) ∘ sys.histL m := rfl
  rw [heq]
  exact (measurable_pi_apply _).comp (Measurable.of_comap_le le_rfl)

lemma measurable_Y_sigmaL {j m : ℕ} (hjm : j ≤ m) :
    Measurable[sys.sigmaL m] (sys.Y j) :=
  sys.measurable_outcomeOfCov.comp (sys.measurable_L_sigmaL hjm)

lemma measurable_A_sigmaABefore {j m : ℕ} (hjm : j < m) :
    Measurable[sys.sigmaABefore m] (sys.A j) :=
  Measurable.of_comap_le (le_iSup₂_of_le j (Finset.mem_range.mpr hjm) le_rfl)

lemma measurable_A_sigmaH (m : ℕ) : Measurable[sys.sigmaH m] (sys.A m) :=
  (sys.measurable_A_sigmaABefore (Nat.lt_succ_self m)).mono le_sup_right le_rfl

lemma measurable_boolInd_A_sigmaH (m : ℕ) :
    Measurable[sys.sigmaH m] (fun ω ↦ boolInd (sys.A m ω)) :=
  @measurable_boolInd Ω (sys.sigmaH m) (sys.A m) (sys.measurable_A_sigmaH m)

lemma measurableSet_overlineAZero_sigmaABefore (m : ℕ) :
    MeasurableSet[sys.sigmaABefore m] (sys.overlineAZero m) := by
  have heq : sys.overlineAZero m = ⋂ j ∈ Finset.range m, {ω | sys.A j ω = false} := by
    ext ω; simp [overlineAZero]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j hj ↦
    (sys.measurable_A_sigmaABefore (Finset.mem_range.mp hj)) (measurableSet_singleton false)

lemma measurableSet_overlineAZero_sigmaG (m : ℕ) :
    MeasurableSet[sys.sigmaG m] (sys.overlineAZero m) :=
  (le_sup_right : sys.sigmaABefore m ≤ sys.sigmaG m) _
    (sys.measurableSet_overlineAZero_sigmaABefore m)

lemma measurableSet_overlineAZero_sigmaH (m : ℕ) :
    MeasurableSet[sys.sigmaH m] (sys.overlineAZero m) :=
  sys.sigmaG_le_sigmaH m _ (sys.measurableSet_overlineAZero_sigmaG m)

lemma measurableSet_overlineAZero_succ_sigmaH (m : ℕ) :
    MeasurableSet[sys.sigmaH m] (sys.overlineAZero (m + 1)) :=
  (le_sup_right : sys.sigmaABefore (m + 1) ≤ sys.sigmaH m) _
    (sys.measurableSet_overlineAZero_sigmaABefore (m + 1))

lemma measurable_initTime : Measurable sys.initTime := by
  refine Finset.measurable_sum _ fun m _ ↦ ?_
  exact measurable_const.ite (sys.measurable_A m (measurableSet_singleton true)) measurable_const

lemma measurable_treatedCount (m k : ℕ) : Measurable (sys.treatedCount m k) := by
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact measurable_const.ite (sys.measurable_A j (measurableSet_singleton true)) measurable_const

/-! #### Treatment Initiation Time and Duration Identities -/

lemma A_mono_le {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ K) {ω : Ω} (hj : sys.A j ω = true) :
    sys.A k ω = true := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0; exact hj
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact hj
    · exact sys.monotone_A k hk ω (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt hk))

lemma initTime_le_succ (ω : Ω) : sys.initTime ω ≤ K + 1 := by
  calc sys.initTime ω ≤ ∑ _m ∈ Finset.range (K + 1), 1 :=
        Finset.sum_le_sum fun m _ ↦ by split_ifs <;> omega
    _ = K + 1 := by simp

lemma overlineAZero_iff_A {m : ℕ} {ω : Ω} :
    ω ∈ sys.overlineAZero m ↔ ∀ j < m, sys.A j ω = false := Iff.rfl

lemma overlineAZero_succ_eq (m : ℕ) :
    sys.overlineAZero (m + 1) = sys.overlineAZero m ∩ {ω | sys.A m ω = false} := by
  ext ω; simp only [overlineAZero, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h m (Nat.lt_succ_self m)⟩
  · rintro ⟨hm, hAm⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hm j hlt
    · exact hAm

lemma overlineAZero_antitone {m n : ℕ} (hmn : m ≤ n) :
    sys.overlineAZero n ⊆ sys.overlineAZero m := fun _ h j hj ↦ h j (hj.trans_le hmn)

lemma mem_overlineAZero_iff_le_initTime {m : ℕ} (hm : m ≤ K + 1) {ω : Ω} :
    ω ∈ sys.overlineAZero m ↔ m ≤ sys.initTime ω := by
  constructor
  · intro h
    calc m = ∑ _j ∈ Finset.range m, 1 := by simp
      _ = ∑ j ∈ Finset.range m, if sys.A j ω then 0 else 1 :=
          Finset.sum_congr rfl fun j hj ↦ by simp [h j (Finset.mem_range.mp hj)]
      _ ≤ ∑ j ∈ Finset.range (K + 1), if sys.A j ω then 0 else 1 :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hm)
  · intro hle j hj
    by_contra htrue
    have hAt : sys.A j ω = true := Bool.eq_true_of_not_eq_false htrue
    have hK : ∀ p ∈ Finset.range (K + 1), j ≤ p → sys.A p ω = true := fun p hp hjp ↦
      sys.A_mono_le hjp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) hAt
    have hsum : sys.initTime ω ≤ j := by
      have hj_le : j ≤ K + 1 := hj.le.trans hm
      calc sys.initTime ω
          = ∑ p ∈ Finset.range j, (if sys.A p ω then 0 else 1) +
              ∑ p ∈ Finset.Ico j (K + 1), (if sys.A p ω then 0 else 1) := by
            rw [initTime, ← Finset.sum_range_add_sum_Ico _ hj_le]
        _ ≤ ∑ _p ∈ Finset.range j, 1 + 0 := by
            refine add_le_add (Finset.sum_le_sum fun p _ ↦ by split_ifs <;> omega) ?_
            refine le_of_eq (Finset.sum_eq_zero fun p hp ↦ ?_)
            have hpt := Finset.mem_Ico.mp hp
            simp [hK p (Finset.mem_range.mpr hpt.2) hpt.1]
        _ = j := by simp
    omega

lemma A_eq_true_iff_initTime_le {m : ℕ} (hm : m ≤ K) {ω : Ω} :
    sys.A m ω = true ↔ sys.initTime ω ≤ m := by
  have hm1 : m + 1 ≤ K + 1 := Nat.add_le_add_right hm 1
  rw [← Bool.not_eq_false, not_iff_comm, ← not_lt]
  have h1 : sys.A m ω = false ↔ ∀ j < m + 1, sys.A j ω = false := by
    constructor
    · intro hm_f j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · by_contra htrue
        have hAt : sys.A j ω = true := Bool.eq_true_of_not_eq_false htrue
        have := sys.A_mono_le hlt.le hm hAt
        simp [hm_f] at this
      · exact hm_f
    · intro hall; exact hall m (Nat.lt_succ_self m)
  rw [h1, show (∀ j < m + 1, sys.A j ω = false) ↔ ω ∈ sys.overlineAZero (m + 1) from Iff.rfl,
    sys.mem_overlineAZero_iff_le_initTime hm1, Nat.succ_le_iff, not_not]

lemma initTime_eq_iff_overlineAZero_and_A {m : ℕ} (hm : m ≤ K) {ω : Ω} :
    sys.initTime ω = m ↔ ω ∈ sys.overlineAZero m ∧ sys.A m ω = true := by
  rw [sys.mem_overlineAZero_iff_le_initTime (hm.trans (Nat.le_succ K)),
    sys.A_eq_true_iff_initTime_le hm]
  omega

lemma initTimeEq_eq_overlineAZero_inter {m : ℕ} (hm : m ≤ K) :
    sys.initTimeEq m = sys.overlineAZero m ∩ {ω | sys.A m ω = true} := by
  ext ω; exact sys.initTime_eq_iff_overlineAZero_and_A hm

lemma measurableSet_initTimeEq_sigmaH {m : ℕ} (hm : m ≤ K) :
    MeasurableSet[sys.sigmaH m] (sys.initTimeEq m) := by
  rw [sys.initTimeEq_eq_overlineAZero_inter hm]
  exact (sys.measurableSet_overlineAZero_sigmaH m).inter
    ((sys.measurable_A_sigmaH m) (measurableSet_singleton true))

lemma sigmaABefore_atom_overlineAZero (m : ℕ) :
    ∀ B, MeasurableSet[sys.sigmaABefore m] B →
      B ∩ sys.overlineAZero m = ∅ ∨ B ∩ sys.overlineAZero m = sys.overlineAZero m := by
  intro B hB
  refine atom_of_const_on_iSup (Finset.range m) ?_ hB
  intro j hj ω₁ h₁ ω₂ h₂
  rw [h₁ j (Finset.mem_range.mp hj), h₂ j (Finset.mem_range.mp hj)]

lemma sigmaABefore_succ_atom_initTimeEq {m : ℕ} (hm : m ≤ K) :
    ∀ B, MeasurableSet[sys.sigmaABefore (m + 1)] B →
      B ∩ sys.initTimeEq m = ∅ ∨ B ∩ sys.initTimeEq m = sys.initTimeEq m := by
  intro B hB
  refine atom_of_const_on_iSup (Finset.range (m + 1)) ?_ hB
  intro j hj ω₁ h₁ ω₂ h₂
  have h1' := (sys.initTime_eq_iff_overlineAZero_and_A hm).mp h₁
  have h2' := (sys.initTime_eq_iff_overlineAZero_and_A hm).mp h₂
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
  · rw [h1'.1 j hlt, h2'.1 j hlt]
  · rw [h1'.2, h2'.2]

lemma treatedCount_eq_sub_of_le_initTime {m k : ℕ} {ω : Ω}
    (hmT : m ≤ sys.initTime ω) (hk : k ≤ K + 1) :
    sys.treatedCount m k ω = if sys.initTime ω < k then k - sys.initTime ω else 0 := by
  by_cases hmk : m < k
  · by_cases hTk : sys.initTime ω < k
    · rw [ite_eq_left hTk, treatedCount]
      have h1 : Finset.Ico m k = Finset.Ico m (sys.initTime ω) ∪ Finset.Ico (sys.initTime ω) k := by
        ext j; simp only [Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Ico m (sys.initTime ω)) (Finset.Ico (sys.initTime ω) k) := by
        rw [Finset.disjoint_left]; intro j h1' h2'
        simp only [Finset.mem_Ico] at h1' h2'; omega
      rw [h1, Finset.sum_union hdisj]
      have hzero : ∑ j ∈ Finset.Ico m (sys.initTime ω), (if sys.A j ω then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjT := (Finset.mem_Ico.mp hj).2
        have hjK : j ≤ K := by omega
        have hfalse : sys.A j ω = false := by
          by_contra htrue
          have := (sys.A_eq_true_iff_initTime_le hjK).mp (Bool.eq_true_of_not_eq_false htrue)
          omega
        simp [hfalse]
      have hone : ∑ j ∈ Finset.Ico (sys.initTime ω) k, (if sys.A j ω then 1 else 0) =
          k - sys.initTime ω := by
        calc ∑ j ∈ Finset.Ico (sys.initTime ω) k, (if sys.A j ω then 1 else 0)
            = ∑ _j ∈ Finset.Ico (sys.initTime ω) k, 1 := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjk := Finset.mem_Ico.mp hj
              have hjK : j ≤ K := by omega
              simp [(sys.A_eq_true_iff_initTime_le hjK).mpr hjk.1]
          _ = k - sys.initTime ω := by simp
      rw [hzero, hone, zero_add]
    · rw [ite_eq_right hTk, treatedCount]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk := Finset.mem_Ico.mp hj
      have hjK : j ≤ K := by omega
      have hfalse : sys.A j ω = false := by
        by_contra htrue
        have := (sys.A_eq_true_iff_initTime_le hjK).mp (Bool.eq_true_of_not_eq_false htrue)
        omega
      simp [hfalse]
  · have hTk_not : ¬ sys.initTime ω < k := by omega
    rw [ite_eq_right hTk_not, treatedCount,
      Finset.Ico_eq_empty_of_le (not_lt.mp hmk), Finset.sum_empty]

lemma treatedCount_eq_sub_of_initTime_eq {m k : ℕ} {ω : Ω}
    (hT : sys.initTime ω = m) (hmk : m < k) (hk : k ≤ K + 1) :
    sys.treatedCount m k ω = k - m := by
  rw [sys.treatedCount_eq_sub_of_le_initTime (le_of_eq hT.symm) hk,
    ite_eq_left (hT ▸ hmk), hT]

end CoarseSNMMProcess

end LongitudinalSystem

/-! ### 3. Coarse SNMM, Propensity, Assumptions, and Mimicking Outcomes (§3–§5, §9) -/

section CausalModelDefs

variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Untreated counterfactual coarse SNMM conditional expectation (Def. `\ref{gamma}`):
`E[Y_k^{(m)} - Y_k^{(∅)} | \overline{L}_m^{(∅)}, T = m]`. -/
def coarseSNMMCondExp (P : Measure Ω) (m k : ℕ) : Ω → ℝ :=
  condExpOn (sys.initTimeEq m) (sys.sigmaL0 m) P (fun ω ↦ sys.Ym m k ω - sys.Y0 k ω)

lemma coarseSNMMCondExp_def (P : Measure Ω) (m k : ℕ) :
    coarseSNMMCondExp sys P m k =
      condExpOn (sys.initTimeEq m) (sys.sigmaL0 m) P (fun ω ↦ sys.Ym m k ω - sys.Y0 k ω) :=
  rfl

lemma measurable_coarseSNMMCondExp (P : Measure Ω) (m k : ℕ) :
    Measurable[MeasurableSpace.comap (sys.histL0 m) inferInstance]
      (coarseSNMMCondExp sys P m k) :=
  measurable_condExpOn (sys.initTimeEq m) (sys.sigmaL0 m) P _

/-- Measurable Doob–Dynkin function `\gamma_k^m : \overline{\mathcal{L}}_m → ℝ` representing
`coarseSNMMCondExp` on `\overline{L}_m^{(∅)}` (Def. `\ref{gamma}`). -/
def coarseSNMMFn (P : Measure Ω) (m k : ℕ) : (Fin (m + 1) → Cov) → ℝ :=
  (Measurable.exists_eq_measurable_comp (measurable_coarseSNMMCondExp sys P m k)).choose

lemma measurable_coarseSNMMFn (P : Measure Ω) (m k : ℕ) :
    Measurable (coarseSNMMFn sys P m k) :=
  (Measurable.exists_eq_measurable_comp
    (measurable_coarseSNMMCondExp sys P m k)).choose_spec.1

lemma coarseSNMMCondExp_eq_comp (P : Measure Ω) (m k : ℕ) :
    coarseSNMMCondExp sys P m k = coarseSNMMFn sys P m k ∘ sys.histL0 m :=
  (Measurable.exists_eq_measurable_comp
    (measurable_coarseSNMMCondExp sys P m k)).choose_spec.2

/-- True propensity score `p(m) = P(A_m = 1 | \overline{A}_{m-1} = \overline{0}, \overline{L}_m)`
as a `sigmaL m`-measurable random variable (`§3`). -/
def propensityCondExp (P : Measure Ω) (m : ℕ) : Ω → ℝ :=
  condExpOn (sys.overlineAZero m) (sys.sigmaL m) P (fun ω ↦ boolInd (sys.A m ω))

lemma propensityCondExp_def (P : Measure Ω) (m : ℕ) :
    propensityCondExp sys P m =
      condExpOn (sys.overlineAZero m) (sys.sigmaL m) P (fun ω ↦ boolInd (sys.A m ω)) := rfl

lemma measurable_propensityCondExp (P : Measure Ω) (m : ℕ) :
    Measurable[MeasurableSpace.comap (sys.histL m) inferInstance]
      (propensityCondExp sys P m) :=
  measurable_condExpOn (sys.overlineAZero m) (sys.sigmaL m) P _

/-- Doob–Dynkin measurable propensity function `p(m; \overline{l}_m)`. -/
def propensityFn (P : Measure Ω) (m : ℕ) : (Fin (m + 1) → Cov) → ℝ :=
  (Measurable.exists_eq_measurable_comp (measurable_propensityCondExp sys P m)).choose

lemma measurable_propensityFn (P : Measure Ω) (m : ℕ) : Measurable (propensityFn sys P m) :=
  (Measurable.exists_eq_measurable_comp
    (measurable_propensityCondExp sys P m)).choose_spec.1

lemma propensityCondExp_eq_comp (P : Measure Ω) (m : ℕ) :
    propensityCondExp sys P m = propensityFn sys P m ∘ sys.histL m :=
  (Measurable.exists_eq_measurable_comp
    (measurable_propensityCondExp sys P m)).choose_spec.2

/-- Assumption `\ref{intconf}` (No unmeasured confounding): for all `m ≤ K` and `k > m`
(`k ≤ K + 1`), `A_m ⊥⊥ Y_k^{(∅)} | \overline{L}_m, \overline{A}_{m-1}` under `P`. -/
def IsNoUnmeasuredConfounding [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
    CondIndep (sys.sigmaG m) (MeasurableSpace.comap (sys.A m) inferInstance)
      (MeasurableSpace.comap (sys.Y0 k) inferInstance) (sys.sigmaG_le m) P

lemma isNoUnmeasuredConfounding_def [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] :
    IsNoUnmeasuredConfounding sys P =
      (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
        CondIndep (sys.sigmaG m) (MeasurableSpace.comap (sys.A m) inferInstance)
          (MeasurableSpace.comap (sys.Y0 k) inferInstance) (sys.sigmaG_le m) P) := rfl

@[simp]
lemma isNoUnmeasuredConfounding_iff [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] :
    IsNoUnmeasuredConfounding sys P ↔
      ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
        CondIndep (sys.sigmaG m) (MeasurableSpace.comap (sys.A m) inferInstance)
          (MeasurableSpace.comap (sys.Y0 k) inferInstance) (sys.sigmaG_le m) P := Iff.rfl

/-- Assumption `\ref{cons}` (Consistency): for `T ≥ k`, `Y_k = Y_k^{(∅)}` and
`\overline{L}_k = \overline{L}_k^{(∅)}`; and `Y^{(T)} = Y`. -/
def IsConsistent : Prop :=
  (∀ k ≤ K + 1, ∀ ω, k ≤ sys.initTime ω →
    sys.Y k ω = sys.Y0 k ω ∧ ∀ j ≤ k, sys.L j ω = sys.L0 j ω) ∧
  (∀ m ≤ K, ∀ k ≤ K + 1, ∀ ω, sys.initTime ω = m → sys.Ym m k ω = sys.Y k ω)

lemma isConsistent_def : IsConsistent sys =
    ((∀ k ≤ K + 1, ∀ ω, k ≤ sys.initTime ω →
      sys.Y k ω = sys.Y0 k ω ∧ ∀ j ≤ k, sys.L j ω = sys.L0 j ω) ∧
    (∀ m ≤ K, ∀ k ≤ K + 1, ∀ ω, sys.initTime ω = m → sys.Ym m k ω = sys.Y k ω)) := rfl

@[simp]
lemma isConsistent_iff : IsConsistent sys ↔
    (∀ k ≤ K + 1, ∀ ω, k ≤ sys.initTime ω →
      sys.Y k ω = sys.Y0 k ω ∧ ∀ j ≤ k, sys.L j ω = sys.L0 j ω) ∧
    (∀ m ≤ K, ∀ k ≤ K + 1, ∀ ω, sys.initTime ω = m → sys.Ym m k ω = sys.Y k ω) := Iff.rfl

/-- Assumption `\ref{model}` (Correct parametric specification of `\gamma`): `γ(ψ_*, m, k, ·)`
matches the true coarse SNMM `coarseSNMMFn` a.e. on `{T = m}` for `m ≤ k ≤ K + 1`. -/
def IsCorrectSNMMModel {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
    (fun ω ↦ γ ψStar m k (sys.histL0 m ω)) =ᵐ[P.restrict (sys.initTimeEq m)]
      coarseSNMMCondExp sys P m k

/-- Generalized model correctness on a restricted window
`Icc (max (m + 1) rMin) (min (m + rMax) (K + 1))` (cf. Assumption `\ref{modelappl}` §9 with
`rMin = 12, rMax = 12`). -/
def HasRestrictedWindow {p : ℕ} (P : Measure Ω) (rMin rMax : ℕ)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ m ≤ K, ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
    (fun ω ↦ γ ψStar m k (sys.histL0 m ω)) =ᵐ[P.restrict (sys.initTimeEq m)]
      coarseSNMMCondExp sys P m k

/-- Definition `\ref{Hdef}` (True blipped-down mimicking outcome):
`H(k) = Y_k - \gamma_k^T(\overline{L}_T)` on `k > T`, and `Y_k` on `k ≤ T`. -/
def mimickingH (γ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if sys.initTime ω < k then
    sys.Y k ω - γ (sys.initTime ω) k (sys.histL (sys.initTime ω) ω)
  else sys.Y k ω

lemma mimickingH_def (γ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ) (k : ℕ) (ω : Ω) :
    mimickingH sys γ k ω =
      if sys.initTime ω < k then
        sys.Y k ω - γ (sys.initTime ω) k (sys.histL (sys.initTime ω) ω)
      else sys.Y k ω := rfl

/-- Parametric mimicking outcome `H_ψ(k)` using parametric specification `γ ψ`. -/
def mimickingHParam {p : ℕ}
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) : ℝ :=
  mimickingH sys (γ ψ) k ω

lemma mimickingHParam_def {p : ℕ}
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    mimickingHParam sys γ ψ k ω = mimickingH sys (γ ψ) k ω := rfl

lemma mimickingH_eq_sum (γ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ) {k : ℕ} (hk : k ≤ K + 1)
    (ω : Ω) :
    mimickingH sys γ k ω = sys.Y k ω -
      ∑ m ∈ Finset.range (K + 1), if sys.initTime ω = m ∧ m < k then
        γ m k (sys.histL m ω) else 0 := by
  rw [mimickingH]
  split_ifs with hTk
  · have hT_mem : sys.initTime ω ∈ Finset.range (K + 1) := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (sys.initTime ω)]
    · simp [hTk]
    · intro b _ hne
      simp [Ne.symm hne]
    · intro hnot; exact absurd hT_mem hnot
  · have hzero : ∑ m ∈ Finset.range (K + 1),
        (if sys.initTime ω = m ∧ m < k then γ m k (sys.histL m ω) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs with h
      · exact absurd (h.1 ▸ h.2) hTk
      · rfl
    rw [hzero, sub_zero]

lemma measurable_mimickingH {γ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    (hγ : ∀ m ≤ K, ∀ k, Measurable (γ m k)) {k : ℕ} (hk : k ≤ K + 1) :
    Measurable (mimickingH sys γ k) := by
  have heq : mimickingH sys γ k = fun ω ↦ sys.Y k ω -
      ∑ m ∈ Finset.range (K + 1), if sys.initTime ω = m ∧ m < k then
        γ m k (sys.histL m ω) else 0 := funext fun ω ↦ mimickingH_eq_sum sys γ hk ω
  rw [heq]
  refine (sys.measurable_Y k).sub (Finset.measurable_sum _ fun m hm ↦ ?_)
  have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  by_cases hmk : m < k
  · have hset : MeasurableSet {ω : Ω | sys.initTime ω = m ∧ m < k} := by
      simp only [hmk, and_true]
      exact sys.measurable_initTime (measurableSet_singleton m)
    exact Measurable.ite hset ((hγ m hmK k).comp (sys.measurable_histL m)) measurable_const
  · simp [hmk]

lemma mimickingH_of_initTime_ge (γ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ) {k : ℕ} {ω : Ω}
    (hle : k ≤ sys.initTime ω) : mimickingH sys γ k ω = sys.Y k ω := by
  rw [mimickingH, ite_eq_right (not_lt.mpr hle)]

lemma mimickingH_of_initTime_eq (γ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ) {m k : ℕ} {ω : Ω}
    (hTm : sys.initTime ω = m) (hmk : m < k) :
    mimickingH sys γ k ω = sys.Y k ω - γ m k (sys.histL m ω) := by
  rw [mimickingH, ite_eq_left (hTm ▸ hmk), hTm]

/-! ### 4. Estimating Functions `G`, `G^*`, IPCW, and Example ART Models (§3, §5–§9) -/

/-- Baseline estimating function `G(ψ, pMod, q)` (Theorem `\ref{see}`, Def. `\ref{Gstar}`). -/
def estFnG {p : ℕ}
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) := by
  classical
  exact ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1),
    (if ω ∈ sys.overlineAZero m then
      (mimickingHParam sys γ ψ k ω * (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) else 0) •
      q m k (sys.histL m ω)

lemma estFnG_def {p : ℕ}
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    estFnG sys γ pMod q ψ ω =
      ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1),
        (@ite _ (ω ∈ sys.overlineAZero m) (Classical.propDecidable _)
          (mimickingHParam sys γ ψ k ω *
            (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) 0) •
          q m k (sys.histL m ω) := rfl

/-- Doubly-robust estimating function `G^*(ψ, pMod, eMod, q)` (Def. `\ref{Gstar}` with explicit
outcome-regression model `eMod m k (histL m ω)` representing
`E[H_ψ(k) | \overline{L}_m, \overline{A}_{m-1}=0]`). -/
def estFnGStarModel {p : ℕ}
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) := by
  classical
  exact ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1),
    (if ω ∈ sys.overlineAZero m then
      ((mimickingHParam sys γ ψ k ω - eMod m k (sys.histL m ω)) *
        (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) else 0) •
      q m k (sys.histL m ω)

lemma estFnGStarModel_def {p : ℕ}
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    estFnGStarModel sys γ pMod eMod q ψ ω =
      ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1),
        (@ite _ (ω ∈ sys.overlineAZero m) (Classical.propDecidable _)
          ((mimickingHParam sys γ ψ k ω - eMod m k (sys.histL m ω)) *
            (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) 0) •
          q m k (sys.histL m ω) := rfl

/-- Conditional expectation `E[H_ψ(k) | \overline{L}_m, \overline{A}_{m-1}=0]` as a `sigmaL m`-
measurable function (via `condExpOn`). -/
def outcomeCondExp {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m k : ℕ) : Ω → ℝ :=
  condExpOn (sys.overlineAZero m) (sys.sigmaL m) P (mimickingHParam sys γ ψ k)

lemma outcomeCondExp_def {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m k : ℕ) :
    outcomeCondExp sys P γ ψ m k =
      condExpOn (sys.overlineAZero m) (sys.sigmaL m) P (mimickingHParam sys γ ψ k) := rfl

lemma measurable_outcomeCondExp {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m k : ℕ) :
    Measurable[MeasurableSpace.comap (sys.histL m) inferInstance]
      (outcomeCondExp sys P γ ψ m k) :=
  measurable_condExpOn (sys.overlineAZero m) (sys.sigmaL m) P _

/-- Doob–Dynkin measurable function representing `E[H_ψ(k) | \overline{L}_m, \overline{A}_{m-1}=0]`
on covariate histories `\overline{l}_m`. -/
def outcomeCondExpFn {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m k : ℕ) : (Fin (m + 1) → Cov) → ℝ :=
  (Measurable.exists_eq_measurable_comp (measurable_outcomeCondExp sys P γ ψ m k)).choose

lemma measurable_outcomeCondExpFn {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m k : ℕ) :
    Measurable (outcomeCondExpFn sys P γ ψ m k) :=
  (Measurable.exists_eq_measurable_comp
    (measurable_outcomeCondExp sys P γ ψ m k)).choose_spec.1

lemma outcomeCondExp_eq_comp {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m k : ℕ) :
    outcomeCondExp sys P γ ψ m k = outcomeCondExpFn sys P γ ψ m k ∘ sys.histL m :=
  (Measurable.exists_eq_measurable_comp
    (measurable_outcomeCondExp sys P γ ψ m k)).choose_spec.2

/-- Doubly-robust estimating function `G^*` using the true conditional expectation
`E[H_ψ(k) | \overline{L}_m, \overline{A}_{m-1}=0]` (Def. `\ref{Gstar}`). -/
def estFnGStar {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  estFnGStarModel sys γ pMod (fun m k ↦ outcomeCondExpFn sys P γ ψ m k) q ψ ω

lemma estFnGStar_def {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    estFnGStar sys P γ pMod q ψ ω =
      estFnGStarModel sys γ pMod (fun m k ↦ outcomeCondExpFn sys P γ ψ m k) q ψ ω := rfl

/-- Restricted-window estimating function `G` over `k ∈ [(m+1) ∨ rMin, (m+rMax) ∧ (K+1)]` (§9). -/
def estFnGWindow {p : ℕ} (rMin rMax : ℕ)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) := by
  classical
  exact ∑ m ∈ Finset.range (K + 1),
    ∑ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
    (if ω ∈ sys.overlineAZero m then
      (mimickingHParam sys γ ψ k ω * (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) else 0) •
      q m k (sys.histL m ω)

lemma estFnGWindow_def {p : ℕ} (rMin rMax : ℕ)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    estFnGWindow sys rMin rMax γ pMod q ψ ω =
      ∑ m ∈ Finset.range (K + 1),
        ∑ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
        (@ite _ (ω ∈ sys.overlineAZero m) (Classical.propDecidable _)
          (mimickingHParam sys γ ψ k ω *
            (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) 0) •
          q m k (sys.histL m ω) := rfl

/-- IPCW weights `W_{m,k} = (∏_{p=m+1}^k cProb(p))⁻¹` for censoring (§7.1). -/
def ipcwWeight (cProb : ℕ → Ω → ℝ) (m k : ℕ) (ω : Ω) : ℝ :=
  (∏ j ∈ Finset.Icc (m + 1) k, cProb j ω)⁻¹

omit [MeasurableSpace Ω] in
lemma ipcwWeight_def (cProb : ℕ → Ω → ℝ) (m k : ℕ) (ω : Ω) :
    ipcwWeight cProb m k ω = (∏ j ∈ Finset.Icc (m + 1) k, cProb j ω)⁻¹ := rfl

/-- IPCW doubly-robust estimating function under monotone censoring (§7.1–§7.2). -/
def estFnGStarIPCW {p : ℕ}
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (C : ℕ → Ω → Bool) (w : ℕ → ℕ → Ω → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) := by
  classical
  exact ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1),
    (if ω ∈ sys.overlineAZero m ∧ (∀ j ≤ k, C j ω = false) then
      w m k ω * ((mimickingHParam sys γ ψ k ω - eMod m k (sys.histL m ω)) *
        (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) else 0) •
      q m k (sys.histL m ω)

lemma estFnGStarIPCW_def {p : ℕ}
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (C : ℕ → Ω → Bool) (w : ℕ → ℕ → Ω → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    estFnGStarIPCW sys γ pMod eMod q C w ψ ω =
      ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1),
        (@ite _ (ω ∈ sys.overlineAZero m ∧ (∀ j ≤ k, C j ω = false)) (Classical.propDecidable _)
          (w m k ω * ((mimickingHParam sys γ ψ k ω - eMod m k (sys.histL m ω)) *
            (boolInd (sys.A m ω) - pMod m (sys.histL m ω)))) 0) •
          q m k (sys.histL m ω) := by
  classical
  unfold estFnGStarIPCW
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> rfl

/-! #### Explicit Example ART Parametrizations (Example `\ref{exART}`, Theorem `\ref{qoptHH}`) -/

/-- Feature vector for the 3-parameter ART treatment-effect model of Eq. `(\ref{modelex})`:
`\gamma_{k,\psi}^m(\overline{l}_m) = (\psi_1 + \psi_2 m + \psi_3 m^2)(k - m) 1_{k > m}`. -/
def exART3Features (m k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  if m < k then
    let d : ℝ := ((k - m : ℕ) : ℝ)
    toLp 2 ![d, (m : ℝ) * d, (m : ℝ) ^ 2 * d]
  else 0

lemma exART3Features_def (m k : ℕ) :
    exART3Features m k =
      if m < k then
        let d : ℝ := ((k - m : ℕ) : ℝ)
        toLp 2 ![d, (m : ℝ) * d, (m : ℝ) ^ 2 * d]
      else 0 := rfl

/-- 3-parameter ART treatment-effect model `exART` (`\ref{modelex}`). -/
def exART3Gamma (ψ : EuclideanSpace ℝ (Fin 3)) (m k : ℕ)
    (_hl : Fin (m + 1) → Cov) : ℝ :=
  ⟪ψ, exART3Features m k⟫_ℝ

omit [MeasurableSpace Cov] in
lemma exART3Gamma_def (ψ : EuclideanSpace ℝ (Fin 3)) (m k : ℕ) (hl : Fin (m + 1) → Cov) :
    exART3Gamma ψ m k hl = ⟪ψ, exART3Features m k⟫_ℝ := rfl

/-- Feature vector `ϕ_8` for the 8-parameter ART treatment-effect model of Theorem `\ref{qoptHH}`
(`(k - m)1_{k>m}`, `m(k - m)`, `m²(k - m)`, `k(k - m)`, `k²(k - m)`, `(k - m)²`,
`lvl_m(k - m)`, `lvl_m 1_{k>m}`). -/
def exART8Features (lvl : Cov → ℝ) (m k : ℕ) (hl : Fin (m + 1) → Cov) :
    EuclideanSpace ℝ (Fin 8) :=
  if m < k then
    let d : ℝ := ((k - m : ℕ) : ℝ)
    let lv : ℝ := lvl (hl ⟨m, Nat.lt_succ_self m⟩)
    toLp 2 ![d, (m : ℝ) * d, (m : ℝ) ^ 2 * d, (k : ℝ) * d, (k : ℝ) ^ 2 * d,
      d ^ 2, lv * d, lv]
  else 0

omit [MeasurableSpace Cov] in
lemma exART8Features_def (lvl : Cov → ℝ) (m k : ℕ) (hl : Fin (m + 1) → Cov) :
    exART8Features lvl m k hl =
      if m < k then
        let d : ℝ := ((k - m : ℕ) : ℝ)
        let lv : ℝ := lvl (hl ⟨m, Nat.lt_succ_self m⟩)
        toLp 2 ![d, (m : ℝ) * d, (m : ℝ) ^ 2 * d, (k : ℝ) * d, (k : ℝ) ^ 2 * d,
          d ^ 2, lv * d, lv]
      else 0 := rfl

/-- 8-parameter ART treatment-effect model of Theorem `\ref{qoptHH}`. -/
def exART8Gamma (lvl : Cov → ℝ) (ψ : EuclideanSpace ℝ (Fin 8)) (m k : ℕ)
    (hl : Fin (m + 1) → Cov) : ℝ :=
  ⟪ψ, exART8Features lvl m k hl⟫_ℝ

omit [MeasurableSpace Cov] in
lemma exART8Gamma_def (lvl : Cov → ℝ) (ψ : EuclideanSpace ℝ (Fin 8)) (m k : ℕ)
    (hl : Fin (m + 1) → Cov) :
    exART8Gamma lvl ψ m k hl = ⟪ψ, exART8Features lvl m k hl⟫_ℝ := rfl

omit [MeasurableSpace Cov] in
lemma exART8Gamma_expand (lvl : Cov → ℝ) (ψ : EuclideanSpace ℝ (Fin 8)) {m k : ℕ}
    (hmk : m < k) (hl : Fin (m + 1) → Cov) :
    exART8Gamma lvl ψ m k hl =
      (ψ 0 + ψ 1 * (m : ℝ) + ψ 2 * (m : ℝ) ^ 2 + ψ 3 * (k : ℝ)) * ((k - m : ℕ) : ℝ) +
      (ψ 4 * (k : ℝ) ^ 2 + ψ 5 * ((k - m : ℕ) : ℝ) +
        ψ 6 * lvl (hl ⟨m, Nat.lt_succ_self m⟩)) * ((k - m : ℕ) : ℝ) +
      ψ 7 * lvl (hl ⟨m, Nat.lt_succ_self m⟩) := by
  simp only [exART8Gamma, exART8Features, ite_eq_left hmk,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end CausalModelDefs

section ConsistentDotLemmas

variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  {sys : CoarseSNMMProcess K Ω Cov}

lemma IsConsistent.Y_eq_Y0 (hcons : IsConsistent sys) {k : ℕ} (hk : k ≤ K + 1) {ω : Ω}
    (hkT : k ≤ sys.initTime ω) : sys.Y k ω = sys.Y0 k ω :=
  (hcons.1 k hk ω hkT).1

lemma IsConsistent.histL_eq_histL0 (hcons : IsConsistent sys) {m : ℕ} (hm : m ≤ K + 1) {ω : Ω}
    (hmT : m ≤ sys.initTime ω) : sys.histL m ω = sys.histL0 m ω := by
  ext j; exact (hcons.1 m hm ω hmT).2 j.1 (Nat.lt_succ_iff.mp j.2)

lemma IsConsistent.Ym_eq_Y (hcons : IsConsistent sys) {m k : ℕ} (hm : m ≤ K) (hk : k ≤ K + 1)
    {ω : Ω} (hTm : sys.initTime ω = m) : sys.Ym m k ω = sys.Y k ω :=
  hcons.2 m hm k hk ω hTm

end ConsistentDotLemmas

end Papers.arxiv_2106_12677

end

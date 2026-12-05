module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00880.AntRadonNikodym
public import Papers.arxiv_2105_00880.AuxLocalization
public import Papers.arxiv_2105_00880.ReinforcementExamples
public import Papers.arxiv_2105_00880.StoppingDigraph
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Ant Random Walk: Absence of Monotonicity and Very Strong Localization (Theorems 4.1 & 4.3)

This module proves Theorems 4.1 and 4.3 for the multi-particle Ant Random Walk in Dirk Erhard and
Guilherme Reis, *Stochastic processes with competing reinforcements*, `arXiv:2105.00880`
(*Ann. Appl. Probab.*, DOI `10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.isStoppingTime_antTauAfter`, `antBreakTime`, `antBreakIter`,
  `isStoppingTime_antBreakTime`, `isStoppingTime_antBreakIter`: shifted hitting times
  $\tau_\rho$ and iterated monotone-exit stopping times $\sigma_k$.
- `ant_monotEvent_eq_zero_of_seriesSum_eq_top`: **Theorem 4.1**, proving
  $\mathbb{P}(\mathrm{Monot}) = 0$ when $\Sigma(W_2/W_1) = \infty$.
- `ant_very_strong_localization`: **Theorem 4.3**, proving $\mathbb{P}(\mathrm{Monot}) = 1$,
  $\Sigma(W_1^{-1}) < \infty$ (when $\ge 2$ circuits), and $\mathbb{P}(\mathrm{LocTrapp}) = 1$
  under condition (4.5) (`SatisfiesA2`).

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 4 (`\label{thm:PMonot0}`, lines 943--1005),
  and Section 5 (`\label{sec:proofAntRW}`,
  lines 1125--1248).

## Formalization Notes

See `README.md#formalization-notes` (`antInfArcDigraph` vs vertex-induced $\mathcal{D}^\infty$,
and the $\Delta = 2$ $C_3$ counterexample to `(4.5) ⟹ Σ(W₁⁻¹) < ∞`).
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

private abbrev AntSt (V : Type*) (N : ℕ) := (Fin N → V) × (V → V → ℤ)

private lemma measurable_fst_seq {V : Type*} [MeasurableSpace V] (N : ℕ) :
    Measurable (fun ω : ℕ → AntSt V N ↦ fun n ↦ (ω n).1) :=
  measurable_pi_iff.mpr fun n ↦ measurable_fst.comp (measurable_pi_apply n)

private lemma measurableSet_piLE_of_equiv {α : Type*} [MeasurableSpace α] (m : ℕ)
    {S : Set (ℕ → α)} (P : (Fin (m + 1) → α) → Prop) (hP : MeasurableSet {w | P w})
    (hiff : ∀ ω : ℕ → α, ω ∈ S ↔ P (fun i : Fin (m + 1) ↦ ω i.1)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ α) m] S := by
  rw [show S = {ω | (fun i : Fin (m + 1) ↦ ω i.1) ∈ {w | P w}} from Set.ext hiff,
    Filtration.piLE_eq_comap_prefix m]
  exact ⟨_, hP, rfl⟩

private lemma hasAntFlowInvariant_parts {V : Type*} [Fintype V] {G : SimpleGraph V} {N : ℕ}
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c) :
    IsAntisymmCross c ∧ IsSupportedOnGraph G c ∧
      (∀ z : V, antTotalFlow G c z = by
        classical
        exact (∑ i : Fin N, if x₀ i = z then (1 : ℤ) else 0) -
          ∑ i : Fin N, if x i = z then (1 : ℤ) else 0) ∧
      ∀ w : V, -(N : ℤ) ≤ antTotalFlow G c w ∧ (w ∉ antEndSet x → 0 ≤ antTotalFlow G c w) := by
  classical
  have h := (hasAntFlowInvariant_def G N x₀ x c).mp hinv
  refine ⟨h.1, h.2.1, fun z ↦ ?_, fun w ↦ ⟨(hinv.flow_bounds w).1, (hinv.flow_bounds w).2.2⟩⟩
  simpa [Finset.sum_sub_distrib] using h.2.2 z

private lemma stopDigraph_exists_adj_of_inv {V : Type*} [Fintype V] (G : SimpleGraph V) {N : ℕ}
    {x₀ x : Fin N → V} {c : V → V → ℤ} (hinv : HasAntFlowInvariant G N x₀ x c)
    (hstop : antEndSet x ⊆ antStrongSet N c) :
    ∀ v ∈ antStopVerts G x c, ∃ w : V, (antStopDigraph G x c).Adj v w :=
  let ⟨ha, hs, _, hf⟩ := hasAntFlowInvariant_parts hinv
  fun _ hv ↦ antStopDigraph_exists_adj G x c ha hs hstop hf hv

private lemma antLaw_prefix_le_mul_aux {V : Type*} [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ}
    (hout : ∀ v ∈ antStopVerts G x₀ c₀, ∃ w, (antStopDigraph G x₀ c₀).Adj v w)
    (m : ℕ) {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) {c : ℝ} (hc_nn : 0 ≤ c)
    (hc : antRnRatio G hdeg (antStopDigraph G x₀ c₀) N W₁ W₂ hW₁ hW₂ (x₀, c₀) m π ≤ c) :
    ((antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x₀, c₀)).map
        fun ω (k : Fin (m + 1)) ↦ (ω k.1).1) {π} ≤
      ENNReal.ofReal c * ((antAuxLaw (antStopDigraph G x₀ c₀) N W₁ hW₁ (x₀, c₀)).map
        fun ω (k : Fin (m + 1)) ↦ (ω k.1).1) {π} := by
  let D := antStopDigraph G x₀ c₀
  let pX := ((antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x₀, c₀)).map
    fun ω (k : Fin (m + 1)) ↦ (ω k.1).1) {π}
  let pY := ((antAuxLaw D N W₁ hW₁ (x₀, c₀)).map
    fun ω (k : Fin (m + 1)) ↦ (ω k.1).1) {π}
  have hpX_ne : pX ≠ ⊤ := measure_ne_top _ _
  have hpY_ne : pY ≠ ⊤ := measure_ne_top _ _
  have hpY_pos : 0 < pY.toReal := antAuxLaw_prefix_real_pos G N W₁ hW₁ hout m hπ
  have hr := (div_le_iff₀ hpY_pos).mp
    (by simpa [antRnRatio_def, Measure.real_def] using hc)
  have hreal : pX ≤ ENNReal.ofReal (c * pY.toReal) := by
    rw [← ENNReal.ofReal_toReal hpX_ne]; exact ENNReal.ofReal_le_ofReal hr
  rwa [ENNReal.ofReal_mul hc_nn, ENNReal.ofReal_toReal hpY_ne] at hreal

private lemma aux_le_antLaw_prefix {V : Type*} [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ}
    (hout : ∀ v ∈ antStopVerts G x₀ c₀, ∃ w, (antStopDigraph G x₀ c₀).Adj v w)
    (m : ℕ) {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) {c : ℝ} (hc_nn : 0 ≤ c)
    (hc : c ≤ antRnRatio G hdeg (antStopDigraph G x₀ c₀) N W₁ W₂ hW₁ hW₂ (x₀, c₀) m π) :
    ENNReal.ofReal c * ((antAuxLaw (antStopDigraph G x₀ c₀) N W₁ hW₁ (x₀, c₀)).map
        fun ω (k : Fin (m + 1)) ↦ (ω k.1).1) {π} ≤
      ((antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x₀, c₀)).map
        fun ω (k : Fin (m + 1)) ↦ (ω k.1).1) {π} := by
  let D := antStopDigraph G x₀ c₀
  let pX := ((antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x₀, c₀)).map
    fun ω (k : Fin (m + 1)) ↦ (ω k.1).1) {π}
  let pY := ((antAuxLaw D N W₁ hW₁ (x₀, c₀)).map
    fun ω (k : Fin (m + 1)) ↦ (ω k.1).1) {π}
  have hpX_ne : pX ≠ ⊤ := measure_ne_top _ _
  have hpY_ne : pY ≠ ⊤ := measure_ne_top _ _
  have hpY_pos : 0 < pY.toReal := antAuxLaw_prefix_real_pos G N W₁ hW₁ hout m hπ
  have hr := (le_div_iff₀ hpY_pos).mp
    (by simpa [antRnRatio_def, Measure.real_def] using hc)
  have hreal : ENNReal.ofReal (c * pY.toReal) ≤ pX := by
    rw [← ENNReal.ofReal_toReal hpX_ne]; exact ENNReal.ofReal_le_ofReal hr
  rwa [ENNReal.ofReal_mul hc_nn, ENNReal.ofReal_toReal hpY_ne] at hreal

/-! ### Section 1: Shifted Stopping Times and Theorem 4.1 -/
section Theorem41

variable {V : Type*}

/-- Any stopping time `ρ` for `Filtration.piLE` produces a stopping time
`antTauAfter V N ρ` (`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 1072 & 1257). -/
theorem isStoppingTime_antTauAfter [Finite V] (N : ℕ) [MeasurableSpace V]
    [DiscreteMeasurableSpace V]
    {ρ : (ℕ → (Fin N → V) × (V → V → ℤ)) → WithTop ℕ}
    (hρ : IsStoppingTime
      (Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → V) × (V → V → ℤ))) ρ) :
    IsStoppingTime
      (Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → V) × (V → V → ℤ)))
      (antTauAfter V N ρ) := by
  classical
  let _ := Fintype.ofFinite V
  intro m
  have hset : {ω : ℕ → AntSt V N | antTauAfter V N ρ ω ≤ WithTop.some m} =
      ⋃ r ∈ Finset.range (m + 1),
        ({ω | ρ ω = WithTop.some r} ∩
          {ω | antTau V N (pathTail ω r) ≤ WithTop.some (m - r)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      Set.mem_inter_iff, antTauAfter_def]
    cases hr : ρ ω with
    | top =>
      change ⊤ ≤ WithTop.some m ↔ _
      simp
    | coe r =>
      change WithTop.some r + antTau V N (pathTail ω r) ≤ WithTop.some m ↔ _
      cases ht : antTau V N (pathTail ω r) with
      | top =>
        rw [WithTop.add_top]
        constructor
        · intro hle; exact absurd (top_le_iff.mp hle) WithTop.coe_ne_top
        · rintro ⟨i, _, hi, hle⟩
          have hi' : r = i := WithTop.coe_eq_coe.mp hi
          subst hi'
          rw [ht] at hle
          exact absurd (top_le_iff.mp hle) WithTop.coe_ne_top
      | coe d =>
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        constructor
        · intro hle
          exact ⟨r, by omega, rfl, by rw [ht, WithTop.coe_le_coe]; omega⟩
        · rintro ⟨i, _, hi, hle⟩
          have hi' : r = i := WithTop.coe_eq_coe.mp hi
          subst hi'
          rw [ht, WithTop.coe_le_coe] at hle
          omega
  change MeasurableSet[Filtration.piLE m]
    {ω : ℕ → AntSt V N | antTauAfter V N ρ ω ≤ WithTop.some m}
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun r hr ↦ MeasurableSet.inter
    ((Filtration.piLE.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) _
      (hρ.measurableSet_eq_of_countable r)) ?_
  refine measurableSet_piLE_of_equiv m (fun w : Fin (m + 1) → AntSt V N ↦
      ∃ j : Fin (m - r + 1), w ⟨j.1 + r, by have := Finset.mem_range.mp hr; omega⟩ ∈
        antTauTarget V N) MeasurableSet.of_discrete fun ω ↦ ?_
  dsimp only [Set.mem_ofPred_eq]
  rw [antTau_def, hittingAfter_le_iff]
  simp only [Set.mem_Icc, zero_le, true_and, pathTail_apply]
  exact ⟨fun ⟨j, hj, hm⟩ ↦ ⟨⟨j, Nat.lt_succ_of_le hj⟩, hm⟩,
    fun ⟨j, hm⟩ ↦ ⟨j.1, Nat.lt_succ_iff.mp j.2, hm⟩⟩

private lemma antTauAfter_mem_target_of_eq_coe {N : ℕ}
    {ρ : (ℕ → AntSt V N) → WithTop ℕ} {ω : ℕ → AntSt V N} {t : ℕ}
    (ht : antTauAfter V N ρ ω = WithTop.some t) :
    ∃ r : ℕ, ρ ω = WithTop.some r ∧ r ≤ t ∧ antEndSet (ω t).1 ⊆ antStrongSet N (ω t).2 := by
  rw [antTauAfter_def] at ht
  cases hr : ρ ω with
  | top => rw [hr] at ht; exact absurd ht WithTop.top_ne_coe
  | coe r =>
    rw [hr] at ht
    change (r : WithTop ℕ) + antTau V N (pathTail ω r) = WithTop.some t at ht
    have htau_ne : antTau V N (pathTail ω r) ≠ ⊤ := fun htop ↦ by
      rw [htop, WithTop.add_top] at ht; exact absurd ht WithTop.top_ne_coe
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp htau_ne
    have hsum : r + d = t := by
      have h' : (WithTop.some (r + d) : WithTop ℕ) = WithTop.some t := by
        simpa [← hd, ← WithTop.coe_add] using ht
      exact WithTop.coe_eq_coe.mp h'
    have hmem := hittingAfter_mem_set_of_ne_top (antTau_def V N ▸ htau_ne)
    rw [← antTau_def V N] at hmem
    change (pathTail ω r) ((antTau V N (pathTail ω r)).untopA) ∈ antTauTarget V N at hmem
    rw [← hd, show (WithTop.some d).untopA = d from rfl, pathTail_apply] at hmem
    have hidx : d + r = t := by omega
    rw [hidx] at hmem
    exact ⟨r, rfl, by omega, mem_antTauTarget_iff.mp hmem⟩

private lemma antLaw_tailGood_eq_zero_of_eventually_lt [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ}
    (hout : ∀ v ∈ antStopVerts G x₀ c₀, ∃ w, (antStopDigraph G x₀ c₀).Adj v w)
    (hlt : ∀ {ε : ℝ}, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ π : Fin (m + 1) → Fin N → V,
      antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π →
      antRnRatio G hdeg (antStopDigraph G x₀ c₀) N W₁ W₂ hW₁ hW₂ (x₀, c₀) m π < ε) :
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x₀, c₀)
      {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G x₀ c₀) N} = 0 := by
  classical
  let _ := Fintype.ofFinite V
  let D := antStopDigraph G x₀ c₀
  let P := antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x₀, c₀)
  let Q := antAuxLaw D N W₁ hW₁ (x₀, c₀)
  let Good : Set (ℕ → AntSt V N) := {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet D N}
  have h0_null : P {ω | ω 0 ≠ (x₀, c₀)} = 0 := by
    dsimp only [P]; rw [antLaw_def]; exact ae_iff.mp (markovChainLaw_dirac_ae_apply_zero _ _)
  have hP_eq : P Good = P ({ω | ω 0 = (x₀, c₀)} ∩ Good) := by
    have hm0 : MeasurableSet {ω : ℕ → AntSt V N | ω 0 = (x₀, c₀)} :=
      (measurableSet_singleton _).preimage (measurable_pi_apply 0)
    have hsplit := measure_inter_add_sdiff (μ := P) Good hm0
    have hdiff0 : P (Good \ {ω | ω 0 = (x₀, c₀)}) = 0 :=
      measure_mono_null (fun _ h ↦ h.2) h0_null
    rw [hdiff0, add_zero, Set.inter_comm] at hsplit; exact hsplit.symm
  have hle_eps : ∀ {ε : ℝ}, 0 < ε → P Good ≤ ENNReal.ofReal ε := fun {ε} hε ↦ by
    obtain ⟨m₀, hm₀⟩ := hlt hε
    let proj : (ℕ → AntSt V N) → Fin (m₀ + 1) → Fin N → V := fun ω i ↦ (ω i.1).1
    have hproj_m : Measurable proj :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)
    let Fp := (Set.toFinite {π : Fin (m₀ + 1) → Fin N → V | antAuxGoodPrefix D x₀ m₀ π}).toFinset
    have hsub : {ω | ω 0 = (x₀, c₀)} ∩ Good ⊆ proj ⁻¹' (Fp : Set (Fin (m₀ + 1) → Fin N → V)) := by
      rintro ω ⟨h0, hg⟩
      simp only [Set.mem_preimage, Finset.mem_coe, Fp, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        antAuxGoodPrefix_def]
      exact ⟨congrArg Prod.fst h0, fun k ↦ (mem_antAuxGoodTrajSet_iff.mp hg) k.1⟩
    have hdisj : Set.PairwiseDisjoint (Fp : Set (Fin (m₀ + 1) → Fin N → V))
        fun π ↦ proj ⁻¹' {π} :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hpre_eq : proj ⁻¹' (Fp : Set (Fin (m₀ + 1) → Fin N → V)) = ⋃ π ∈ Fp, proj ⁻¹' {π} := by
      ext; simp
    calc P Good = P ({ω | ω 0 = (x₀, c₀)} ∩ Good) := hP_eq
      _ ≤ P (proj ⁻¹' (Fp : Set _)) := measure_mono hsub
      _ = ∑ π ∈ Fp, P (proj ⁻¹' {π}) := by
          rw [hpre_eq, measure_biUnion_finset hdisj fun _ _ ↦ (measurableSet_singleton _).preimage
            hproj_m]
      _ ≤ ∑ π ∈ Fp, ENNReal.ofReal ε * (Q.map proj) {π} := Finset.sum_le_sum fun π hπ ↦ by
          rw [← Measure.map_apply hproj_m (measurableSet_singleton π)]
          have hπ' := (Set.Finite.mem_toFinset _).mp hπ
          exact antLaw_prefix_le_mul_aux G hdeg N W₁ W₂ hW₁ hW₂ hout m₀ hπ' hε.le
            (hm₀ m₀ le_rfl π hπ').le
      _ = ENNReal.ofReal ε * ∑ π ∈ Fp, Q (proj ⁻¹' {π}) := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun π _ ↦ Measure.map_apply hproj_m (measurableSet_singleton π)
      _ = ENNReal.ofReal ε * Q (proj ⁻¹' (Fp : Set _)) := by
          rw [hpre_eq, measure_biUnion_finset hdisj fun _ _ ↦ (measurableSet_singleton _).preimage
            hproj_m]
      _ ≤ ENNReal.ofReal ε := by simpa using mul_le_mul_of_nonneg_left prob_le_one bot_le
  by_contra hne
  have hfin : P Good ≠ ⊤ := measure_ne_top P Good
  have hx_pos : 0 < (P Good).toReal := ENNReal.toReal_pos hne hfin
  have h1 : ENNReal.ofReal (P Good).toReal ≤ ENNReal.ofReal ((P Good).toReal / 2) := by
    rw [ENNReal.ofReal_toReal hfin]; exact hle_eps (half_pos hx_pos)
  rw [ENNReal.ofReal_le_ofReal_iff (half_pos hx_pos).le] at h1
  linarith

private lemma antMonotEvent_of_tailGood {G : SimpleGraph V} {N : ℕ} {ω : ℕ → AntSt V N}
    (hstep : ∀ n : ℕ, ∃ (j : Fin N) (u : V), G.Adj ((ω n).1 j) u ∧
      ω (n + 1) = (Function.update (ω n).1 j u, antCrossUpdate (ω n).2 ((ω n).1 j) u))
    (hanti : ∀ n : ℕ, IsAntisymmCross (ω n).2) {t : ℕ}
    (hgood : (fun n ↦ (pathTail ω t n).1) ∈
      antAuxGoodTrajSet (antStopDigraph G (ω t).1 (ω t).2) N) :
    ω ∈ antMonotEvent V N := by
  rw [antMonotEvent_def]
  refine ⟨t, fun u v ↦ ?_⟩
  have hno_step : ∀ {a b : V}, ¬ (antStopDigraph G (ω t).1 (ω t).2).Adj a b →
      ∀ n ≥ t, ¬ (∃ j : Fin N, (ω n).1 j = a ∧ (ω (n + 1)).1 j = b ∧
        ∀ i : Fin N, i ≠ j → (ω n).1 i = (ω (n + 1)).1 i) := by
    intro a b hnot n hn ⟨j, hja, hjb, hfix⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hadj := (mem_antAuxGoodTrajSet_iff.mp hgood) k
    rw [latticeDigraph_adj] at hadj
    rcases hadj with ⟨j₀, hfix₀, hadj₀⟩
    rw [pathTail_apply, pathTail_apply, show k + t = t + k by omega,
      show k + 1 + t = t + k + 1 by omega] at hfix₀ hadj₀
    have hne_ab : a ≠ b := by
      intro heq; subst heq
      have hj_eq : j₀ = j := by
        by_contra hne
        have hfix' : (ω (t + k)).1 j₀ = (ω (t + k + 1)).1 j₀ := hfix j₀ hne
        exact (antStopDigraph_isLoopless G (ω t).1 (ω t).2).ne_of_adj hadj₀ hfix'
      subst hj_eq
      exact (antStopDigraph_isLoopless G (ω t).1 (ω t).2).ne_of_adj hadj₀ (hja.trans hjb.symm)
    have hj_eq : j₀ = j := by
      by_contra hne
      have h1 : (ω (t + k)).1 j = (ω (t + k + 1)).1 j := hfix₀ j (fun h ↦ hne h.symm)
      exact hne_ab (hja.symm.trans (h1.trans hjb))
    subst hj_eq
    rw [hja, hjb] at hadj₀
    exact hnot hadj₀
  by_cases huv : 0 < (ω t).2 u v
  · left
    have hnot_vu : ¬ (antStopDigraph G (ω t).1 (ω t).2).Adj v u := by
      intro h; have h1 := ((antStopDigraph_adj G (ω t).1 (ω t).2 v u).mp h).2.2.2
      have h2 := (isAntisymmCross_def (ω t).2).mp (hanti t) u v; omega
    have hstep_le : ∀ n ≥ t, (ω n).2 u v ≤ (ω (n + 1)).2 u v := fun n hn ↦ by
      rcases hstep n with ⟨j, w, hadjG, heq⟩
      have hne_w : (ω n).1 j ≠ w := G.ne_of_adj hadjG
      by_cases hvu : (ω n).1 j = v ∧ w = u
      · exfalso; refine hno_step hnot_vu n hn ⟨j, hvu.1, ?_, fun i hi ↦ ?_⟩
        · rw [heq]; dsimp only; rw [Function.update_self]; exact hvu.2
        · rw [heq]; dsimp only; rw [Function.update_of_ne hi]
      · rw [heq]; dsimp only
        by_cases huv' : u = (ω n).1 j ∧ v = w
        · have hne_uv : u ≠ v := huv'.1 ▸ huv'.2 ▸ hne_w
          rw [← huv'.1, ← huv'.2, antCrossUpdate_self _ hne_uv]; omega
        · have hvu' : ¬ (u = w ∧ v = (ω n).1 j) := fun ⟨h1, h2⟩ ↦ hvu ⟨h2.symm, h1.symm⟩
          rw [antCrossUpdate_other _ huv' hvu']
    intro n₁ n₂ hn₁ hn₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn₂
    induction d with
    | zero => simp
    | succ d ih => exact (ih (Nat.le_add_right n₁ d)).trans (hstep_le (n₁ + d) (by omega))
  · right
    have hnot_uv : ¬ (antStopDigraph G (ω t).1 (ω t).2).Adj u v := fun h ↦
      huv ((antStopDigraph_adj G (ω t).1 (ω t).2 u v).mp h).2.2.2
    have hstep_le : ∀ n ≥ t, (ω (n + 1)).2 u v ≤ (ω n).2 u v := fun n hn ↦ by
      rcases hstep n with ⟨j, w, hadjG, heq⟩
      have hne_w : (ω n).1 j ≠ w := G.ne_of_adj hadjG
      by_cases huv' : (ω n).1 j = u ∧ w = v
      · exfalso; refine hno_step hnot_uv n hn ⟨j, huv'.1, ?_, fun i hi ↦ ?_⟩
        · rw [heq]; dsimp only; rw [Function.update_self]; exact huv'.2
        · rw [heq]; dsimp only; rw [Function.update_of_ne hi]
      · rw [heq]; dsimp only
        by_cases hvu : u = w ∧ v = (ω n).1 j
        · have hne_vu : v ≠ u := hvu.2 ▸ hvu.1 ▸ hne_w
          rw [← hvu.2, ← hvu.1, antCrossUpdate_symm _ hne_vu]; omega
        · have huv'' : ¬ (u = (ω n).1 j ∧ v = w) := fun ⟨h1, h2⟩ ↦ huv' ⟨h1.symm, h2.symm⟩
          rw [antCrossUpdate_other _ huv'' hvu]
    intro n₁ n₂ hn₁ hn₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn₂
    induction d with
    | zero => simp
    | succ d ih => exact (hstep_le (n₁ + d) (by omega)).trans (ih (Nat.le_add_right n₁ d))

private lemma exists_tailGood_of_antMonotEvent [Finite V] (G : SimpleGraph V) {N : ℕ}
    {ω : ℕ → AntSt V N}
    (hstep : ∀ n : ℕ, ∃ (j : Fin N) (u : V), G.Adj ((ω n).1 j) u ∧
      ω (n + 1) = (Function.update (ω n).1 j u, antCrossUpdate (ω n).2 ((ω n).1 j) u))
    (hanti : ∀ n : ℕ, IsAntisymmCross (ω n).2)
    (hfin : ∀ r : ℕ, antTauAfter V N (fun _ ↦ (r : WithTop ℕ)) ω ≠ ⊤)
    (hm : ω ∈ antMonotEvent V N) :
    ∃ (r t : ℕ), antTauAfter V N (fun _ ↦ (r : WithTop ℕ)) ω = WithTop.some t ∧
      (fun n ↦ (pathTail ω t n).1) ∈ antAuxGoodTrajSet (antStopDigraph G (ω t).1 (ω t).2) N := by
  classical
  let _ := Fintype.ofFinite V
  rw [antMonotEvent_def] at hm
  rcases hm with ⟨m₀, hm₀⟩
  have hcut_ex : ∀ p : V × V, ∃ cut : ℕ, m₀ ≤ cut ∧
      ((∀ n ≥ m₀, (ω n).2 p.1 p.2 ≤ (ω (n + 1)).2 p.1 p.2) ∧ 0 < (ω cut).2 p.1 p.2 ∨
       (∀ n ≥ cut, ¬ (ω n).2 p.1 p.2 < (ω (n + 1)).2 p.1 p.2)) := fun ⟨u, v⟩ ↦ by
    rcases hm₀ u v with hnd | hni
    · have hnd_step : ∀ n ≥ m₀, (ω n).2 u v ≤ (ω (n + 1)).2 u v :=
        fun n hn ↦ hnd n (n + 1) hn (Nat.le_succ n)
      by_cases hex : ∃ k ≥ m₀, 0 < (ω k).2 u v
      · rcases hex with ⟨k, hk, hpos⟩; exact ⟨k, hk, Or.inl ⟨hnd_step, hpos⟩⟩
      · push Not at hex
        have hfin_inc : ∃ cut ≥ m₀, ∀ n ≥ cut, ¬ (ω n).2 u v < (ω (n + 1)).2 u v := by
          by_contra hinf
          push Not at hinf
          let B := (-(ω m₀).2 u v).toNat + 2
          have hchain : ∀ L : ℕ, ∃ k ≥ m₀, (ω m₀).2 u v + (L : ℤ) ≤ (ω k).2 u v := by
            intro L
            induction L with
            | zero => exact ⟨m₀, le_rfl, by simp⟩
            | succ L ih =>
              rcases ih with ⟨k, hk, hle⟩
              obtain ⟨n, hnk, hinc⟩ := hinf k hk
              have hmon := hnd k n hk hnk
              exact ⟨n + 1, by omega, by omega⟩
          obtain ⟨k, hk, hle⟩ := hchain B
          have hle0 := hex k hk
          omega
        rcases hfin_inc with ⟨cut, hcut, hno⟩
        exact ⟨cut, hcut, Or.inr hno⟩
    · exact ⟨m₀, le_rfl, Or.inr fun n hn hlt ↦
        not_lt.mpr (hni n (n + 1) hn (Nat.le_succ n)) hlt⟩
  choose cut hcut_ge hcut_spec using hcut_ex
  let r : ℕ := max m₀ (Finset.univ.sup cut)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hfin r)
  obtain ⟨r₀, hr₀, hrt, _⟩ := antTauAfter_mem_target_of_eq_coe ht.symm
  have hr₀_eq : r₀ = r := WithTop.coe_eq_coe.mp hr₀.symm
  subst hr₀_eq
  refine ⟨r, t, ht.symm, ?_⟩
  rw [mem_antAuxGoodTrajSet_iff]
  intro k
  rw [latticeDigraph_adj]
  rcases hstep (k + t) with ⟨j, v', hadj, heq⟩
  have hfix : ∀ i : Fin N, i ≠ j → (pathTail ω t k).1 i = (pathTail ω t (k + 1)).1 i := by
    intro i hi
    simp only [pathTail_apply]
    rw [show k + 1 + t = k + t + 1 by omega, heq]
    exact (Function.update_of_ne hi v' (ω (k + t)).1).symm
  have hstep_pos : (ω (k + t)).2 ((ω (k + t)).1 j) v' <
      (ω (k + t + 1)).2 ((ω (k + t)).1 j) v' := by
    have hne := G.ne_of_adj hadj
    rw [heq]; dsimp only; rw [antCrossUpdate_self _ hne]; omega
  have hsup_le : Finset.univ.sup cut ≤ r := le_max_right m₀ _
  have hle_cut : cut ((ω (k + t)).1 j, v') ≤ k + t := by
    have h1 := (Finset.le_sup (f := cut) (Finset.mem_univ ((ω (k + t)).1 j, v'))).trans hsup_le
    omega
  have hc_le_t : cut ((ω (k + t)).1 j, v') ≤ t :=
    ((Finset.le_sup (f := cut) (Finset.mem_univ ((ω (k + t)).1 j, v'))).trans hsup_le).trans hrt
  have hpos_t : 0 < (ω t).2 ((ω (k + t)).1 j) v' := by
    rcases hcut_spec ((ω (k + t)).1 j, v') with ⟨hnd, hpos_c⟩ | hno
    · have hmon : ∀ a b : ℕ, m₀ ≤ a → a ≤ b →
          (ω a).2 ((ω (k + t)).1 j) v' ≤ (ω b).2 ((ω (k + t)).1 j) v' := by
        intro a b ha hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => simp
        | succ d ih =>
          exact (ih (Nat.le_add_right a d)).trans (hnd (a + d) (by omega))
      exact lt_of_lt_of_le hpos_c (hmon _ t (hcut_ge _) hc_le_t)
    · exact absurd hstep_pos (hno (k + t) hle_cut)
  have hneg_t : (ω t).2 v' ((ω (k + t)).1 j) ≠ 0 := by
    have := (isAntisymmCross_def (ω t).2).mp (hanti t) ((ω (k + t)).1 j) v'
    omega
  have hu_mem : ((ω (k + t)).1 j) ∈ antStopVerts G (ω t).1 (ω t).2 := by
    rw [antStopVerts_eq_union]
    exact Or.inr ⟨v', hadj, by omega⟩
  have hv_mem : v' ∈ antStopVerts G (ω t).1 (ω t).2 := by
    rw [antStopVerts_eq_union]
    exact Or.inr ⟨(ω (k + t)).1 j, hadj.symm, hneg_t⟩
  refine ⟨j, hfix, ?_⟩
  simp only [pathTail_apply, show k + 1 + t = k + t + 1 by omega, heq, Function.update_self]
  exact (antStopDigraph_adj G (ω t).1 (ω t).2 _ _).mpr ⟨hu_mem, hv_mem, hadj, hpos_t⟩

/-- **Theorem 4.1 (`\label{thm:PMonot0}`, `ER_Polynomial_Reinforcement_RW-R2.tex`, line 943)**:
if $W_1 \in \mathcal{P}_{\le}$, $W_2 \in \mathcal{P}_{\ge}$, $W_2$ is `ShiftBounded`, and
$\sum_k W_2(k) / W_1(k) = \infty$, then $\mathbb{P}(\mathrm{Monot}) = 0$ on every finite
connected graph $G$ containing at least one circuit. -/
theorem ant_monotEvent_eq_zero_of_seriesSum_eq_top [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hcyc : ¬ G.IsAcyclic) (hdeg : ∀ v : V, (G.neighborSet v).Nonempty)
    (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (h1 : MemPLe W₁) (h2 : MemPGe W₂)
    (hshift : ShiftBounded W₂ N) (hdiv : seriesSum (fun k ↦ W₂ k / W₁ k) = ⊤)
    (x₀ : Fin N → V) :
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antMonotEvent V N) = 0 := by
  classical
  let _ := Fintype.ofFinite V
  let P := antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀)
  let GoodTail : Set (ℕ → AntSt V N) := {η |
    HasAntFlowInvariant G N x₀ (η 0).1 (η 0).2 ∧
    antEndSet (η 0).1 ⊆ antStrongSet N (η 0).2 ∧
    (fun n ↦ (η n).1) ∈ antAuxGoodTrajSet (antStopDigraph G (η 0).1 (η 0).2) N}
  have hGoodTail_meas : MeasurableSet GoodTail := by
    rw [show GoodTail = ⋃ s : AntSt V N,
        if HasAntFlowInvariant G N x₀ s.1 s.2 ∧ antEndSet s.1 ⊆ antStrongSet N s.2 then
          {η | η 0 = s} ∩ ((fun η n ↦ (η n).1) ⁻¹'
            antAuxGoodTrajSet (antStopDigraph G s.1 s.2) N)
        else ∅ by
      ext η; simp only [GoodTail, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h; refine ⟨η 0, ?_⟩; simp [h]
      · rintro ⟨s, hs⟩; split_ifs at hs with hc
        · rcases hs with ⟨rfl, hg⟩; exact ⟨hc.1, hc.2, hg⟩
        · exact False.elim hs]
    refine MeasurableSet.iUnion fun s ↦ ?_
    split_ifs
    · exact ((measurableSet_singleton s).preimage (measurable_pi_apply 0)).inter
        ((measurableSet_antAuxGoodTrajSet V (antStopDigraph G s.1 s.2) N).preimage
          (measurable_fst_seq N))
    · exact MeasurableSet.empty
  have hGoodTail_null : ∀ s : AntSt V N, antLaw G hdeg N W₁ W₂ hW₁ hW₂ s GoodTail = 0 := by
    intro s
    have hs0 : antLaw G hdeg N W₁ W₂ hW₁ hW₂ s {η | η 0 ≠ s} = 0 := by
      rw [antLaw_def]; exact ae_iff.mp (markovChainLaw_dirac_ae_apply_zero _ s)
    by_cases hc : HasAntFlowInvariant G N x₀ s.1 s.2 ∧ antEndSet s.1 ⊆ antStrongSet N s.2
    · obtain ⟨ha, hsup, hfl, _⟩ := hasAntFlowInvariant_parts hc.1
      have hout := stopDigraph_exists_adj_of_inv G hc.1 hc.2
      have h0 := antLaw_tailGood_eq_zero_of_eventually_lt G hdeg N W₁ W₂ hW₁ hW₂ hout
        fun {ε} hε ↦ antRnRatio_eventually_lt G hdeg N W₁ W₂ hW₁ hW₂ h1 h2 hshift hdiv x₀ s.1
          s.2 ha hsup (fun z ↦ by convert hfl z) hout hε
      exact measure_mono_null (fun η hη ↦ by
        by_cases he : η 0 = s
        · exact Or.inr (he ▸ hη.2.2)
        · exact Or.inl he) (measure_union_null hs0 h0)
    · exact measure_mono_null (t := {η | η 0 ≠ s})
        (fun η hη (h0 : η 0 = s) ↦ hc ⟨h0 ▸ hη.1, h0 ▸ hη.2.1⟩) hs0
  have hae_valid : ∀ᵐ ω ∂P,
      (∀ n : ℕ, ∃ (j : Fin N) (u : V), G.Adj ((ω n).1 j) u ∧
        ω (n + 1) = (Function.update (ω n).1 j u, antCrossUpdate (ω n).2 ((ω n).1 j) u)) ∧
      (∀ n : ℕ, IsAntisymmCross (ω n).2) ∧
      (∀ n : ℕ, HasAntFlowInvariant G N x₀ (ω n).1 (ω n).2) ∧
      (∀ r : ℕ, antTauAfter V N (fun _ ↦ (r : WithTop ℕ)) ω ≠ ⊤) := by
    have hstep := antLaw_ae_step G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀)
    have hanti := antLaw_ae_isAntisymmCross G hdeg N W₁ W₂ hW₁ hW₂
      (ξ := antInitState x₀) (by simp [isAntisymmCross_def])
    have hinv := antLaw_ae_hasAntFlowInvariant G hdeg N W₁ W₂ hW₁ hW₂
      (hasAntFlowInvariant_antInitState G N x₀)
    have hfin : ∀ᵐ ω ∂P, ∀ r : ℕ, antTauAfter V N (fun _ ↦ (r : WithTop ℕ)) ω ≠ ⊤ :=
      ae_all_iff.mpr fun r ↦ antLaw_ae_antTauAfter_ne_top G hconn hcyc hdeg N W₁ W₂ hW₁ hW₂
        (ξ := antInitState x₀) (by simp [isAntisymmCross_def])
        (isStoppingTime_const _ r) (by simp)
    filter_upwards [hstep, hanti, hinv, hfin] with ω h1' h2' h3' h4'
    exact ⟨h1', h2', h3', h4'⟩
  have hr_null : ∀ r : ℕ,
      P ({ω | antTauAfter V N (fun _ ↦ (r : WithTop ℕ)) ω ≠ ⊤} ∩
        stoppedValue (fun n ↦ (shift (AntSt V N))^[n])
          (antTauAfter V N (fun _ ↦ (r : WithTop ℕ))) ⁻¹' GoodTail) = 0 := by
    intro r
    let τr := antTauAfter V N (fun _ ↦ (r : WithTop ℕ))
    have hτr : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ AntSt V N)) τr :=
      isStoppingTime_antTauAfter (V := V) N
        (isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ ↦ AntSt V N)) r)
    change P ({ω | τr ω ≠ ⊤} ∩
      stoppedValue (fun n ↦ (shift (AntSt V N))^[n]) τr ⁻¹' GoodTail) = 0
    rw [← Set.univ_inter {ω | τr ω ≠ ⊤}]
    dsimp only [P]
    rw [antLaw_def, Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac (antInitState x₀)) (antKernel G hdeg N W₁ W₂ hW₁ hW₂) hτr MeasurableSet.univ
      hGoodTail_meas]
    have hz : (fun ω ↦ markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) τr ω))
        (antKernel G hdeg N W₁ W₂ hW₁ hW₂) GoodTail) = fun _ ↦ 0 :=
      funext fun ω ↦ (antLaw_def G hdeg N W₁ W₂ hW₁ hW₂ _).symm ▸ hGoodTail_null _
    simp [hz]
  refine measure_mono_null (fun ω hω ↦ ?_)
    (measure_union_null (ae_iff.mp hae_valid) (measure_iUnion_null hr_null))
  by_cases hv : (∀ n, ∃ j u, G.Adj ((ω n).1 j) u ∧
        ω (n + 1) = (Function.update (ω n).1 j u, antCrossUpdate (ω n).2 ((ω n).1 j) u)) ∧
      (∀ n, IsAntisymmCross (ω n).2) ∧
      (∀ n, HasAntFlowInvariant G N x₀ (ω n).1 (ω n).2) ∧
      (∀ r : ℕ, antTauAfter V N (fun _ ↦ (r : WithTop ℕ)) ω ≠ ⊤)
  · rcases hv with ⟨hs, ha, hi, hf⟩
    obtain ⟨r, t, ht, hgood⟩ := exists_tailGood_of_antMonotEvent G hs ha hf hω
    obtain ⟨_, _, _, hstop⟩ := antTauAfter_mem_target_of_eq_coe ht
    refine Or.inr (Set.mem_iUnion.mpr ⟨r, ?_, ?_⟩)
    · dsimp only [Set.mem_ofPred_eq]; rw [ht]; exact WithTop.coe_ne_top
    have hsh : stoppedValue (fun n ↦ (shift (AntSt V N))^[n])
        (antTauAfter V N (fun _ ↦ (r : WithTop ℕ))) ω = pathTail ω t := by
      change (shift (AntSt V N))^[(antTauAfter V N (fun _ ↦ (r : WithTop ℕ)) ω).untopA] ω = _
      rw [ht]; exact (pathTail_eq_shift_iterate ω t).symm
    rw [Set.mem_preimage, hsh]
    exact ⟨by simpa [pathTail_apply] using hi t, by simpa [pathTail_apply] using hstop, by
      simpa [pathTail_apply] using hgood⟩
  · exact Or.inl hv

end Theorem41

/-! ### Section 2: Iterated Break Stopping Times and Theorem 4.3 -/
section Theorem43

variable {V : Type*}

private lemma antLaw_tailGood_ge_of_rnRatio_lower_bound [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ}
    (hout : ∀ v ∈ antStopVerts G x₀ c₀, ∃ w, (antStopDigraph G x₀ c₀).Adj v w)
    (hclosed : ∀ u v : V, (antStopDigraph G x₀ c₀).Adj u v → v ∈ antStopVerts G x₀ c₀)
    (hξ : ∀ j : Fin N, x₀ j ∈ antStopVerts G x₀ c₀)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hlb : ∀ (m : ℕ) (π : Fin (m + 1) → Fin N → V),
      antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π →
      δ ≤ antRnRatio G hdeg (antStopDigraph G x₀ c₀) N W₁ W₂ hW₁ hW₂ (x₀, c₀) m π) :
    ENNReal.ofReal δ ≤ antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x₀, c₀)
      {ω | (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G x₀ c₀) N} := by
  classical
  let _ := Fintype.ofFinite V
  let D := antStopDigraph G x₀ c₀
  let P := antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x₀, c₀)
  let Q := antAuxLaw D N W₁ hW₁ (x₀, c₀)
  let GoodM (m : ℕ) : Set (ℕ → AntSt V N) :=
    {ω | antAuxGoodPrefix D x₀ m fun i : Fin (m + 1) ↦ (ω i.1).1}
  have hInter : ⋂ m : ℕ, GoodM m =
      {ω | (ω 0).1 = x₀ ∧ (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet D N} := by
    ext ω
    simp only [Set.mem_iInter, GoodM, Set.mem_ofPred_eq, antAuxGoodPrefix_def,
      mem_antAuxGoodTrajSet_iff]
    exact ⟨fun h ↦ ⟨(h 0).1, fun k ↦ (h (k + 1)).2 ⟨k, Nat.lt_succ_self k⟩⟩,
      fun ⟨h0, ha⟩ m ↦ ⟨h0, fun k ↦ ha k.1⟩⟩
  have hQ_ae : Q (⋂ m : ℕ, GoodM m) = 1 := by
    have h0 : ∀ᵐ ω ∂Q, ω 0 = (x₀, c₀) := by
      dsimp only [Q]; rw [antAuxLaw_def]; exact markovChainLaw_dirac_ae_apply_zero _ _
    have hstep := antAuxLaw_ae_mem_and_step D N W₁ hW₁ hout hclosed (ξ := (x₀, c₀)) hξ
    have hmeas_inter : MeasurableSet (⋂ m : ℕ, GoodM m) := by
      rw [hInter]
      exact ((measurableSet_singleton x₀).preimage (measurable_fst.comp (measurable_pi_apply
        0))).inter ((measurableSet_antAuxGoodTrajSet V D N).preimage (measurable_fst_seq N))
    refine (mem_ae_iff_prob_eq_one hmeas_inter).mp ?_
    rw [hInter]
    filter_upwards [h0, hstep] with ω h0' hstep'
    refine ⟨congrArg Prod.fst h0', mem_antAuxGoodTrajSet_iff.mpr fun n ↦ ?_⟩
    rcases hstep'.2 n with ⟨j, u, ha, heq⟩
    rw [latticeDigraph_adj]
    exact ⟨j, fun i hi ↦ by
        rw [heq]; dsimp only; exact (Function.update_of_ne hi u (ω n).1).symm,
      by rw [heq]; simpa using ha⟩
  have hstep_le (m : ℕ) : ENNReal.ofReal δ * Q (GoodM m) ≤ P (GoodM m) := by
    let proj : (ℕ → AntSt V N) → Fin (m + 1) → Fin N → V := fun ω i ↦ (ω i.1).1
    have hproj_m : Measurable proj :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)
    let Fp := (Set.toFinite {π : Fin (m + 1) → Fin N → V | antAuxGoodPrefix D x₀ m π}).toFinset
    have hGood_eq : GoodM m = ⋃ π ∈ Fp, proj ⁻¹' {π} := by
      ext ω; simp [GoodM, Fp, proj]
    have hdisj : Set.PairwiseDisjoint (Fp : Set (Fin (m + 1) → Fin N → V))
        fun π ↦ proj ⁻¹' {π} :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hGood_eq,
      measure_biUnion_finset hdisj (fun _ _ ↦ (measurableSet_singleton _).preimage hproj_m),
      measure_biUnion_finset hdisj (fun _ _ ↦ (measurableSet_singleton _).preimage hproj_m),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun π hπ ↦ ?_
    rw [← Measure.map_apply hproj_m (measurableSet_singleton π),
      ← Measure.map_apply hproj_m (measurableSet_singleton π)]
    have hπ' := (Set.Finite.mem_toFinset _).mp hπ
    exact aux_le_antLaw_prefix G hdeg N W₁ W₂ hW₁ hW₂ hout m hπ' hδ0.le (hlb m π hπ')
  have hanti : Antitone GoodM := fun m₁ m₂ hm ω hω ↦ by
    simp only [GoodM, Set.mem_ofPred_eq, antAuxGoodPrefix_def] at hω ⊢
    exact ⟨hω.1, fun k ↦ hω.2 ⟨k.1, lt_of_lt_of_le k.2 hm⟩⟩
  have hmeas_Gm : ∀ m, NullMeasurableSet (GoodM m) P := fun m ↦ by
    let proj : (ℕ → AntSt V N) → Fin (m + 1) → Fin N → V := fun ω i ↦ (ω i.1).1
    have hpm : Measurable proj :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)
    exact (MeasurableSet.of_discrete.preimage hpm :
      MeasurableSet (proj ⁻¹' {π | antAuxGoodPrefix D x₀ m π})).nullMeasurableSet
  have htP := tendsto_measure_iInter_atTop hmeas_Gm hanti ⟨0, measure_ne_top P _⟩
  rw [hInter] at htP
  have h_all : ∀ m : ℕ, ENNReal.ofReal δ ≤ P (GoodM m) := fun m ↦ by
    have hQ1 : 1 ≤ Q (GoodM m) := hQ_ae ▸ measure_mono (Set.iInter_subset GoodM m)
    exact (le_mul_of_one_le_right bot_le hQ1).trans (hstep_le m)
  exact (ge_of_tendsto htP (Filter.Eventually.of_forall h_all)).trans
    (measure_mono fun _ h ↦ h.2)

/-- First step `n ≥ 1` where a trajectory exits `antAuxGoodTrajSet` for the stopping digraph at its
initial state `η 0` (`ER_Polynomial_Reinforcement_RW-R2.tex`, line 1201). -/
noncomputable def antBreakTime (G : SimpleGraph V) (N : ℕ)
    (η : ℕ → (Fin N → V) × (V → V → ℤ)) : WithTop ℕ := by
  classical
  exact if hex : ∃ n : ℕ, 1 ≤ n ∧
      ¬ (latticeDigraph (antStopDigraph G (η 0).1 (η 0).2) N).Adj (η (n - 1)).1 (η n).1 then
    WithTop.some (Nat.find hex)
  else ⊤

@[simp]
theorem antBreakTime_eq_top_iff {G : SimpleGraph V} {N : ℕ}
    {η : ℕ → (Fin N → V) × (V → V → ℤ)} :
    antBreakTime G N η = ⊤ ↔
      (fun n ↦ (η n).1) ∈ antAuxGoodTrajSet (antStopDigraph G (η 0).1 (η 0).2) N := by
  classical
  simp only [antBreakTime, mem_antAuxGoodTrajSet_iff]
  split_ifs with hex
  · simp only [WithTop.coe_ne_top, false_iff]
    intro h
    rcases hex with ⟨n, hn1, hnot⟩
    exact hnot (by simpa [Nat.sub_add_cancel hn1] using h (n - 1))
  · push Not at hex
    simp only [true_iff]
    intro n
    exact hex (n + 1) (Nat.le_add_left 1 n)

theorem isStoppingTime_antBreakTime [Finite V] (G : SimpleGraph V) (N : ℕ)
    [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    IsStoppingTime
      (Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → V) × (V → V → ℤ)))
      (antBreakTime G N) := by
  classical
  let _ := Fintype.ofFinite V
  intro m
  refine measurableSet_piLE_of_equiv m (fun w : Fin (m + 1) → AntSt V N ↦
      ∃ n : Fin (m + 1), 1 ≤ n.1 ∧
        ¬ (latticeDigraph (antStopDigraph G (w 0).1 (w 0).2) N).Adj
          (w ⟨n.1 - 1, lt_of_le_of_lt (Nat.sub_le n.1 1) n.2⟩).1 (w n).1)
    MeasurableSet.of_discrete fun η ↦ ?_
  simp only [antBreakTime, Set.mem_ofPred_eq]
  split_ifs with hex
  · rw [WithTop.coe_le_coe]
    constructor
    · intro hle; obtain ⟨h1, hnot⟩ := Nat.find_spec hex
      exact ⟨⟨Nat.find hex, Nat.lt_succ_of_le hle⟩, h1, hnot⟩
    · rintro ⟨n, hn1, hnot⟩
      exact (Nat.find_le ⟨hn1, hnot⟩).trans (Nat.lt_succ_iff.mp n.2)
  · constructor
    · intro htop; exact absurd (top_le_iff.mp htop) WithTop.coe_ne_top
    · rintro ⟨n, hn1, hnot⟩; exact absurd ⟨n.1, hn1, hnot⟩ hex

/-- Iterated monotone-exit stopping times `σ_k` (`ER_Polynomial_Reinforcement_RW-R2.tex`,
lines 1200--1205): `σ_0 = 0`, `σ_{k+1} = τ_{σ_k} + antBreakTime ∘ θ_{τ_{σ_k}}`. -/
noncomputable def antBreakIter (G : SimpleGraph V) (N : ℕ) :
    ℕ → (ℕ → (Fin N → V) × (V → V → ℤ)) → WithTop ℕ
  | 0, _ => 0
  | k + 1, ω =>
    WithTop.recTopCoe ⊤
      (fun t : ℕ ↦ WithTop.some t + antBreakTime G N (pathTail ω t))
      (antTauAfter V N (antBreakIter G N k) ω)

@[simp]
theorem antBreakIter_zero (G : SimpleGraph V) (N : ℕ)
    (ω : ℕ → (Fin N → V) × (V → V → ℤ)) :
    antBreakIter G N 0 ω = 0 := by rfl

theorem antBreakIter_succ_eq_top {G : SimpleGraph V} {N k : ℕ}
    {ω : ℕ → (Fin N → V) × (V → V → ℤ)}
    (h : antTauAfter V N (antBreakIter G N k) ω = ⊤) :
    antBreakIter G N (k + 1) ω = ⊤ := by
  rw [antBreakIter, h, WithTop.recTopCoe_top]

theorem antBreakIter_succ_eq_coe {G : SimpleGraph V} {N k t : ℕ}
    {ω : ℕ → (Fin N → V) × (V → V → ℤ)}
    (h : antTauAfter V N (antBreakIter G N k) ω = WithTop.some t) :
    antBreakIter G N (k + 1) ω = WithTop.some t + antBreakTime G N (pathTail ω t) := by
  rw [antBreakIter, h]; rfl

theorem isStoppingTime_antBreakIter [Finite V] (G : SimpleGraph V) (N : ℕ)
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (k : ℕ) :
    IsStoppingTime
      (Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → V) × (V → V → ℤ)))
      (antBreakIter G N k) := by
  classical
  let _ := Fintype.ofFinite V
  induction k with
  | zero => exact isStoppingTime_const _ 0
  | succ k ih =>
    intro m
    let τk := antTauAfter V N (antBreakIter G N k)
    have hτk := isStoppingTime_antTauAfter N ih
    have heq : {ω : ℕ → AntSt V N | antBreakIter G N (k + 1) ω ≤ WithTop.some m} =
        ⋃ t ∈ Finset.range (m + 1),
          ({ω | τk ω = WithTop.some t} ∩
            {ω | antBreakTime G N (pathTail ω t) ≤ WithTop.some (m - t)}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_inter_iff]
      cases h : τk ω with
      | top =>
        rw [antBreakIter_succ_eq_top h]
        constructor
        · intro hle; exact absurd (top_le_iff.mp hle) WithTop.coe_ne_top
        · rintro ⟨_, _, hi, _⟩; exact absurd hi WithTop.top_ne_coe
      | coe t =>
        rw [antBreakIter_succ_eq_coe h]
        simp only [WithTop.coe_eq_coe]
        cases hb : antBreakTime G N (pathTail ω t) with
        | top =>
          rw [WithTop.add_top]
          constructor
          · intro hle; exact absurd (top_le_iff.mp hle) WithTop.coe_ne_top
          · rintro ⟨i, _, hi, hle⟩; subst hi; rw [hb] at hle
            exact absurd (top_le_iff.mp hle) WithTop.coe_ne_top
        | coe d =>
          rw [← WithTop.coe_add, WithTop.coe_le_coe]
          constructor
          · intro hle; exact ⟨t, by omega, rfl, by rw [hb, WithTop.coe_le_coe]; omega⟩
          · rintro ⟨i, _, hi, hle⟩; subst hi; rw [hb, WithTop.coe_le_coe] at hle; omega
    change MeasurableSet[Filtration.piLE m] _
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun t ht ↦ ?_
    have htm : t < m + 1 := Finset.mem_range.mp ht
    refine MeasurableSet.inter
      ((Filtration.piLE.mono (Nat.lt_succ_iff.mp htm)) _
        (hτk.measurableSet_eq_of_countable t))
      (measurableSet_piLE_of_equiv m (fun w : Fin (m + 1) → AntSt V N ↦
          ∃ j : Fin (m - t + 1), 1 ≤ j.1 ∧
            ¬ (latticeDigraph (antStopDigraph G (w ⟨t, htm⟩).1 (w ⟨t, htm⟩).2) N).Adj
              (w ⟨(j.1 - 1) + t, by omega⟩).1 (w ⟨j.1 + t, by omega⟩).1)
        MeasurableSet.of_discrete fun ω ↦ ?_)
    simp only [antBreakTime, Set.mem_ofPred_eq, pathTail_apply, zero_add]
    split_ifs with hex
    · rw [WithTop.coe_le_coe]
      constructor
      · intro hle; obtain ⟨h1, hnot⟩ := Nat.find_spec hex
        exact ⟨⟨Nat.find hex, Nat.lt_succ_of_le hle⟩, h1, hnot⟩
      · rintro ⟨j, hj1, hnot⟩
        exact (Nat.find_le ⟨hj1, hnot⟩).trans (Nat.lt_succ_iff.mp j.2)
    · constructor
      · intro htop; exact absurd (top_le_iff.mp htop) WithTop.coe_ne_top
      · rintro ⟨j, hj1, hnot⟩; exact absurd ⟨j.1, hj1, hnot⟩ hex

private lemma antInfVertices_pathTail {N : ℕ} (π : ℕ → Fin N → V) (t : ℕ) :
    antInfVertices (pathTail π t) = antInfVertices π := by
  ext v
  simp only [mem_antInfVertices_iff]
  constructor
  · rintro ⟨j, hj⟩; refine ⟨j, fun m ↦ ?_⟩
    obtain ⟨n, _, hn⟩ := hj m; exact ⟨n + t, by omega, by simpa [pathTail_apply] using hn⟩
  · rintro ⟨j, hj⟩; refine ⟨j, fun m ↦ ?_⟩
    obtain ⟨n, hn, hv⟩ := hj (m + t)
    exact ⟨n - t, by omega, by simpa [pathTail_apply, Nat.sub_add_cancel (by omega : t ≤ n)]
      using hv⟩

private lemma antInfArcDigraph_pathTail {N : ℕ} (π : ℕ → Fin N → V) (t : ℕ) :
    (antInfArcDigraph (pathTail π t)).arcSet = (antInfArcDigraph π).arcSet := by
  ext ⟨u, v⟩
  simp only [Digraph.mem_arcSet_iff, antInfArcDigraph_adj]
  refine and_congr_right fun _ ↦ ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨n, _, j, h1, h2⟩ := h m
    exact ⟨n + t, by omega, j, by simpa [pathTail_apply] using h1,
      by simpa [pathTail_apply, Nat.add_assoc, Nat.add_comm 1 t] using h2⟩
  · obtain ⟨n, hn, j, h1, h2⟩ := h (m + t)
    exact ⟨n - t, by omega, j,
      by simpa [pathTail_apply, Nat.sub_add_cancel (by omega : t ≤ n)] using h1,
      by simpa [pathTail_apply, show n - t + 1 + t = n + 1 by omega] using h2⟩

/-- **Theorem 4.3 (`\label{theo:very-strong}`, `ER_Polynomial_Reinforcement_RW-R2.tex`,
line 1003)**: under condition (4.5) (`SatisfiesA2 G.maxDegree N W₁ W₂`) on a finite connected graph
`G` with at least one circuit, without further assumptions on `W₁, W₂ > 0`:
1. $\mathbb{P}(\mathrm{Monot}) = 1$;
2. if $G$ has at least two circuits (`¬ Subsingleton (UndirectedCircuit G)`), then
   $\sum_{k=0}^\infty W_1(k)^{-1} < \infty$;
3. $\mathbb{P}(\mathrm{LocTrapp}) = 1$. -/
theorem ant_very_strong_localization [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hcyc : ¬ G.IsAcyclic)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (hA2 : SatisfiesA2 G.maxDegree N W₁ W₂) (x₀ : Fin N → V) :
    antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antMonotEvent V N) = 1 ∧
      (¬ Subsingleton (UndirectedCircuit G) → Summable (fun k : ℕ ↦ (W₁ k)⁻¹)) ∧
      antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀) (antLocTrappEvent G N) = 1 := by
  classical
  let P := antLaw G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀)
  obtain ⟨δ, hδ0, hδ_bound⟩ := antRnRatio_lower_bound_of_satisfiesA2 G hdeg N W₁ W₂ hW₁ hW₂ hA2
  let GoodS (s : AntSt V N) : Prop :=
    HasAntFlowInvariant G N x₀ s.1 s.2 ∧ antEndSet s.1 ⊆ antStrongSet N s.2
  have hlow_good : ∀ s : AntSt V N, GoodS s →
      ENNReal.ofReal δ ≤ antLaw G hdeg N W₁ W₂ hW₁ hW₂ s
        {η | (fun n ↦ (η n).1) ∈ antAuxGoodTrajSet (antStopDigraph G s.1 s.2) N} := by
    intro ⟨x, c⟩ ⟨hinv, hstop⟩
    dsimp only at hinv hstop
    obtain ⟨ha, hs, hfl, _⟩ := hasAntFlowInvariant_parts hinv
    have hout := stopDigraph_exists_adj_of_inv G hinv hstop
    have hclosed : ∀ u v : V, (antStopDigraph G x c).Adj u v → v ∈ antStopVerts G x c :=
      fun _ _ h ↦ ((antStopDigraph_adj G x c _ _).mp h).2.1
    have hξ : ∀ j : Fin N, x j ∈ antStopVerts G x c :=
      fun j ↦ antStopVerts_eq_union G x c ▸ Or.inl (mem_antEndSet_iff.mpr ⟨j, rfl⟩)
    exact antLaw_tailGood_ge_of_rnRatio_lower_bound G hdeg N W₁ W₂ hW₁ hW₂ hout hclosed hξ hδ0
      fun m π hπ ↦ hδ_bound x₀ x c ha hs (fun z ↦ by convert hfl z) hout m π hπ
  have hex_good : ∃ s : AntSt V N, GoodS s := by
    have hae_fin := antLaw_ae_antTau_ne_top G hconn hcyc hdeg N W₁ W₂ hW₁ hW₂
      (ξ := antInitState x₀) (by simp [isAntisymmCross_def])
    have hae_inv := antLaw_ae_hasAntFlowInvariant G hdeg N W₁ W₂ hW₁ hW₂
      (hasAntFlowInvariant_antInitState G N x₀)
    obtain ⟨ω, hfin, hinv⟩ := (hae_fin.and hae_inv).exists
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hmem := hittingAfter_mem_set_of_ne_top (antTau_def V N ▸ hfin)
    rw [← antTau_def V N] at hmem
    change ω (antTau V N ω).untopA ∈ antTauTarget V N at hmem
    rw [← ht] at hmem
    exact ⟨ω t, hinv t, mem_antTauTarget_iff.mp hmem⟩
  have hδ1 : δ ≤ 1 := by
    obtain ⟨s₀, hs₀⟩ := hex_good
    exact ENNReal.ofReal_le_one.mp ((hlow_good s₀ hs₀).trans prob_le_one)
  let BreakBad : Set (ℕ → AntSt V N) := {η | GoodS (η 0) ∧ antBreakTime G N η ≠ ⊤}
  have hBB_meas : MeasurableSet BreakBad := by
    rw [show BreakBad = ⋃ s : AntSt V N,
        if GoodS s then {η | η 0 = s} ∩ ((fun η n ↦ (η n).1) ⁻¹'
          antAuxGoodTrajSet (antStopDigraph G s.1 s.2) N)ᶜ
        else ∅ by
      ext η
      simp only [BreakBad, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hg, hnt⟩
        refine ⟨η 0, ?_⟩
        split_ifs
        exact ⟨rfl, fun hm ↦ hnt (antBreakTime_eq_top_iff.mpr hm)⟩
      · rintro ⟨s, hs⟩
        split_ifs at hs with hg
        · rcases hs with ⟨rfl, hnot⟩
          exact ⟨hg, fun ht ↦ hnot (antBreakTime_eq_top_iff.mp ht)⟩
        · exact hs.elim]
    refine MeasurableSet.iUnion fun s ↦ ?_
    split_ifs
    · exact ((measurableSet_singleton s).preimage (measurable_pi_apply 0)).inter
        ((measurableSet_antAuxGoodTrajSet V (antStopDigraph G s.1 s.2) N).preimage
          (measurable_fst_seq N)).compl
    · exact MeasurableSet.empty
  have hBB_le : ∀ s : AntSt V N,
      antLaw G hdeg N W₁ W₂ hW₁ hW₂ s BreakBad ≤ ENNReal.ofReal (1 - δ) := fun s ↦ by
    have hs0 : antLaw G hdeg N W₁ W₂ hW₁ hW₂ s {η | η 0 ≠ s} = 0 := by
      rw [antLaw_def]; exact ae_iff.mp (markovChainLaw_dirac_ae_apply_zero _ s)
    by_cases hs : GoodS s
    · let GoodSet := {η : ℕ → AntSt V N |
        (fun n ↦ (η n).1) ∈ antAuxGoodTrajSet (antStopDigraph G s.1 s.2) N}
      have hGm : MeasurableSet GoodSet :=
        (measurableSet_antAuxGoodTrajSet V (antStopDigraph G s.1 s.2) N).preimage
          (measurable_fst_seq N)
      have h1 := prob_compl_eq_one_sub (μ := antLaw G hdeg N W₁ W₂ hW₁ hW₂ s) hGm
      have hcompl : antLaw G hdeg N W₁ W₂ hW₁ hW₂ s GoodSetᶜ ≤ ENNReal.ofReal (1 - δ) := by
        rw [h1, ENNReal.ofReal_sub 1 hδ0.le, ENNReal.ofReal_one]
        exact tsub_le_tsub_left (hlow_good s hs) 1
      refine (measure_mono (t := {η | η 0 ≠ s} ∪ GoodSetᶜ) fun η hη ↦ ?_).trans
        ((measure_union_le {η | η 0 ≠ s} GoodSetᶜ).trans (by rw [hs0, zero_add]; exact hcompl))
      rcases hη with ⟨_, hnt⟩
      by_cases h0 : η 0 = s
      · right; simpa [GoodSet, h0, antBreakTime_eq_top_iff] using hnt
      · exact Or.inl h0
    · have h0 : antLaw G hdeg N W₁ W₂ hW₁ hW₂ s BreakBad = 0 :=
        measure_mono_null (t := {η : ℕ → AntSt V N | η 0 ≠ s})
          (fun η hη (h0 : η 0 = s) ↦ hs (h0 ▸ hη.1)) hs0
      rw [h0]; exact bot_le
  have hinv_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, HasAntFlowInvariant G N x₀ (ω n).1 (ω n).2 :=
    antLaw_ae_hasAntFlowInvariant G hdeg N W₁ W₂ hW₁ hW₂ (hasAntFlowInvariant_antInitState G N x₀)
  let InvAll : Set (ℕ → AntSt V N) := {ω | ∀ n : ℕ, HasAntFlowInvariant G N x₀ (ω n).1 (ω n).2}
  have hInv_compl : P InvAllᶜ = 0 := ae_iff.mp hinv_ae
  have h_decay : ∀ k : ℕ, P {ω | antBreakIter G N k ω ≠ ⊤} ≤ ENNReal.ofReal ((1 - δ) ^ k) := by
    intro k
    induction k with
    | zero => simp [antBreakIter_zero]
    | succ k ih =>
      let τk := antTauAfter V N (antBreakIter G N k)
      have hτk := isStoppingTime_antTauAfter N (isStoppingTime_antBreakIter G N k)
      have hsub1 : InvAll ∩ {ω | antBreakIter G N (k + 1) ω ≠ ⊤} ⊆
          Set.univ ∩ {ω | τk ω ≠ ⊤} ∩
            stoppedValue (fun n ↦ (shift (AntSt V N))^[n]) τk ⁻¹' BreakBad := by
        rintro ω ⟨hinv, hne⟩
        cases hτ : τk ω with
        | top => exact absurd (antBreakIter_succ_eq_top hτ) hne
        | coe t =>
          have hne' : antBreakTime G N (pathTail ω t) ≠ ⊤ := fun ht ↦ hne (by
            rw [antBreakIter_succ_eq_coe hτ, ht, WithTop.add_top])
          obtain ⟨_, _, _, hstop⟩ := antTauAfter_mem_target_of_eq_coe hτ
          have hsh : stoppedValue (fun n ↦ (shift (AntSt V N))^[n]) τk ω = pathTail ω t := by
            change (shift (AntSt V N))^[(τk ω).untopA] ω = _; rw [hτ]
            exact (pathTail_eq_shift_iterate ω t).symm
          refine ⟨⟨trivial, by dsimp only [Set.mem_ofPred_eq]; rw [hτ]; exact WithTop.coe_ne_top⟩,
            ?_⟩
          rw [Set.mem_preimage, hsh]
          exact ⟨⟨by simpa [pathTail_apply] using hinv t,
            by simpa [pathTail_apply] using hstop⟩, hne'⟩
      have hτ_le : P {ω | τk ω ≠ ⊤} ≤ P {ω | antBreakIter G N k ω ≠ ⊤} :=
        measure_mono fun ω hne htop ↦ hne (by simp [τk, antTauAfter_def, htop])
      calc P {ω | antBreakIter G N (k + 1) ω ≠ ⊤}
          ≤ P (InvAll ∩ {ω | antBreakIter G N (k + 1) ω ≠ ⊤}) + P InvAllᶜ :=
            (measure_mono fun ω hω ↦ (Classical.em (ω ∈ InvAll)).elim
              (fun hi ↦ Or.inl ⟨hi, hω⟩) Or.inr).trans (measure_union_le _ _)
        _ ≤ P (Set.univ ∩ {ω | τk ω ≠ ⊤} ∩
              stoppedValue (fun n ↦ (shift (AntSt V N))^[n]) τk ⁻¹' BreakBad) := by
            rw [hInv_compl, add_zero]; exact measure_mono hsub1
        _ = ∫⁻ ω in Set.univ ∩ {ω | τk ω ≠ ⊤},
              antLaw G hdeg N W₁ W₂ hW₁ hW₂ (stoppedValue (fun n x ↦ x n) τk ω) BreakBad ∂P := by
            dsimp only [P]; rw [antLaw_def,
              Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
                (Measure.dirac (antInitState x₀)) (antKernel G hdeg N W₁ W₂ hW₁ hW₂) hτk
                MeasurableSet.univ hBB_meas]
            simp only [antLaw_def]
            rfl
        _ ≤ ∫⁻ _ in Set.univ ∩ {ω | τk ω ≠ ⊤}, ENNReal.ofReal (1 - δ) ∂P :=
            setLIntegral_mono' (MeasurableSet.univ.inter ((measurableSet_singleton ⊤).preimage
              hτk.measurable').compl) fun ω _ ↦ hBB_le _
        _ = ENNReal.ofReal (1 - δ) * P {ω | τk ω ≠ ⊤} := by rw [setLIntegral_const, Set.univ_inter]
        _ ≤ ENNReal.ofReal (1 - δ) * ENNReal.ofReal ((1 - δ) ^ k) :=
            mul_le_mul_of_nonneg_left (hτ_le.trans ih) bot_le
        _ = ENNReal.ofReal ((1 - δ) ^ (k + 1)) := by
            rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1), pow_succ']
  have hgeom : Summable (fun k : ℕ ↦ (1 - δ) ^ k) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hδ1) (by linarith)
  have hsum_lt : (∑' k : ℕ, P {ω | antBreakIter G N k ω ≠ ⊤}) < ⊤ := by
    refine lt_of_le_of_lt (tsum_le_tsum h_decay) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (sub_nonneg.mpr hδ1) k) hgeom]
    exact ENNReal.ofReal_lt_top
  have hall_null : P {ω | ∀ k : ℕ, antBreakIter G N k ω ≠ ⊤} = 0 := by
    have hlimsup0 := measure_limsup_atTop_eq_zero hsum_lt.ne
    refine measure_mono_null (fun ω hω ↦ ?_) hlimsup0
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact Set.mem_iInter.mpr fun n ↦
      Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨le_rfl, hω n⟩⟩
  have htau_top_null (j : ℕ) :
      P {ω | antBreakIter G N j ω ≠ ⊤ ∧
        antTauAfter V N (antBreakIter G N j) ω = ⊤} = 0 := by
    let σj := antBreakIter G N j
    have hσj : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ AntSt V N)) σj :=
      isStoppingTime_antBreakIter G N j
    let TauTop : Set (ℕ → AntSt V N) := {η | IsAntisymmCross (η 0).2 ∧ antTau V N η = ⊤}
    have hTauTop_m : MeasurableSet TauTop :=
      ((MeasurableSet.of_discrete (s := {c : V → V → ℤ | IsAntisymmCross c})).preimage
        (measurable_snd.comp (measurable_pi_apply 0))).inter
        ((measurableSet_singleton ⊤).preimage (isStoppingTime_antTau (V := V) N).measurable')
    have hTT_null : ∀ s : AntSt V N, antLaw G hdeg N W₁ W₂ hW₁ hW₂ s TauTop = 0 := fun s ↦ by
      have hs0 : antLaw G hdeg N W₁ W₂ hW₁ hW₂ s {η | η 0 ≠ s} = 0 := by
        rw [antLaw_def]; exact ae_iff.mp (markovChainLaw_dirac_ae_apply_zero _ s)
      by_cases ha : IsAntisymmCross s.2
      · have hm : MeasurableSet {η : ℕ → AntSt V N | antTau V N η ≠ ⊤} :=
          ((measurableSet_singleton ⊤).preimage
            (isStoppingTime_antTau (V := V) N).measurable').compl
        have hne : antLaw G hdeg N W₁ W₂ hW₁ hW₂ s {η | antTau V N η = ⊤} = 0 := by
          have h0 := (prob_compl_eq_zero_iff (μ := antLaw G hdeg N W₁ W₂ hW₁ hW₂ s) hm).mpr
            (antLaw_antTau_ne_top_eq_one G hconn hcyc hdeg N W₁ W₂ hW₁ hW₂ ha)
          simpa [Set.compl_ofPred] using h0
        exact measure_mono_null (fun η hη ↦ hη.2) hne
      · exact measure_mono_null (t := {η : ℕ → AntSt V N | η 0 ≠ s})
          (fun η hη (h0 : η 0 = s) ↦ ha (h0 ▸ hη.1)) hs0
    have hae_anti : ∀ᵐ ω ∂P, ∀ n : ℕ, IsAntisymmCross (ω n).2 :=
      antLaw_ae_isAntisymmCross G hdeg N W₁ W₂ hW₁ hW₂
        (ξ := antInitState x₀) (by simp [isAntisymmCross_def])
    have hsub : {ω | ∀ n, IsAntisymmCross (ω n).2} ∩
        {ω | σj ω ≠ ⊤ ∧ antTauAfter V N σj ω = ⊤} ⊆
        Set.univ ∩ {ω | σj ω ≠ ⊤} ∩
          stoppedValue (fun n ↦ (shift (AntSt V N))^[n]) σj ⁻¹' TauTop := by
      rintro ω ⟨hanti, hne, htop⟩
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
      have ht_top : antTau V N (pathTail ω r) = ⊤ := by
        rw [antTauAfter_def, ← hr, WithTop.add_eq_top] at htop
        exact htop.resolve_left (by simp)
      have hsh : stoppedValue (fun n ↦ (shift (AntSt V N))^[n]) σj ω = pathTail ω r := by
        change (shift (AntSt V N))^[(σj ω).untopA] ω = _; rw [← hr]
        exact (pathTail_eq_shift_iterate ω r).symm
      refine ⟨⟨trivial, hne⟩, ?_⟩
      rw [Set.mem_preimage, hsh]
      exact ⟨by simpa [pathTail_apply] using hanti r, ht_top⟩
    have hI0 : P (Set.univ ∩ {ω | σj ω ≠ ⊤} ∩
        stoppedValue (fun n ↦ (shift (AntSt V N))^[n]) σj ⁻¹' TauTop) = 0 := by
      dsimp only [P]; rw [antLaw_def,
        Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
          (Measure.dirac (antInitState x₀)) (antKernel G hdeg N W₁ W₂ hW₁ hW₂) hσj
          MeasurableSet.univ hTauTop_m]
      have hz : ∀ ω : ℕ → AntSt V N,
          markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) σj ω))
            (antKernel G hdeg N W₁ W₂ hW₁ hW₂) TauTop = 0 :=
        fun ω ↦ (antLaw_def G hdeg N W₁ W₂ hW₁ hW₂ _).symm ▸ hTT_null _
      simp_rw [hz]; exact lintegral_zero
    exact measure_mono_null (fun ω hω ↦ by
      by_cases ha : ∀ n, IsAntisymmCross (ω n).2
      · exact Or.inr (hsub ⟨ha, hω⟩)
      · exact Or.inl ha) (measure_union_null (ae_iff.mp hae_anti) hI0)
  have hae_ex : ∀ᵐ ω ∂P, ∃ t : ℕ, GoodS (ω t) ∧
      (fun n ↦ (pathTail ω t n).1) ∈
        antAuxGoodTrajSet (antStopDigraph G (ω t).1 (ω t).2) N := by
    have hno_bad : ∀ᵐ ω ∂P, ∀ j : ℕ,
        ¬ (antBreakIter G N j ω ≠ ⊤ ∧ antTauAfter V N (antBreakIter G N j) ω = ⊤) :=
      ae_all_iff.mpr fun j ↦ compl_mem_ae_iff.mpr (htau_top_null j)
    filter_upwards [hinv_ae, compl_mem_ae_iff.mpr hall_null, hno_bad] with ω hinv htop hnb
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at htop
    let k := Nat.find htop
    have hk_top : antBreakIter G N k ω = ⊤ := Nat.find_spec htop
    have hk0 : k ≠ 0 := fun h0 ↦ by have : antBreakIter G N 0 ω = ⊤ := h0 ▸ hk_top; simp at this
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [hj] at hk_top
    have hj_ne : antBreakIter G N j ω ≠ ⊤ :=
      Nat.find_min htop (show j < k by rw [hj]; exact Nat.lt_succ_self j)
    have hτj_ne : antTauAfter V N (antBreakIter G N j) ω ≠ ⊤ := fun ht ↦ hnb j ⟨hj_ne, ht⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτj_ne
    rw [antBreakIter_succ_eq_coe ht.symm, WithTop.add_eq_top] at hk_top
    rcases hk_top with h1 | hb
    · exact absurd h1 WithTop.coe_ne_top
    · obtain ⟨_, _, _, hstop⟩ := antTauAfter_mem_target_of_eq_coe ht.symm
      exact ⟨t, ⟨hinv t, hstop⟩, by simpa [pathTail_apply] using antBreakTime_eq_top_iff.mp hb⟩
  have hstep_ae := antLaw_ae_step G hdeg N W₁ W₂ hW₁ hW₂ (antInitState x₀)
  have hanti_ae := antLaw_ae_isAntisymmCross G hdeg N W₁ W₂ hW₁ hW₂
    (ξ := antInitState x₀) (by simp [isAntisymmCross_def])
  have hmonot_one : P (antMonotEvent V N) = 1 := by
    refine le_antisymm prob_le_one ?_
    have hae_m : ∀ᵐ ω ∂P, ω ∈ antMonotEvent V N := by
      filter_upwards [hstep_ae, hanti_ae, hae_ex] with ω hs ha ⟨t, _, hg⟩
      exact antMonotEvent_of_tailGood hs ha hg
    have h0 : P (antMonotEvent V N)ᶜ = 0 := ae_iff.mp hae_m
    have huniv : P Set.univ = 1 := measure_univ
    have hle := measure_union_le (μ := P) (antMonotEvent V N) (antMonotEvent V N)ᶜ
    rw [Set.union_compl_self, huniv, h0, add_zero] at hle
    exact hle
  have hlem2 : ¬ Subsingleton (UndirectedCircuit G) → Summable (fun k : ℕ ↦ (W₁ k)⁻¹) := fun htwo ↦
    satisfiesA2_implies_summable_inv (three_le_maxDegree_of_not_subsingleton_undirectedCircuit hconn
      htwo) hW₁ hW₂ hA2
  have hcase : Subsingleton (UndirectedCircuit G) ∨ Summable (fun k : ℕ ↦ (W₁ k)⁻¹) :=
    (Classical.em _).elim Or.inl fun h ↦ Or.inr (hlem2 h)
  let BadTrapTail : Set (ℕ → AntSt V N) := ⋃ s : AntSt V N,
    if GoodS s then {η | η 0 = s} ∩ ((fun η n ↦ (η n).1) ⁻¹'
      (antAuxGoodTrajSet (antStopDigraph G s.1 s.2) N \
        antAuxTrapSet (antStopDigraph G s.1 s.2) N))
    else ∅
  have hBTT_meas : MeasurableSet BadTrapTail := by
    refine MeasurableSet.iUnion fun s ↦ ?_
    split_ifs
    · exact ((measurableSet_singleton s).preimage (measurable_pi_apply 0)).inter
        (((measurableSet_antAuxGoodTrajSet V (antStopDigraph G s.1 s.2) N).diff
          (measurableSet_antAuxTrapSet V (antStopDigraph G s.1 s.2) N)).preimage
          (measurable_fst_seq N))
    · exact MeasurableSet.empty
  have hBTT_null : ∀ s : AntSt V N, antLaw G hdeg N W₁ W₂ hW₁ hW₂ s BadTrapTail = 0 := fun s ↦
    measure_iUnion_null fun s' ↦ by
      split_ifs with hs'
      · by_cases heq : s' = s
        · subst heq
          have hsub : {η : ℕ → AntSt V N | η 0 = s'} ∩
              (fun η n ↦ (η n).1) ⁻¹' (antAuxGoodTrajSet (antStopDigraph G s'.1 s'.2) N \
                antAuxTrapSet (antStopDigraph G s'.1 s'.2) N) ⊆
              {ω : ℕ → AntSt V N |
                (fun n ↦ (ω n).1) ∈ antAuxGoodTrajSet (antStopDigraph G s'.1 s'.2) N ∧
                (fun n ↦ (ω n).1) ∉ antAuxTrapSet (antStopDigraph G s'.1 s'.2) N} :=
            fun _ h ↦ h.2
          have hz := antLaw_antAuxGoodTrajSet_diff_antAuxTrapSet_eq_zero G hdeg W₁ W₂ hW₁ hW₂
            hs'.1 hs'.2 hcase
          exact measure_mono_null hsub (by convert hz)
        · have hs0 : antLaw G hdeg N W₁ W₂ hW₁ hW₂ s {η | η 0 ≠ s} = 0 := by
            rw [antLaw_def]; exact ae_iff.mp (markovChainLaw_dirac_ae_apply_zero _ s)
          exact measure_mono_null (t := {η : ℕ → AntSt V N | η 0 ≠ s})
            (fun η hη (h0 : η 0 = s) ↦ heq (hη.1.symm.trans h0)) hs0
      · simp
  have hshift_null (t : ℕ) : P ((fun ω ↦ pathTail ω t) ⁻¹' BadTrapTail) = 0 := by
    have hfun : (fun ω : ℕ → AntSt V N ↦ pathTail ω t) = (shift (AntSt V N))^[t] :=
      funext fun ω ↦ pathTail_eq_shift_iterate ω t
    rw [hfun, ← Measure.map_apply (measurable_shift_iterate t) hBTT_meas]
    dsimp only [P]; rw [antLaw_def, Measure.markovChainLaw_map_shift_iterate,
      Measure.markovChainLaw_eq_comp, Measure.bind_apply hBTT_meas (Kernel.aemeasurable _)]
    simp_rw [Kernel.markovChainKernel_apply, ← antLaw_def, hBTT_null]
    exact lintegral_zero
  have hloc_one : P (antLocTrappEvent G N) = 1 := by
    have hno_btt : ∀ᵐ ω ∂P, ∀ t : ℕ, pathTail ω t ∉ BadTrapTail :=
      ae_all_iff.mpr fun t ↦ compl_mem_ae_iff.mpr (hshift_null t)
    have hae_loc : ∀ᵐ ω ∂P, ω ∈ antLocTrappEvent G N := by
      filter_upwards [hstep_ae, hanti_ae, hae_ex, hno_btt] with ω hs ha ⟨t, hgS, hgd⟩ hnb
      rw [antLocTrappEvent_def]
      refine ⟨antMonotEvent_of_tailGood hs ha hgd, ?_⟩
      have htrap : (fun n ↦ (pathTail ω t n).1) ∈
          antAuxTrapSet (antStopDigraph G (ω t).1 (ω t).2) N := by
        by_contra hnt
        refine hnb t (Set.mem_iUnion.mpr ⟨ω t, ?_⟩)
        split_ifs
        exact ⟨by simp [pathTail_apply], hgd, hnt⟩
      rw [antAuxTrapSet_def] at htrap
      rcases htrap with ⟨_, K, C, hK1, hKN, hCcyc, hCdisj, hV, hE⟩
      have hπ : (fun n ↦ (pathTail ω t n).1) = pathTail (fun n ↦ (ω n).1) t :=
        funext fun n ↦ by simp [pathTail_apply]
      rw [hπ, antInfVertices_pathTail] at hV
      rw [hπ, antInfArcDigraph_pathTail] at hE
      exact ⟨K, C, hK1, hKN,
        fun i ↦ (hCcyc i).mono fun _ _ h ↦ ((antStopDigraph_adj G _ _ _ _).mp h).2.2.1,
        hCdisj, hV, hE⟩
    have h0 : P (antLocTrappEvent G N)ᶜ = 0 := ae_iff.mp hae_loc
    have huniv : P Set.univ = 1 := measure_univ
    have hle := measure_union_le (μ := P) (antLocTrappEvent G N) (antLocTrappEvent G N)ᶜ
    rw [Set.union_compl_self, huniv, h0, add_zero] at hle
    exact le_antisymm prob_le_one hle
  exact ⟨hmonot_one, hlem2, hloc_one⟩

end Theorem43

end Papers.arxiv_2105_00880

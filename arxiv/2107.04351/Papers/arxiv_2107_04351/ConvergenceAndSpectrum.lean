module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank den Hollander, Maarten Markering,
   "Breaking of ensemble equivalence for dense random graphs under a single constraint",
   arXiv:2107.04351, https://arxiv.org/abs/2107.04351, DOI:
   https://doi.org/10.1017/jpr.2022.127. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DenseGraphLimits.GraphonOperatorExt
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2107_04351.ReplicaSymmetry

import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Constant
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Phase Diagram, Graphon Convergence, and Spectral Signature

Formalization of the unified phase diagram (Theorem 1.6), canonical and microcanonical empirical
graphon concentration and weak convergence (Section 5: Lemma 5.1, Corollary 5.2, Lemma 5.3), and
the maximal adjacency eigenvalue scaling limit, strict negativity, and boundary Taylor asymptotics
in the replica-symmetric breaking regime (Section 1.2.4 and Theorem 1.9) from `arXiv:2107.04351`,
all proved under standard Lean axioms.

## Main declarations

- `thm_phase_a`, `thm_phase`: unified graphon/ensemble phase diagram (Theorem 1.6)
- `empiricalGraphonMap`, `canonicalMaximizerGraphons`, `microcanonicalMinimizers`
- `exists_pos_eventually_canonicalMeasure_infDist_le_exp`,
  `limsup_div_sq_log_canonicalMeasure_infDist_lt_zero`, `lemma_convergencecanonicalminimisers`
- `cor_convergencecanonical`, `canonicalGraphonLaw`, `canonicalLimitLaw`,
  `cor_convergencecanonical_probMeasure`
- `exists_pos_eventually_microcanonicalMeasure_infDist_le_exp`, `lemma_convergencemicrocanonical`,
  `lemma_convergencemicrocanonical_thick`, `tendsto_microcanonical_expectation_of_unique_min`
- `maxAdjEigenvalue`, `spectralGap`, `tendsto_canonical_div_n_maxAdjEigenvalue`,
  `tendsto_microcanonical_div_n_maxAdjEigenvalue`, `thm_gap_exact`, `thm_gap_asymptotics`
-/

public section

namespace Papers.arxiv_2107_04351

open Filter MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits
open scoped ENNReal NNReal Topology unitInterval Asymptotics BoundedContinuousFunction

private theorem half_I_mem_Ioo : ((1 / 2 : ℝ)) ∈ Ioo (0 : ℝ) 1 := by norm_num
private noncomputable def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
private theorem halfI_val : (halfI : ℝ) = 1 / 2 := rfl

private theorem card_edgeFinset_ge_one_of_kZero_lt {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hgt : kZero < (F.edgeFinset.card : ℝ)) : 1 ≤ F.edgeFinset.card := by
  have h1 : (1 : ℝ) ≤ (F.edgeFinset.card : ℝ) := (kZero_spec.1.trans hgt).le
  exact_mod_cast h1

private theorem one_le_maxDegree_of_card_edgeFinset {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) : 1 ≤ F.maxDegree := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  rcases e with ⟨u, v⟩
  have hadj : F.Adj u v := SimpleGraph.mem_edgeFinset.mp he
  have hdeg : 1 ≤ F.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset F u v).mpr hadj⟩
  exact hdeg.trans (F.degree_le_maxDegree u)

/-- For `k > kZero`, the lower coexistence edge density `qOne k` lies in `[0, 1]`. -/
theorem qOne_mem_Icc {k : ℝ} (hk : kZero < k) : qOne k ∈ Icc (0 : ℝ) 1 := by
  have hc := qOne_qTwo_chain hk
  exact ⟨by linarith [hc.1], by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
    hc.2.2.2.2.2]⟩

/-- For `k > kZero`, the upper coexistence edge density `qTwo k` lies in `[0, 1]`. -/
theorem qTwo_mem_Icc {k : ℝ} (hk : kZero < k) : qTwo k ∈ Icc (0 : ℝ) 1 := by
  have hc := qOne_qTwo_chain hk
  exact ⟨by linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1], hc.2.2.2.2.2.le⟩

private theorem half_pow_le_of_logb_le {T₀ : ℝ} (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) {k : ℕ}
    (hlog : Real.logb 2 (1 / T₀) ≤ (k : ℝ)) : (1 / 2 : ℝ) ^ k ≤ T₀ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, div_le_iff₀ hlog2, one_div, Real.log_inv] at hlog
  have h1 : Real.log ((1 / 2 : ℝ) ^ k) ≤ Real.log T₀ := by
    rw [Real.log_pow, one_div, Real.log_inv]; linarith
  exact (Real.log_le_log_iff (by positivity) hT₀.1).mp h1

private theorem sum_measureReal_univ {n : ℕ} (μ : Measure (SimpleGraph (Fin n)))
    [IsProbabilityMeasure μ] : ∑ G : SimpleGraph (Fin n), μ.real {G} = 1 := by
  classical
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun G _ ↦ measure_ne_top _ _),
    sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]

private theorem measureReal_eq_sum_filter {n : ℕ} (μ : Measure (SimpleGraph (Fin n)))
    [IsFiniteMeasure μ] (S : Set (SimpleGraph (Fin n))) :
    μ.real S = ∑ G ∈ S.toFinite.toFinset, μ.real {G} := by
  classical
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun G _ ↦ measure_ne_top _ _),
    sum_measure_singleton, Set.Finite.coe_toFinset]

private theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
      linarith
    linarith

private theorem tendsto_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp (by
    simpa [neg_mul] using hsq.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

private theorem uniformOn_toReal_eq_div {n : ℕ} (S E : Set (SimpleGraph (Fin n))) :
    (ProbabilityTheory.uniformOn S E).toReal = ((S ∩ E).ncard : ℝ) / (S.ncard : ℝ) := by
  classical
  have h1 := ProbabilityTheory.uniformOn_apply_finset
    (s := S.toFinite.toFinset) (t := E.toFinite.toFinset)
  simp only [Set.Finite.coe_toFinset] at h1
  rw [h1, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Set.ncard_eq_toFinset_card S S.toFinite, Set.ncard_eq_toFinset_card (S ∩ E) (S ∩ E).toFinite]
  congr 2; exact congrArg Finset.card (by ext G; simp)

private theorem div_sq_log_card_mem_Icc_real (n : ℕ) (S : Set (SimpleGraph (Fin n))) :
    Real.log (Nat.card S : ℝ) / (n : ℝ) ^ 2 ∈ Icc 0 (Real.log 2 / 2) := by
  classical
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨div_nonneg (by
    rcases Nat.eq_zero_or_pos (Nat.card S) with h0 | hp
    · rw [h0]; simp
    · exact Real.log_nonneg (by exact_mod_cast hp)) (sq_nonneg _), ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using div_nonneg hlog2 (by norm_num : (0 : ℝ) ≤ 2)
  rcases Nat.eq_zero_or_pos (Nat.card S) with h0 | hp
  · rw [h0]; simpa using div_nonneg hlog2 (by norm_num : (0 : ℝ) ≤ 2)
  let f : SimpleGraph (Fin n) → Set ((⊤ : SimpleGraph (Fin n)).edgeSet) :=
    fun G ↦ {e | (e : Sym2 (Fin n)) ∈ G.edgeSet}
  have hf : Function.Injective f := fun G₁ G₂ h ↦ SimpleGraph.edgeSet_injective <| Set.ext fun e ↦
    if hd : e.IsDiag then by simp [hd]
    else by
      have ht : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := by simpa [SimpleGraph.edgeSet_top] using hd
      have hiff : (⟨e, ht⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ∈ f G₁ ↔
          (⟨e, ht⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ∈ f G₂ := by rw [h]
      simpa [f] using hiff
  have hcard : Nat.card S ≤ 2 ^ (n.choose 2) := by
    calc Nat.card S ≤ Nat.card (SimpleGraph (Fin n)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ ≤ Nat.card (Set ((⊤ : SimpleGraph (Fin n)).edgeSet)) := Nat.card_le_card_of_injective f hf
      _ = 2 ^ Nat.card ((⊤ : SimpleGraph (Fin n)).edgeSet) := by
          simp [Nat.card_eq_fintype_card, Fintype.card_set]
      _ = 2 ^ (n.choose 2) := by
          rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
            SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hlog_le : Real.log (Nat.card S : ℝ) ≤ (n.choose 2 : ℝ) * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hp)
      (show (Nat.card S : ℝ) ≤ (2 : ℝ) ^ (n.choose 2) by exact_mod_cast hcard)
  have hch : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, sq]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    exact_mod_cast hnat
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; nlinarith

/-! ### 1. Unified Phase Diagram (Theorem 1.6) -/

/-- **Theorem 1.6(a)** (`thm:phase`, graphon/ensemble form): for a finite simple graph `F` with
`e(F) ≥ 1`, `T₀ ∈ (0, 1)`, `log₂(1 / T₀) ≤ e(F)`, and limiting canonical multiplier `θ₀`,
ensemble equivalence (`s_∞ = 0`) holds when `e(F) ≤ kCrit T₀` and breaking of ensemble
equivalence (`s_∞ > 0`) holds when `kCrit T₀ < e(F)`. -/
theorem thm_phase_a {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hk : 1 ≤ F.edgeFinset.card) {T₀ θ₀ : ℝ} (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hlog : Real.logb 2 (1 / T₀) ≤ (F.edgeFinset.card : ℝ))
    (hmax : IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy F t) univ θ₀) :
    ((F.edgeFinset.card : ℝ) ≤ kCrit T₀ → specificRelativeEntropyVar F T₀ θ₀ = 0) ∧
      (kCrit T₀ < (F.edgeFinset.card : ℝ) → 0 < specificRelativeEntropyVar F T₀ θ₀) := by
  have hT₀_Ico : T₀ ∈ Ico ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1 :=
    ⟨half_pow_le_of_logb_le hT₀ hlog, hT₀.2⟩
  have hne := nonempty_constrainedGraphons F hk (Ioo_subset_Icc_self hT₀)
  have hconv := lemma_convexminorantEE F hk hT₀_Ico hmax
  have h1d := thm_phase_a_1d (k := (F.edgeFinset.card : ℝ)) hT₀
  refine ⟨fun hle ↦ hconv.mpr (h1d.1.mpr hle), fun hgt ↦ ?_⟩
  have hne0 : specificRelativeEntropyVar F T₀ θ₀ ≠ 0 := fun h0 ↦ h1d.2.mpr hgt (hconv.mp h0)
  exact lt_of_le_of_ne (specificRelativeEntropyVar_nonneg F hne θ₀) (Ne.symm hne0)

/-- **Theorem 1.6** (`thm:phase`, unified graphon/ensemble statement):
(a) `kCrit : (0, 1) → [1, ∞)` separates ensemble equivalence (`log₂(1 / T₀) ≤ e(F) ≤ kCrit T₀`)
from breaking of ensemble equivalence (`kCrit T₀ < e(F)`),
(b) `kCrit` achieves its unique minimum `kZero` at `tZero`,
(c) `kCrit` is real analytic on `(0, 1) \ {tZero}`, and
(d) `(1 / 2) ^ kCrit T ~ T` as `T ↓ 0` and `kCrit T * (1 / 2) ^ kCrit T ~ 1 - T` as `T ↑ 1`. -/
theorem thm_phase {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hk : 1 ≤ F.edgeFinset.card) :
    (∀ T₀ ∈ Ioo (0 : ℝ) 1, 1 ≤ kCrit T₀) ∧
    (∀ {T₀ θ₀ : ℝ}, T₀ ∈ Ioo (0 : ℝ) 1 → Real.logb 2 (1 / T₀) ≤ (F.edgeFinset.card : ℝ) →
      IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy F t) univ θ₀ →
      ((F.edgeFinset.card : ℝ) ≤ kCrit T₀ → specificRelativeEntropyVar F T₀ θ₀ = 0) ∧
      (kCrit T₀ < (F.edgeFinset.card : ℝ) → 0 < specificRelativeEntropyVar F T₀ θ₀)) ∧
    (kCrit tZero = kZero ∧ ∀ T ∈ Ioo (0 : ℝ) 1, T ≠ tZero → kCrit tZero < kCrit T) ∧
    (∀ T ∈ Ioo (0 : ℝ) 1, T ≠ tZero → AnalyticAt ℝ kCrit T) ∧
    Tendsto (fun T : ℝ ↦ (1 / 2 : ℝ) ^ kCrit T / T) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun T : ℝ ↦ kCrit T * (1 / 2 : ℝ) ^ kCrit T / (1 - T)) (𝓝[<] 1) (𝓝 1) :=
  ⟨fun _ hT ↦ kZero_spec.1.le.trans (kCrit_ge_kZero hT),
   fun hT₀ hlog hmax ↦ thm_phase_a F hk hT₀ hlog hmax,
   ⟨kCrit_tZero, kCrit_unique_min⟩,
   fun _ hT hne ↦ analyticAt_kCrit hT hne,
   tendsto_half_rpow_kCrit_div,
   tendsto_kCrit_mul_half_rpow_div⟩

/-! ### 2. Empirical Graphons, Canonical Maximizers, and Microcanonical Minimizers -/

/-- Empirical graphon class `G ↦ [W_G] ∈ GraphonSpaceI` associated to a finite graph on `Fin n`. -/
noncomputable def empiricalGraphonMap (n : ℕ) (G : SimpleGraph (Fin n)) : GraphonSpaceI :=
  SeparationQuotient.mk (finiteGraphGraphon G)

/-- Definitional unfolding of `empiricalGraphonMap`. -/
theorem empiricalGraphonMap_def (n : ℕ) (G : SimpleGraph (Fin n)) :
    empiricalGraphonMap n G = SeparationQuotient.mk (finiteGraphGraphon G) := by rfl

/-- Measurability of `empiricalGraphonMap n`. -/
theorem measurable_empiricalGraphonMap (n : ℕ) : Measurable (empiricalGraphonMap n) :=
  (funext (empiricalGraphonMap_def n)) ▸ measurable_mk_finiteGraphGraphon n

/-- For `n > 0`, the graphon homomorphism density of `empiricalGraphonMap n G` equals
`homDensityFin F G`. -/
theorem homDensityOnSpace_empiricalGraphonMap {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    homDensityOnSpace F (empiricalGraphonMap n G) = homDensityFin F G := by
  rw [empiricalGraphonMap_def, homDensityOnSpace_mk, homDensity_finiteGraphGraphon F hn G]

/-- Set of constant graphons maximizing the 1D canonical variational problem `lFun θ (e(F))`. -/
def canonicalMaximizerGraphons {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (θ : ℝ) : Set GraphonSpaceI :=
  {x | ∃ u : I, IsLMax θ (F.edgeFinset.card : ℝ) (u : ℝ) ∧
    x = SeparationQuotient.mk (Graphon.const (volume : Measure I) u)}

/-- Definitional unfolding of `canonicalMaximizerGraphons`. -/
theorem canonicalMaximizerGraphons_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (θ : ℝ) :
    canonicalMaximizerGraphons F θ =
      {x | ∃ u : I, IsLMax θ (F.edgeFinset.card : ℝ) (u : ℝ) ∧
        x = SeparationQuotient.mk (Graphon.const (volume : Measure I) u)} := by rfl

/-- Membership characterization for `canonicalMaximizerGraphons`. -/
@[simp]
theorem mem_canonicalMaximizerGraphons {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {θ : ℝ} {x : GraphonSpaceI} :
    x ∈ canonicalMaximizerGraphons F θ ↔
      ∃ u : I, IsLMax θ (F.edgeFinset.card : ℝ) (u : ℝ) ∧
        x = SeparationQuotient.mk (Graphon.const (volume : Measure I) u) := by rfl

/-- Nonemptiness of `canonicalMaximizerGraphons F θ` whenever `1 ≤ F.edgeFinset.card`. -/
theorem nonempty_canonicalMaximizerGraphons {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) (θ : ℝ) :
    (canonicalMaximizerGraphons F θ).Nonempty := by
  obtain ⟨u, hu⟩ := exists_isLMax (Nat.cast_pos.mpr hk) θ
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := ((isLMax_def _ _ _).mp hu).1
  exact ⟨SeparationQuotient.mk (Graphon.const (volume : Measure I) ⟨u, hu_mem⟩),
    ⟨⟨u, hu_mem⟩, hu, rfl⟩⟩

/-- For `1 ≤ e(F)` and `0 ≤ θ`, `canonicalMaximizerGraphons F θ` is the exact set of graphon
maximizers of `x ↦ θ * homDensityOnSpace F x - graphonEntropy x` (via Chatterjee–Diaconis). -/
theorem canonicalMaximizerGraphons_eq_argmax {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) {θ : ℝ} (hθ : 0 ≤ θ) :
    canonicalMaximizerGraphons F θ =
      {x : GraphonSpaceI | θ * homDensityOnSpace F x - graphonEntropy x =
        limitingFreeEnergy F θ} := by
  have hk_pos : (0 : ℝ) < (F.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hk
  ext x
  simp only [mem_canonicalMaximizerGraphons, mem_ofPred_eq]
  refine ⟨fun ⟨u, hu, hxeq⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [hxeq, homDensityOnSpace_mk, homDensity_const, graphonEntropy_const,
      limitingFreeEnergy_eq_lSup F hk hθ, ← hu.lFun_eq_lSup, lFun_def, Real.rpow_natCast]
  · have hpsi_eq : limitingFreeEnergy F θ - Real.log 2 / 2 =
        ⨆ u : I, (θ * (u : ℝ) ^ F.edgeFinset.card - bernoulliRate (1 / 2) (u : ℝ)) := by
      rw [limitingFreeEnergy_eq_sup_rate_add, add_sub_cancel_right]
      exact DenseGraphLimits.chatterjeeDiaconis_sup_eq (μ := (volume : Measure I))
        F hθ half_I_mem_Ioo hk
    have hx_rate : θ * homDensityOnSpace F x - graphonRateOnSpace (1 / 2) x =
        ⨆ u : I, (θ * (u : ℝ) ^ F.edgeFinset.card - bernoulliRate (1 / 2) (u : ℝ)) := by
      rw [← hpsi_eq, ← hx, graphonEntropy_def]; ring
    obtain ⟨u, rfl, hu_max⟩ := DenseGraphLimits.chatterjeeDiaconis_eq_const_of_isMax
      (μ := (volume : Measure I)) F hθ half_I_mem_Ioo hk hx_rate
    refine ⟨u, (isLMax_iff_eq_lSup hk_pos).mpr ⟨u.2, ?_⟩, rfl⟩
    rw [← limitingFreeEnergy_eq_lSup F hk hθ, lFun_def, Real.rpow_natCast,
      bernoulliEntropy_eq_bernoulliRate_sub]; linarith

/-- Closedness of `canonicalMaximizerGraphons F θ` for `1 ≤ e(F)` and `0 ≤ θ`. -/
theorem isClosed_canonicalMaximizerGraphons {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsClosed (canonicalMaximizerGraphons F θ) := by
  rw [canonicalMaximizerGraphons_eq_argmax F hk hθ]
  have heq : {x : GraphonSpaceI | θ * homDensityOnSpace F x - graphonEntropy x =
      limitingFreeEnergy F θ} =
      {x : GraphonSpaceI |
        graphonEntropy x - θ * homDensityOnSpace F x ≤ -limitingFreeEnergy F θ} := by
    ext x; simp only [mem_ofPred_eq]
    have hle : θ * homDensityOnSpace F x - graphonEntropy x ≤ limitingFreeEnergy F θ :=
      limitingFreeEnergy_def F θ ▸ le_ciSup (bddAbove_limitingFreeEnergy F θ) x
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq]
  have hlsc : LowerSemicontinuous fun x : GraphonSpaceI ↦
      graphonEntropy x - θ * homDensityOnSpace F x :=
    lowerSemicontinuous_graphonEntropy.add
      ((continuous_const.mul (continuous_homDensityOnSpace F)).neg.lowerSemicontinuous)
  rw [← isOpen_compl_iff]
  have hcompl : {x : GraphonSpaceI |
      graphonEntropy x - θ * homDensityOnSpace F x ≤ -limitingFreeEnergy F θ}ᶜ =
      {x : GraphonSpaceI |
        -limitingFreeEnergy F θ < graphonEntropy x - θ * homDensityOnSpace F x} := by
    ext x; simp [not_le]
  rw [hcompl]
  exact hlsc.isOpen_preimage (-limitingFreeEnergy F θ)

/-- At the coexistence tilt `thetaHat (e(F))` for `e(F) > kZero`, `canonicalMaximizerGraphons`
consists precisely of the two constant graphons `qOne (e(F))` and `qTwo (e(F))`. -/
theorem canonicalMaximizerGraphons_thetaHat {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hgt : kZero < (F.edgeFinset.card : ℝ)) :
    canonicalMaximizerGraphons F (thetaHat (F.edgeFinset.card : ℝ)) =
      {SeparationQuotient.mk (Graphon.const (volume : Measure I)
          ⟨qOne (F.edgeFinset.card : ℝ), qOne_mem_Icc hgt⟩),
       SeparationQuotient.mk (Graphon.const (volume : Measure I)
          ⟨qTwo (F.edgeFinset.card : ℝ), qTwo_mem_Icc hgt⟩)} := by
  ext x
  simp only [mem_canonicalMaximizerGraphons, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨u, hu, hxeq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hxeq]
    rcases (isLMax_iff_of_eq_thetaHat hgt).mp hu with h1 | h2
    · left; congr 2; ext; exact h1.trans (qOne_def _).symm
    · right; congr 2; ext; exact h2.trans (qTwo_def _).symm
  · rcases h with rfl | rfl
    · exact ⟨⟨qOne _, qOne_mem_Icc hgt⟩,
        (isLMax_iff_of_eq_thetaHat hgt).mpr (Or.inl (qOne_def _)), rfl⟩
    · exact ⟨⟨qTwo _, qTwo_mem_Icc hgt⟩,
        (isLMax_iff_of_eq_thetaHat hgt).mpr (Or.inr (qTwo_def _)), rfl⟩

/-- Set of entropy minimizers `\tilde F^*` inside `constrainedGraphons F T₀`. -/
def microcanonicalMinimizers {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (T₀ : ℝ) : Set GraphonSpaceI :=
  {x ∈ constrainedGraphons F T₀ |
    ∀ y ∈ constrainedGraphons F T₀, graphonEntropy x ≤ graphonEntropy y}

/-- Definitional unfolding of `microcanonicalMinimizers`. -/
theorem microcanonicalMinimizers_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (T₀ : ℝ) :
    microcanonicalMinimizers F T₀ =
      {x ∈ constrainedGraphons F T₀ |
        ∀ y ∈ constrainedGraphons F T₀, graphonEntropy x ≤ graphonEntropy y} := by rfl

/-- Membership characterization for `microcanonicalMinimizers`. -/
@[simp]
theorem mem_microcanonicalMinimizers {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T₀ : ℝ} {x : GraphonSpaceI} :
    x ∈ microcanonicalMinimizers F T₀ ↔
      x ∈ constrainedGraphons F T₀ ∧
        ∀ y ∈ constrainedGraphons F T₀, graphonEntropy x ≤ graphonEntropy y := by rfl

/-- Nonemptiness of `microcanonicalMinimizers F T₀` when `constrainedGraphons F T₀` is nonempty. -/
theorem nonempty_microcanonicalMinimizers {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T₀ : ℝ} (hne : (constrainedGraphons F T₀).Nonempty) :
    (microcanonicalMinimizers F T₀).Nonempty := by
  obtain ⟨x₀, hx₀, hx₀_min⟩ := LowerSemicontinuousOn.exists_isMinOn hne
    (isCompact_constrainedGraphons F T₀)
    (lowerSemicontinuous_graphonEntropy.lowerSemicontinuousOn _)
  exact ⟨x₀, hx₀, fun y hy ↦ hx₀_min hy⟩

/-- Closedness of `microcanonicalMinimizers F T₀` in `GraphonSpaceI`. -/
theorem isClosed_microcanonicalMinimizers {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (T₀ : ℝ) : IsClosed (microcanonicalMinimizers F T₀) := by
  by_cases hne : (constrainedGraphons F T₀).Nonempty
  · set m : ℝ := sInf (graphonEntropy '' constrainedGraphons F T₀)
    have hbdd : BddBelow (graphonEntropy '' constrainedGraphons F T₀) :=
      ⟨-(Real.log 2 / 2), fun _ ⟨y, _, h⟩ ↦ h ▸ (graphonEntropy_mem_Icc y).1⟩
    have heq : microcanonicalMinimizers F T₀ =
        constrainedGraphons F T₀ ∩ {x : GraphonSpaceI | graphonEntropy x ≤ m} := by
      ext x
      simp only [mem_microcanonicalMinimizers, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, le_csInf (hne.image _) fun _ ⟨y, hy, h⟩ ↦ h ▸ hmin y hy⟩,
        fun ⟨hx, hle⟩ ↦ ⟨hx, fun y hy ↦ hle.trans (csInf_le hbdd ⟨y, hy, rfl⟩)⟩⟩
    rw [heq]
    refine (isCompact_constrainedGraphons F T₀).isClosed.inter ?_
    rw [← isOpen_compl_iff]
    have hcompl : {x : GraphonSpaceI | graphonEntropy x ≤ m}ᶜ =
        {x : GraphonSpaceI | m < graphonEntropy x} := by ext x; simp [not_le]
    rw [hcompl]
    exact lowerSemicontinuous_graphonEntropy.isOpen_preimage m
  · have hemp : microcanonicalMinimizers F T₀ = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      hne ⟨x, hx.1⟩
    rw [hemp]; exact isClosed_empty

/-- In the Lubetzky–Zhao replica-symmetric region (`InRSRegion F T` and `T > (1 / 2) ^ e(F)`),
`microcanonicalMinimizers F T` is the singleton containing the constant graphon `T ^ (1 / e(F))`. -/
theorem microcanonicalMinimizers_eq_singleton_of_inRSRegion {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) {T : ℝ}
    (hRS : InRSRegion F T) (hT_gt : (1 / 2 : ℝ) ^ F.edgeFinset.card < T) :
    ∃ hT : T ^ (1 / (F.edgeFinset.card : ℝ)) ∈ Icc (0 : ℝ) 1,
      microcanonicalMinimizers F T =
        {SeparationQuotient.mk (Graphon.const (volume : Measure I)
          ⟨T ^ (1 / (F.edgeFinset.card : ℝ)), hT⟩)} := by
  have hd : 1 ≤ F.maxDegree := one_le_maxDegree_of_card_edgeFinset F hk
  have hk_pos : (0 : ℝ) < (F.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨hT_Ico, _⟩ := (inRSRegion_def F T).mp hRS
  have hT_pos : 0 < T := lt_of_le_of_lt (by positivity) hT_gt
  have hT_mem : T ^ (1 / (F.edgeFinset.card : ℝ)) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hT_pos.le _, Real.rpow_le_one hT_pos.le hT_Ico.2.le (by positivity)⟩
  set c : GraphonSpaceI :=
    SeparationQuotient.mk (Graphon.const (volume : Measure I) ⟨_, hT_mem⟩)
  have hc_mem : c ∈ constrainedGraphons F T := by
    rw [mem_constrainedGraphons, homDensityOnSpace_mk, homDensity_const, ← Real.rpow_natCast,
      ← Real.rpow_mul hT_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hc_ent : graphonEntropy c = jFun (F.edgeFinset.card : ℝ) T := by
    rw [graphonEntropy_const, jFun_def]
  obtain ⟨_, hlb, huniq⟩ := unique_graphonEntropy_minimizer_of_inRSRegion F hk hd hRS hT_gt
  refine ⟨hT_mem, ?_⟩
  ext x
  simp only [mem_microcanonicalMinimizers, mem_singleton_iff]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, fun hxeq ↦ ?_⟩
  · have hx_ge : T ≤ homDensityOnSpace F x := ((mem_constrainedGraphons F).mp hx).ge
    have hx_eq : graphonEntropy x = jFun (F.edgeFinset.card : ℝ) T :=
      le_antisymm ((hmin c hc_mem).trans_eq hc_ent) (hlb x hx_ge)
    obtain ⟨_, hxeq⟩ := huniq x hx_ge hx_eq
    exact hxeq
  · subst hxeq
    exact ⟨hc_mem, fun y hy ↦ hc_ent.trans_le (hlb y ((mem_constrainedGraphons F).mp hy).ge)⟩

/-! ### 3. Canonical Concentration and Weak Convergence (Lemma 5.1 & Corollary 5.2) -/

private theorem eventually_ncard_le_exp_of_isClosed {K : Set GraphonSpaceI} (hK : IsClosed K)
    (B : ℝ) {δ : ℝ} (hδ : 0 < δ) (hB : ∀ x ∈ K, -graphonEntropy x ≤ B)
    (A : ∀ n : ℕ, Set (SimpleGraph (Fin n)))
    (hsub : ∀ᶠ n : ℕ in atTop, A n ⊆ {G : SimpleGraph (Fin n) | empiricalGraphonMap n G ∈ K}) :
    ∀ᶠ n : ℕ in atTop, ((A n).ncard : ℝ) ≤ Real.exp ((n : ℝ) ^ 2 * (B + δ)) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hKne
    set rENN : ℝ≥0∞ := ⨅ x ∈ K, graphonRateENNReal halfI x
    have hup : limsup (fun n : ℕ ↦ Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2) atTop ≤
        Real.log 2 / 2 - rENN.toReal :=
      limsup_div_sq_log_card_le_of_isClosed hK ⟨x₀, hx₀⟩ A (by
        filter_upwards [hsub] with n hn G hG; exact hn hG)
    have hr_ge : ENNReal.ofReal (Real.log 2 / 2 - B) ≤ rENN := le_iInf₂ fun x hx ↦ by
      rw [graphonRateENNReal_of_mem_Ioo half_I_mem_Ioo, halfI_val]
      exact ENNReal.ofReal_le_ofReal (by linarith [hB x hx, graphonEntropy_def x])
    have hr_lt : rENN < ⊤ := (iInf₂_le x₀ hx₀).trans_lt
      (by rw [graphonRateENNReal_of_mem_Ioo half_I_mem_Ioo]; exact ENNReal.ofReal_lt_top)
    have hr_toReal : Real.log 2 / 2 - B ≤ rENN.toReal := by
      have h1 := ENNReal.toReal_mono hr_lt.ne hr_ge
      by_cases hnn : 0 ≤ Real.log 2 / 2 - B
      · rwa [ENNReal.toReal_ofReal hnn] at h1
      · push Not at hnn; exact hnn.le.trans ENNReal.toReal_nonneg
    have hev := eventually_lt_of_limsup_lt (show limsup (fun n : ℕ ↦
        Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2) atTop < B + δ by linarith)
      ⟨Real.log 2 / 2, eventually_atTop.mpr ⟨0, fun n _ ↦ (div_sq_log_card_mem_Icc_real n _).2⟩⟩
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [Nat.card_coe_set_eq] at hn
    rcases Nat.eq_zero_or_pos (A n).ncard with h0 | hpos
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · have hlog_lt : Real.log ((A n).ncard : ℝ) < (n : ℝ) ^ 2 * (B + δ) := by
        rw [div_lt_iff₀ hn2] at hn; linarith
      calc ((A n).ncard : ℝ) = Real.exp (Real.log ((A n).ncard : ℝ)) :=
            (Real.exp_log (by exact_mod_cast hpos)).symm
        _ ≤ Real.exp ((n : ℝ) ^ 2 * (B + δ)) := Real.exp_le_exp.mpr hlog_lt.le
  · filter_upwards [hsub] with n hn
    have hemp : A n = ∅ := eq_empty_of_forall_notMem fun G hG ↦ hKne ⟨_, hn hG⟩
    rw [hemp, Set.ncard_empty, Nat.cast_zero]; exact (Real.exp_pos _).le

private theorem eventually_mul_exp_neg_le_one {C c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C * Real.exp (-c * (n : ℝ) ^ 2) ≤ 1 := by
  have h2 : Tendsto (fun n : ℕ ↦ C * Real.exp (-c * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_exp_neg_mul_sq hc).const_mul C
  exact (h2.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le

/-- Exponential concentration of the canonical ensemble around `canonicalMaximizerGraphons F θ₀`
for any `e(F) ≥ 1` and `θ n → θ₀ ≥ 0` (**Lemma 5.1** exponential rate). -/
theorem exists_pos_eventually_canonicalMeasure_infDist_le_exp {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card)
    {θ : ℕ → ℝ} {θ₀ η : ℝ} (hθ : Tendsto θ atTop (𝓝 θ₀)) (hθ₀ : 0 ≤ θ₀) (hη : 0 < η) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      (canonicalMeasure F n (θ n)
        {G : SimpleGraph (Fin n) |
          η ≤ Metric.infDist (empiricalGraphonMap n G) (canonicalMaximizerGraphons F θ₀)}).toReal ≤
        Real.exp (-c * (n : ℝ) ^ 2) := by
  classical
  set U : Set GraphonSpaceI := canonicalMaximizerGraphons F θ₀
  set A : Set GraphonSpaceI := {x : GraphonSpaceI | η ≤ Metric.infDist x U}
  have hA_closed : IsClosed A := isClosed_le continuous_const (Metric.continuous_infDist_pt U)
  by_cases hA_ne : A.Nonempty
  · have hlsc : LowerSemicontinuous fun x : GraphonSpaceI ↦
        graphonEntropy x - θ₀ * homDensityOnSpace F x :=
      lowerSemicontinuous_graphonEntropy.add
        ((continuous_const.mul (continuous_homDensityOnSpace F)).neg.lowerSemicontinuous)
    obtain ⟨x₀, hx₀A, hx₀_min⟩ := LowerSemicontinuousOn.exists_isMinOn hA_ne hA_closed.isCompact
      (hlsc.lowerSemicontinuousOn A)
    have hx₀_notU : x₀ ∉ U := fun hmem ↦ by
      have h0 : Metric.infDist x₀ U = 0 := Metric.infDist_zero_of_mem hmem
      have hge : η ≤ Metric.infDist x₀ U := hx₀A; linarith
    have hx₀_lt : θ₀ * homDensityOnSpace F x₀ - graphonEntropy x₀ < limitingFreeEnergy F θ₀ := by
      have hle : θ₀ * homDensityOnSpace F x₀ - graphonEntropy x₀ ≤ limitingFreeEnergy F θ₀ :=
        limitingFreeEnergy_def F θ₀ ▸ le_ciSup (bddAbove_limitingFreeEnergy F θ₀) x₀
      have hne_eq : θ₀ * homDensityOnSpace F x₀ - graphonEntropy x₀ ≠ limitingFreeEnergy F θ₀ :=
        fun heq ↦ hx₀_notU (by rw [show U = canonicalMaximizerGraphons F θ₀ from rfl,
          canonicalMaximizerGraphons_eq_argmax F hk hθ₀]; exact heq)
      exact lt_of_le_of_ne hle hne_eq
    set ε : ℝ := (limitingFreeEnergy F θ₀ - (θ₀ * homDensityOnSpace F x₀ - graphonEntropy x₀)) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hA_gap : ∀ x ∈ A, θ₀ * homDensityOnSpace F x - graphonEntropy x ≤
        limitingFreeEnergy F θ₀ - 4 * ε := fun x hx ↦ by
      have hm : graphonEntropy x₀ - θ₀ * homDensityOnSpace F x₀ ≤
          graphonEntropy x - θ₀ * homDensityOnSpace F x := hx₀_min hx
      dsimp [ε]; linarith
    set N : ℕ := Nat.ceil (θ₀ / ε) + 1
    let B : ℕ → Set GraphonSpaceI := fun m ↦
      A ∩ {x : GraphonSpaceI | (m : ℝ) * ε ≤ θ₀ * homDensityOnSpace F x ∧
        θ₀ * homDensityOnSpace F x ≤ ((m : ℝ) + 1) * ε}
    let Bn : ℕ → ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun m n ↦
      {G : SimpleGraph (Fin n) | empiricalGraphonMap n G ∈ B m}
    have hB_closed : ∀ m, IsClosed (B m) := fun m ↦
      hA_closed.inter <|
        (isClosed_le continuous_const (continuous_const.mul (continuous_homDensityOnSpace F))).inter
          (isClosed_le (continuous_const.mul (continuous_homDensityOnSpace F)) continuous_const)
    have hB_all : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Finset.range N,
        ((Bn m n).ncard : ℝ) ≤
          Real.exp ((n : ℝ) ^ 2 * (limitingFreeEnergy F θ₀ - (m : ℝ) * ε - 7 / 2 * ε)) := by
      refine Filter.eventually_all_finset (Finset.range N) |>.mpr fun m _ ↦ ?_
      have h := eventually_ncard_le_exp_of_isClosed (hB_closed m)
        (limitingFreeEnergy F θ₀ - (m : ℝ) * ε - 4 * ε) (show 0 < ε / 2 by linarith)
        (fun x ⟨hxA, hxm⟩ ↦ by linarith [hA_gap x hxA, hxm.1])
        (Bn m) (Eventually.of_forall fun _ _ hG ↦ hG)
      exact h.mono fun n hn ↦ by convert hn using 2; ring
    have hθ_ev : ∀ᶠ n : ℕ in atTop, |θ n - θ₀| ≤ ε / 2 := by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hθ (ε / 2) (by linarith)
      exact eventually_atTop.mpr ⟨M, fun n hn ↦ (Real.dist_eq (θ n) θ₀ ▸ hM n hn).le⟩
    have hpsi_ev : ∀ᶠ n : ℕ in atTop,
        limitingFreeEnergy F θ₀ - ε / 2 ≤ freeEnergy F n (θ n) := by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_freeEnergy_of_tendsto F hθ) (ε / 2)
        (by linarith)
      exact eventually_atTop.mpr ⟨M, fun n hn ↦ by
        have h := abs_lt.mp (Real.dist_eq _ _ ▸ hM n hn); linarith⟩
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hB_all, hθ_ev, hpsi_ev, eventually_ge_atTop 1,
      eventually_mul_exp_neg_le_one (C := (N : ℝ)) (c := ε / 2) (by linarith)]
      with n hBn hθn hpsin hn1 hNexp
    set S : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) | η ≤ Metric.infDist (empiricalGraphonMap n G) U}
    have hS_sub : S.toFinite.toFinset ⊆
        (Finset.range N).biUnion fun m ↦ (Bn m n).toFinite.toFinset := fun G hG ↦ by
      have hGS : empiricalGraphonMap n G ∈ A := (Set.Finite.mem_toFinset S.toFinite).mp hG
      set y : ℝ := θ₀ * homDensityOnSpace F (empiricalGraphonMap n G)
      have hy0 : 0 ≤ y := mul_nonneg hθ₀ (homDensityOnSpace_nonneg F _)
      have hy_le : y ≤ θ₀ :=
        (mul_le_mul_of_nonneg_left (homDensityOnSpace_le_one F _) hθ₀).trans_eq (mul_one _)
      set m : ℕ := Nat.floor (y / ε)
      have hm_lt : m < N := by
        have h1 : m ≤ Nat.ceil (θ₀ / ε) :=
          Nat.floor_le_of_le ((div_le_div_of_nonneg_right hy_le hε.le).trans (Nat.le_ceil _))
        omega
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt,
        (Set.Finite.mem_toFinset (Bn m n).toFinite).mpr ⟨hGS, ?_, ?_⟩⟩
      · have h1 := Nat.floor_le (div_nonneg hy0 hε.le); rwa [le_div_iff₀ hε] at h1
      · have h1 := Nat.lt_floor_add_one (y / ε); rw [div_lt_iff₀ hε] at h1; exact h1.le
    have hslice_le : ∀ m ∈ Finset.range N,
        ∑ G ∈ (Bn m n).toFinite.toFinset, (canonicalMeasure F n (θ n)).real {G} ≤
          Real.exp (-(3 / 2 * ε) * (n : ℝ) ^ 2) := fun m hm ↦ by
      have hterm : ∀ G ∈ (Bn m n).toFinite.toFinset,
          (canonicalMeasure F n (θ n)).real {G} ≤
            Real.exp ((n : ℝ) ^ 2 * (((m : ℝ) + 1) * ε + ε / 2 - freeEnergy F n (θ n))) := by
        intro G hG
        have hGm : empiricalGraphonMap n G ∈ B m :=
          (Set.Finite.mem_toFinset (Bn m n).toFinite).mp hG
        rw [canonicalMeasure_singleton]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        have hdiff : θ n * homDensityFin F G - θ₀ * homDensityFin F G ≤ ε / 2 := by
          calc θ n * homDensityFin F G - θ₀ * homDensityFin F G
              = (θ n - θ₀) * homDensityFin F G := by ring
            _ ≤ |θ n - θ₀| * 1 := mul_le_mul (le_abs_self _) (homDensityFin_le_one F G)
                  (homDensityFin_nonneg F G) (abs_nonneg _)
            _ ≤ ε / 2 := by linarith
        have hhom : homDensityFin F G = homDensityOnSpace F (empiricalGraphonMap n G) :=
          (homDensityOnSpace_empiricalGraphonMap F hn1 G).symm
        have hupper : θ₀ * homDensityFin F G ≤ ((m : ℝ) + 1) * ε := hhom ▸ hGm.2.2
        linarith
      calc ∑ G ∈ (Bn m n).toFinite.toFinset, (canonicalMeasure F n (θ n)).real {G}
          ≤ ∑ _G ∈ (Bn m n).toFinite.toFinset,
              Real.exp ((n : ℝ) ^ 2 * (((m : ℝ) + 1) * ε + ε / 2 - freeEnergy F n (θ n))) :=
            Finset.sum_le_sum hterm
        _ = ((Bn m n).ncard : ℝ) *
              Real.exp ((n : ℝ) ^ 2 * (((m : ℝ) + 1) * ε + ε / 2 - freeEnergy F n (θ n))) := by
            rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ (Bn m n).toFinite]
        _ ≤ Real.exp ((n : ℝ) ^ 2 * (limitingFreeEnergy F θ₀ - (m : ℝ) * ε - 7 / 2 * ε)) *
              Real.exp ((n : ℝ) ^ 2 * (((m : ℝ) + 1) * ε + ε / 2 - freeEnergy F n (θ n))) :=
            mul_le_mul_of_nonneg_right (hBn m hm) (Real.exp_nonneg _)
        _ = Real.exp ((n : ℝ) ^ 2 * (limitingFreeEnergy F θ₀ - freeEnergy F n (θ n) - 2 * ε)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(3 / 2 * ε) * (n : ℝ) ^ 2) := Real.exp_le_exp.mpr <| by
            have h1 : limitingFreeEnergy F θ₀ - freeEnergy F n (θ n) - 2 * ε ≤ -(3 / 2 * ε) := by
              linarith
            nlinarith [sq_nonneg (n : ℝ)]
    have hmeas : (canonicalMeasure F n (θ n) S).toReal =
        ∑ G ∈ S.toFinite.toFinset, (canonicalMeasure F n (θ n)).real {G} :=
      measureReal_eq_sum_filter (canonicalMeasure F n (θ n)) S
    calc (canonicalMeasure F n (θ n) S).toReal
        ≤ ∑ G ∈ (Finset.range N).biUnion (fun m ↦ (Bn m n).toFinite.toFinset),
            (canonicalMeasure F n (θ n)).real {G} := by
          rw [hmeas]
          exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ measureReal_nonneg
      _ ≤ ∑ m ∈ Finset.range N,
            ∑ G ∈ (Bn m n).toFinite.toFinset, (canonicalMeasure F n (θ n)).real {G} :=
          sum_biUnion_le_of_nonneg _ _ fun _ ↦ measureReal_nonneg
      _ ≤ ∑ _m ∈ Finset.range N, Real.exp (-(3 / 2 * ε) * (n : ℝ) ^ 2) :=
          Finset.sum_le_sum hslice_le
      _ = ((N : ℝ) * Real.exp (-(ε / 2) * (n : ℝ) ^ 2)) * Real.exp (-ε * (n : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ 1 * Real.exp (-ε * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hNexp (Real.exp_nonneg _)
      _ = Real.exp (-ε * (n : ℝ) ^ 2) := one_mul _
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩
    have hemp : {G : SimpleGraph (Fin n) | η ≤ Metric.infDist (empiricalGraphonMap n G) U} = ∅ :=
      eq_empty_of_forall_notMem fun G hG ↦ hA_ne ⟨_, hG⟩
    rw [hemp, measure_empty, ENNReal.toReal_zero]; exact (Real.exp_pos _).le

/-- Exponential upper-rate form of **Lemma 5.1** in `EReal`: the logarithmic decay rate of the
canonical probability outside an `η`-neighborhood of `canonicalMaximizerGraphons F θ₀` is
strictly negative. -/
theorem limsup_div_sq_log_canonicalMeasure_infDist_lt_zero {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card)
    {θ : ℕ → ℝ} {θ₀ η : ℝ} (hθ : Tendsto θ atTop (𝓝 θ₀)) (hθ₀ : 0 ≤ θ₀) (hη : 0 < η) :
    limsup (fun n : ℕ ↦
      ((((n : ℝ) ^ 2)⁻¹ : ℝ) : EReal) *
        ENNReal.log (canonicalMeasure F n (θ n)
          {G : SimpleGraph (Fin n) |
            η ≤ Metric.infDist (empiricalGraphonMap n G) (canonicalMaximizerGraphons F θ₀)}))
      atTop < 0 := by
  obtain ⟨c, hc, hev⟩ := exists_pos_eventually_canonicalMeasure_infDist_le_exp F hk hθ hθ₀ hη
  have hle : limsup (fun n : ℕ ↦
      ((((n : ℝ) ^ 2)⁻¹ : ℝ) : EReal) *
        ENNReal.log (canonicalMeasure F n (θ n)
          {G : SimpleGraph (Fin n) |
            η ≤ Metric.infDist (empiricalGraphonMap n G) (canonicalMaximizerGraphons F θ₀)}))
      atTop ≤ ((-c : ℝ) : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    set μS : ℝ≥0∞ := canonicalMeasure F n (θ n)
      {G : SimpleGraph (Fin n) |
        η ≤ Metric.infDist (empiricalGraphonMap n G) (canonicalMaximizerGraphons F θ₀)}
    have hμS_le : μS ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) := by
      have hne_top : μS ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne_top]
      exact ENNReal.ofReal_le_ofReal hn
    have hlog_le : ENNReal.log μS ≤ ((-c * (n : ℝ) ^ 2 : ℝ) : EReal) :=
      (ENNReal.log_le_log hμS_le).trans_eq <| by
        rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hlog_le
      (show (0 : EReal) ≤ ((((n : ℝ) ^ 2)⁻¹ : ℝ) : EReal) by
        exact_mod_cast (inv_nonneg.mpr hn2.le))
    refine hmul.trans_eq ?_
    rw [← EReal.coe_mul]; congr 1; field_simp [hn2.ne']
  exact hle.trans_lt (by exact_mod_cast neg_lt_zero.mpr hc)

/-- **Lemma 5.1** (`lemma:convergencecanonicalminimisers`): for `e(F) ≥ 1` and `θ n → θ₀ ≥ 0`,
the cut distance from `empiricalGraphonMap n G` to `canonicalMaximizerGraphons F θ₀` converges
to `0` in probability under `canonicalMeasure F n (θ n)`. -/
theorem lemma_convergencecanonicalminimisers {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) {θ : ℕ → ℝ} {θ₀ η : ℝ}
    (hθ : Tendsto θ atTop (𝓝 θ₀)) (hθ₀ : 0 ≤ θ₀) (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      (canonicalMeasure F n (θ n)
        {G : SimpleGraph (Fin n) |
          η ≤ Metric.infDist (empiricalGraphonMap n G) (canonicalMaximizerGraphons F θ₀)}).toReal)
      atTop (𝓝 0) := by
  obtain ⟨c, hc, hev⟩ := exists_pos_eventually_canonicalMeasure_infDist_le_exp F hk hθ hθ₀ hη
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hev
    (tendsto_exp_neg_mul_sq hc)

private theorem abs_integral_sub_two_balls_le {n : ℕ} [DecidableEq (SimpleGraph (Fin n))]
    (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ]
    {B₁ B₂ E : Finset (SimpleGraph (Fin n))}
    (hdisj₁₂ : Disjoint B₁ B₂) (hdisj₁E : Disjoint B₁ E) (hdisj₂E : Disjoint B₂ E)
    (hunion : B₁ ∪ B₂ ∪ E = Finset.univ)
    {g : SimpleGraph (Fin n) → ℝ} {c₁ c₂ δ M : ℝ} (hδ : 0 ≤ δ)
    (hg₁ : ∀ G ∈ B₁, |g G - c₁| ≤ δ) (hg₂ : ∀ G ∈ B₂, |g G - c₂| ≤ δ)
    (hgE : ∀ G ∈ E, |g G| ≤ M) :
    |(∫ G : SimpleGraph (Fin n), g G ∂μ) -
        ((∑ G ∈ B₁, μ.real {G}) * c₁ + (∑ G ∈ B₂, μ.real {G}) * c₂)| ≤
      2 * δ + (∑ G ∈ E, μ.real {G}) * M := by
  have hsplit : ∀ h : SimpleGraph (Fin n) → ℝ,
      ∑ G : SimpleGraph (Fin n), h G =
        (∑ G ∈ B₁, h G) + (∑ G ∈ B₂, h G) + (∑ G ∈ E, h G) := fun h ↦ by
    rw [← Finset.sum_union hdisj₁₂, ← Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨hdisj₁E, hdisj₂E⟩), hunion]
  have hpsum : (∑ G ∈ B₁, μ.real {G}) + (∑ G ∈ B₂, μ.real {G}) + (∑ G ∈ E, μ.real {G}) = 1 := by
    rw [← hsplit (fun G ↦ μ.real {G}), sum_measureReal_univ]
  have hp₁_le : ∑ G ∈ B₁, μ.real {G} ≤ 1 := by
    linarith [Finset.sum_nonneg (s := B₂) (f := fun G ↦ μ.real {G}) fun _ _ ↦ measureReal_nonneg,
      Finset.sum_nonneg (s := E) (f := fun G ↦ μ.real {G}) fun _ _ ↦ measureReal_nonneg]
  have hp₂_le : ∑ G ∈ B₂, μ.real {G} ≤ 1 := by
    linarith [Finset.sum_nonneg (s := B₁) (f := fun G ↦ μ.real {G}) fun _ _ ↦ measureReal_nonneg,
      Finset.sum_nonneg (s := E) (f := fun G ↦ μ.real {G}) fun _ _ ↦ measureReal_nonneg]
  have hball : ∀ (B : Finset (SimpleGraph (Fin n))) (c : ℝ),
      (∑ G ∈ B, μ.real {G} ≤ 1) → (∀ G ∈ B, |g G - c| ≤ δ) →
      |∑ G ∈ B, μ.real {G} * g G - (∑ G ∈ B, μ.real {G}) * c| ≤ δ := fun B c hBle hgB ↦ by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ G ∈ B, |μ.real {G} * g G - μ.real {G} * c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ G ∈ B, μ.real {G} * δ := Finset.sum_le_sum fun G hG ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hgB G hG) measureReal_nonneg
      _ = (∑ G ∈ B, μ.real {G}) * δ := by rw [← Finset.sum_mul]
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hBle hδ
      _ = δ := one_mul _
  have h1 := hball B₁ c₁ hp₁_le hg₁; have h2 := hball B₂ c₂ hp₂_le hg₂
  have h3 : |∑ G ∈ E, μ.real {G} * g G| ≤ (∑ G ∈ E, μ.real {G}) * M :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun G hG ↦ by
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hgE G hG) measureReal_nonneg).trans_eq
      (Finset.sum_mul _ _ _).symm
  have hint : ∫ G : SimpleGraph (Fin n), g G ∂μ =
      (∑ G ∈ B₁, μ.real {G} * g G) + (∑ G ∈ B₂, μ.real {G} * g G) +
        (∑ G ∈ E, μ.real {G} * g G) := by
    rw [integral_fintype Integrable.of_finite]
    simpa only [smul_eq_mul] using hsplit (fun G ↦ μ.real {G} * g G)
  rw [hint, show (∑ G ∈ B₁, μ.real {G} * g G) + (∑ G ∈ B₂, μ.real {G} * g G) +
      (∑ G ∈ E, μ.real {G} * g G) - ((∑ G ∈ B₁, μ.real {G}) * c₁ + (∑ G ∈ B₂, μ.real {G}) * c₂) =
      ((∑ G ∈ B₁, μ.real {G} * g G - (∑ G ∈ B₁, μ.real {G}) * c₁) +
        (∑ G ∈ B₂, μ.real {G} * g G - (∑ G ∈ B₂, μ.real {G}) * c₂)) +
      (∑ G ∈ E, μ.real {G} * g G) by ring]
  have ht1 := abs_add_le
    ((∑ G ∈ B₁, μ.real {G} * g G - (∑ G ∈ B₁, μ.real {G}) * c₁) +
      (∑ G ∈ B₂, μ.real {G} * g G - (∑ G ∈ B₂, μ.real {G}) * c₂))
    (∑ G ∈ E, μ.real {G} * g G)
  have ht2 := abs_add_le
    (∑ G ∈ B₁, μ.real {G} * g G - (∑ G ∈ B₁, μ.real {G}) * c₁)
    (∑ G ∈ B₂, μ.real {G} * g G - (∑ G ∈ B₂, μ.real {G}) * c₂)
  linarith

/-- **Corollary 5.2** (`cor:convergencecanonical`, bounded-continuous test functions):
in the breaking regime `e(F) > kZero`, `T₀ ∈ (T₁(k), T₂(k))`, for `T n → T₀`, `θ n → θ₀`
satisfying the soft constraint `E_can[t(F, G)] = T n`, the canonical empirical graphon laws
converge weakly to the convex combination of Dirac masses at the two constant graphons
`qOne k` and `qTwo k` with weights `(T₂(k) - T₀) / (T₂(k) - T₁(k))` and
`(T₀ - T₁(k)) / (T₂(k) - T₁(k))`. -/
theorem cor_convergencecanonical {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hgt : kZero < (F.edgeFinset.card : ℝ)) {T θ : ℕ → ℝ} {T₀ θ₀ : ℝ}
    (hT₀ : T₀ ∈ Ioo (tOne (F.edgeFinset.card : ℝ)) (tTwo (F.edgeFinset.card : ℝ)))
    (hT : Tendsto T atTop (𝓝 T₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hsoft : ∀ᶠ n in atTop,
      ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n (θ n) = T n)
    (f : GraphonSpaceI →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ G : SimpleGraph (Fin n), f (empiricalGraphonMap n G) ∂canonicalMeasure F n (θ n))
      atTop
      (𝓝 (((tTwo (F.edgeFinset.card : ℝ) - T₀) /
              (tTwo (F.edgeFinset.card : ℝ) - tOne (F.edgeFinset.card : ℝ))) *
            f (SeparationQuotient.mk (Graphon.const (volume : Measure I)
              ⟨qOne (F.edgeFinset.card : ℝ), qOne_mem_Icc hgt⟩)) +
          ((T₀ - tOne (F.edgeFinset.card : ℝ)) /
              (tTwo (F.edgeFinset.card : ℝ) - tOne (F.edgeFinset.card : ℝ))) *
            f (SeparationQuotient.mk (Graphon.const (volume : Measure I)
              ⟨qTwo (F.edgeFinset.card : ℝ), qTwo_mem_Icc hgt⟩)))) := by
  classical
  set k : ℝ := (F.edgeFinset.card : ℝ)
  have hk : 1 ≤ F.edgeFinset.card := card_edgeFinset_ge_one_of_kZero_lt F hgt
  have hchain := tOne_tTwo_chain hgt
  have hT₀_Ico : T₀ ∈ Ico ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1 := by
    rw [← Real.rpow_natCast]; exact ⟨(hchain.1.trans hT₀.1).le, hT₀.2.trans hchain.2.2⟩
  have hmax := lemma_tuningparameter F hT hθ hsoft
  have hθ₀_eq : θ₀ = thetaHat k :=
    ((thm_subgraph_bee_iff F hk hT₀_Ico hmax).2 hgt).2 <|
      (((thm_subgraph_bee_iff F hk hT₀_Ico hmax).2 hgt).1).mpr hT₀
  have hθ₀_nn : 0 ≤ θ₀ := hθ₀_eq ▸ (thetaHat_pos hgt).le
  set u₁ : GraphonSpaceI :=
    SeparationQuotient.mk (Graphon.const (volume : Measure I) ⟨qOne k, qOne_mem_Icc hgt⟩)
  set u₂ : GraphonSpaceI :=
    SeparationQuotient.mk (Graphon.const (volume : Measure I) ⟨qTwo k, qTwo_mem_Icc hgt⟩)
  have hU_eq : canonicalMaximizerGraphons F θ₀ = {u₁, u₂} :=
    hθ₀_eq ▸ canonicalMaximizerGraphons_thetaHat F hgt
  have hdist_u : 0 < dist u₁ u₂ := by
    rw [dist_graphonSpace_mk_mk, cutDist_const_const]
    have hc := qOne_qTwo_chain hgt
    exact abs_pos.mpr (sub_ne_zero.mpr (by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]))
  have hhom₁ : homDensityOnSpace F u₁ = tOne k := by
    rw [homDensityOnSpace_mk, homDensity_const, ← Real.rpow_natCast, tOne_def]
  have hhom₂ : homDensityOnSpace F u₂ = tTwo k := by
    rw [homDensityOnSpace_mk, homDensity_const, ← Real.rpow_natCast, tTwo_def]
  set D : ℝ := tTwo k - tOne k; have hD : 0 < D := sub_pos.mpr hchain.2.1
  set p : ℝ := (tTwo k - T₀) / D; set q : ℝ := (T₀ - tOne k) / D
  have hpq : p + q = 1 := by
    have hD' : tTwo k - tOne k ≠ 0 := hD.ne'; dsimp [p, q, D]; field_simp [hD']; ring
  set M : ℝ := ‖f‖ + 1; have hM_pos : 0 < M := by dsimp [M]; linarith [norm_nonneg f]
  have hf_le : ∀ x : GraphonSpaceI, |f x| ≤ M := fun x ↦ by
    have h := f.norm_coe_le_norm x; rw [Real.norm_eq_abs] at h; dsimp [M]; linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  set K : ℝ := 10 * M / D + 2 * M + 2; have hK_pos : 0 < K := by positivity
  set δ : ℝ := ε / (2 * K); have hδ : 0 < δ := by positivity
  obtain ⟨η₁, hη₁, hη₁_hom⟩ := Metric.continuousAt_iff.mp
    ((continuous_homDensityOnSpace F).continuousAt (x := u₁)) δ hδ
  obtain ⟨η₂, hη₂, hη₂_hom⟩ := Metric.continuousAt_iff.mp
    ((continuous_homDensityOnSpace F).continuousAt (x := u₂)) δ hδ
  obtain ⟨η₃, hη₃, hη₃_f⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := u₁)) δ hδ
  obtain ⟨η₄, hη₄, hη₄_f⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := u₂)) δ hδ
  set η : ℝ := min (dist u₁ u₂ / 2) (min (min η₁ η₂) (min η₃ η₄))
  have hη : 0 < η := lt_min (by linarith) (lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄))
  have hη_half : η ≤ dist u₁ u₂ / 2 := min_le_left _ _
  have hev_tail : ∀ᶠ n : ℕ in atTop,
      (canonicalMeasure F n (θ n)
        {G : SimpleGraph (Fin n) | η ≤ Metric.infDist (empiricalGraphonMap n G) {u₁, u₂}}).toReal <
        δ := by
    rw [← hU_eq]; exact (lemma_convergencecanonicalminimisers F hk hθ hθ₀_nn hη).eventually
      (gt_mem_nhds hδ)
  have hev_T : ∀ᶠ n : ℕ in atTop, |T n - T₀| < δ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT δ hδ
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ Real.dist_eq (T n) T₀ ▸ hN n hn⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hev_tail.and (hev_T.and (hsoft.and (eventually_ge_atTop 1))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hEn, hTn, hsoft_n, hn1⟩ := hN₀ n hn
  set μ := canonicalMeasure F n (θ n)
  let B₁ : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G ↦ dist (empiricalGraphonMap n G) u₁ < η
  let B₂ : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G ↦ dist (empiricalGraphonMap n G) u₂ < η
  let E : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G ↦ η ≤ Metric.infDist (empiricalGraphonMap n G) {u₁, u₂}
  have hdisj₁₂ : Disjoint B₁ B₂ := Finset.disjoint_filter.mpr fun G _ h1 h2 ↦ by
    have htri := dist_triangle_left u₁ u₂ (empiricalGraphonMap n G)
    rw [dist_comm u₁, dist_comm u₂ u₁] at htri; linarith
  have hmem_E : ∀ G : SimpleGraph (Fin n),
      G ∈ E ↔ ¬ (dist (empiricalGraphonMap n G) u₁ < η ∨
        dist (empiricalGraphonMap n G) u₂ < η) := fun G ↦ by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, ← not_lt]
    rw [Metric.infDist_lt_iff (insert_nonempty u₁ {u₂})]
    simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  have hdisj₁E : Disjoint B₁ E := Finset.disjoint_left.mpr fun G h1 hE ↦
    (hmem_E G).mp hE (Or.inl (Finset.mem_filter.mp h1).2)
  have hdisj₂E : Disjoint B₂ E := Finset.disjoint_left.mpr fun G h2 hE ↦
    (hmem_E G).mp hE (Or.inr (Finset.mem_filter.mp h2).2)
  have hunion : B₁ ∪ B₂ ∪ E = Finset.univ := by
    ext G; simp only [Finset.mem_union, Finset.mem_univ, iff_true, B₁, B₂, Finset.mem_filter,
      true_and, hmem_E G]; tauto
  set p₁ : ℝ := ∑ G ∈ B₁, μ.real {G}; set p₂ : ℝ := ∑ G ∈ B₂, μ.real {G}
  set pE : ℝ := ∑ G ∈ E, μ.real {G}
  have hpE_nn : 0 ≤ pE := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hpsum : p₁ + p₂ + pE = 1 := by
    rw [← Finset.sum_union hdisj₁₂, ← Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨hdisj₁E, hdisj₂E⟩), hunion, sum_measureReal_univ]
  have hpE_lt : pE < δ := by
    have hE_eq : (E : Set (SimpleGraph (Fin n))) =
        {G : SimpleGraph (Fin n) | η ≤ Metric.infDist (empiricalGraphonMap n G) {u₁, u₂}} := by
      ext G; simp [E]
    have hpE_eq : pE = (μ {G | η ≤ Metric.infDist (empiricalGraphonMap n G) {u₁, u₂}}).toReal := by
      rw [← hE_eq]; dsimp [pE]; simp only [Measure.real]
      rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]
    rwa [hpE_eq]
  have hT_approx : |T n - (p₁ * tOne k + p₂ * tTwo k)| ≤ 2 * δ + pE := by
    rw [← hsoft_n, ← mul_one pE]
    refine abs_integral_sub_two_balls_le μ hdisj₁₂ hdisj₁E hdisj₂E hunion hδ.le
      (fun G hG ↦ ?_) (fun G hG ↦ ?_) (fun G _ ↦ ?_)
    · have hhd := hη₁_hom ((Finset.mem_filter.mp hG).2.trans_le
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      rw [Real.dist_eq, homDensityOnSpace_empiricalGraphonMap F hn1 G, hhom₁] at hhd; exact hhd.le
    · have hhd := hη₂_hom ((Finset.mem_filter.mp hG).2.trans_le
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      rw [Real.dist_eq, homDensityOnSpace_empiricalGraphonMap F hn1 G, hhom₂] at hhd; exact hhd.le
    · rw [abs_of_nonneg (homDensityFin_nonneg F G)]; exact homDensityFin_le_one F G
  have hp₁_err : |p₁ - p| ≤ 5 * δ / D := by
    have hmul_id : (p₁ - p) * D =
        (T₀ - T n) + (T n - (p₁ * tOne k + p₂ * tTwo k)) - pE * tTwo k := by
      have hpD : p * D = tTwo k - T₀ := div_mul_cancel₀ _ hD.ne'
      have hsub : p₂ = 1 - p₁ - pE := by linarith
      rw [hsub]; dsimp [D] at hpD ⊢; linarith
    have ht2_le : |tTwo k| ≤ 1 := by
      rw [abs_of_pos (lt_trans (Real.rpow_pos_of_pos (by norm_num) k)
        (hchain.1.trans hchain.2.1))]
      exact hchain.2.2.le
    have hprod_le : |(p₁ - p) * D| ≤ 5 * δ := by
      rw [hmul_id]
      have h1 := abs_sub ((T₀ - T n) + (T n - (p₁ * tOne k + p₂ * tTwo k))) (pE * tTwo k)
      have h2 := abs_add_le (T₀ - T n) (T n - (p₁ * tOne k + p₂ * tTwo k))
      rw [abs_sub_comm T₀ (T n)] at h2; rw [abs_mul, abs_of_nonneg hpE_nn] at h1
      have h3 : pE * |tTwo k| ≤ pE := mul_le_of_le_one_right hpE_nn ht2_le
      linarith
    rw [abs_mul, abs_of_pos hD] at hprod_le; rwa [le_div_iff₀ hD]
  have hp₂_err : |p₂ - q| ≤ 5 * δ / D + δ := by
    have h1 := abs_sub (-(p₁ - p)) pE
    rw [abs_neg, abs_of_nonneg hpE_nn] at h1
    rw [show p₂ - q = -(p₁ - p) - pE by linarith]; linarith
  have hf_approx : |(∫ G : SimpleGraph (Fin n), f (empiricalGraphonMap n G) ∂μ) -
      (p₁ * f u₁ + p₂ * f u₂)| ≤ 2 * δ + pE * M :=
    abs_integral_sub_two_balls_le μ hdisj₁₂ hdisj₁E hdisj₂E hunion hδ.le
      (fun G hG ↦ (Real.dist_eq _ _ ▸ hη₃_f ((Finset.mem_filter.mp hG).2.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).le)
      (fun G hG ↦ (Real.dist_eq _ _ ▸ hη₄_f ((Finset.mem_filter.mp hG).2.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).le)
      (fun _ _ ↦ hf_le _)
  have hpEM : pE * M ≤ M * δ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpE_lt.le hM_pos.le
  rw [Real.dist_eq]
  have hwt : |(p₁ * f u₁ + p₂ * f u₂) - (p * f u₁ + q * f u₂)| ≤
      M * (5 * δ / D) + M * (5 * δ / D + δ) := by
    rw [show (p₁ * f u₁ + p₂ * f u₂) - (p * f u₁ + q * f u₂) =
        (p₁ - p) * f u₁ + (p₂ - q) * f u₂ by ring]
    calc _ ≤ |(p₁ - p) * f u₁| + |(p₂ - q) * f u₂| := abs_add_le _ _
      _ = |p₁ - p| * |f u₁| + |p₂ - q| * |f u₂| := by rw [abs_mul, abs_mul]
      _ ≤ (5 * δ / D) * M + (5 * δ / D + δ) * M :=
          add_le_add (mul_le_mul hp₁_err (hf_le u₁) (abs_nonneg _) (by positivity))
            (mul_le_mul hp₂_err (hf_le u₂) (abs_nonneg _) (by positivity))
      _ = M * (5 * δ / D) + M * (5 * δ / D + δ) := by ring
  have hfinal_eq : (2 * δ + M * δ) + (M * (5 * δ / D) + M * (5 * δ / D + δ)) = K * δ := by
    dsimp [K]; ring
  have hKδ : K * δ = ε / 2 := by dsimp [δ]; field_simp [hK_pos.ne']
  have htri := abs_add_le
    ((∫ G : SimpleGraph (Fin n), f (empiricalGraphonMap n G) ∂μ) - (p₁ * f u₁ + p₂ * f u₂))
    ((p₁ * f u₁ + p₂ * f u₂) - (p * f u₁ + q * f u₂))
  rw [sub_add_sub_cancel] at htri; linarith

/-- Empirical graphon law of the canonical ensemble as a `ProbabilityMeasure GraphonSpaceI`. -/
noncomputable def canonicalGraphonLaw {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (θ : ℝ) : ProbabilityMeasure GraphonSpaceI :=
  have : IsProbabilityMeasure ((canonicalMeasure F n θ).map (empiricalGraphonMap n)) :=
    ⟨by rw [Measure.map_apply (measurable_empiricalGraphonMap n) .univ, preimage_univ,
          measure_univ]⟩
  ((canonicalMeasure F n θ).map (empiricalGraphonMap n)).toProbabilityMeasure

/-- Underlying measure of `canonicalGraphonLaw`. -/
theorem canonicalGraphonLaw_def {V : Type*} [Fintype V] (F : SimpleGraph V) (n : ℕ) (θ : ℝ) :
    (canonicalGraphonLaw F n θ : Measure GraphonSpaceI) =
      (canonicalMeasure F n θ).map (empiricalGraphonMap n) := by
  have : IsProbabilityMeasure ((canonicalMeasure F n θ).map (empiricalGraphonMap n)) :=
    ⟨by rw [Measure.map_apply (measurable_empiricalGraphonMap n) .univ, preimage_univ,
          measure_univ]⟩
  exact Measure.coe_toProbabilityMeasure _

/-- Limiting two-point canonical graphon law
`((tTwo k - T₀) / (tTwo k - tOne k)) • δ_{u₁} + ((T₀ - tOne k) / (tTwo k - tOne k)) • δ_{u₂}`
as a `ProbabilityMeasure GraphonSpaceI`. -/
noncomputable def canonicalLimitLaw {k T₀ : ℝ} (hgt : kZero < k)
    (hT₀ : T₀ ∈ Ioo (tOne k) (tTwo k)) : ProbabilityMeasure GraphonSpaceI :=
  let u₁ : GraphonSpaceI :=
    SeparationQuotient.mk (Graphon.const (volume : Measure I) ⟨qOne k, qOne_mem_Icc hgt⟩)
  let u₂ : GraphonSpaceI :=
    SeparationQuotient.mk (Graphon.const (volume : Measure I) ⟨qTwo k, qTwo_mem_Icc hgt⟩)
  let p : ℝ := (tTwo k - T₀) / (tTwo k - tOne k)
  let q : ℝ := (T₀ - tOne k) / (tTwo k - tOne k)
  let μ : Measure GraphonSpaceI :=
    ENNReal.ofReal p • Measure.dirac u₁ + ENNReal.ofReal q • Measure.dirac u₂
  have hD : 0 < tTwo k - tOne k := sub_pos.mpr (tOne_tTwo_chain hgt).2.1
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hT₀.2.le) hD.le
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hT₀.1.le) hD.le
  have hpq : p + q = 1 := by dsimp [p, q]; field_simp [hD.ne']; ring
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ .univ, indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one]⟩
  μ.toProbabilityMeasure

/-- Underlying measure of `canonicalLimitLaw`. -/
theorem canonicalLimitLaw_def {k T₀ : ℝ} (hgt : kZero < k) (hT₀ : T₀ ∈ Ioo (tOne k) (tTwo k)) :
    (canonicalLimitLaw hgt hT₀ : Measure GraphonSpaceI) =
      ENNReal.ofReal ((tTwo k - T₀) / (tTwo k - tOne k)) •
        Measure.dirac (SeparationQuotient.mk (Graphon.const (volume : Measure I)
          ⟨qOne k, qOne_mem_Icc hgt⟩)) +
      ENNReal.ofReal ((T₀ - tOne k) / (tTwo k - tOne k)) •
        Measure.dirac (SeparationQuotient.mk (Graphon.const (volume : Measure I)
          ⟨qTwo k, qTwo_mem_Icc hgt⟩)) := by rfl

/-- **Corollary 5.2** (`cor:convergencecanonical`, weak convergence in `ProbabilityMeasure`):
the empirical graphon laws `canonicalGraphonLaw F n (θ n)` converge weakly to
`canonicalLimitLaw hgt hT₀` in `ProbabilityMeasure GraphonSpaceI`. -/
theorem cor_convergencecanonical_probMeasure {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hgt : kZero < (F.edgeFinset.card : ℝ)) {T θ : ℕ → ℝ} {T₀ θ₀ : ℝ}
    (hT₀ : T₀ ∈ Ioo (tOne (F.edgeFinset.card : ℝ)) (tTwo (F.edgeFinset.card : ℝ)))
    (hT : Tendsto T atTop (𝓝 T₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hsoft : ∀ᶠ n in atTop,
      ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n (θ n) = T n) :
    Tendsto (fun n : ℕ ↦ canonicalGraphonLaw F n (θ n)) atTop
      (𝓝 (canonicalLimitLaw hgt hT₀)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  set k : ℝ := (F.edgeFinset.card : ℝ)
  have hD : 0 < tTwo k - tOne k := sub_pos.mpr (tOne_tTwo_chain hgt).2.1
  have hp : 0 ≤ (tTwo k - T₀) / (tTwo k - tOne k) := div_nonneg (sub_nonneg.mpr hT₀.2.le) hD.le
  have hq : 0 ≤ (T₀ - tOne k) / (tTwo k - tOne k) := div_nonneg (sub_nonneg.mpr hT₀.1.le) hD.le
  set μ₁ : Measure GraphonSpaceI := ENNReal.ofReal ((tTwo k - T₀) / (tTwo k - tOne k)) •
    Measure.dirac (SeparationQuotient.mk (Graphon.const (volume : Measure I)
      ⟨qOne k, qOne_mem_Icc hgt⟩))
  set μ₂ : Measure GraphonSpaceI := ENNReal.ofReal ((T₀ - tOne k) / (tTwo k - tOne k)) •
    Measure.dirac (SeparationQuotient.mk (Graphon.const (volume : Measure I)
      ⟨qTwo k, qTwo_mem_Icc hgt⟩))
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  have hlim : ∫ x, f x ∂(canonicalLimitLaw hgt hT₀ : Measure GraphonSpaceI) =
      ((tTwo k - T₀) / (tTwo k - tOne k)) *
        f (SeparationQuotient.mk (Graphon.const (volume : Measure I) ⟨qOne k, qOne_mem_Icc hgt⟩)) +
      ((T₀ - tOne k) / (tTwo k - tOne k)) *
        f (SeparationQuotient.mk (Graphon.const (volume : Measure I)
          ⟨qTwo k, qTwo_mem_Icc hgt⟩)) := by
    rw [canonicalLimitLaw_def]
    have hi₁ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := μ₁)
    have hi₂ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := μ₂)
    rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
      smul_eq_mul, smul_eq_mul]
  rw [hlim]
  refine (cor_convergencecanonical F hgt hT₀ hT hθ hsoft f).congr fun n ↦ ?_
  rw [canonicalGraphonLaw_def, integral_map (measurable_empiricalGraphonMap n).aemeasurable
    f.continuous.aestronglyMeasurable]

/-! ### 4. Microcanonical Concentration (Lemma 5.3) -/

private theorem exists_gap_of_infDist_microcanonicalMinimizers {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {T₀ η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ δ > 0, ∀ x : GraphonSpaceI,
      |homDensityOnSpace F x - T₀| ≤ δ →
      η ≤ Metric.infDist x (microcanonicalMinimizers F T₀) →
      sInf (graphonEntropy '' constrainedGraphons F T₀) + 2 * ε ≤ graphonEntropy x := by
  by_contra h; push Not at h
  have hseq : ∀ m : ℕ, ∃ x : GraphonSpaceI,
      |homDensityOnSpace F x - T₀| ≤ 1 / ((m : ℝ) + 1) ∧
      η ≤ Metric.infDist x (microcanonicalMinimizers F T₀) ∧
      graphonEntropy x < sInf (graphonEntropy '' constrainedGraphons F T₀) +
        2 * (1 / ((m : ℝ) + 1)) := fun m ↦
    h (1 / ((m : ℝ) + 1)) (by positivity) (1 / ((m : ℝ) + 1)) (by positivity)
  choose x hx_dist hx_inf hx_ent using hseq
  obtain ⟨x₀, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq fun m ↦ mem_univ (x m)
  have hhom_T₀ : Tendsto (fun m ↦ homDensityOnSpace F (x (φ m))) atTop (𝓝 T₀) := by
    rw [Metric.tendsto_atTop]; intro r hr
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
    refine ⟨M, fun m hm ↦ ?_⟩
    have h2 : (M : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hm.trans (hφ_mono.id_le m)
    have h4 : 1 < r * (M : ℝ) := by rwa [div_lt_iff₀ hr, mul_comm] at hM
    exact (Real.dist_eq _ _).trans_lt ((hx_dist (φ m)).trans_lt
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith))
  have hx₀_mem : x₀ ∈ constrainedGraphons F T₀ := (mem_constrainedGraphons F).mpr <|
    tendsto_nhds_unique (((continuous_homDensityOnSpace F).continuousAt.tendsto).comp hφ_lim)
      hhom_T₀
  have hx₀_inf : η ≤ Metric.infDist x₀ (microcanonicalMinimizers F T₀) :=
    ge_of_tendsto
      (((Metric.continuous_infDist_pt (microcanonicalMinimizers F T₀)).continuousAt.tendsto).comp
        hφ_lim)
      (Eventually.of_forall fun m ↦ hx_inf (φ m))
  have hx₀_ent : graphonEntropy x₀ ≤ sInf (graphonEntropy '' constrainedGraphons F T₀) := by
    by_contra hgt; push Not at hgt
    set gap : ℝ := (graphonEntropy x₀ - sInf (graphonEntropy '' constrainedGraphons F T₀)) / 2
    have hgap : 0 < gap := by dsimp [gap]; linarith
    have hev1 : ∀ᶠ m in atTop,
        sInf (graphonEntropy '' constrainedGraphons F T₀) + gap < graphonEntropy (x (φ m)) :=
      hφ_lim.eventually (lowerSemicontinuous_graphonEntropy x₀ _ (by dsimp [gap]; linarith))
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / gap)
    have hev2 : ∀ᶠ m in atTop, 2 * (1 / ((φ m : ℝ) + 1)) < gap := by
      refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
      have h2 : (M : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hm.trans (hφ_mono.id_le m)
      have h4 : 2 < gap * (M : ℝ) := by rwa [div_lt_iff₀ hgap, mul_comm] at hM
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith
    obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
    linarith [hx_ent (φ m)]
  have hbdd : BddBelow (graphonEntropy '' constrainedGraphons F T₀) :=
    ⟨-(Real.log 2 / 2), fun _ ⟨y, _, h⟩ ↦ h ▸ (graphonEntropy_mem_Icc y).1⟩
  have hx₀_min : x₀ ∈ microcanonicalMinimizers F T₀ :=
    ⟨hx₀_mem, fun y hy ↦ hx₀_ent.trans (csInf_le hbdd ⟨y, hy, rfl⟩)⟩
  linarith [Metric.infDist_zero_of_mem hx₀_min]

private theorem eventually_uniformOn_infDist_le_exp {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T₀ η ε δ : ℝ} (hε : 0 < ε)
    (hgap : ∀ x : GraphonSpaceI, |homDensityOnSpace F x - T₀| ≤ δ →
      η ≤ Metric.infDist x (microcanonicalMinimizers F T₀) →
      sInf (graphonEntropy '' constrainedGraphons F T₀) + 2 * ε ≤ graphonEntropy x)
    (S : ∀ n : ℕ, Set (SimpleGraph (Fin n)))
    (hS_pos : ∀ᶠ n : ℕ in atTop, 0 < (S n).ncard)
    (hS_sub : ∀ᶠ n : ℕ in atTop, S n ⊆ {G | |homDensityFin F G - T₀| ≤ δ})
    (hS_vol : ∀ᶠ n : ℕ in atTop,
      -sInf (graphonEntropy '' constrainedGraphons F T₀) - ε / 2 ≤
        (1 / (n : ℝ) ^ 2) * Real.log ((S n).ncard : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (ProbabilityTheory.uniformOn (S n)
        {G : SimpleGraph (Fin n) |
          η ≤ Metric.infDist (empiricalGraphonMap n G) (microcanonicalMinimizers F T₀)}).toReal ≤
        Real.exp (-ε * (n : ℝ) ^ 2) := by
  set m : ℝ := sInf (graphonEntropy '' constrainedGraphons F T₀)
  let K : Set GraphonSpaceI :=
    {x : GraphonSpaceI | |homDensityOnSpace F x - T₀| ≤ δ ∧
      η ≤ Metric.infDist x (microcanonicalMinimizers F T₀)}
  have hK_closed : IsClosed K :=
    (isClosed_le ((continuous_homDensityOnSpace F).sub continuous_const).abs continuous_const).inter
      (isClosed_le continuous_const (Metric.continuous_infDist_pt (microcanonicalMinimizers F T₀)))
  let A : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    S n ∩ {G : SimpleGraph (Fin n) |
      η ≤ Metric.infDist (empiricalGraphonMap n G) (microcanonicalMinimizers F T₀)}
  have hA_card := eventually_ncard_le_exp_of_isClosed hK_closed (-m - 2 * ε)
    (show 0 < ε / 2 by linarith) (fun x ⟨hx1, hx2⟩ ↦ by linarith [hgap x hx1 hx2]) A <| by
    filter_upwards [hS_sub, eventually_ge_atTop 1] with n hn hn1 G ⟨hG1, hG2⟩
    refine ⟨?_, hG2⟩
    rw [homDensityOnSpace_empiricalGraphonMap F hn1 G]; exact hn hG1
  filter_upwards [hS_pos, hA_card, hS_vol, eventually_ge_atTop 1] with n hn_pos hAn hvoln hn1
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hmic_pos : (0 : ℝ) < ((S n).ncard : ℝ) := by exact_mod_cast hn_pos
  have hlog_ge : (n : ℝ) ^ 2 * (-m - ε / 2) ≤ Real.log ((S n).ncard : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hvoln hn2.le
    rwa [← mul_assoc, mul_one_div_cancel hn2.ne', one_mul] at h
  have hmic_ge : Real.exp ((n : ℝ) ^ 2 * (-m - ε / 2)) ≤ ((S n).ncard : ℝ) :=
    (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log hmic_pos)
  rw [uniformOn_toReal_eq_div, div_le_iff₀ hmic_pos]
  calc ((A n).ncard : ℝ) ≤ Real.exp ((n : ℝ) ^ 2 * (-m - 2 * ε + ε / 2)) := hAn
    _ = Real.exp (-ε * (n : ℝ) ^ 2) * Real.exp ((n : ℝ) ^ 2 * (-m - ε / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-ε * (n : ℝ) ^ 2) * ((S n).ncard : ℝ) :=
        mul_le_mul_of_nonneg_left hmic_ge (Real.exp_nonneg _)

/-- Exponential concentration of the exact microcanonical ensemble around
`microcanonicalMinimizers F T₀` under `IsMicrocanonicallyRegular F T T₀` (**Lemma 5.3**). -/
theorem exists_pos_eventually_microcanonicalMeasure_infDist_le_exp {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {T : ℕ → ℝ} {T₀ η : ℝ}
    (hreg : IsMicrocanonicallyRegular F T T₀) (hη : 0 < η) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      (microcanonicalMeasure F n (T n)
        {G : SimpleGraph (Fin n) |
          η ≤ Metric.infDist (empiricalGraphonMap n G) (microcanonicalMinimizers F T₀)}).toReal ≤
        Real.exp (-c * (n : ℝ) ^ 2) := by
  obtain ⟨hgraph, hT, hvol⟩ := (isMicrocanonicallyRegular_def F T T₀).mp hreg
  obtain ⟨ε, hε, δ, hδ, hgap⟩ := exists_gap_of_infDist_microcanonicalMinimizers F (T₀ := T₀) hη
  refine ⟨ε, hε, ?_⟩
  simp_rw [microcanonicalMeasure_def]
  refine eventually_uniformOn_infDist_le_exp F hε hgap (fun n ↦ microcanonicalSet F n (T n))
    (hgraph.mono fun _ hn ↦ (Set.ncard_pos (Set.toFinite _)).mpr ((isGraphical_def _ _ _).mp hn))
    ?_ ?_
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT δ hδ
    exact eventually_atTop.mpr ⟨N, fun n hn G hG ↦ by
      change |homDensityFin F G - T₀| ≤ δ
      rw [(mem_microcanonicalSet F).mp hG]; exact (Real.dist_eq (T n) T₀ ▸ hN n hn).le⟩
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hvol (ε / 2) (by linarith)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have h := abs_lt.mp (Real.dist_eq _ _ ▸ hN n hn); linarith⟩

/-- **Lemma 5.3** (`lemma:convergencemicrocanonical`): under `IsMicrocanonicallyRegular F T T₀`,
the empirical graphon `empiricalGraphonMap n G` under `microcanonicalMeasure F n (T n)` converges
in probability to `microcanonicalMinimizers F T₀`. -/
theorem lemma_convergencemicrocanonical {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T : ℕ → ℝ} {T₀ η : ℝ}
    (hreg : IsMicrocanonicallyRegular F T T₀) (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      (microcanonicalMeasure F n (T n)
        {G : SimpleGraph (Fin n) |
          η ≤ Metric.infDist (empiricalGraphonMap n G) (microcanonicalMinimizers F T₀)}).toReal)
      atTop (𝓝 0) := by
  obtain ⟨c, hc, hev⟩ := exists_pos_eventually_microcanonicalMeasure_infDist_le_exp F hreg hη
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hev
    (tendsto_exp_neg_mul_sq hc)

/-- Unconditional thickened version of **Lemma 5.3** (`lemma_convergencemicrocanonical_thick`):
without assuming microcanonical regularity, for every `η > 0` there exists `δ₀ > 0` such that
for all `δ ∈ (0, δ₀)`, the `δ`-thickened microcanonical probability of deviating by `≥ η` from
`microcanonicalMinimizers F T₀` converges exponentially to `0`. -/
theorem lemma_convergencemicrocanonical_thick {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T₀ η : ℝ} (hne : (constrainedGraphons F T₀).Nonempty) (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      Tendsto (fun n : ℕ ↦
        (thickMicrocanonicalMeasure F n T₀ δ
          {G : SimpleGraph (Fin n) |
            η ≤ Metric.infDist (empiricalGraphonMap n G) (microcanonicalMinimizers F T₀)}).toReal)
        atTop (𝓝 0) := by
  obtain ⟨ε, hε, δ₀, hδ₀, hgap⟩ := exists_gap_of_infDist_microcanonicalMinimizers F (T₀ := T₀) hη
  obtain ⟨x₀, hx₀⟩ := nonempty_microcanonicalMinimizers F hne
  set m : ℝ := sInf (graphonEntropy '' constrainedGraphons F T₀)
  have hbdd : BddBelow (graphonEntropy '' constrainedGraphons F T₀) :=
    ⟨-(Real.log 2 / 2), fun _ ⟨y, _, h⟩ ↦ h ▸ (graphonEntropy_mem_Icc y).1⟩
  have hx₀_ent : graphonEntropy x₀ = m :=
    le_antisymm (le_csInf (hne.image _) fun _ ⟨y, hy, h⟩ ↦ h ▸ hx₀.2 y hy)
      (csInf_le hbdd ⟨x₀, hx₀.1, rfl⟩)
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  have hopen_sub : ∀ᶠ n : ℕ in atTop,
      {G : SimpleGraph (Fin n) | SeparationQuotient.mk (finiteGraphGraphon G) ∈
        {x : GraphonSpaceI | |homDensityOnSpace F x - T₀| < δ}} ⊆
        thickMicrocanonicalSet F n T₀ δ := by
    filter_upwards [eventually_ge_atTop 1] with n hn1 G hG
    change |homDensityOnSpace F (SeparationQuotient.mk (finiteGraphGraphon G)) - T₀| < δ at hG
    rw [homDensityOnSpace_mk, homDensity_finiteGraphGraphon F hn1 G] at hG
    exact (mem_thickMicrocanonicalSet F).mpr hG.le
  have hU_open : IsOpen {x : GraphonSpaceI | |homDensityOnSpace F x - T₀| < δ} :=
    isOpen_lt ((continuous_homDensityOnSpace F).sub continuous_const).abs continuous_const
  have hx₀U : x₀ ∈ {x : GraphonSpaceI | |homDensityOnSpace F x - T₀| < δ} := by
    change |homDensityOnSpace F x₀ - T₀| < δ
    rw [(mem_constrainedGraphons F).mp hx₀.1, sub_self, abs_zero]; exact hδ.1
  have hthick_pos := (eventually_card_pos_of_isOpen hU_open ⟨x₀, hx₀U⟩
    (fun n ↦ thickMicrocanonicalSet F n T₀ δ) hopen_sub).mono fun _ h ↦ by
      rwa [Nat.card_coe_set_eq] at h
  have hliminf := le_liminf_div_sq_log_card_of_mem_isOpen hU_open hx₀U
    (fun n ↦ thickMicrocanonicalSet F n T₀ δ) hopen_sub
  have hvol_lo : ∀ᶠ n : ℕ in atTop,
      -m - ε / 2 ≤ (1 / (n : ℝ) ^ 2) * Real.log ((thickMicrocanonicalSet F n T₀ δ).ncard : ℝ) := by
    have hlt : -m - ε / 2 <
        liminf (fun n : ℕ ↦ Real.log (Nat.card (thickMicrocanonicalSet F n T₀ δ) : ℝ) /
          (n : ℝ) ^ 2) atTop := by rw [← hx₀_ent, graphonEntropy_def]; linarith
    have h := eventually_lt_of_lt_liminf hlt
      ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ (div_sq_log_card_mem_Icc_real n _).1⟩⟩
    exact h.mono fun n hn ↦ by rw [Nat.card_coe_set_eq] at hn; rw [one_div_mul_eq_div]; exact hn.le
  have hev := eventually_uniformOn_infDist_le_exp F hε
    (fun x hx1 hx2 ↦ hgap x (hx1.trans hδ.2.le) hx2)
    (fun n ↦ thickMicrocanonicalSet F n T₀ δ) hthick_pos
    (Eventually.of_forall fun _ _ hG ↦ (mem_thickMicrocanonicalSet F).mp hG) hvol_lo
  simp_rw [thickMicrocanonicalMeasure_def]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hev
    (tendsto_exp_neg_mul_sq hε)

/-- Convergence of microcanonical expectations `E_mic[f([W_G])] → f x₀` for every bounded
continuous `f : GraphonSpaceI →ᵇ ℝ` when `microcanonicalMinimizers F T₀ = {x₀}`. -/
theorem tendsto_microcanonical_expectation_of_unique_min {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {T : ℕ → ℝ} {T₀ : ℝ} {x₀ : GraphonSpaceI}
    (hreg : IsMicrocanonicallyRegular F T T₀)
    (huniq : microcanonicalMinimizers F T₀ = {x₀}) (f : GraphonSpaceI →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ G : SimpleGraph (Fin n), f (empiricalGraphonMap n G) ∂microcanonicalMeasure F n (T n))
      atTop (𝓝 (f x₀)) := by
  classical
  obtain ⟨hgraph, _, _⟩ := (isMicrocanonicallyRegular_def F T T₀).mp hreg
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := x₀))
    (ε / 2) (by linarith)
  set M : ℝ := 2 * ‖f‖ + 1; have hM : 0 < M := by dsimp [M]; linarith [norm_nonneg f]
  have hev_tail : ∀ᶠ n : ℕ in atTop,
      (microcanonicalMeasure F n (T n)
        {G : SimpleGraph (Fin n) |
          η ≤ Metric.infDist (empiricalGraphonMap n G) (microcanonicalMinimizers F T₀)}).toReal <
        ε / (2 * M) := (lemma_convergencemicrocanonical F hreg hη).eventually
    (gt_mem_nhds (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hgraph.and hev_tail)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn_gr, hEn⟩ := hN₀ n hn
  set μ := microcanonicalMeasure F n (T n)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_microcanonicalMeasure F hn_gr
  let E : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G ↦ η ≤ dist (empiricalGraphonMap n G) x₀
  let B : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G ↦ ¬ (η ≤ dist (empiricalGraphonMap n G) x₀)
  have hprob : ∑ G : SimpleGraph (Fin n), μ.real {G} = 1 := sum_measureReal_univ μ
  have hpE_eq : ∑ G ∈ E, μ.real {G} = (μ {G | η ≤ Metric.infDist
      (empiricalGraphonMap n G) (microcanonicalMinimizers F T₀)}).toReal := by
    have hE_eq : (E : Set (SimpleGraph (Fin n))) =
        {G | η ≤ Metric.infDist (empiricalGraphonMap n G) (microcanonicalMinimizers F T₀)} := by
      ext G; simp [E, huniq, Metric.infDist_singleton]
    rw [← hE_eq]; simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]
  have hrew : (∫ G : SimpleGraph (Fin n), f (empiricalGraphonMap n G) ∂μ) - f x₀ =
      ∑ G : SimpleGraph (Fin n), μ.real {G} * (f (empiricalGraphonMap n G) - f x₀) := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob, one_mul]
  rw [Real.dist_eq, hrew]
  calc |∑ G : SimpleGraph (Fin n), μ.real {G} * (f (empiricalGraphonMap n G) - f x₀)|
      ≤ (∑ G ∈ E, |μ.real {G} * (f (empiricalGraphonMap n G) - f x₀)|) +
          (∑ G ∈ B, |μ.real {G} * (f (empiricalGraphonMap n G) - f x₀)|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    _ ≤ (∑ G ∈ E, μ.real {G}) * M + (∑ G ∈ B, μ.real {G}) * (ε / 2) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine add_le_add (Finset.sum_le_sum fun G _ ↦ ?_) (Finset.sum_le_sum fun G hG ↦ ?_)
        · rw [abs_mul, abs_of_nonneg measureReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          have h1 := f.norm_coe_le_norm (empiricalGraphonMap n G)
          have h2 := f.norm_coe_le_norm x₀; rw [Real.norm_eq_abs] at h1 h2
          have h3 := abs_sub (f (empiricalGraphonMap n G)) (f x₀); dsimp [M]; linarith
        · rw [abs_mul, abs_of_nonneg measureReal_nonneg]
          have hfd := hball (lt_of_not_ge (Finset.mem_filter.mp hG).2)
          rw [Real.dist_eq] at hfd; exact mul_le_mul_of_nonneg_left hfd.le measureReal_nonneg
    _ < (ε / (2 * M)) * M + 1 * (ε / 2) := by
        have hB_le : ∑ G ∈ B, μ.real {G} ≤ 1 := hprob ▸ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ ↦ measureReal_nonneg
        have h1 := mul_lt_mul_of_pos_right (hpE_eq.symm ▸ hEn) hM
        have h2 := mul_le_mul_of_nonneg_right hB_le (show 0 ≤ ε / 2 by linarith)
        linarith
    _ = ε := by field_simp [hM.ne']; ring

/-! ### 5. Maximal Adjacency Eigenvalue and Spectral Signature (Section 1.2.4 & Theorem 1.9) -/

/-- Largest eigenvalue `λ_n(G)` of the adjacency matrix of a finite simple graph on `Fin n`,
equal to `SimpleGraph.spectralRadius G`. -/
noncomputable def maxAdjEigenvalue {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical exact SimpleGraph.spectralRadius G

/-- `maxAdjEigenvalue G` equals `SimpleGraph.spectralRadius G` for any decidable adjacency. -/
theorem maxAdjEigenvalue_eq_spectralRadius {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    maxAdjEigenvalue G = SimpleGraph.spectralRadius G := by
  classical
  rw [maxAdjEigenvalue]
  congr 1

/-- For `n > 0`, `maxAdjEigenvalue G` equals the top adjacency eigenvalue `G.adjEigenvalues 0`. -/
theorem maxAdjEigenvalue_eq_adjEigenvalues_zero {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    maxAdjEigenvalue G = G.adjEigenvalues ⟨0, by simp [hn]⟩ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [maxAdjEigenvalue_eq_spectralRadius, SimpleGraph.spectralRadius_eq_adjEigenvalues_zero]

/-- For `n > 0`, the rescaled largest adjacency eigenvalue `(1 / n) * λ_n(G)` equals the
graphon operator norm `graphonOpNormOnSpace (empiricalGraphonMap n G)`. -/
theorem one_div_mul_maxAdjEigenvalue_eq_graphonOpNormOnSpace {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) :
    (1 / (n : ℝ)) * maxAdjEigenvalue G =
      DenseGraphLimits.graphonOpNormOnSpace (empiricalGraphonMap n G) := by
  classical
  rw [maxAdjEigenvalue_eq_spectralRadius, empiricalGraphonMap_def,
    DenseGraphLimits.graphonOpNormOnSpace_mk,
    DenseGraphLimits.graphonOpNorm_finiteGraphGraphon hn G, one_div_mul_eq_div]

/-- Finite-size spectral gap `Δ_n = E_can[λ_n] - E_mic[λ_n]` (Section 1.2.4, eq. (1.16)). -/
noncomputable def spectralGap {V : Type*} [Fintype V] (F : SimpleGraph V) (n : ℕ) (T θ : ℝ) : ℝ :=
  (∫ G : SimpleGraph (Fin n), maxAdjEigenvalue G ∂canonicalMeasure F n θ) -
    (∫ G : SimpleGraph (Fin n), maxAdjEigenvalue G ∂microcanonicalMeasure F n T)

/-- Definitional unfolding of `spectralGap`. -/
theorem spectralGap_def {V : Type*} [Fintype V] (F : SimpleGraph V) (n : ℕ) (T θ : ℝ) :
    spectralGap F n T θ =
      (∫ G : SimpleGraph (Fin n), maxAdjEigenvalue G ∂canonicalMeasure F n θ) -
        (∫ G : SimpleGraph (Fin n), maxAdjEigenvalue G ∂microcanonicalMeasure F n T) := by rfl

/-- Canonical scaling limit of the rescaled largest adjacency eigenvalue `n⁻¹ E_can[λ_n]`
in the breaking regime `e(F) > kZero`, `T₀ ∈ (T₁(k), T₂(k))`. -/
theorem tendsto_canonical_div_n_maxAdjEigenvalue {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hgt : kZero < (F.edgeFinset.card : ℝ)) {T θ : ℕ → ℝ} {T₀ θ₀ : ℝ}
    (hT₀ : T₀ ∈ Ioo (tOne (F.edgeFinset.card : ℝ)) (tTwo (F.edgeFinset.card : ℝ)))
    (hT : Tendsto T atTop (𝓝 T₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hsoft : ∀ᶠ n in atTop,
      ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n (θ n) = T n) :
    Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) *
        ∫ G : SimpleGraph (Fin n), maxAdjEigenvalue G ∂canonicalMeasure F n (θ n))
      atTop
      (𝓝 (((tTwo (F.edgeFinset.card : ℝ) - T₀) /
              (tTwo (F.edgeFinset.card : ℝ) - tOne (F.edgeFinset.card : ℝ))) *
            (tOne (F.edgeFinset.card : ℝ)) ^ (1 / (F.edgeFinset.card : ℝ)) +
          ((T₀ - tOne (F.edgeFinset.card : ℝ)) /
              (tTwo (F.edgeFinset.card : ℝ) - tOne (F.edgeFinset.card : ℝ))) *
            (tTwo (F.edgeFinset.card : ℝ)) ^ (1 / (F.edgeFinset.card : ℝ)))) := by
  have hcor := cor_convergencecanonical F hgt hT₀ hT hθ hsoft
    (DenseGraphLimits.graphonOpNormBCF (μ := (volume : Measure I)))
  rw [DenseGraphLimits.graphonOpNormBCF_apply, DenseGraphLimits.graphonOpNormBCF_apply,
    DenseGraphLimits.graphonOpNormOnSpace_const,
    DenseGraphLimits.graphonOpNormOnSpace_const] at hcor
  dsimp only at hcor
  rw [← tOne_rpow_inv hgt, ← tTwo_rpow_inv hgt] at hcor
  refine hcor.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  dsimp only
  rw [DenseGraphLimits.graphonOpNormBCF_apply,
    one_div_mul_maxAdjEigenvalue_eq_graphonOpNormOnSpace hn1 G]

/-- Microcanonical scaling limit of the rescaled largest adjacency eigenvalue `n⁻¹ E_mic[λ_n]`
in the Lubetzky–Zhao replica-symmetric region `InRSRegion F T₀` (`T₀ > (1 / 2) ^ e(F)`). -/
theorem tendsto_microcanonical_div_n_maxAdjEigenvalue {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) {T : ℕ → ℝ} {T₀ : ℝ}
    (hRS : InRSRegion F T₀) (hT₀_gt : (1 / 2 : ℝ) ^ F.edgeFinset.card < T₀)
    (hreg : IsMicrocanonicallyRegular F T T₀) :
    Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) *
        ∫ G : SimpleGraph (Fin n), maxAdjEigenvalue G ∂microcanonicalMeasure F n (T n))
      atTop (𝓝 (T₀ ^ (1 / (F.edgeFinset.card : ℝ)))) := by
  obtain ⟨_, huniq⟩ := microcanonicalMinimizers_eq_singleton_of_inRSRegion F hk hRS hT₀_gt
  have hmic := tendsto_microcanonical_expectation_of_unique_min F hreg huniq
    (DenseGraphLimits.graphonOpNormBCF (μ := (volume : Measure I)))
  rw [DenseGraphLimits.graphonOpNormBCF_apply,
    DenseGraphLimits.graphonOpNormOnSpace_const] at hmic
  dsimp only at hmic
  refine hmic.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  dsimp only
  rw [DenseGraphLimits.graphonOpNormBCF_apply,
    one_div_mul_maxAdjEigenvalue_eq_graphonOpNormOnSpace hn1 G]

/-- **Theorem 1.9** (`thm:gap`, exact formula and strict negativity): for `T₀` in the
replica-symmetric part of the breaking phase `(T₁(k), T₂(k)) ∩ InRSRegion F`, along any
microcanonically regular sequence `T n → T₀` and matching canonical multipliers `θ n → θ₀`,
the rescaled spectral gap `n⁻¹ (E_can[λ_n] - E_mic[λ_n])` converges to
`spectralGapFormula (e(F)) T₀`, which is strictly negative. -/
theorem thm_gap_exact {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hgt : kZero < (F.edgeFinset.card : ℝ)) {T θ : ℕ → ℝ} {T₀ θ₀ : ℝ}
    (hT₀ : T₀ ∈ Ioo (tOne (F.edgeFinset.card : ℝ)) (tTwo (F.edgeFinset.card : ℝ)))
    (hRS : InRSRegion F T₀) (hreg : IsMicrocanonicallyRegular F T T₀)
    (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hsoft : ∀ᶠ n in atTop,
      ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n (θ n) = T n) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * spectralGap F n (T n) (θ n)) atTop
        (𝓝 (spectralGapFormula (F.edgeFinset.card : ℝ) T₀)) ∧
      spectralGapFormula (F.edgeFinset.card : ℝ) T₀ < 0 := by
  set k : ℝ := (F.edgeFinset.card : ℝ)
  have hk : 1 ≤ F.edgeFinset.card := card_edgeFinset_ge_one_of_kZero_lt F hgt
  have hT₀_gt : (1 / 2 : ℝ) ^ F.edgeFinset.card < T₀ := by
    rw [← Real.rpow_natCast]; exact (tOne_tTwo_chain hgt).1.trans hT₀.1
  have hT : Tendsto T atTop (𝓝 T₀) := ((isMicrocanonicallyRegular_def F T T₀).mp hreg).2.1
  have hcan := tendsto_canonical_div_n_maxAdjEigenvalue F hgt hT₀ hT hθ hsoft
  have hmic := tendsto_microcanonical_div_n_maxAdjEigenvalue F hk hRS hT₀_gt hreg
  have hD : (tTwo k - tOne k) ≠ 0 := (sub_pos.mpr (tOne_tTwo_chain hgt).2.1).ne'
  have hdiff := hcan.sub hmic
  rw [show ((tTwo k - T₀) / (tTwo k - tOne k)) * (tOne k) ^ (1 / k) +
      ((T₀ - tOne k) / (tTwo k - tOne k)) * (tTwo k) ^ (1 / k) - T₀ ^ (1 / k) =
      spectralGapFormula k T₀ by
    rw [spectralGapFormula_def]; field_simp [hD]] at hdiff
  refine ⟨hdiff.congr fun n ↦ ?_, spectralGapFormula_neg hgt hT₀⟩
  rw [spectralGap_def, mul_sub]

/-- **Theorem 1.9** (`thm:gap`, boundary Taylor asymptotics): when `e(F) > kZero` and
`Δ(F) < e(F)`, right neighborhoods of `T₁(e(F))` and left neighborhoods of `T₂(e(F))` lie in
the replica-symmetric part of the breaking phase where `spectralGapFormula (e(F)) T < 0` is the
limiting rescaled spectral gap, and `spectralGapFormula (e(F))` admits the first-order Taylor
expansions with coefficients `spectralTaylorCoeff (tOne (e(F))) (e(F))` and
`spectralTaylorCoeff (tTwo (e(F))) (e(F))`. -/
theorem thm_gap_asymptotics {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hgt : kZero < (F.edgeFinset.card : ℝ)) (hdk : F.maxDegree < F.edgeFinset.card) :
    (∀ᶠ T in 𝓝[>] (tOne (F.edgeFinset.card : ℝ)),
        T ∈ Ioo (tOne (F.edgeFinset.card : ℝ)) (tTwo (F.edgeFinset.card : ℝ)) ∧
          InRSRegion F T ∧ spectralGapFormula (F.edgeFinset.card : ℝ) T < 0) ∧
    (∀ᶠ T in 𝓝[<] (tTwo (F.edgeFinset.card : ℝ)),
        T ∈ Ioo (tOne (F.edgeFinset.card : ℝ)) (tTwo (F.edgeFinset.card : ℝ)) ∧
          InRSRegion F T ∧ spectralGapFormula (F.edgeFinset.card : ℝ) T < 0) ∧
    ((fun T ↦ spectralGapFormula (F.edgeFinset.card : ℝ) T -
        spectralTaylorCoeff (tOne (F.edgeFinset.card : ℝ)) (F.edgeFinset.card : ℝ) *
          (T - tOne (F.edgeFinset.card : ℝ)))
      =O[𝓝[>] (tOne (F.edgeFinset.card : ℝ))]
      (fun T ↦ (T - tOne (F.edgeFinset.card : ℝ)) ^ 2)) ∧
    ((fun T ↦ spectralGapFormula (F.edgeFinset.card : ℝ) T -
        spectralTaylorCoeff (tTwo (F.edgeFinset.card : ℝ)) (F.edgeFinset.card : ℝ) *
          (T - tTwo (F.edgeFinset.card : ℝ)))
      =O[𝓝[<] (tTwo (F.edgeFinset.card : ℝ))]
      (fun T ↦ (T - tTwo (F.edgeFinset.card : ℝ)) ^ 2)) :=
  ⟨(eventually_inRSRegion_nhdsGT_tOne F hgt hdk).mono fun _ ⟨hT, hRS⟩ ↦
      ⟨hT, hRS, spectralGapFormula_neg hgt hT⟩,
   (eventually_inRSRegion_nhdsLT_tTwo F hgt hdk).mono fun _ ⟨hT, hRS⟩ ↦
      ⟨hT, hRS, spectralGapFormula_neg hgt hT⟩,
   spectralGapFormula_taylor_right hgt,
   spectralGapFormula_taylor_left hgt⟩

end Papers.arxiv_2107_04351

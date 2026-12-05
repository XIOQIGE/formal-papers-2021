module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Chiaradonna, Nicolas Lanchier,
   "Bidirectional bond percolation model for the spread of information in financial markets",
   arXiv:2109.04958 (v1), https://arxiv.org/abs/2109.04958. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04958.SubtreeIndependence

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Exponential Decay of the Wet Cluster Diameter (Lemma 9 and Theorem 3)

Formalizes Section 2 (Theorem 3, lines 168–179) and Section 6 (Lemma 9 and the
proof of Theorem 3, lines 419–471) of Chiaradonna and Lanchier (`arXiv:2109.04958v1`),
building on `Papers.arxiv_2109_04958.SubtreeIndependence`:

- `measureReal_replicate_zero_mem_ulamHarrisAliveSet`: real probability $1$ that
  `List.replicate r 0` is alive when $\mu(\{0\}) = 0$, together with the exact upward wet distance
  tail law $\mathbb{P}_r(D > n) = q^{n+1}\mathbf{1}_{\{n < r\}}$.
- `integral_highestWetGenSize_zero`, `integral_highestWetGenSize_succ_lt`,
  `integral_highestWetGenSize_succ_ge`: **Lemma 9 (`\label{lem:decay}`)**:
  $\mathbb{E}_r[X_0] = 1$ and
  $\mathbb{E}_r[X_{n+1}] = \mu p\,\mathbb{E}_r[X_n] + (1 - p)\,q^{n+1}\mathbf{1}_{\{n < r\}}$.
- `prob_clusterDiamGe_two_mul_le_sum`, `prob_clusterDiamGe_two_mul_le`,
  `prob_clusterDiamGe_two_mul_le_of_eq`, `tendsto_prob_clusterDiamGe_two_mul`: **Theorem 3
  (`\label{th:decay}`)**: unrolled finite-sum bound, closed-form geometric ratio bound ($p > 0$,
  $q \ne \mu p$), boundary bound ($q = \mu p$), and subcritical exponential decay ($\mu p < 1$).
- `decay_ratio_erratum_counterexample`, `subcritical_parameters_joint_witness`: source erratum
  counterexample at $q = \mu p$ (where $1 - q / (\mu p) = 0$ in the literal closed-form ratio of
  `\label{th:decay}`, e.g. $\mu = \delta_2$, $p = 1/4$, $q = 1/2$; see
  `README.md#formalization-notes`) and non-deterministic positive-variance joint parameter
  non-vacuity witness ($\mu = \tfrac{1}{2}\delta_1 + \tfrac{1}{2}\delta_2$, $p = 1/3$, $q = 1/4$).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2109_04958

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-! ### 1. Almost-sure ray survival and upward wet distance tail law -/
section RaySurvivalAndUpwardTail

private lemma coe_clampUnit_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (clampUnit p : ℝ) = p := by simp [clampUnit, min_eq_right hp1, max_eq_right hp0]

private lemma integrable_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a t))
      (integrable_finset_sum_fn t fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma bernoulliHomMeasure_real_forall_mem_finset {ι : Type*} (p : unitInterval)
    (S : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | ∀ u ∈ S, ω u = true} = (p : ℝ) ^ S.card := by
  let ftrue : ↥(S : Set ι) → Bool := fun _ ↦ true
  have hpre : {ω : ι → Bool | ∀ u ∈ S, ω u = true} =
      (S : Set ι).domRestrict ⁻¹' ({ftrue} : Set (↥(S : Set ι) → Bool)) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Set.domRestrict_apply, Subtype.forall, Finset.mem_coe, ftrue]
  rw [bernoulliHomMeasure_def, hpre, measureReal_def,
    ← Measure.map_apply (Set.measurable_restrict (S : Set ι)) (measurableSet_singleton ftrue),
    map_domRestrict_bernoulliProdMeasure, ← measureReal_def, bernoulliProdMeasure_real_singleton]
  simp [ftrue]

private lemma measurableSet_ulamHarrisAliveSet_mem (u : List ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | u ∈ ulamHarrisAliveSet ω} := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [show {ω : List ℕ → ℕ | [] ∈ ulamHarrisAliveSet ω} = Set.univ by ext ω; simp]
    exact MeasurableSet.univ
  | append_singleton v i ih =>
    rw [show {ω : List ℕ → ℕ | v ++ [i] ∈ ulamHarrisAliveSet ω} =
      {ω : List ℕ → ℕ | v ∈ ulamHarrisAliveSet ω} ∩ {ω : List ℕ → ℕ | i < ω v} by ext ω; simp]
    exact ih.inter (measurableSet_lt measurable_const (measurable_pi_apply v))

/-- When $\mu(\{0\}) = 0$, the real probability that `List.replicate r 0` is alive in the
Galton–Watson tree under `bidirGWMeasure μ p q` equals $1$. -/
theorem measureReal_replicate_zero_mem_ulamHarrisAliveSet (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (p q : ℝ) (r : ℕ) :
    (bidirGWMeasure μ p q).real {c | List.replicate r 0 ∈ ulamHarrisAliveSet c.1} = 1 := by
  let A : Set BidirGWConfig := {c | List.replicate r 0 ∈ ulamHarrisAliveSet c.1}
  have hA : MeasurableSet A := (measurableSet_ulamHarrisAliveSet_mem _).preimage measurable_fst
  have h1 := measure_add_measure_compl (μ := bidirGWMeasure μ p q) hA
  rw [measure_univ, show Aᶜ = {c | ¬ List.replicate r 0 ∈ ulamHarrisAliveSet c.1} from rfl,
    ae_iff.mp (ae_replicate_zero_mem_ulamHarrisAliveSet μ hμ0 p q r), add_zero] at h1
  rw [measureReal_def, h1, ENNReal.toReal_one]

private lemma measureReal_le_highestWetDist_replicate (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {r k : ℕ} (hkr : k ≤ r) :
    (bidirGWMeasure μ p q).real {c | k ≤ highestWetDist c (List.replicate r 0)} = q ^ k := by
  let x := List.replicate r 0
  let S : Finset (List ℕ) := (Finset.range k).image (fun m ↦ x.take (x.length - m))
  have hinj : Set.InjOn (fun m ↦ x.take (x.length - m)) (Finset.range k : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
    have hlen := congrArg List.length heq
    simp only [x, List.length_replicate, List.length_take] at hlen; omega
  have hS_card : S.card = k := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hset : {c : BidirGWConfig | k ≤ highestWetDist c x} =
      Set.univ ×ˢ (Set.univ ×ˢ {ω₃ : List ℕ → Bool | ∀ u ∈ S, ω₃ u = true}) := by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, S, Finset.mem_image,
      Finset.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [← upwardOpen_iff_le_highestWetDist (by simpa [x] using hkr)]; rfl
  rw [bidirGWMeasure_def, hset, measureReal_def, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, one_mul, one_mul, ← measureReal_def,
    bernoulliHomMeasure_real_forall_mem_finset, hS_card, coe_clampUnit_of_mem_Icc hq0 hq1]

private lemma measureReal_lt_highestWetDist_replicate_of_lt (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {r n : ℕ} (hnr : n < r) :
    (bidirGWMeasure μ p q).real {c | n < highestWetDist c (List.replicate r 0)} = q ^ (n + 1) := by
  rw [show {c : BidirGWConfig | n < highestWetDist c (List.replicate r 0)} =
    {c : BidirGWConfig | n + 1 ≤ highestWetDist c (List.replicate r 0)} by ext c; simp]
  exact measureReal_le_highestWetDist_replicate μ p hq0 hq1 (Nat.succ_le_of_lt hnr)

private lemma measureReal_lt_highestWetDist_replicate_of_ge (μ : Measure ℕ) (p q : ℝ)
    {r n : ℕ} (hrn : r ≤ n) :
    (bidirGWMeasure μ p q).real {c | n < highestWetDist c (List.replicate r 0)} = 0 := by
  rw [show {c : BidirGWConfig | n < highestWetDist c (List.replicate r 0)} = ∅ by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (highestWetDist_le_length c (List.replicate r 0)).trans (by simpa using hrn),
    measureReal_empty]

end RaySurvivalAndUpwardTail

/-! ### 2. Deterministic generation recursion from the highest wet vertex -/
section DeterministicGenRecursion

private def GenWetPred (r d n : ℕ) (c : BidirGWConfig) (w : List ℕ) : Prop :=
  ∃ m ∈ Finset.range (min d n + 1),
    List.replicate m 0 <+: w ∧ DownwardOpenFrom c (List.replicate (r - d + m) 0) (w.drop m)

private lemma measurableSet_downwardOpenFrom_aux (u w : List ℕ) :
    MeasurableSet {c : BidirGWConfig | DownwardOpenFrom c u w} := by
  induction w generalizing u with
  | nil => simp
  | cons i w' ih =>
    simp only [downwardOpenFrom_cons, Set.ofPred_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (ih (u ++ [i])))
    · exact measurableSet_lt measurable_const ((measurable_pi_apply u).comp measurable_fst)
    · exact (measurableSet_singleton true).preimage
        ((measurable_pi_apply (u ++ [i])).comp (measurable_fst.comp measurable_snd))

private lemma measurableSet_genWetPred (r d n : ℕ) (w : List ℕ) :
    MeasurableSet {c : BidirGWConfig | GenWetPred r d n c w} := by
  have heq : {c : BidirGWConfig | GenWetPred r d n c w} =
      ⋃ m ∈ Finset.range (min d n + 1),
        {c : BidirGWConfig | List.replicate m 0 <+: w} ∩
          {c : BidirGWConfig | DownwardOpenFrom c (List.replicate (r - d + m) 0) (w.drop m)} := by
    ext c; simp only [GenWetPred, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact exists_congr fun m ↦ ⟨fun ⟨hm, h1, h2⟩ ↦ ⟨hm, h1, h2⟩, fun ⟨hm, h1, h2⟩ ↦ ⟨hm, h1, h2⟩⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun m _ ↦
    (MeasurableSet.const _).inter (measurableSet_downwardOpenFrom_aux _ _)

private lemma downwardOpenFrom_congr_of_length {c₁ c₂ : BidirGWConfig} {u w : List ℕ}
    (h₁ : ∀ v, v.length < u.length + w.length → c₁.1 v = c₂.1 v)
    (h₂ : ∀ v, v.length ≤ u.length + w.length → c₁.2.1 v = c₂.2.1 v) :
    DownwardOpenFrom c₁ u w ↔ DownwardOpenFrom c₂ u w := by
  induction w generalizing u with
  | nil => simp
  | cons i w' ih =>
    simp only [downwardOpenFrom_cons]
    have h₁' : ∀ v, v.length < (u ++ [i]).length + w'.length → c₁.1 v = c₂.1 v := fun v hv ↦
      h₁ v (by simp at hv ⊢; omega)
    have h₂' : ∀ v, v.length ≤ (u ++ [i]).length + w'.length → c₁.2.1 v = c₂.2.1 v := fun v hv ↦
      h₂ v (by simp at hv ⊢; omega)
    rw [h₁ u (by simp), h₂ (u ++ [i]) (by simp), ih h₁' h₂']

private lemma genWetPred_congr {r d n : ℕ} {w : List ℕ} (hw : w.length = n)
    {c₁ c₂ : BidirGWConfig}
    (h₁ : ∀ v, v.length < r - d + n → c₁.1 v = c₂.1 v)
    (h₂ : ∀ v, v.length ≤ r - d + n → c₁.2.1 v = c₂.2.1 v) :
    GenWetPred r d n c₁ w ↔ GenWetPred r d n c₂ w := by
  refine exists_congr fun m ↦ and_congr_right fun hm ↦ and_congr_right fun _ ↦ ?_
  simp only [Finset.mem_range] at hm
  have hlen : (List.replicate (r - d + m) 0).length + (w.drop m).length = r - d + n := by
    simp only [List.length_replicate, List.length_drop, hw]; omega
  exact downwardOpenFrom_congr_of_length (fun v hv ↦ h₁ v (hlen ▸ hv))
    (fun v hv ↦ h₂ v (hlen ▸ hv))

private lemma genWetPred_mk_false (r d n : ℕ) (c : BidirGWConfig) (w : List ℕ) :
    GenWetPred r d n (c.1, c.2.1, fun _ ↦ false) w ↔ GenWetPred r d n c w :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    downwardOpenFrom_congr_of_length (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma replicate_take_sub_eq (r k : ℕ) :
    (List.replicate r 0).take ((List.replicate r 0).length - k) = List.replicate (r - k) 0 := by
  simp [List.take_replicate]

private lemma mem_highestWetGenFinset_replicate_iff {c : BidirGWConfig} {r d n : ℕ}
    (hx : List.replicate r 0 ∈ ulamHarrisAliveSet c.1)
    (hD : highestWetDist c (List.replicate r 0) = d) {w : List ℕ} (hw : w.length = n) :
    w ∈ highestWetGenFinset c (List.replicate r 0) n ↔ GenWetPred r d n c w := by
  have hdr : d ≤ r :=
    hD ▸ (highestWetDist_le_length c (List.replicate r 0)).trans_eq List.length_replicate
  rw [mem_highestWetGenFinset_iff hx, hD, replicate_take_sub_eq]
  refine ⟨fun ⟨_, hreach⟩ ↦ ?_, fun ⟨m, hm, hpref, hd⟩ ↦ ⟨hw, ?_⟩⟩
  · rcases (bidirReachable_iff_ancestor_down hx).mp hreach with ⟨k, hk, hup, w', heq, hd⟩
    simp only [List.length_replicate] at hk
    have hkd : k ≤ d := hD ▸ (upwardOpen_iff_le_highestWetDist (by simpa using hk)).mp hup
    rw [replicate_take_sub_eq] at heq hd
    have hsplit : List.replicate (r - k) 0 =
        List.replicate (r - d) 0 ++ List.replicate (d - k) 0 := by
      rw [← List.replicate_add]; congr 1; omega
    rw [hsplit, List.append_assoc] at heq
    have hw_eq := List.append_cancel_left heq
    have hmk : d - k ≤ min d n := by
      have hlen := congrArg List.length hw_eq
      simp only [hw, List.length_append, List.length_replicate] at hlen; omega
    refine ⟨d - k, Finset.mem_range.mpr (Nat.lt_succ_of_le hmk), ?_, ?_⟩
    · rw [hw_eq]; exact List.prefix_append _ _
    · have hdrop : w.drop (d - k) = w' := by rw [hw_eq]; simp
      rw [hdrop, show r - d + (d - k) = r - k by omega]; exact hd
  · simp only [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hm
    rcases hpref with ⟨w', hw_eq⟩
    have hdrop : w.drop m = w' := by rw [← hw_eq]; simp
    rw [hdrop] at hd
    refine (bidirReachable_iff_ancestor_down hx).mpr ⟨d - m, by simp; omega, ?_, w', ?_, ?_⟩
    · exact (upwardOpen_iff_le_highestWetDist (by simp; omega)).mpr (by rw [hD]; omega)
    · rw [replicate_take_sub_eq, show r - (d - m) = r - d + m by omega,
        show r - d + m = (r - d) + m by omega, List.replicate_add, List.append_assoc, ← hw_eq]
    · rw [replicate_take_sub_eq, show r - (d - m) = r - d + m by omega]; exact hd

private lemma highestWetGenSize_replicate_zero_eq_one {c : BidirGWConfig} {r : ℕ}
    (hx : List.replicate r 0 ∈ ulamHarrisAliveSet c.1) :
    highestWetGenSize c (List.replicate r 0) 0 = 1 := by
  have hfin : highestWetGenFinset c (List.replicate r 0) 0 = {[]} := by
    ext w
    cases w with
    | nil => rw [mem_highestWetGenFinset_replicate_iff hx rfl List.length_nil]; simp [GenWetPred]
    | cons a w' => rw [mem_highestWetGenFinset_iff hx]; simp
  rw [highestWetGenSize_def, hfin, Finset.card_singleton]

private def activeGenFinset (c : BidirGWConfig) (r n : ℕ)
    (hx : List.replicate r 0 ∈ ulamHarrisAliveSet c.1) :
    Finset {w : List ℕ // w.length = n} :=
  (highestWetGenFinset c (List.replicate r 0) n).attach.map
    ({ toFun := fun w ↦ ⟨w.1, ((mem_highestWetGenFinset_iff hx).mp w.2).1⟩
       inj' := fun _ _ h ↦ Subtype.ext
         (congrArg (Subtype.val : {w : List ℕ // w.length = n} → List ℕ) h) } :
      {w : List ℕ // w ∈ highestWetGenFinset c (List.replicate r 0) n} ↪
        {w : List ℕ // w.length = n})

private lemma sum_activeGenFinset {α : Type*} [AddCommMonoid α] (c : BidirGWConfig) (r n : ℕ)
    (hx : List.replicate r 0 ∈ ulamHarrisAliveSet c.1) (g : List ℕ → α) :
    ∑ w ∈ activeGenFinset c r n hx, g w.1 =
      ∑ w ∈ highestWetGenFinset c (List.replicate r 0) n, g w := by
  rw [activeGenFinset, Finset.sum_map]
  exact Finset.sum_attach (highestWetGenFinset c (List.replicate r 0) n) g

private lemma mem_activeGenFinset_iff {c : BidirGWConfig} {r n : ℕ}
    (hx : List.replicate r 0 ∈ ulamHarrisAliveSet c.1) (w : {w : List ℕ // w.length = n}) :
    w ∈ activeGenFinset c r n hx ↔ w.1 ∈ highestWetGenFinset c (List.replicate r 0) n := by
  dsimp only [activeGenFinset]; rw [Finset.mem_map]
  simp only [Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ congrArg Subtype.val heq ▸ hu, fun hw ↦ ⟨w.1, hw, rfl⟩⟩

private lemma snoc_mem_highestWetGenFinset_replicate_iff {c : BidirGWConfig} {r d n : ℕ}
    (hx : List.replicate r 0 ∈ ulamHarrisAliveSet c.1)
    (hD : highestWetDist c (List.replicate r 0) = d) {w : List ℕ} (hw : w.length = n) (i : ℕ) :
    w ++ [i] ∈ highestWetGenFinset c (List.replicate r 0) (n + 1) ↔
      w ∈ highestWetGenFinset c (List.replicate r 0) n ∧
        ((n < d ∧ w = List.replicate n 0 ∧ i = 0) ∨
          (i < c.1 (List.replicate (r - d) 0 ++ w) ∧
            c.2.1 (List.replicate (r - d) 0 ++ w ++ [i]) = true)) := by
  have hdr : d ≤ r :=
    hD ▸ (highestWetDist_le_length c (List.replicate r 0)).trans_eq List.length_replicate
  rw [mem_highestWetGenFinset_iff hx, mem_highestWetGenFinset_iff hx, hD, replicate_take_sub_eq]
  simp only [List.length_append, List.length_singleton, hw, true_and]
  let u₀ := List.replicate (r - d) 0
  change u₀ ++ (w ++ [i]) ∈ wetCluster c (List.replicate r 0) ↔
    u₀ ++ w ∈ wetCluster c (List.replicate r 0) ∧ _
  refine ⟨fun hreach ↦ ?_, fun ⟨hreach, hstep⟩ ↦ ?_⟩
  · rcases (bidirReachable_iff_ancestor_down hx).mp hreach with ⟨k, hk, hup, w', heq, hd⟩
    simp only [List.length_replicate] at hk
    have hkd : k ≤ d := hD ▸ (upwardOpen_iff_le_highestWetDist (by simpa using hk)).mp hup
    rw [replicate_take_sub_eq] at heq hd
    cases w' using List.reverseRecOn with
    | nil =>
      rw [List.append_nil, ← List.append_assoc u₀ w [i]] at heq
      have hlen := congrArg List.length heq
      simp only [u₀, List.length_append, List.length_replicate, List.length_singleton, hw] at hlen
      have hnd : n < d := by omega
      have hkeq : k = d - (n + 1) := by omega
      have hrep_split : List.replicate (r - k) 0 = List.replicate (r - d + n) 0 ++ [0] := by
        rw [show r - k = (r - d + n) + 1 by omega, List.replicate_succ']
      rw [hrep_split] at heq
      rcases List.append_inj heq (by simp [u₀, hw]) with ⟨hw_eq, hi_eq⟩
      have hw_rep : w = List.replicate n 0 := by
        have hrep_n : List.replicate (r - d + n) 0 = u₀ ++ List.replicate n 0 := by
          dsimp [u₀]; rw [← List.replicate_add]
        rw [hrep_n] at hw_eq; exact List.append_cancel_left hw_eq
      refine ⟨?_, Or.inl ⟨hnd, hw_rep, List.singleton_inj.mp hi_eq⟩⟩
      refine (bidirReachable_iff_ancestor_down hx).mpr ⟨d - n, by simp; omega, ?_, [], ?_, trivial⟩
      · exact (upwardOpen_iff_le_highestWetDist (by simp; omega)).mpr (by rw [hD]; omega)
      · rw [replicate_take_sub_eq, List.append_nil, show r - (d - n) = r - d + n by omega, hw_eq]
    | append_singleton w'' j =>
      rw [← List.append_assoc u₀ w [i],
        ← List.append_assoc (List.replicate (r - k) 0) w'' [j]] at heq
      have hlen_s : (u₀ ++ w).length = (List.replicate (r - k) 0 ++ w'').length := by
        have hlen := congrArg List.length heq
        simp only [List.length_append, List.length_singleton] at hlen ⊢
        exact Nat.succ_inj.mp hlen
      rcases List.append_inj heq hlen_s with ⟨hw_eq, hj_eq⟩
      obtain rfl := List.singleton_inj.mp hj_eq
      rcases (downwardOpenFrom_append_iff c _ w'' [i]).mp hd with ⟨hd₁, hd₂⟩
      rw [← hw_eq] at hd₂; simp only [downwardOpenFrom_cons, downwardOpenFrom_nil, and_true] at hd₂
      refine ⟨?_, Or.inr hd₂⟩
      refine (bidirReachable_iff_ancestor_down hx).mpr ⟨k, by simp; omega, hup, w'', ?_, ?_⟩
      · rw [replicate_take_sub_eq]; exact hw_eq
      · rw [replicate_take_sub_eq]; exact hd₁
  · rcases hstep with ⟨hnd, rfl, rfl⟩ | ⟨hi, hopen⟩
    · refine (bidirReachable_iff_ancestor_down hx).mpr
        ⟨d - (n + 1), by simp; omega, ?_, [], ?_, trivial⟩
      · exact (upwardOpen_iff_le_highestWetDist (by simp; omega)).mpr (by rw [hD]; omega)
      · rw [replicate_take_sub_eq, List.append_nil, ← List.append_assoc,
          show r - (d - (n + 1)) = (r - d + n) + 1 by omega, List.replicate_succ']
        dsimp [u₀]; rw [← List.replicate_add]
    · have huwi_alive : (u₀ ++ w) ++ [i] ∈ ulamHarrisAliveSet c.1 :=
        mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨mem_wetCluster_subset_alive hx hreach, hi⟩
      rw [← List.append_assoc]; exact hreach.tail (Or.inl ⟨i, rfl, huwi_alive, hopen⟩)

private def childCount (v : List ℕ) (c : BidirGWConfig) : ℝ :=
  ∑ i ∈ Finset.range (c.1 v), if c.2.1 (v ++ [i]) = true then 1 else 0

private def childCountIcoOne (v : List ℕ) (c : BidirGWConfig) : ℝ :=
  ∑ i ∈ Finset.Ico 1 (c.1 v), if c.2.1 (v ++ [i]) = true then 1 else 0

private lemma one_add_childCountIcoOne_eq {v : List ℕ} {c : BidirGWConfig} (hv : 0 < c.1 v) :
    1 + childCountIcoOne v c =
      (if c.2.1 (v ++ [0]) = true then (0 : ℝ) else 1) +
        ∑ i ∈ Finset.range (c.1 v), if c.2.1 (v ++ [i]) = true then 1 else 0 := by
  have hrange : Finset.range (c.1 v) = insert 0 (Finset.Ico 1 (c.1 v)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp)]; dsimp [childCountIcoOne]; split_ifs <;> ring

private lemma highestWetGenSize_replicate_succ_eq {c : BidirGWConfig} {r d n : ℕ}
    (hx : List.replicate r 0 ∈ ulamHarrisAliveSet c.1)
    (hD : highestWetDist c (List.replicate r 0) = d) :
    (highestWetGenSize c (List.replicate r 0) (n + 1) : ℝ) =
      if n < d then
        1 + childCountIcoOne (List.replicate (r - d) 0 ++ List.replicate n 0) c +
          ∑' w : {w : List ℕ // w.length = n},
            if w = ⟨List.replicate n 0, List.length_replicate⟩ then 0
            else {c | GenWetPred r d n c w.1}.indicator
              (childCount (List.replicate (r - d) 0 ++ w.1)) c
      else
        ∑' w : {w : List ℕ // w.length = n},
          {c | GenWetPred r d n c w.1}.indicator
            (childCount (List.replicate (r - d) 0 ++ w.1)) c := by
  classical
  have hdr : d ≤ r :=
    hD ▸ (highestWetDist_le_length c (List.replicate r 0)).trans_eq List.length_replicate
  let childSet : List ℕ → Finset ℕ := fun w ↦
    let v := List.replicate (r - d) 0 ++ w
    let openSet := (Finset.range (c.1 v)).filter (fun i ↦ c.2.1 (v ++ [i]) = true)
    if n < d ∧ w = List.replicate n 0 then insert 0 openSet else openSet
  have hunion : highestWetGenFinset c (List.replicate r 0) (n + 1) =
      (highestWetGenFinset c (List.replicate r 0) n).biUnion fun w ↦
        (childSet w).image (fun i ↦ w ++ [i]) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_image]; refine ⟨fun hu ↦ ?_, ?_⟩
    · have hlen : u.length = n + 1 := ((mem_highestWetGenFinset_iff hx).mp hu).1
      have hne : u ≠ [] := mt List.length_eq_zero_iff.mpr (by omega)
      have hu_eq : u = u.dropLast ++ [u.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hdrop_len : u.dropLast.length = n := by
        rw [hu_eq, List.length_append, List.length_singleton] at hlen; omega
      rw [hu_eq] at hu
      rcases (snoc_mem_highestWetGenFinset_replicate_iff hx hD hdrop_len (u.getLast hne)).mp hu with
        ⟨hdrop_mem, hcond⟩
      refine ⟨u.dropLast, hdrop_mem, u.getLast hne, ?_, hu_eq.symm⟩
      dsimp only [childSet]; split_ifs with hsp
      · rcases hcond with ⟨_, _, hi0⟩ | ⟨hi, hopen⟩
        · simp [hi0]
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hopen⟩)
      · rcases hcond with hsp' | ⟨hi, hopen⟩
        · exact (hsp ⟨hsp'.1, hsp'.2.1⟩).elim
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hopen⟩
    · rintro ⟨w, hw_mem, i, hi_mem, rfl⟩
      have hw_len : w.length = n := ((mem_highestWetGenFinset_iff hx).mp hw_mem).1
      refine (snoc_mem_highestWetGenFinset_replicate_iff hx hD hw_len i).mpr ⟨hw_mem, ?_⟩
      dsimp only [childSet] at hi_mem; split_ifs at hi_mem with hsp
      · rcases Finset.mem_insert.mp hi_mem with rfl | hi_filt
        · exact Or.inl ⟨hsp.1, hsp.2, rfl⟩
        · rcases Finset.mem_filter.mp hi_filt with ⟨hi_lt, hopen⟩
          exact Or.inr ⟨Finset.mem_range.mp hi_lt, hopen⟩
      · rcases Finset.mem_filter.mp hi_mem with ⟨hi_lt, hopen⟩
        exact Or.inr ⟨Finset.mem_range.mp hi_lt, hopen⟩
  have hcard_nat : highestWetGenSize c (List.replicate r 0) (n + 1) =
      ∑ w ∈ highestWetGenFinset c (List.replicate r 0) n, (childSet w).card := by
    rw [highestWetGenSize_def, hunion, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun w _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
        List.singleton_inj.mp (List.append_cancel_left h)
    · intro w₁ _ w₂ _ hw12; refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hw12 ?_
      simp only [Finset.mem_image] at hu₁ hu₂
      rcases hu₁ with ⟨i₁, _, rfl⟩; rcases hu₂ with ⟨i₂, _, heq⟩
      exact (List.append_inj_left' heq (by simp)).symm
  have hnot_F : ∀ w : {w : List ℕ // w.length = n},
      w ∉ activeGenFinset c r n hx → ¬ GenWetPred r d n c w.1 := fun w hw_not hpred ↦
    hw_not ((mem_activeGenFinset_iff hx w).mpr
      ((mem_highestWetGenFinset_replicate_iff hx hD w.2).mpr hpred))
  have htsum_eq : (∑ w ∈ highestWetGenFinset c (List.replicate r 0) n, ((childSet w).card : ℝ)) =
      ∑' w : {w : List ℕ // w.length = n},
        {c | GenWetPred r d n c w.1}.indicator (fun _ ↦ ((childSet w.1).card : ℝ)) c := by
    have hts : (∑' w : {w : List ℕ // w.length = n},
        {c | GenWetPred r d n c w.1}.indicator (fun _ ↦ ((childSet w.1).card : ℝ)) c) =
        ∑ w ∈ activeGenFinset c r n hx,
          {c | GenWetPred r d n c w.1}.indicator (fun _ ↦ ((childSet w.1).card : ℝ)) c :=
      tsum_eq_sum fun w hw_not ↦ by simp [hnot_F w hw_not]
    rw [hts, sum_activeGenFinset c r n hx
      (fun u : List ℕ ↦ {c | GenWetPred r d n c u}.indicator (fun _ ↦ ((childSet u).card : ℝ)) c)]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hpred : GenWetPred r d n c w :=
      (mem_highestWetGenFinset_replicate_iff hx hD
        ((mem_highestWetGenFinset_iff hx).mp hw).1).mp hw
    simp [hpred]
  have hcard_other : ∀ w : {w : List ℕ // w.length = n},
      ¬ (n < d ∧ w.1 = List.replicate n 0) →
      ((childSet w.1).card : ℝ) = childCount (List.replicate (r - d) 0 ++ w.1) c := fun w hnot ↦ by
    simp only [childSet, hnot, ↓reduceIte, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, childCount]
  rw [hcard_nat, Nat.cast_sum, htsum_eq]
  split_ifs with hnd
  · let w₀ : {w : List ℕ // w.length = n} := ⟨List.replicate n 0, List.length_replicate⟩
    have hw₀_pred : GenWetPred r d n c w₀.1 :=
      ⟨n, Finset.mem_range.mpr (by omega), List.prefix_refl _, by simp [w₀]⟩
    let term : {w : List ℕ // w.length = n} → ℝ := fun w ↦
      {c | GenWetPred r d n c w.1}.indicator (fun _ ↦ ((childSet w.1).card : ℝ)) c
    have hsum_split : (∑' w, term w) = term w₀ + ∑' w, if w = w₀ then 0 else term w := by
      have hdec : term = fun w ↦
          (if w = w₀ then term w₀ else 0) + (if w = w₀ then 0 else term w) := by
        funext w; by_cases hw : w = w₀ <;> simp [hw]
      nth_rw 1 [hdec]
      rw [(summable_of_ne_finset_zero (s := {w₀}) fun w hw ↦
          ite_eq_right_iff.mpr fun heq ↦ absurd (Finset.mem_singleton.mpr heq) hw).tsum_add
        (summable_of_ne_finset_zero (s := activeGenFinset c r n hx) fun w hw_not ↦ by
          by_cases hw : w = w₀ <;> simp [term, hw, hnot_F w hw_not]),
        tsum_eq_single w₀ (fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hw),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hsum_split]
    dsimp only [term]
    rw [Set.indicator_of_mem hw₀_pred]
    have hv₀_pos : 0 < c.1 (List.replicate (r - d) 0 ++ List.replicate n 0) := by
      have hpref :
          List.replicate (r - d) 0 ++ List.replicate n 0 ++ [0] <+: List.replicate r 0 := by
        rw [← List.replicate_add, ← List.replicate_succ']
        exact ⟨List.replicate (r - (r - d + n + 1)) 0, by rw [← List.replicate_add]; congr 1; omega⟩
      exact (mem_ulamHarrisAliveSet_snoc_iff.mp (mem_ulamHarrisAliveSet_of_prefix hpref hx)).2
    have hsp_card : ((childSet w₀.1).card : ℝ) =
        1 + childCountIcoOne (List.replicate (r - d) 0 ++ List.replicate n 0) c := by
      dsimp only [childSet, w₀]
      simp only [hnd, and_self, ↓reduceIte]
      rw [one_add_childCountIcoOne_eq hv₀_pos]
      by_cases h0 : 0 ∈ (Finset.range (c.1 (List.replicate (r - d) 0 ++ List.replicate n 0))).filter
          (fun i ↦ c.2.1 (List.replicate (r - d) 0 ++ List.replicate n 0 ++ [i]) = true)
      · have hopen0 : c.2.1 (List.replicate (r - d) 0 ++ List.replicate n 0 ++ [0]) = true :=
          (Finset.mem_filter.mp h0).2
        rw [Finset.insert_eq_of_mem h0, Finset.card_filter]; simp at hopen0
        simp [hopen0]
      · have hopen0 :
            c.2.1 (List.replicate (r - d) 0 ++ List.replicate n 0 ++ [0]) ≠ true := fun ht ↦
          h0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv₀_pos, ht⟩)
        rw [Finset.card_insert_of_notMem h0, Finset.card_filter, Nat.cast_add, Nat.cast_one,
          add_comm]
        simp at hopen0; simp [hopen0]
    rw [hsp_card]
    congr 1
    refine tsum_congr fun w ↦ ?_
    by_cases hw : w = w₀
    · subst hw; simp [w₀]
    · have hnot : ¬ (n < d ∧ w.1 = List.replicate n 0) := fun h ↦ hw (Subtype.ext h.2)
      by_cases hp : GenWetPred r d n c w.1
      · simp only [Set.mem_ofPred_eq, hp, Set.indicator_of_mem, hcard_other w hnot]; rfl
      · simp only [Set.mem_ofPred_eq, hp, not_false_eq_true, Set.indicator_of_notMem]; rfl
  · refine tsum_congr fun w ↦ ?_
    have hnot : ¬ (n < d ∧ w.1 = List.replicate n 0) := fun h ↦ hnd h.1
    by_cases hp : GenWetPred r d n c w.1
    · simp only [Set.mem_ofPred_eq, hp, Set.indicator_of_mem, hcard_other w hnot]
    · simp only [Set.mem_ofPred_eq, hp, not_false_eq_true, Set.indicator_of_notMem]

end DeterministicGenRecursion

/-! ### 3. Independence factorization and Lemma 9 (`\label{lem:decay}`) -/
section Lemma9ExpectationRecursion

private lemma measurable_childSum (s : ℕ → Finset ℕ) (v : List ℕ) :
    Measurable fun c : BidirGWConfig ↦
      ∑ i ∈ s (c.1 v), if c.2.1 (v ++ [i]) = true then (1 : ℝ) else 0 :=
  (measurable_from_prod_countable_left (f := fun p : BidirGWConfig × ℕ ↦
    ∑ i ∈ s p.2, if p.1.2.1 (v ++ [i]) = true then (1 : ℝ) else 0) fun k ↦
      Finset.measurable_sum (s k) fun i _ ↦ Measurable.ite
        ((measurableSet_singleton true).preimage
          ((measurable_pi_apply (v ++ [i])).comp (measurable_fst.comp measurable_snd)))
        measurable_const measurable_const).comp
    (measurable_id.prodMk ((measurable_pi_apply v).comp measurable_fst))

private lemma measurable_childCount (v : List ℕ) : Measurable (childCount v) :=
  measurable_childSum Finset.range v
private lemma measurable_childCountIcoOne (v : List ℕ) : Measurable (childCountIcoOne v) :=
  measurable_childSum (Finset.Ico 1) v

private lemma integrable_fst_eval_prod {β : Type*} [MeasurableSpace β]
    {P₂ : Measure β} [IsProbabilityMeasure P₂]
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (v : List ℕ) :
    Integrable (fun z : (List ℕ → ℕ) × β ↦ (z.1 v : ℝ)) ((gwTreeMeasure μ).prod P₂) := by
  have hcomp : (fun z : (List ℕ → ℕ) × β ↦ z.1 v) = (fun ω₁ : List ℕ → ℕ ↦ ω₁ v) ∘ Prod.fst := rfl
  have hmap : ((gwTreeMeasure μ).prod P₂).map (fun z : (List ℕ → ℕ) × β ↦ z.1 v) = μ := by
    rw [hcomp, ← Measure.map_map (measurable_pi_apply v) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, gwTreeMeasure_map_eval]
  rw [← hmap] at hint
  exact (integrable_map_measure (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable
    ((measurable_pi_apply v).comp measurable_fst).aemeasurable).mp hint

private lemma integrable_childSum_le_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {eval : Ω → ℕ} (hf_meas : Measurable f)
    (heval_int : Integrable (fun ω ↦ (eval ω : ℝ)) P)
    (hnn : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ (eval ω : ℝ)) :
    Integrable f P :=
  heval_int.mono' hf_meas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hnn ω)]; exact hle ω)

private lemma integrable_childCount (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (p q : ℝ) (v : List ℕ) :
    Integrable (childCount v) (bidirGWMeasure μ p q) :=
  integrable_childSum_le_eval (measurable_childCount v) (integrable_fst_eval_prod μ hint v)
    (fun c ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    (fun c ↦ (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
      split_ifs <;> norm_num).trans_eq (by simp))

private lemma integrable_childCountIcoOne (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (p q : ℝ) (v : List ℕ) :
    Integrable (childCountIcoOne v) (bidirGWMeasure μ p q) :=
  integrable_childSum_le_eval (measurable_childCountIcoOne v) (integrable_fst_eval_prod μ hint v)
    (fun c ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    (fun c ↦ (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
      split_ifs <;> norm_num).trans (by simp))

private lemma integral_bernoulli_childSum (p : unitInterval) (v : List ℕ) (S : Finset ℕ) :
    ∫ ω₂ : List ℕ → Bool,
      (∑ i ∈ S, if ω₂ (v ++ [i]) = true then (1 : ℝ) else 0)
      ∂bernoulliHomMeasure (List ℕ) p = (S.card : ℝ) * (p : ℝ) := by
  have hmeas_i : ∀ i : ℕ, MeasurableSet {ω₂ : List ℕ → Bool | ω₂ (v ++ [i]) = true} := fun i ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply (v ++ [i]))
  let fi : ℕ → (List ℕ → Bool) → ℝ := fun i ω₂ ↦ if ω₂ (v ++ [i]) = true then 1 else 0
  have hfi_eq : ∀ i, fi i = {ω₂ : List ℕ → Bool | ω₂ (v ++ [i]) = true}.indicator 1 := fun i ↦ by
    ext ω₂; dsimp only [fi]; by_cases h : ω₂ (v ++ [i]) = true <;> simp [h]
  have hfi_int : ∀ i ∈ S, Integrable (fi i) (bernoulliHomMeasure (List ℕ) p) := fun i _ ↦
    hfi_eq i ▸ (integrable_const (1 : ℝ)).indicator (hmeas_i i)
  rw [integral_finset_sum_fn S hfi_int]
  have hterm : ∀ i ∈ S,
      ∫ ω₂ : List ℕ → Bool, fi i ω₂ ∂bernoulliHomMeasure (List ℕ) p = (p : ℝ) := by
    intro i _
    have h1 : (∫ ω₂ : List ℕ → Bool,
        {ω₂ : List ℕ → Bool | ω₂ (v ++ [i]) = true}.indicator (1 : (List ℕ → Bool) → ℝ) ω₂
        ∂bernoulliHomMeasure (List ℕ) p) =
        (bernoulliHomMeasure (List ℕ) p).real {ω₂ : List ℕ → Bool | ω₂ (v ++ [i]) = true} :=
      integral_indicator_one (hmeas_i i)
    rw [hfi_eq i, h1, bernoulliHomMeasure_def]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private lemma integral_indicator_mul_childCount (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℝ)
    (v : List ℕ) (T₁₂ : Set ((List ℕ → ℕ) × (List ℕ → Bool))) (hT₁₂_meas : MeasurableSet T₁₂)
    (hT₁₂_inv : ∀ z₁ z₂, (∀ u, u.length < v.length → z₁.1 u = z₂.1 u) →
      (∀ u', u'.length ≤ v.length → z₁.2 u' = z₂.2 u') → (z₁ ∈ T₁₂ ↔ z₂ ∈ T₁₂))
    (E₃ : Set (List ℕ → Bool)) (_hE₃_meas : MeasurableSet E₃) :
    ∫ c : BidirGWConfig,
      (T₁₂ ×ˢ E₃).indicator (fun _ ↦ (1 : ℝ)) ((c.1, c.2.1), c.2.2) * childCount v c
      ∂bidirGWMeasure μ p q =
      (offspringMean μ * p) *
        ∫ c : BidirGWConfig, (T₁₂ ×ˢ E₃).indicator (fun _ ↦ (1 : ℝ)) ((c.1, c.2.1), c.2.2)
          ∂bidirGWMeasure μ p q := by
  let P₁ := gwTreeMeasure μ
  let P₂ := bernoulliHomMeasure (List ℕ) (clampUnit p)
  let P₃ := bernoulliHomMeasure (List ℕ) (clampUnit q)
  let cc₁₂ : (List ℕ → ℕ) × (List ℕ → Bool) → ℝ := fun z ↦
    ∑ i ∈ Finset.range (z.1 v), if z.2 (v ++ [i]) = true then 1 else 0
  have hprod_split : ∀ (g : (List ℕ → ℕ) × (List ℕ → Bool) → ℝ),
      ∫ c : BidirGWConfig,
        (T₁₂ ×ˢ E₃).indicator (fun _ ↦ (1 : ℝ)) ((c.1, c.2.1), c.2.2) * g (c.1, c.2.1)
        ∂bidirGWMeasure μ p q =
      (∫ z, T₁₂.indicator (fun _ ↦ (1 : ℝ)) z * g z ∂(P₁.prod P₂)) *
        ∫ ω₃, E₃.indicator (fun _ ↦ (1 : ℝ)) ω₃ ∂P₃ := by
    intro g
    have hrew : (fun c : BidirGWConfig ↦
        (T₁₂ ×ˢ E₃).indicator (fun _ ↦ (1 : ℝ)) ((c.1, c.2.1), c.2.2) * g (c.1, c.2.1)) =
        fun c ↦ (T₁₂.indicator (fun _ ↦ (1 : ℝ)) (c.1, c.2.1) * g (c.1, c.2.1)) *
          E₃.indicator (fun _ ↦ (1 : ℝ)) c.2.2 := by
      funext c; by_cases h12 : (c.1, c.2.1) ∈ T₁₂ <;> by_cases h3 : c.2.2 ∈ E₃ <;>
        simp [Set.mem_prod, h12, h3]
    rw [hrew, bidirGWMeasure_def,
      ← (MeasureTheory.measurePreserving_prodAssoc P₁ P₂ P₃).integral_comp'
        (fun c : BidirGWConfig ↦
          (T₁₂.indicator (fun _ ↦ (1 : ℝ)) (c.1, c.2.1) * g (c.1, c.2.1)) *
            E₃.indicator (fun _ ↦ (1 : ℝ)) c.2.2)]
    exact integral_prod_mul (f := fun z ↦ T₁₂.indicator (fun _ ↦ (1 : ℝ)) z * g z)
      (g := fun ω₃ ↦ E₃.indicator (fun _ ↦ (1 : ℝ)) ω₃)
  change ∫ c : BidirGWConfig,
    (T₁₂ ×ˢ E₃).indicator (fun _ ↦ (1 : ℝ)) ((c.1, c.2.1), c.2.2) * cc₁₂ (c.1, c.2.1)
    ∂bidirGWMeasure μ p q = _
  have h1 := hprod_split (fun _ ↦ 1); simp only [mul_one] at h1
  rw [hprod_split cc₁₂, h1, ← mul_assoc]; congr 1
  have hcc₁₂_meas : Measurable cc₁₂ :=
    (measurable_childCount v).comp (measurable_fst.prodMk
      (measurable_snd.prodMk (measurable_const (a := fun _ : List ℕ ↦ false))))
  have hcc₁₂_int : Integrable cc₁₂ (P₁.prod P₂) :=
    integrable_childSum_le_eval hcc₁₂_meas (integrable_fst_eval_prod μ hint v)
      (fun z ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      (fun z ↦ (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
        split_ifs <;> norm_num).trans_eq (by simp))
  have hint_prod_left : Integrable (fun z ↦ T₁₂.indicator (fun _ ↦ (1 : ℝ)) z * cc₁₂ z)
      (P₁.prod P₂) := by
    refine hcc₁₂_int.mono'
      ((Measurable.indicator measurable_const hT₁₂_meas).mul hcc₁₂_meas).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have hnn : 0 ≤ cc₁₂ z := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    by_cases hz : z ∈ T₁₂ <;> simp [hz, hnn, Real.norm_of_nonneg hnn]
  rw [integral_prod _ hint_prod_left]
  let S₂ : Set (List ℕ) := {u' | u'.length ≤ v.length}
  have hinner : ∀ ω₁ : List ℕ → ℕ,
      (∫ ω₂, T₁₂.indicator (fun _ ↦ (1 : ℝ)) (ω₁, ω₂) * cc₁₂ (ω₁, ω₂) ∂P₂) =
        (∫ ω₂, T₁₂.indicator (fun _ ↦ (1 : ℝ)) (ω₁, ω₂) ∂P₂) * ((ω₁ v : ℝ) * p) := by
    intro ω₁
    let g₁ : (S₂ → Bool) → ℝ := fun r₂ ↦
      T₁₂.indicator (fun _ ↦ (1 : ℝ)) (ω₁, fun u' ↦ if hu' : u' ∈ S₂ then r₂ ⟨u', hu'⟩ else false)
    let g₂ : ((S₂ᶜ : Set (List ℕ)) → Bool) → ℝ := fun r₂ ↦
      ∑ i ∈ Finset.range (ω₁ v), if r₂ ⟨v ++ [i], by simp [S₂]⟩ = true then 1 else 0
    have hg₁_meas : Measurable g₁ := (Measurable.indicator measurable_const hT₁₂_meas).comp
      (measurable_const.prodMk (measurable_pi_iff.mpr fun u' ↦ by
        by_cases hu' : u' ∈ S₂
        · simp only [hu', ↓reduceDIte]; exact measurable_pi_apply _
        · simp only [hu', ↓reduceDIte]; exact measurable_const))
    have hg₂_meas : Measurable g₂ :=
      Finset.measurable_sum (Finset.range (ω₁ v)) fun i _ ↦ Measurable.ite
        ((measurableSet_singleton true).preimage
          (measurable_pi_apply (⟨v ++ [i], by simp [S₂]⟩ : (S₂ᶜ : Set (List ℕ)))))
        measurable_const measurable_const
    have hf₁_eq : (fun ω₂ ↦ T₁₂.indicator (fun _ ↦ (1 : ℝ)) (ω₁, ω₂)) = g₁ ∘ S₂.domRestrict := by
      funext ω₂; dsimp only [g₁, Function.comp_apply]
      have hiff : (ω₁, ω₂) ∈ T₁₂ ↔
          (ω₁, fun u' ↦ if hu' : u' ∈ S₂ then S₂.domRestrict ω₂ ⟨u', hu'⟩ else false) ∈ T₁₂ :=
        hT₁₂_inv _ _ (fun _ _ ↦ rfl) fun u' hu' ↦ by simp [S₂, hu']
      by_cases hmem : (ω₁, ω₂) ∈ T₁₂
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem)]
    have hind₂ : IndepFun (fun ω₂ ↦ T₁₂.indicator (fun _ ↦ (1 : ℝ)) (ω₁, ω₂))
        (fun ω₂ ↦ cc₁₂ (ω₁, ω₂)) P₂ := by
      rw [hf₁_eq, show (fun ω₂ ↦ cc₁₂ (ω₁, ω₂)) = g₂ ∘ (S₂ᶜ : Set (List ℕ)).domRestrict from rfl]
      exact (indepFun_domRestrict_bernoulliProdMeasure _ disjoint_compl_right).comp
        hg₁_meas hg₂_meas
    have hmul₂ := hind₂.integral_mul_eq_mul_integral
      ((Measurable.indicator measurable_const hT₁₂_meas).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hcc₁₂_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul₂
    rw [hmul₂]; dsimp only [cc₁₂]
    rw [integral_bernoulli_childSum, Finset.card_range, coe_clampUnit_of_mem_Icc hp0 hp1]
  simp_rw [hinner]
  let F : (List ℕ → ℕ) → ℝ := fun ω₁ ↦ ∫ ω₂, T₁₂.indicator (fun _ ↦ (1 : ℝ)) (ω₁, ω₂) ∂P₂
  have hF_meas : Measurable F :=
    (Measurable.indicator measurable_const
      hT₁₂_meas).stronglyMeasurable.integral_prod_right'.measurable
  let S₁ : Set (List ℕ) := {u | u.length < v.length}
  let G₁ : (S₁ → ℕ) → ℝ := fun r₁ ↦ F (fun u ↦ if hu : u ∈ S₁ then r₁ ⟨u, hu⟩ else 0)
  let G₂ : (({v} : Set (List ℕ)) → ℕ) → ℝ := fun r₁ ↦ (r₁ ⟨v, rfl⟩ : ℝ) * p
  have hG₁_meas : Measurable G₁ := hF_meas.comp (measurable_pi_iff.mpr fun u ↦ by
    by_cases hu : u ∈ S₁
    · simp only [hu, ↓reduceDIte]; exact measurable_pi_apply _
    · simp only [hu, ↓reduceDIte]; exact measurable_const)
  have hG₂_meas : Measurable G₂ :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_pi_apply (⟨v, rfl⟩ : ({v} : Set (List ℕ))))).mul_const p
  have hF_eq : F = G₁ ∘ S₁.domRestrict := by
    funext ω₁; dsimp only [F, G₁, Function.comp_apply]; congr 1 with ω₂
    have hiff : (ω₁, ω₂) ∈ T₁₂ ↔
        ((fun u ↦ if hu : u ∈ S₁ then S₁.domRestrict ω₁ ⟨u, hu⟩ else 0), ω₂) ∈ T₁₂ :=
      hT₁₂_inv _ _ (fun u hu ↦ by simp [S₁, hu]) (fun _ _ ↦ rfl)
    by_cases hmem : (ω₁, ω₂) ∈ T₁₂
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem)]
  have hind₁ : IndepFun F (fun ω₁ : List ℕ → ℕ ↦ (ω₁ v : ℝ) * p) P₁ := by
    rw [hF_eq, show (fun ω₁ : List ℕ → ℕ ↦ (ω₁ v : ℝ) * p) = G₂ ∘ ({v} : Set (List ℕ)).domRestrict
      from rfl]
    exact (TauCeti.Probability.indepFun_domRestrict_infinitePi _
      (Set.disjoint_singleton_right.mpr (by simp [S₁]))).comp hG₁_meas hG₂_meas
  have hmap_eval : ∫ ω₁ : List ℕ → ℕ, (ω₁ v : ℝ) ∂gwTreeMeasure μ = offspringMean μ := by
    have h1 : ∫ ω₁ : List ℕ → ℕ, (ω₁ v : ℝ) ∂gwTreeMeasure μ =
        ∫ k : ℕ, (k : ℝ) ∂((gwTreeMeasure μ).map (fun ω₁ : List ℕ → ℕ ↦ ω₁ v)) :=
      (integral_map (measurable_pi_apply v).aemeasurable
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable).symm
    rw [h1, gwTreeMeasure_map_eval μ v, offspringMean_def]
  have hmean_v : ∫ ω₁ : List ℕ → ℕ, (ω₁ v : ℝ) * p ∂P₁ = offspringMean μ * p := by
    rw [integral_mul_const]; exact congrArg (· * p) hmap_eval
  have hmul₁ := hind₁.integral_mul_eq_mul_integral hF_meas.aestronglyMeasurable
    (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_pi_apply v)).mul_const p).aestronglyMeasurable
  simp only [Pi.mul_apply] at hmul₁
  rw [hmul₁, hmean_v, integral_prod _ ((integrable_const (1 : ℝ)).indicator hT₁₂_meas)]
  ring

private lemma integral_indicator_mul_childCountIcoOne (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (q : ℝ) (v : List ℕ) (E₃ : Set (List ℕ → Bool)) (hE₃_meas : MeasurableSet E₃) :
    ∫ c : BidirGWConfig,
      (Set.univ ×ˢ (Set.univ ×ˢ E₃)).indicator (fun _ ↦ (1 : ℝ)) c * childCountIcoOne v c
      ∂bidirGWMeasure μ p q =
      ((offspringMean μ - 1) * p) *
        (bernoulliHomMeasure (List ℕ) (clampUnit q)).real E₃ := by
  let P₁ := gwTreeMeasure μ
  let P₂ := bernoulliHomMeasure (List ℕ) (clampUnit p)
  let P₃ := bernoulliHomMeasure (List ℕ) (clampUnit q)
  have hrew : (fun c : BidirGWConfig ↦
      (Set.univ ×ˢ (Set.univ ×ˢ E₃)).indicator (fun _ ↦ (1 : ℝ)) c * childCountIcoOne v c) =
      fun c ↦ childCountIcoOne v (c.1, c.2.1, fun _ ↦ false) *
        E₃.indicator (fun _ ↦ (1 : ℝ)) c.2.2 := by
    funext c; by_cases h3 : c.2.2 ∈ E₃ <;> simp [childCountIcoOne, h3]
  have hE₃_int : ∫ ω₃, E₃.indicator (fun _ ↦ (1 : ℝ)) ω₃ ∂P₃ =
      (bernoulliHomMeasure (List ℕ) (clampUnit q)).real E₃ := integral_indicator_one hE₃_meas
  have hassoc : ∀ x : ((List ℕ → ℕ) × (List ℕ → Bool)) × (List ℕ → Bool),
      MeasurableEquiv.prodAssoc x = (x.1.1, (x.1.2, x.2)) := fun _ ↦ rfl
  rw [hrew, bidirGWMeasure_def,
    ← (MeasureTheory.measurePreserving_prodAssoc P₁ P₂ P₃).integral_comp'
      (fun c : BidirGWConfig ↦
        childCountIcoOne v (c.1, c.2.1, fun _ ↦ false) * E₃.indicator (fun _ ↦ (1 : ℝ)) c.2.2)]
  simp_rw [hassoc]
  rw [integral_prod_mul (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦
      childCountIcoOne v (z.1, z.2, fun _ ↦ false))
    (fun ω₃ : List ℕ → Bool ↦ E₃.indicator (fun _ ↦ (1 : ℝ)) ω₃), hE₃_int]
  congr 1
  have hcc_int : Integrable (fun z : (List ℕ → ℕ) × (List ℕ → Bool) ↦
      childCountIcoOne v (z.1, z.2, fun _ ↦ false)) (P₁.prod P₂) :=
    integrable_childSum_le_eval
      ((measurable_childCountIcoOne v).comp (measurable_fst.prodMk
        (measurable_snd.prodMk (measurable_const (a := fun _ : List ℕ ↦ false)))))
      (integrable_fst_eval_prod μ hint v)
      (fun z ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      (fun z ↦ (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
        split_ifs <;> norm_num).trans (by simp))
  rw [integral_prod _ hcc_int]
  dsimp only [P₂]
  simp_rw [childCountIcoOne, integral_bernoulli_childSum, Nat.card_Ico,
    coe_clampUnit_of_mem_Icc hp0 hp1]
  have hae_pos : ∀ᵐ ω₁ ∂P₁, 1 ≤ ω₁ v := by
    rw [ae_iff, show {ω₁ : List ℕ → ℕ | ¬ 1 ≤ ω₁ v} =
        (fun ω₁ : List ℕ → ℕ ↦ ω₁ v) ⁻¹' ({0} : Set ℕ) by ext ω₁; simp,
      ← Measure.map_apply (measurable_pi_apply v) (measurableSet_singleton 0),
      gwTreeMeasure_map_eval, hμ0]
  have hae_eq : (fun ω₁ : List ℕ → ℕ ↦ ((ω₁ v - 1 : ℕ) : ℝ) * p) =ᵐ[P₁]
      fun ω₁ : List ℕ → ℕ ↦ ((ω₁ v : ℝ) - 1) * p := by
    filter_upwards [hae_pos] with ω₁ hω₁; rw [Nat.cast_sub hω₁, Nat.cast_one]
  have hmap_v : P₁.map (fun ω₁ : List ℕ → ℕ ↦ ω₁ v) = μ := gwTreeMeasure_map_eval μ v
  have hint_v : Integrable (fun ω₁ : List ℕ → ℕ ↦ (ω₁ v : ℝ)) P₁ := by
    rw [← hmap_v] at hint
    exact (integrable_map_measure (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable
      (measurable_pi_apply v).aemeasurable).mp hint
  have hmap_eval : ∫ ω₁ : List ℕ → ℕ, (ω₁ v : ℝ) ∂P₁ = offspringMean μ := by
    have h1 : ∫ ω₁ : List ℕ → ℕ, (ω₁ v : ℝ) ∂P₁ =
        ∫ k : ℕ, (k : ℝ) ∂(P₁.map (fun ω₁ : List ℕ → ℕ ↦ ω₁ v)) :=
      (integral_map (measurable_pi_apply v).aemeasurable
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable).symm
    rw [h1, hmap_v, offspringMean_def]
  rw [integral_congr_ae hae_eq, integral_mul_const, integral_sub hint_v (integrable_const _),
    integral_const, probReal_univ, one_smul, hmap_eval]

/-- **Lemma 9 (`\label{lem:decay}`, base case $n = 0$)**: when $\mu(\{0\}) = 0$, the expected
number of wet vertices at generation $0$ from the highest wet vertex equals $1$. -/
theorem integral_highestWetGenSize_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (p q : ℝ) (r : ℕ) :
    ∫ c, (highestWetGenSize c (List.replicate r 0) 0 : ℝ) ∂bidirGWMeasure μ p q = 1 := by
  have hae : (fun c : BidirGWConfig ↦ (highestWetGenSize c (List.replicate r 0) 0 : ℝ)) =ᵐ[
      bidirGWMeasure μ p q] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_replicate_zero_mem_ulamHarrisAliveSet μ hμ0 p q r] with c hc
    exact_mod_cast highestWetGenSize_replicate_zero_eq_one hc
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma summable_integral_of_lintegral_tsum_ne_top {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ι → Ω → ℝ}
    (hf_int : ∀ i, Integrable (f i) P) (hf_nn : ∀ i ω, 0 ≤ f i ω)
    (hne : (∑' i, ∫⁻ ω, ‖f i ω‖ₑ ∂P) ≠ ⊤) :
    Summable fun i ↦ ∫ ω, f i ω ∂P := by
  have hnn : ∀ i, 0 ≤ ∫ ω, f i ω ∂P := fun i ↦ integral_nonneg (hf_nn i)
  have hnorm : (fun i ↦ ∫⁻ ω, ‖f i ω‖ₑ ∂P) = fun i ↦ ENNReal.ofReal (∫ ω, f i ω ∂P) :=
    funext fun i ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf_int i)]; congr 1
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ Real.norm_of_nonneg (hf_nn i ω))
  have hcoe : (fun i ↦ ENNReal.ofReal (∫ ω, f i ω ∂P)) =
      fun i ↦ ((NNReal.mk (∫ ω, f i ω ∂P) (hnn i)) : ℝ≥0∞) :=
    funext fun i ↦ ENNReal.ofReal_eq_coe_nnreal (hnn i)
  rw [hnorm, hcoe, ENNReal.tsum_coe_ne_top_iff_summable] at hne
  exact NNReal.summable_coe.mpr hne

private lemma integral_tsum_of_nonneg_summable {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Countable ι] {f : ι → Ω → ℝ}
    (hf_int : ∀ i, Integrable (f i) P) (hf_nn : ∀ i ω, 0 ≤ f i ω)
    (hsum : Summable fun i ↦ ∫ ω, f i ω ∂P) :
    ∫ ω, ∑' i, f i ω ∂P = ∑' i, ∫ ω, f i ω ∂P := by
  have hnorm : Summable fun i ↦ ∫ ω, ‖f i ω‖ ∂P := by
    convert hsum using 2 with i
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ Real.norm_of_nonneg (hf_nn i ω))
  exact (integral_tsum_of_summable_integral_norm hf_int hnorm).symm

private lemma integrable_and_integral_highestWetGenSize_step (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hμ0 : μ {0} = 0) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℝ) (r n : ℕ)
    (hint_n : Integrable (fun c : BidirGWConfig ↦ (highestWetGenSize c (List.replicate r 0) n : ℝ))
      (bidirGWMeasure μ p q)) :
    Integrable (fun c : BidirGWConfig ↦ (highestWetGenSize c (List.replicate r 0) (n + 1) : ℝ))
        (bidirGWMeasure μ p q) ∧
      ∫ c, (highestWetGenSize c (List.replicate r 0) (n + 1) : ℝ) ∂bidirGWMeasure μ p q =
        offspringMean μ * p *
          (∫ c, (highestWetGenSize c (List.replicate r 0) n : ℝ) ∂bidirGWMeasure μ p q) +
        (1 - p) * (bidirGWMeasure μ p q).real {c | n < highestWetDist c (List.replicate r 0)} := by
  let P := bidirGWMeasure μ p q
  let x := List.replicate r 0
  have hae_alive := ae_replicate_zero_mem_ulamHarrisAliveSet μ hμ0 p q r
  let E₃ : ℕ → Set (List ℕ → Bool) := fun d ↦
    {ω₃ | highestWetDist (fun _ ↦ 0, fun _ ↦ false, ω₃) x = d}
  have hE₃_meas : ∀ d : ℕ, MeasurableSet (E₃ d) := fun d ↦
    (measurableSet_singleton d).preimage ((measurable_highestWetDist x).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  let Ed : ℕ → Set BidirGWConfig := fun d ↦ Set.univ ×ˢ (Set.univ ×ˢ E₃ d)
  have hEd_iff : ∀ d c, c ∈ Ed d ↔ highestWetDist c x = d := fun d c ↦ by
    simp [Ed, E₃, highestWetDist_def]
  have hEd_meas : ∀ d : ℕ, MeasurableSet (Ed d) := fun d ↦
    MeasurableSet.univ.prod (MeasurableSet.univ.prod (hE₃_meas d))
  have hEd_real : ∀ d : ℕ, (bidirGWMeasure μ p q).real (Ed d) =
      (bernoulliHomMeasure (List ℕ) (clampUnit q)).real (E₃ d) := fun d ↦ by
    rw [measureReal_def, bidirGWMeasure_def, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, one_mul, one_mul, ← measureReal_def]
  have hpart_all : ∀ c : BidirGWConfig,
      ∑ d ∈ Finset.range (r + 1), (Ed d).indicator (fun _ ↦ (1 : ℝ)) c = 1 := by
    intro c
    have hd_mem : highestWetDist c x ∈ Finset.range (r + 1) := Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((highestWetDist_le_length c x).trans_eq List.length_replicate))
    rw [Finset.sum_eq_single (highestWetDist c x)]
    · exact Set.indicator_of_mem ((hEd_iff _ _).mpr rfl) _
    · intro d _ hne; exact Set.indicator_of_notMem (fun hc ↦ hne ((hEd_iff _ _).mp hc).symm) _
    · intro hnot; exact (hnot hd_mem).elim
  have hint_Ed_Xn : ∀ d : ℕ, Integrable (fun c : BidirGWConfig ↦
      (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x n : ℝ)) P := fun d ↦
    hint_n.mono' ((Measurable.indicator measurable_const (hEd_meas d)).mul
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_highestWetGenSize x n))).aestronglyMeasurable
      (Eventually.of_forall fun c ↦ by by_cases hc : c ∈ Ed d <;> simp [hc, x])
  have hstep_d : ∀ d ∈ Finset.range (r + 1),
      Integrable (fun c : BidirGWConfig ↦
        (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x (n + 1) : ℝ)) P ∧
      ∫ c : BidirGWConfig,
        (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x (n + 1) : ℝ) ∂P =
        (offspringMean μ * p) *
          (∫ c : BidirGWConfig,
            (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x n : ℝ) ∂P) +
        (if n < d then (1 - p) * P.real (Ed d) else 0) := by
    intro d hd_range
    have hdr : d ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hd_range)
    let T₁₂ : {w : List ℕ // w.length = n} → Set ((List ℕ → ℕ) × (List ℕ → Bool)) := fun w ↦
      {z | GenWetPred r d n (z.1, z.2, fun _ ↦ false) w.1}
    have hT₁₂_meas : ∀ w, MeasurableSet (T₁₂ w) := fun w ↦
      (measurableSet_genWetPred r d n w.1).preimage
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    let Td : {w : List ℕ // w.length = n} → Set BidirGWConfig := fun w ↦
      {c | (c.1, c.2.1) ∈ T₁₂ w ∧ c.2.2 ∈ E₃ d}
    have hTd_iff : ∀ w c, c ∈ Td w ↔ GenWetPred r d n c w.1 ∧ highestWetDist c x = d :=
      fun w c ↦ by simp [Td, T₁₂, E₃, highestWetDist_def, x, genWetPred_mk_false]
    have hTd_meas : ∀ w, MeasurableSet (Td w) := fun w ↦
      ((hT₁₂_meas w).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
        ((hE₃_meas d).preimage (measurable_snd.comp measurable_snd))
    have hTd_ind : ∀ w c, (Td w).indicator (fun _ ↦ (1 : ℝ)) c =
        ((T₁₂ w) ×ˢ (E₃ d)).indicator (fun _ ↦ (1 : ℝ)) ((c.1, c.2.1), c.2.2) := fun w c ↦ by
      simp only [Set.indicator, Set.mem_prod, Td, Set.mem_ofPred_eq]
      by_cases h12 : (c.1, c.2.1) ∈ T₁₂ w <;> by_cases h3 : c.2.2 ∈ E₃ d <;> simp [h12, h3]
    have hnot_Td : ∀ c w (hxa : List.replicate r 0 ∈ ulamHarrisAliveSet c.1),
        highestWetDist c x = d → w ∉ activeGenFinset c r n hxa → c ∉ Td w :=
      fun c w hxa hcD hw_not h ↦ hw_not ((mem_activeGenFinset_iff hxa w).mpr
        ((mem_highestWetGenFinset_replicate_iff hxa hcD w.2).mpr ((hTd_iff w c).mp h).1))
    have hae_Xn : (fun c : BidirGWConfig ↦
        (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x n : ℝ)) =ᵐ[P]
        fun c ↦ ∑' w : {w : List ℕ // w.length = n}, (Td w).indicator (fun _ ↦ (1 : ℝ)) c := by
      filter_upwards [hae_alive] with c hx
      by_cases hcD : highestWetDist c x = d
      · have hts : (∑' w : {w : List ℕ // w.length = n}, (Td w).indicator (fun _ ↦ (1 : ℝ)) c) =
            ∑ w ∈ activeGenFinset c r n hx, (Td w).indicator (fun _ ↦ (1 : ℝ)) c :=
          tsum_eq_sum fun w hw ↦ Set.indicator_of_notMem (hnot_Td c w hx hcD hw) _
        let g : List ℕ → ℝ := fun u ↦ {c | GenWetPred r d n (c.1, c.2.1, fun _ ↦ false) u ∧
          c.2.2 ∈ E₃ d}.indicator (fun _ ↦ 1) c
        have hrew_sum : (∑ w ∈ activeGenFinset c r n hx, (Td w).indicator (fun _ ↦ (1 : ℝ)) c) =
            ∑ w ∈ activeGenFinset c r n hx, g w.1 :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [Set.indicator_of_mem ((hEd_iff d c).mpr hcD), one_mul, hts, hrew_sum,
          sum_activeGenFinset c r n hx g, highestWetGenSize_def, Finset.card_eq_sum_ones,
          Nat.cast_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hpred := (mem_highestWetGenFinset_replicate_iff hx hcD
          ((mem_highestWetGenFinset_iff hx).mp hw).1).mp hw
        have hmem : c ∈ {c | GenWetPred r d n (c.1, c.2.1, fun _ ↦ false) w ∧ c.2.2 ∈ E₃ d} :=
          ⟨(genWetPred_mk_false r d n c w).mpr hpred, hcD⟩
        rw [Nat.cast_one]; exact (Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))).symm
      · rw [Set.indicator_of_notMem (fun h ↦ hcD ((hEd_iff d c).mp h)), zero_mul]
        exact ((tsum_congr fun w ↦
          Set.indicator_of_notMem (fun h ↦ hcD ((hTd_iff w c).mp h).2) _).trans tsum_zero).symm
    have hs_ind_int : ∀ w : {w : List ℕ // w.length = n},
        Integrable (fun c : BidirGWConfig ↦ (Td w).indicator (fun _ ↦ (1 : ℝ)) c) P := fun w ↦
      (integrable_const (1 : ℝ)).indicator (hTd_meas w)
    have hsum_ind : Summable (fun w : {w : List ℕ // w.length = n} ↦
        ∫ c, (Td w).indicator (fun _ ↦ (1 : ℝ)) c ∂P) := by
      refine summable_integral_of_lintegral_tsum_ne_top hs_ind_int
        (fun w c ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c) ?_
      rw [← lintegral_tsum fun w ↦
        ((Measurable.indicator measurable_const (hTd_meas w)).eNorm).aemeasurable]
      have hae_enorm : (fun c : BidirGWConfig ↦
          ∑' w : {w : List ℕ // w.length = n}, ‖(Td w).indicator (fun _ ↦ (1 : ℝ)) c‖ₑ) =ᵐ[P]
          fun c ↦ ‖(Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x n : ℝ)‖ₑ := by
        filter_upwards [hae_Xn, hae_alive] with c hc hxa
        by_cases hcEd : c ∈ Ed d
        · have hcD : highestWetDist c x = d := (hEd_iff d c).mp hcEd
          have hsupp : ∀ w ∉ activeGenFinset c r n hxa,
              ‖(Td w).indicator (fun _ ↦ (1 : ℝ)) c‖ₑ = 0 := fun w hw_not ↦ by
            simp [Set.indicator_of_notMem (hnot_Td c w hxa hcD hw_not)]
          have htsum_enorm : (∑' w, ‖(Td w).indicator (fun _ ↦ (1 : ℝ)) c‖ₑ) =
              ∑ w ∈ activeGenFinset c r n hxa, ‖(Td w).indicator (fun _ ↦ (1 : ℝ)) c‖ₑ :=
            tsum_eq_sum hsupp
          have htsum_real : (∑' w, (Td w).indicator (fun _ ↦ (1 : ℝ)) c) =
              ∑ w ∈ activeGenFinset c r n hxa, (Td w).indicator (fun _ ↦ (1 : ℝ)) c :=
            tsum_eq_sum fun w hw ↦ Set.indicator_of_notMem (hnot_Td c w hxa hcD hw) _
          have h_enorm : ∀ w, ‖(Td w).indicator (fun _ ↦ (1 : ℝ)) c‖ₑ =
              ENNReal.ofReal ((Td w).indicator (fun _ ↦ (1 : ℝ)) c) := fun w ↦
            Real.eNorm_eq_ofReal_abs ((Td w).indicator (fun _ ↦ (1 : ℝ)) c) ▸
              by rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c)]
          rw [htsum_enorm]; simp_rw [h_enorm]
          rw [← ENNReal.ofReal_sum_of_nonneg
              (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c),
            ← htsum_real, ← hc, Real.eNorm_eq_ofReal_abs _,
            abs_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c)
              (Nat.cast_nonneg _))]
        · have hzero : ∀ w, ‖(Td w).indicator (fun _ ↦ (1 : ℝ)) c‖ₑ = 0 := fun w ↦ by
            simp [Set.indicator_of_notMem (fun h ↦ hcEd ((hEd_iff d c).mpr ((hTd_iff w c).mp h).2))]
          simp [hzero, hcEd]
      rw [lintegral_congr_ae hae_enorm]; exact (hint_Ed_Xn d).2.ne
    have htsum_ind_eq : (∑' w : {w : List ℕ // w.length = n},
        ∫ c, (Td w).indicator (fun _ ↦ (1 : ℝ)) c ∂P) =
        ∫ c, (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x n : ℝ) ∂P := by
      rw [← integral_tsum_of_nonneg_summable hs_ind_int
        (fun w c ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c) hsum_ind]
      exact integral_congr_ae hae_Xn.symm
    let termChild : {w : List ℕ // w.length = n} → BidirGWConfig → ℝ := fun w c ↦
      (Td w).indicator (childCount (List.replicate (r - d) 0 ++ w.1)) c
    have hterm_meas : ∀ w, Measurable (termChild w) := fun w ↦
      (measurable_childCount _).indicator (hTd_meas w)
    have hterm_nn : ∀ w c, 0 ≤ termChild w c := fun w c ↦
      Set.indicator_nonneg (fun c' _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) c
    have hterm_int : ∀ w, Integrable (termChild w) P := fun w ↦
      (integrable_childCount μ hint p q _).indicator (hTd_meas w)
    have hterm_integral : ∀ w : {w : List ℕ // w.length = n},
        ∫ c, termChild w c ∂P =
          (offspringMean μ * p) * ∫ c, (Td w).indicator (fun _ ↦ (1 : ℝ)) c ∂P := by
      intro w
      let v := List.replicate (r - d) 0 ++ w.1
      have hv_len : v.length = r - d + n := by simp [v, w.2]
      have hrew_tc : termChild w = fun c ↦
          ((T₁₂ w) ×ˢ (E₃ d)).indicator (fun _ ↦ (1 : ℝ)) ((c.1, c.2.1), c.2.2) *
            childCount v c := by
        funext c; rw [← hTd_ind w c]; by_cases hc : c ∈ Td w <;> simp [termChild, v, hc]
      rw [hrew_tc, integral_indicator_mul_childCount μ hint hp0 hp1 q v (T₁₂ w) (hT₁₂_meas w)
        (fun z₁ z₂ h₁ h₂ ↦ genWetPred_congr w.2 (hv_len ▸ h₁) (hv_len ▸ h₂)) (E₃ d) (hE₃_meas d)]
      congr 1 with c
    have hsum_child : Summable (fun w : {w : List ℕ // w.length = n} ↦ ∫ c, termChild w c ∂P) := by
      simp_rw [hterm_integral]; exact hsum_ind.mul_left _
    have hSall_eq : ∫ c, ∑' w, termChild w c ∂P =
        (offspringMean μ * p) *
          ∫ c, (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x n : ℝ) ∂P := by
      rw [integral_tsum_of_nonneg_summable hterm_int hterm_nn hsum_child]
      simp_rw [hterm_integral]; rw [tsum_mul_left, htsum_ind_eq]
    have hlint_child_lt : (∫⁻ c, ∑' w, ‖termChild w c‖ₑ ∂P) < ⊤ := by
      rw [lintegral_tsum fun w ↦ (hterm_meas w).eNorm.aemeasurable]
      have hnorm_eq : (fun w ↦ ∫⁻ c, ‖termChild w c‖ₑ ∂P) =
          fun w ↦ ENNReal.ofReal (∫ c, termChild w c ∂P) := funext fun w ↦ by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hterm_int w)]; congr 1
        exact integral_congr_ae (Eventually.of_forall fun c ↦ Real.norm_of_nonneg (hterm_nn w c))
      have hnn_child : ∀ w, 0 ≤ ∫ c, termChild w c ∂P := fun w ↦ integral_nonneg (hterm_nn w)
      have hsumm_nn : Summable (fun w ↦ NNReal.mk (∫ c, termChild w c ∂P) (hnn_child w)) :=
        NNReal.summable_coe.mp hsum_child
      rw [hnorm_eq]
      exact (by simpa only [ENNReal.ofReal_eq_coe_nnreal (hnn_child _)] using
        ENNReal.tsum_coe_ne_top_iff_summable.mpr hsumm_nn :
          (∑' w, ENNReal.ofReal (∫ c, termChild w c ∂P)) ≠ ⊤).lt_top
    have h_enorm_le_child : ∀ (g : BidirGWConfig → ℝ),
        (∀ c, 0 ≤ g c) → (∀ᵐ c ∂P, g c ≤ 1 + ∑' w, termChild w c) → (∫⁻ c, ‖g c‖ₑ ∂P) < ⊤ := by
      intro g hg_nn hae_le
      have hlt_one_add : (∫⁻ c, (1 : ℝ≥0∞) + ∑' w, ‖termChild w c‖ₑ ∂P) < ⊤ := by
        rw [lintegral_add_left measurable_const]
        simpa using ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hlint_child_lt⟩
      refine (lintegral_mono_ae ?_).trans_lt hlt_one_add
      filter_upwards [hae_le] with c hc
      rw [Real.eNorm_eq_ofReal_abs (g c), abs_of_nonneg (hg_nn c)]
      have h_enorm : ∀ w, ‖termChild w c‖ₑ = ENNReal.ofReal (termChild w c) := fun w ↦
        Real.eNorm_eq_ofReal_abs (termChild w c) ▸ by rw [abs_of_nonneg (hterm_nn w c)]
      simp_rw [h_enorm]
      have htsum_nn : 0 ≤ ∑' w, termChild w c := tsum_nonneg fun w ↦ hterm_nn w c
      refine (ENNReal.ofReal_le_ofReal hc).trans ?_
      rw [ENNReal.ofReal_add zero_le_one htsum_nn, ENNReal.ofReal_one]
      refine add_le_add le_rfl ?_
      by_cases hsumm_c : Summable (fun w ↦ termChild w c)
      · rw [ENNReal.ofReal_tsum_of_nonneg (hterm_nn · c) hsumm_c]
      · simp [tsum_eq_zero_of_not_summable hsumm_c]
    have hmeas_Ed_succ : Measurable (fun c : BidirGWConfig ↦
        (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x (n + 1) : ℝ)) :=
      (Measurable.indicator measurable_const (hEd_meas d)).mul
        ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_highestWetGenSize x (n + 1)))
    have hEd_int1 : ∫ c, (Ed d).indicator (fun _ ↦ (1 : ℝ)) c ∂P = P.real (Ed d) :=
      integral_indicator_one (hEd_meas d)
    by_cases hnd : n < d
    · simp only [hnd, ↓reduceIte]
      let w₀ : {w : List ℕ // w.length = n} := ⟨List.replicate n 0, List.length_replicate⟩
      have hTdw₀ : Td w₀ = Ed d := by
        ext c; simp only [hTd_iff, Ed, GenWetPred, Set.mem_prod, Set.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun hc ↦
          ⟨⟨n, Finset.mem_range.mpr (by omega), List.prefix_refl _, by simp [w₀]⟩, hc⟩⟩
      let termOther : {w : List ℕ // w.length = n} → BidirGWConfig → ℝ := fun w c ↦
        if w = w₀ then 0 else termChild w c
      have hother_nn : ∀ w c, 0 ≤ termOther w c := fun w c ↦ by
        by_cases hw : w = w₀ <;> simp [termOther, hw, hterm_nn w c]
      have hother_int : ∀ w, Integrable (termOther w) P := fun w ↦ by
        by_cases hw : w = w₀ <;> simp [termOther, hw, hterm_int w]
      have hsum_other : Summable (fun w ↦ ∫ c, termOther w c ∂P) :=
        Summable.of_nonneg_of_le (fun w ↦ integral_nonneg (hother_nn w)) (fun w ↦ by
          by_cases hw : w = w₀
          · subst hw; simp only [termOther, ↓reduceIte, integral_zero]
            exact integral_nonneg (hterm_nn w₀)
          · simp only [termOther, hw, ↓reduceIte, le_rfl]) hsum_child
      have hSother_eq : ∫ c, ∑' w, termOther w c ∂P =
          (offspringMean μ * p) *
            (∫ c, (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x n : ℝ) ∂P -
              P.real (Ed d)) := by
        rw [integral_tsum_of_nonneg_summable hother_int hother_nn hsum_other]
        have hsplit_sum : (∑' w, ∫ c, termChild w c ∂P) =
            (∫ c, termChild w₀ c ∂P) + ∑' w, ∫ c, termOther w c ∂P := by
          have hdecomp_int : (fun w ↦ ∫ c, termChild w c ∂P) = fun w ↦
              (if w = w₀ then ∫ c, termChild w₀ c ∂P else 0) + ∫ c, termOther w c ∂P := by
            funext w; by_cases hw : w = w₀ <;> simp [termOther, hw]
          rw [hdecomp_int, (summable_of_ne_finset_zero (s := {w₀})
            (fun w hw ↦ by simp at hw; simp [hw])).tsum_add hsum_other]; simp
        have hw₀_int : ∫ c, termChild w₀ c ∂P = (offspringMean μ * p) * P.real (Ed d) := by
          rw [hterm_integral w₀, hTdw₀, hEd_int1]
        have hSall_sum : (∑' w, ∫ c, termChild w c ∂P) =
            (offspringMean μ * p) *
              ∫ c, (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x n : ℝ) ∂P :=
          (integral_tsum_of_nonneg_summable hterm_int hterm_nn hsum_child).symm.trans hSall_eq
        linarith
      let v₀ := List.replicate (r - d) 0 ++ List.replicate n 0
      have hsp_int : Integrable (fun c : BidirGWConfig ↦
          (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * childCountIcoOne v₀ c) P :=
        (integrable_childCountIcoOne μ hint p q v₀).mono'
          ((Measurable.indicator measurable_const (hEd_meas d)).mul
            (measurable_childCountIcoOne v₀)).aestronglyMeasurable
          (Eventually.of_forall fun c ↦ by
            have hnn : 0 ≤ childCountIcoOne v₀ c :=
              Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
            by_cases hc : c ∈ Ed d <;> simp [hc, hnn, Real.norm_of_nonneg hnn])
      have hsp_eq : ∫ c : BidirGWConfig,
          (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * childCountIcoOne v₀ c ∂P =
          ((offspringMean μ - 1) * p) * P.real (Ed d) := by
        rw [integral_indicator_mul_childCountIcoOne μ hμ0 hint hp0 hp1 q v₀ (E₃ d) (hE₃_meas d),
          hEd_real d]
      have hae_succ : (fun c : BidirGWConfig ↦
          (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x (n + 1) : ℝ)) =ᵐ[P]
          fun c ↦ ((Ed d).indicator (fun _ ↦ (1 : ℝ)) c +
            (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * childCountIcoOne v₀ c) +
            ∑' w, termOther w c := by
        filter_upwards [hae_alive] with c hx
        by_cases hcD : highestWetDist c x = d
        · rw [Set.indicator_of_mem ((hEd_iff d c).mpr hcD), one_mul, one_mul,
            highestWetGenSize_replicate_succ_eq hx hcD]
          simp only [hnd, ↓reduceIte]; congr 1; refine tsum_congr fun w ↦ ?_
          by_cases hw : w = w₀
          · simp only [termOther, hw, w₀, ↓reduceIte]
          · simp only [termOther, hw, w₀, ↓reduceIte, termChild]
            by_cases hp : GenWetPred r d n c w.1
            · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((hTd_iff w c).mpr ⟨hp, hcD⟩)]
            · rw [Set.indicator_of_notMem hp,
                Set.indicator_of_notMem (fun h ↦ hp ((hTd_iff w c).mp h).1)]
        · rw [Set.indicator_of_notMem (fun h ↦ hcD ((hEd_iff d c).mp h)), zero_mul, zero_mul,
            add_zero, zero_add]
          refine ((tsum_congr fun w ↦ ?_).trans tsum_zero).symm
          by_cases hw : w = w₀
          · simp [termOther, hw]
          · simp only [termOther, hw, ↓reduceIte, termChild]
            exact Set.indicator_of_notMem (fun h ↦ hcD ((hTd_iff w c).mp h).2) _
      have hint_succ_d : Integrable (fun c : BidirGWConfig ↦
          (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x (n + 1) : ℝ)) P := by
        refine ⟨hmeas_Ed_succ.aestronglyMeasurable, h_enorm_le_child _
          (fun c ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c)
            (Nat.cast_nonneg _)) ?_⟩
        filter_upwards [hae_succ, hae_alive] with c hc hxa
        rw [hc]
        by_cases hcEd : c ∈ Ed d
        · have hcD : highestWetDist c x = d := (hEd_iff d c).mp hcEd
          have hsupp : ∀ w ∉ activeGenFinset c r n hxa, termChild w c = 0 := fun w hw_not ↦ by
            simp [termChild, Set.indicator_of_notMem (hnot_Td c w hxa hcD hw_not)]
          have hsumm_c : Summable (fun w ↦ termChild w c) := summable_of_ne_finset_zero hsupp
          have hsumm_o : Summable (fun w ↦ termOther w c) :=
            summable_of_ne_finset_zero (s := activeGenFinset c r n hxa) fun w hw_not ↦ by
              by_cases hw : w = w₀ <;> simp [termOther, hw, hsupp w hw_not]
          have hsplit_c : (∑' w, termChild w c) = termChild w₀ c + ∑' w, termOther w c := by
            have hdec : (fun w ↦ termChild w c) = fun w ↦
                (if w = w₀ then termChild w₀ c else 0) + termOther w c := by
              funext w; by_cases hw : w = w₀ <;> simp [termOther, hw]
            rw [hdec, (summable_of_ne_finset_zero (s := {w₀}) fun w hw ↦
                ite_eq_right_iff.mpr fun heq ↦ absurd (Finset.mem_singleton.mpr heq) hw).tsum_add
              hsumm_o,
              tsum_eq_single w₀ (fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hw),
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          have hw₀_val : termChild w₀ c = childCount v₀ c := by
            have hmem : c ∈ Td w₀ := hTdw₀ ▸ hcEd; simp [termChild, hmem, v₀, w₀]
          have hv₀_pos : 0 < c.1 v₀ := by
            have hpref : v₀ ++ [0] <+: x := by
              dsimp only [v₀, x]; rw [← List.replicate_add, ← List.replicate_succ']
              exact ⟨List.replicate (r - (r - d + n + 1)) 0, by
                rw [← List.replicate_add]; congr 1; omega⟩
            exact (mem_ulamHarrisAliveSet_snoc_iff.mp
              (mem_ulamHarrisAliveSet_of_prefix hpref hxa)).2
          rw [Set.indicator_of_mem hcEd, one_mul, hsplit_c, hw₀_val,
            one_add_childCountIcoOne_eq hv₀_pos]
          have hbit : (if c.2.1 (v₀ ++ [0]) = true then (0 : ℝ) else 1) ≤ 1 := by
            split_ifs <;> norm_num
          dsimp only [childCount] at *; linarith
        · have hzero : ∀ w, termChild w c = 0 := fun w ↦
            Set.indicator_of_notMem (fun h ↦ hcEd ((hEd_iff d c).mpr ((hTd_iff w c).mp h).2)) _
          have hzero_o : ∀ w, termOther w c = 0 := fun w ↦ by
            by_cases hw : w = w₀ <;> simp [termOther, hw, hzero w]
          simp [hcEd, hzero, hzero_o]
      have hSother_int : Integrable (fun c ↦ ∑' w, termOther w c) P :=
        (hint_succ_d.sub (((integrable_const (1 : ℝ)).indicator (hEd_meas d)).add hsp_int)).congr
          (hae_succ.mono fun c hc ↦ by simp only [Pi.sub_apply, Pi.add_apply] at *; linarith)
      have hint_left : Integrable (fun c : BidirGWConfig ↦
          (Ed d).indicator (fun _ ↦ (1 : ℝ)) c +
            (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * childCountIcoOne v₀ c) P :=
        ((integrable_const (1 : ℝ)).indicator (hEd_meas d)).add hsp_int
      refine ⟨hint_succ_d, ?_⟩
      rw [integral_congr_ae hae_succ, integral_add hint_left hSother_int,
        integral_add ((integrable_const (1 : ℝ)).indicator (hEd_meas d)) hsp_int,
        hEd_int1, hsp_eq, hSother_eq]
      ring
    · simp only [hnd, ↓reduceIte]
      have hae_succ : (fun c : BidirGWConfig ↦
          (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x (n + 1) : ℝ)) =ᵐ[P]
          fun c ↦ ∑' w, termChild w c := by
        filter_upwards [hae_alive] with c hx
        by_cases hcD : highestWetDist c x = d
        · rw [Set.indicator_of_mem ((hEd_iff d c).mpr hcD), one_mul,
            highestWetGenSize_replicate_succ_eq hx hcD]
          simp only [hnd, ↓reduceIte]; refine tsum_congr fun w ↦ ?_; dsimp only [termChild]
          by_cases hp : GenWetPred r d n c w.1
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((hTd_iff w c).mpr ⟨hp, hcD⟩)]
          · rw [Set.indicator_of_notMem hp,
              Set.indicator_of_notMem (fun h ↦ hp ((hTd_iff w c).mp h).1)]
        · rw [Set.indicator_of_notMem (fun h ↦ hcD ((hEd_iff d c).mp h)), zero_mul]
          exact ((tsum_congr fun w ↦
            Set.indicator_of_notMem (fun h ↦ hcD ((hTd_iff w c).mp h).2) _).trans tsum_zero).symm
      refine ⟨⟨hmeas_Ed_succ.aestronglyMeasurable, h_enorm_le_child _
        (fun c ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c)
          (Nat.cast_nonneg _)) (hae_succ.mono fun _ hc ↦ by linarith)⟩, ?_⟩
      rw [integral_congr_ae hae_succ, hSall_eq, add_zero]
  have hdecomp : ∀ m : ℕ, (fun c : BidirGWConfig ↦ (highestWetGenSize c x m : ℝ)) =
      fun c ↦ ∑ d ∈ Finset.range (r + 1),
        (Ed d).indicator (fun _ ↦ (1 : ℝ)) c * (highestWetGenSize c x m : ℝ) := fun m ↦ by
    funext c; rw [← Finset.sum_mul, hpart_all c, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hdecomp (n + 1)]; exact integrable_finset_sum_fn _ fun d hd ↦ (hstep_d d hd).1
  · rw [hdecomp (n + 1), integral_finset_sum_fn _ fun d hd ↦ (hstep_d d hd).1,
      Finset.sum_congr rfl fun d hd ↦ (hstep_d d hd).2,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← integral_finset_sum_fn _ fun d _ ↦ hint_Ed_Xn d,
      ← hdecomp n]
    congr 1
    have htail_set : {c : BidirGWConfig | n < highestWetDist c x} =
        ⋃ d ∈ (Finset.range (r + 1)).filter (fun d ↦ n < d), Ed d := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
        hEd_iff]
      exact ⟨fun hn ↦ ⟨highestWetDist c x, ⟨Nat.lt_succ_of_le
        ((highestWetDist_le_length c x).trans_eq List.length_replicate), hn⟩, rfl⟩,
        fun ⟨d, ⟨_, hn⟩, hd⟩ ↦ hd ▸ hn⟩
    rw [htail_set, measureReal_biUnion_finset]
    · rw [← Finset.sum_filter, ← Finset.mul_sum]
    · intro d₁ _ d₂ _ hne
      exact Set.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne
        ((hEd_iff d₁ c).mp hc₁ |>.symm.trans ((hEd_iff d₂ c).mp hc₂))
    · intro d _; exact hEd_meas d

private lemma integrable_highestWetGenSize_replicate (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (q : ℝ) (r n : ℕ) :
    Integrable (fun c : BidirGWConfig ↦ (highestWetGenSize c (List.replicate r 0) n : ℝ))
      (bidirGWMeasure μ p q) := by
  induction n with
  | zero => exact (integrable_const (1 : ℝ)).congr ((ae_replicate_zero_mem_ulamHarrisAliveSet
      μ hμ0 p q r).mono fun c hc ↦ by
        dsimp only; exact_mod_cast (highestWetGenSize_replicate_zero_eq_one hc).symm)
  | succ n ih =>
    exact (integrable_and_integral_highestWetGenSize_step μ hμ0 hint hp0 hp1 q r n ih).1

/-- **Lemma 9 (`\label{lem:decay}`, regime $n < r$)**: when $\mu(\{0\}) = 0$, $\mu$ has finite
mean, and $p, q \in [0, 1]$, for every $n < r$,
$\mathbb{E}_r[X_{n+1}] = \mu p\,\mathbb{E}_r[X_n] + (1 - p)\,q^{n+1}$. -/
theorem integral_highestWetGenSize_succ_lt (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p q : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {r n : ℕ} (hnr : n < r) :
    ∫ c, (highestWetGenSize c (List.replicate r 0) (n + 1) : ℝ) ∂bidirGWMeasure μ p q =
      offspringMean μ * p * (∫ c, (highestWetGenSize c (List.replicate r 0) n : ℝ)
        ∂bidirGWMeasure μ p q) + (1 - p) * q ^ (n + 1) := by
  rw [(integrable_and_integral_highestWetGenSize_step μ hμ0 hint hp0 hp1 q r n
      (integrable_highestWetGenSize_replicate μ hμ0 hint hp0 hp1 q r n)).2,
    measureReal_lt_highestWetDist_replicate_of_lt μ p hq0 hq1 hnr]

/-- **Lemma 9 (`\label{lem:decay}`, regime $r \le n$)**: when $\mu(\{0\}) = 0$, $\mu$ has finite
mean, and $p \in [0, 1]$, for every $n \ge r$,
$\mathbb{E}_r[X_{n+1}] = \mu p\,\mathbb{E}_r[X_n]$. -/
theorem integral_highestWetGenSize_succ_ge (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (q : ℝ) {r n : ℕ} (hrn : r ≤ n) :
    ∫ c, (highestWetGenSize c (List.replicate r 0) (n + 1) : ℝ) ∂bidirGWMeasure μ p q =
      offspringMean μ * p * (∫ c, (highestWetGenSize c (List.replicate r 0) n : ℝ)
        ∂bidirGWMeasure μ p q) := by
  rw [(integrable_and_integral_highestWetGenSize_step μ hμ0 hint hp0 hp1 q r n
      (integrable_highestWetGenSize_replicate μ hμ0 hint hp0 hp1 q r n)).2,
    measureReal_lt_highestWetDist_replicate_of_ge μ p q hrn, mul_zero, add_zero]

end Lemma9ExpectationRecursion
/-! ### 4. Exponential decay of the wet cluster diameter (Theorem 3, `\label{th:decay}`) -/
section Theorem3DiameterDecay

private lemma integral_highestWetGenSize_le_sum_of_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p q : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {r n : ℕ} (hnr : n ≤ r) :
    ∫ c, (highestWetGenSize c (List.replicate r 0) n : ℝ) ∂bidirGWMeasure μ p q ≤
      ∑ k ∈ Finset.range (n + 1), (offspringMean μ * p) ^ (n - k) * q ^ k := by
  have hmp_nn : 0 ≤ offspringMean μ * p := mul_nonneg (offspringMean_nonneg μ) hp0
  induction n with
  | zero => rw [integral_highestWetGenSize_zero μ hμ0 p q r]; simp
  | succ n ih =>
    have hlt : n < r := Nat.lt_of_succ_le hnr
    rw [integral_highestWetGenSize_succ_lt μ hμ0 hint hp0 hp1 hq0 hq1 hlt, Finset.sum_range_succ,
      Nat.sub_self, pow_zero, one_mul]
    have hstep1 := mul_le_mul_of_nonneg_left (ih hlt.le) hmp_nn
    have hstep2 : (1 - p) * q ^ (n + 1) ≤ 1 * q ^ (n + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0 (n + 1))
    rw [Finset.mul_sum, Finset.sum_congr
      (g := fun k ↦ (offspringMean μ * p) ^ (n + 1 - k) * q ^ k) rfl fun k hk ↦ by
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']; ring] at hstep1
    linarith

private lemma integral_highestWetGenSize_eq_pow_mul_of_ge (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (q : ℝ) {r n : ℕ} (hrn : r ≤ n) :
    ∫ c, (highestWetGenSize c (List.replicate r 0) n : ℝ) ∂bidirGWMeasure μ p q =
      (offspringMean μ * p) ^ (n - r) *
        ∫ c, (highestWetGenSize c (List.replicate r 0) r : ℝ) ∂bidirGWMeasure μ p q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrn
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih => rw [← add_assoc, integral_highestWetGenSize_succ_ge μ hμ0 hint hp0 hp1 q
      (Nat.le_add_right r d), ih (Nat.le_add_right r d), pow_succ']; ring

/-- **Theorem 3 (`\label{th:decay}`, unrolled finite-sum bound)**: for all $p, q \in [0, 1]$ and
all $n > r$,
$\mathbb{P}_r(\mathrm{diam}(\mathscr{C}) \ge 2n) \le
\bigl(\sum_{k=0}^r (\mu p)^{r-k} q^k\bigr) (\mu p)^{n-r}$,
valid uniformly across all parameter regimes including $q = \mu p$ and $p = 0$. -/
theorem prob_clusterDiamGe_two_mul_le_sum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p q : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {r n : ℕ} (hrn : r < n) :
    (bidirGWMeasure μ p q).real {c | clusterDiamGe c (List.replicate r 0) (2 * n)} ≤
      (∑ k ∈ Finset.range (r + 1), (offspringMean μ * p) ^ (r - k) * q ^ k) *
        (offspringMean μ * p) ^ (n - r) := by
  let P := bidirGWMeasure μ p q
  let x := List.replicate r 0
  have hae_le : {c : BidirGWConfig | clusterDiamGe c x (2 * n)}.indicator (fun _ ↦ (1 : ℝ))
      ≤ᵐ[P] fun c ↦ (highestWetGenSize c x n : ℝ) := by
    filter_upwards [ae_replicate_zero_mem_ulamHarrisAliveSet μ hμ0 p q r] with c hx
    by_cases hdiam : clusterDiamGe c x (2 * n)
    · rw [Set.indicator_of_mem hdiam]
      exact Nat.one_le_cast.mpr
        (two_mul_le_dist_imp_highestWetGenSize_pos hx hdiam (by simpa [x] using hrn))
    · rw [Set.indicator_of_notMem hdiam]; exact Nat.cast_nonneg _
  have hprob_le :
      P.real {c | clusterDiamGe c x (2 * n)} ≤ ∫ c, (highestWetGenSize c x n : ℝ) ∂P := by
    rw [← integral_indicator_one (measurableSet_clusterDiamGe x (2 * n))]
    exact integral_mono_ae
      ((integrable_const (1 : ℝ)).indicator (measurableSet_clusterDiamGe x (2 * n)))
      (integrable_highestWetGenSize_replicate μ hμ0 hint hp0 hp1 q r n) hae_le
  calc P.real {c | clusterDiamGe c x (2 * n)}
      ≤ ∫ c, (highestWetGenSize c x n : ℝ) ∂P := hprob_le
    _ = (offspringMean μ * p) ^ (n - r) * ∫ c, (highestWetGenSize c x r : ℝ) ∂P :=
          integral_highestWetGenSize_eq_pow_mul_of_ge μ hμ0 hint hp0 hp1 q hrn.le
    _ ≤ (offspringMean μ * p) ^ (n - r) *
          ∑ k ∈ Finset.range (r + 1), (offspringMean μ * p) ^ (r - k) * q ^ k :=
          mul_le_mul_of_nonneg_left
            (integral_highestWetGenSize_le_sum_of_le μ hμ0 hint hp0 hp1 hq0 hq1 le_rfl)
            (pow_nonneg (mul_nonneg (offspringMean_nonneg μ) hp0) _)
    _ = (∑ k ∈ Finset.range (r + 1), (offspringMean μ * p) ^ (r - k) * q ^ k) *
          (offspringMean μ * p) ^ (n - r) := mul_comm _ _

/-- **Theorem 3 (`\label{th:decay}`, closed-form geometric ratio bound)**: when $p \in (0, 1]$,
$q \in [0, 1]$, and $q \ne \mu p$, for every $n > r$,
$\mathbb{P}_r(\mathrm{diam}(\mathscr{C}) \ge 2n) \le
\frac{1 - (q / (\mu p))^{r + 1}}{1 - q / (\mu p)} (\mu p)^n$. -/
theorem prob_clusterDiamGe_two_mul_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p q : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq_ne : q ≠ offspringMean μ * p)
    {r n : ℕ} (hrn : r < n) :
    (bidirGWMeasure μ p q).real {c | clusterDiamGe c (List.replicate r 0) (2 * n)} ≤
      ((1 - (q / (offspringMean μ * p)) ^ (r + 1)) / (1 - q / (offspringMean μ * p))) *
        (offspringMean μ * p) ^ n := by
  have hae_pos : ∀ᵐ k : ℕ ∂μ, (1 : ℝ) ≤ (k : ℝ) := by
    rw [ae_iff, show {k : ℕ | ¬ (1 : ℝ) ≤ (k : ℝ)} = {0} by ext k; simp, hμ0]
  have hmean_ge : 1 ≤ offspringMean μ := by
    calc (1 : ℝ) = ∫ _k : ℕ, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ k : ℕ, (k : ℝ) ∂μ := integral_mono_ae (integrable_const _) hint hae_pos
      _ = offspringMean μ := (offspringMean_def μ).symm
  set m := offspringMean μ * p
  have hm_pos : 0 < m := mul_pos (by linarith) hp0
  have hratio_ne : q / m ≠ 1 := fun heq ↦ hq_ne ((div_eq_one_iff_eq hm_pos.ne').mp heq)
  have hsum_id : (∑ k ∈ Finset.range (r + 1), m ^ (r - k) * q ^ k) * m ^ (n - r) =
      ((1 - (q / m) ^ (r + 1)) / (1 - q / m)) * m ^ n := by
    have hterm : ∀ k ∈ Finset.range (r + 1), m ^ (r - k) * q ^ k = m ^ r * (q / m) ^ k :=
      fun k hk ↦ by
        rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero k hm_pos.ne')]
        calc m ^ (r - k) * q ^ k * m ^ k = (m ^ (r - k) * m ^ k) * q ^ k := by ring
          _ = m ^ r * q ^ k := by
            rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq hratio_ne, ← neg_div_neg_eq,
      neg_sub, neg_sub, mul_comm (m ^ r), mul_assoc, ← pow_add, Nat.add_sub_of_le hrn.le]
  exact (prob_clusterDiamGe_two_mul_le_sum μ hμ0 hint hp0.le hp1 hq0 hq1 hrn).trans_eq hsum_id

/-- **Theorem 3 (`\label{th:decay}`, boundary regime $q = \mu p$)**: when $q = \mu p$, for
every $n > r$,
$\mathbb{P}_r(\mathrm{diam}(\mathscr{C}) \ge 2n) \le (r + 1)(\mu p)^n$. -/
theorem prob_clusterDiamGe_two_mul_le_of_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p q : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq_eq : q = offspringMean μ * p)
    {r n : ℕ} (hrn : r < n) :
    (bidirGWMeasure μ p q).real {c | clusterDiamGe c (List.replicate r 0) (2 * n)} ≤
      ((r : ℝ) + 1) * (offspringMean μ * p) ^ n := by
  set m := offspringMean μ * p
  refine (prob_clusterDiamGe_two_mul_le_sum μ hμ0 hint hp0 hp1 hq0 hq1 hrn).trans_eq ?_
  rw [Finset.sum_congr (g := fun _ ↦ m ^ r) rfl fun k hk ↦ by
      rw [hq_eq, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk))],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc,
    ← pow_add, Nat.add_sub_of_le hrn.le]

/-- **Theorem 3 (`\label{th:decay}`, asymptotic exponential decay)**: in the subcritical phase
$\mu p < 1$, the tail probability $\mathbb{P}_r(\mathrm{diam}(\mathscr{C}) \ge 2n)$
converges to $0$ exponentially fast as $n \to \infty$. -/
theorem tendsto_prob_clusterDiamGe_two_mul (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p q : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hsub : offspringMean μ * p < 1) (r : ℕ) :
    Tendsto (fun n : ℕ ↦
      (bidirGWMeasure μ p q).real {c | clusterDiamGe c (List.replicate r 0) (2 * n)})
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      have hp0' := tendsto_pow_atTop_nhds_zero_of_lt_one
        (mul_nonneg (offspringMean_nonneg μ) hp0) hsub
      simpa using (hp0'.comp (tendsto_sub_atTop_nat r)).const_mul
        (∑ k ∈ Finset.range (r + 1), (offspringMean μ * p) ^ (r - k) * q ^ k))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((eventually_gt_atTop r).mono fun _ hn ↦
      prob_clusterDiamGe_two_mul_le_sum μ hμ0 hint hp0 hp1 hq0 hq1 hn)

end Theorem3DiameterDecay

/-! ### 5. Source erratum witness and joint parameter non-vacuity check -/
section ErratumAndNonVacuity

/-- **Source erratum counterexample (`\label{th:decay}` division by zero at $q = \mu p$)**:
for $\mu = \delta_2$, $p = 1/4$, $q = 1/2$, all standing hypotheses hold with $\mu p = 1/2 < 1$
and $q = \mu p$, so the denominator $1 - q / (\mu p)$ in the closed-form ratio of
`\label{th:decay}` vanishes (evaluating to $0$ in Lean), whereas for $r = 0$ and $n = 1$ we have
$\mathbb{P}_0(\mathrm{diam}(\mathscr{C}) \ge 2) \ge 1/16 > 0$. -/
theorem decay_ratio_erratum_counterexample :
    let μ : Measure ℕ := Measure.dirac 2; let p : ℝ := 1 / 4; let q : ℝ := 1 / 2
    IsProbabilityMeasure μ ∧ μ {0} = 0 ∧ offspringMean μ = 2 ∧
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ offspringMean μ * p < 1 ∧
      q = offspringMean μ * p ∧ 1 - q / (offspringMean μ * p) = 0 ∧
      ((1 - (q / (offspringMean μ * p)) ^ (0 + 1)) / (1 - q / (offspringMean μ * p))) *
        (offspringMean μ * p) ^ 1 = 0 ∧
      (1 / 16 : ℝ) ≤ (bidirGWMeasure μ p q).real {c | clusterDiamGe c [] 2} ∧
      0 < (bidirGWMeasure μ p q).real {c | clusterDiamGe c [] 2} := by
  intro μ p q
  have hmean : offspringMean μ = 2 := by dsimp [μ]; rw [offspringMean_dirac]; norm_num
  let E : Set BidirGWConfig := {ω₁ : List ℕ → ℕ | ω₁ [] = 2} ×ˢ
    ({ω₂ : List ℕ → Bool | ∀ u ∈ ({[0], [1]} : Finset (List ℕ)), ω₂ u = true} ×ˢ Set.univ)
  have hsub : E ⊆ {c | clusterDiamGe c [] 2} := by
    rintro ⟨ω₁, ω₂, ω₃⟩ ⟨hroot, hdown, _⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq] at hroot hdown
    have hy : [0] ∈ ulamHarrisAliveSet ω₁ :=
      mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet ω₁, by omega⟩
    have hz : [1] ∈ ulamHarrisAliveSet ω₁ :=
      mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet ω₁, by omega⟩
    refine ⟨[0], Relation.ReflTransGen.single (Or.inl ⟨0, rfl, hy, hdown.1⟩),
      [1], Relation.ReflTransGen.single (Or.inl ⟨1, rfl, hz, hdown.2⟩), hy, hz, ?_⟩
    have hreach : (aliveTreeGraph ω₁).Reachable ⟨[0], hy⟩ ⟨[1], hz⟩ :=
      (connected_aliveTreeGraph ω₁) _ _
    have hnot_adj : ¬ (aliveTreeGraph ω₁).Adj ⟨[0], hy⟩ ⟨[1], hz⟩ := by
      rw [aliveTreeGraph_adj]; rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> simp at hi
    by_contra hlt; dsimp only at hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
      (by omega : (aliveTreeGraph ω₁).dist ⟨[0], hy⟩ ⟨[1], hz⟩ ≤ 1) with hd0 | hd1
    · exact (by simp : (⟨[0], hy⟩ : ulamHarrisAliveSet ω₁) ≠ ⟨[1], hz⟩)
        ((hreach.dist_eq_zero_iff).mp hd0)
    · exact hnot_adj ((SimpleGraph.dist_eq_one_iff_adj).mp hd1)
  have hE_prob : (bidirGWMeasure μ p q).real E = 1 / 16 := by
    have hgw : (gwTreeMeasure μ).real {ω₁ : List ℕ → ℕ | ω₁ [] = 2} = 1 := by
      rw [measureReal_def,
        show {ω₁ : List ℕ → ℕ | ω₁ [] = 2} = (fun ω₁ : List ℕ → ℕ ↦ ω₁ []) ⁻¹' {2} from rfl,
        ← Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton 2),
        gwTreeMeasure_map_eval]; simp [μ]
    rw [bidirGWMeasure_def, measureReal_def, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hgw,
      bernoulliHomMeasure_real_forall_mem_finset,
      show ({[0], [1]} : Finset (List ℕ)).card = 2 by decide,
      coe_clampUnit_of_mem_Icc (by norm_num [p]) (by norm_num [p])]
    norm_num [p]
  have hlower : (1 / 16 : ℝ) ≤ (bidirGWMeasure μ p q).real {c | clusterDiamGe c [] 2} :=
    hE_prob ▸ measureReal_mono hsub
  refine ⟨inferInstance, by simp [μ], hmean, by norm_num [p], by norm_num [p], by norm_num [q],
    by norm_num [q], by rw [hmean]; norm_num [p], by rw [hmean]; norm_num [p, q],
    by rw [hmean]; norm_num [p, q], by rw [hmean]; norm_num [p, q], hlower, by linarith⟩

/-- **Joint parameter non-vacuity witness**: on the non-deterministic positive-variance law
$\mu = \tfrac{1}{2}\delta_1 + \tfrac{1}{2}\delta_2$ ($\mu = 3/2$, $\sigma^2 = 1/4 > 0$),
$p = 1/3$, $q = 1/4$, all standing hypotheses of Theorems 1, 2, and 3 hold simultaneously. -/
theorem subcritical_parameters_joint_witness :
    let μ : Measure ℕ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    let p : ℝ := 1 / 3; let q : ℝ := 1 / 4
    IsProbabilityMeasure μ ∧ μ {0} = 0 ∧ Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧
      0 < ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ ∧
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
      offspringMean μ * p < 1 ∧ offspringMean μ * p * q ≠ 1 ∧ q ≠ offspringMean μ * p := by
  intro μ p q
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ :=
    ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
  have hmean : offspringMean μ = 3 / 2 := by
    rw [offspringMean_def, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure (c := (1 / 2 : ℝ≥0∞)) (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (c := (1 / 2 : ℝ≥0∞)) (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp; norm_num
  have hvar : ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ = 1 / 4 := by
    rw [offspringVar_eq_integral_sq_sub μ h2, hmean, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure (c := (1 / 2 : ℝ≥0∞)) (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (c := (1 / 2 : ℝ≥0∞)) (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp; norm_num
  refine ⟨hprob, by simp [μ], h2, by rw [hvar]; norm_num, by norm_num [p], by norm_num [p],
    by norm_num [q], by norm_num [q], by rw [hmean]; norm_num [p], by rw [hmean]; norm_num [p, q],
    by rw [hmean]; norm_num [p, q]⟩

end ErratumAndNonVacuity
end Papers.arxiv_2109_04958

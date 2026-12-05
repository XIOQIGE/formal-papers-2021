module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafal Wisniewski, Manuela L. Bujorianu,
   "Safe Dynamic Programming", arXiv:2109.03307 (arXiv:2109.03307v1),
   https://arxiv.org/abs/2109.03307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03307.CountableBellman
import Mathlib.Analysis.PSeries

/-!
# Infinite-Carrier Proposition 1 Counterexamples

This module provides compiling infinite-state and infinite-action counterexamples to Proposition 1
(`\label{RelationGreenAndValue}`) of Rafal Wisniewski and Manuela L. Bujorianu,
*Safe Dynamic Programming* (`arXiv:2109.03307v1`), on canonical `ℕ` and `Bool × ℕ` carriers under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03307.discrepancy_prop1_infinite_counterexample`

## Source correspondence

* `\label{RelationGreenAndValue}` — `discrepancy_prop1_infinite_counterexample`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

section Prop1InfiniteCounterexamples

private theorem ennreal_hasSum_toReal_bc {α : Type*} {f : α → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) :
    HasSum (fun x ↦ (f x).toReal) (∑' x, f x).toReal := by
  have hnt : ∀ x, f x ≠ ⊤ := ne_top_of_tsum_ne_top hf
  let g : α → NNReal := fun x ↦ (f x).toNNReal
  have hg_eq : f = fun x ↦ (g x : ℝ≥0∞) := funext fun x ↦ (ENNReal.coe_toNNReal (hnt x)).symm
  have hs : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 (hg_eq ▸ hf)
  rw [hg_eq, ← ENNReal.coe_tsum hs, ENNReal.coe_toReal]
  simpa [g] using NNReal.hasSum_coe.2 hs.hasSum

private theorem stoppedCost_integrand_eq_lt_bc {X U : Type*} {ρ : U → X → ℝ} {E : Set X}
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) (ω : ℕ → X × U) (t : ℕ) :
    (if (t : WithTop ℕ) ≤ firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ t ω else 0) =
      if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ t ω else 0 := by
  by_cases hlt : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)
  · simp [hlt, hlt.le]
  · by_cases hle : (t : WithTop ℕ) ≤ firstHitTime E (fun n ↦ (ω n).1)
    · have heq : firstHitTime E (fun n ↦ (ω n).1) = (t : WithTop ℕ) :=
        le_antisymm (not_lt.1 hlt) hle
      have hmem : (ω t).1 ∈ E := by
        have hm := stoppedValue_firstHitTime_mem (A := E) (ω := fun n ↦ (ω n).1)
          (by rw [heq]; exact WithTop.coe_ne_top)
        rwa [stoppedValue_of_eq heq] at hm
      simp [hle, hlt, rewardProcess_apply, hρE _ _ hmem]
    · simp [hle, hlt]

private theorem measurableSet_lt_firstHitTime_fst_bc {X U : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace U] (E : Set X) (t : ℕ) :
    MeasurableSet[pathFiltration (X × U) t]
      {ω : ℕ → X × U | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} := by
  have heq : {ω : ℕ → X × U | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} =
      ⋂ s ∈ Finset.Iic t, (fun ω : ℕ → X × U ↦ ω s) ⁻¹' {xu : X × U | xu.1 ∈ Eᶜ} := by
    ext ω; simp [lt_firstHitTime_iff, Finset.mem_Iic]
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Iic t)) fun s hs ↦
    (pathFiltration (X × U)).mono (Finset.mem_Iic.1 hs) _
      ((adapted_coord (X × U) s) ((DiscreteMeasurableSpace.forall_measurableSet Eᶜ).preimage
        measurable_fst))

private theorem mdpPointLaw_ae_fst_zero_bc {X U : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [Countable U] (P_c : X → U → PMF X) (π : Policy X U) (i : X) :
    ∀ᵐ ω ∂mdpPointLaw P_c π i, (ω 0).1 = i := by
  have hnull : mdpPointLaw P_c π i {ω | (ω 0).1 ≠ i} = 0 := by
    have hm : Measurable (fun ω : ℕ → X × U ↦ fun t ↦ (ω t).1) := by fun_prop
    have hpre : {ω : ℕ → X × U | (ω 0).1 ≠ i} =
        (fun ω t ↦ (ω t).1) ⁻¹' {w : ℕ → X | w 0 ≠ i} := rfl
    have hm0 : MeasurableSet {w : ℕ → X | w 0 ≠ i} :=
      ((measurableSet_singleton i).preimage (measurable_pi_apply 0)).compl
    rw [hpre, ← Measure.map_apply hm hm0, mdpPointLaw_map_fst_eq_chainPointLaw, chainPointLaw_def,
      chainLaw_def]
    exact ae_iff.1 (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (Kernel.ofPMF (inducedTransition P_c π)) i)
  exact ae_iff.2 (by simpa using hnull)

private def natEscapePMF (n : ℕ) : PMF ℕ :=
  ⟨fun y ↦ (if y = n + 2 then ENNReal.ofReal ((n + 1 : ℝ) / (n + 2)) else 0) +
      if y = 0 then ENNReal.ofReal (1 / (n + 2 : ℝ)) else 0, by
    have h1 : HasSum (fun y : ℕ ↦ if y = n + 2 then
        ENNReal.ofReal ((n + 1 : ℝ) / (n + 2)) else 0)
        (ENNReal.ofReal ((n + 1 : ℝ) / (n + 2))) := hasSum_ite_eq _ _
    have h2 : HasSum (fun y : ℕ ↦ if y = 0 then
        ENNReal.ofReal (1 / (n + 2 : ℝ)) else 0)
        (ENNReal.ofReal (1 / (n + 2 : ℝ))) := hasSum_ite_eq _ _
    have hsum := h1.add h2
    have hone : ENNReal.ofReal ((n + 1 : ℝ) / (n + 2)) + ENNReal.ofReal (1 / (n + 2 : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
      norm_num [show (n : ℝ) + 1 + 1 = n + 2 by ring, div_self (by positivity : (n : ℝ) + 2 ≠ 0)]
    exact hone ▸ hsum⟩

private lemma natEscapePMF_apply_succ (n : ℕ) :
    natEscapePMF n (n + 2) = ENNReal.ofReal ((n + 1 : ℝ) / (n + 2)) := by
  dsimp only [natEscapePMF, DFunLike.coe]; simp

private lemma natEscapePMF_apply_zero (n : ℕ) :
    natEscapePMF n 0 = ENNReal.ofReal (1 / (n + 2 : ℝ)) := by
  dsimp only [natEscapePMF, DFunLike.coe]; simp

private lemma natEscapePMF_apply_eq_zero {n y : ℕ} (hy1 : y ≠ n + 2) (hy2 : y ≠ 0) :
    natEscapePMF n y = 0 := by
  dsimp only [natEscapePMF, DFunLike.coe]; simp [hy1, hy2]

private lemma natEscape_tabooKernelPow_eq (P : ℕ → PMF ℕ)
    (hstep : ∀ n : ℕ, P (n + 1) = natEscapePMF n) :
    let E : Set ℕ := {0}
    ∀ (t a : ℕ) (j : ↥Eᶜ),
      tabooKernelPow P Eᶜ t ⟨a + 1, by simp [E]⟩ j =
        if j.1 = a + 1 + t then ((a + 1 : ℝ) / (a + 1 + t)) else 0 := by
  intro E t
  induction t with
  | zero =>
    intro a j
    rw [tabooKernelPow_zero]
    by_cases hja : j.1 = a + 1
    · have hj : (⟨a + 1, by simp [E]⟩ : ↥Eᶜ) = j := Subtype.ext hja.symm
      subst hj; simp [div_self (by positivity : (a : ℝ) + 1 ≠ 0)]
    · have hj : (⟨a + 1, by simp [E]⟩ : ↥Eᶜ) ≠ j := fun h ↦ hja (congrArg Subtype.val h).symm
      simp [hj, hja]
  | succ t ih =>
    intro a j
    rw [tabooKernelPow_succ_left]
    have hsingle : ∀ m : ↥Eᶜ, m ≠ ⟨a + 2, by simp [E]⟩ →
        (P (a + 1) m.1).toReal * tabooKernelPow P Eᶜ t m j = 0 := fun m hm ↦ by
      have hm0 : m.1 ≠ 0 := m.2
      have hma : m.1 ≠ a + 2 := fun h ↦ hm (Subtype.ext h)
      rw [hstep a, natEscapePMF_apply_eq_zero hma hm0, ENNReal.toReal_zero, zero_mul]
    rw [tsum_eq_single ⟨a + 2, by simp [E]⟩ hsingle, hstep a, natEscapePMF_apply_succ,
      ENNReal.toReal_ofReal (by positivity), ih (a + 1) j]
    by_cases hja : j.1 = a + 1 + (t + 1)
    · have hja' : (a + 1) + 1 + t = a + 1 + (t + 1) := by omega
      simp [hja, hja']
      have hne1 : (a : ℝ) + 2 ≠ 0 := by positivity
      have hne2 : (a : ℝ) + 1 + (t + 1 : ℕ) ≠ 0 := by positivity
      field_simp; ring
    · have hja' : j.1 ≠ a + 1 + 1 + t := by omega
      simp [hja, hja']

private lemma natEscape_ae_stay_zero (P : ℕ → PMF ℕ) (h0 : P 0 = PMF.pure 0) (x : ℕ) :
    ∀ᵐ w ∂chainPointLaw P x, ∀ s t : ℕ, s ≤ t → w s = 0 → w t = 0 := by
  rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro t
  by_cases hst : s ≤ t
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst; clear hst
    have hnull : chainPointLaw P x {w | w s = 0 ∧ w (s + m) ≠ 0} = 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        let A : Set (ℕ → ℕ) := {w | w s = 0}
        have hAm : MeasurableSet[pathFiltration ℕ (s + m)] A :=
          (pathFiltration ℕ).mono (Nat.le_add_right s m) _
            ((adapted_coord ℕ s) (measurableSet_singleton 0))
        have hsub : {w : ℕ → ℕ | w s = 0 ∧ w (s + (m + 1)) ≠ 0} ⊆
            {w | w s = 0 ∧ w (s + m) ≠ 0} ∪
              ⋃ j ∈ ({0}ᶜ : Set ℕ), A ∩ {w | w (s + m) = 0} ∩ {w | w (s + m + 1) = j} := by
          intro w hw
          by_cases hsm : w (s + m) = 0
          · exact Or.inr (Set.mem_biUnion hw.2 ⟨⟨hw.1, hsm⟩, rfl⟩)
          · exact Or.inl ⟨hw.1, hsm⟩
        refine measure_mono_null hsub (measure_union_null ih ?_)
        refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun j hj ↦ ?_
        have hBm : MeasurableSet[pathFiltration ℕ (s + m)] (A ∩ {w | w (s + m) = 0}) :=
          hAm.inter ((adapted_coord ℕ (s + m)) (measurableSet_singleton 0))
        rw [chainPointLaw_def, chainLaw_inter_eval_succ _ P hBm j]
        refine tsum_eq_zero_iff.2 fun y ↦ ?_
        by_cases hy0 : y = 0
        · subst hy0
          have hj0 : j ≠ 0 := hj
          simp [h0, PMF.pure_apply, hj0]
        · have hemp : A ∩ {w | w (s + m) = 0} ∩ {w | w (s + m) = y} = ∅ := by
            ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]; intro h1 h2; exact hy0 (h2.symm.trans h1.2)
          rw [hemp, measure_empty, zero_mul]
    have hset : {w : ℕ → ℕ | ¬(s ≤ s + m → w s = 0 → w (s + m) = 0)} =
        {w | w s = 0 ∧ w (s + m) ≠ 0} := by
      ext w; simp only [Set.mem_ofPred_eq]; push Not
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.le_add_right s m, h⟩⟩
    exact ae_iff.2 (by rwa [hset])
  · exact Eventually.of_forall fun _ h ↦ False.elim (hst h)

private lemma natEscape_ae_det_prefix (P : ℕ → PMF ℕ)
    (hstep : ∀ n : ℕ, P (n + 1) = natEscapePMF n) :
    ∀ᵐ w ∂chainPointLaw P 1, ∀ t : ℕ, (∀ s ≤ t, w s ≠ 0) → w t = t + 1 := by
  rw [ae_all_iff]; intro t
  induction t with
  | zero =>
    have hae : ∀ᵐ w ∂chainPointLaw P 1, w 0 = 1 := by
      rw [chainPointLaw_def, chainLaw_def]
      exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (Kernel.ofPMF P) 1
    exact hae.mono fun w h0 _ ↦ h0
  | succ t ih =>
    have hbad : chainPointLaw P 1 {w | (∀ s ≤ t + 1, w s ≠ 0) ∧ w (t + 1) ≠ t + 2} = 0 := by
      have hbad2 : chainPointLaw P 1
          {w | (∀ s < t, w s ≠ 0) ∧ w t = t + 1 ∧ w (t + 1) ≠ 0 ∧ w (t + 1) ≠ t + 2} = 0 := by
        let A : Set (ℕ → ℕ) := {w | (∀ s < t, w s ≠ 0) ∧ w t = t + 1}
        have hAm : MeasurableSet[pathFiltration ℕ t] A := by
          have heq : A = (⋂ s ∈ Finset.range t, (fun w : ℕ → ℕ ↦ w s) ⁻¹' {0}ᶜ) ∩
              (fun w ↦ w t) ⁻¹' {t + 1} := by ext w; simp [A, Finset.mem_range]
          rw [heq]
          exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range t)) fun s hs ↦
            (pathFiltration ℕ).mono (Nat.le_of_lt (Finset.mem_range.1 hs)) _
              ((adapted_coord ℕ s) (measurableSet_singleton 0).compl)).inter
            ((adapted_coord ℕ t) (measurableSet_singleton (t + 1)))
        have hsub : {w : ℕ → ℕ | (∀ s < t, w s ≠ 0) ∧ w t = t + 1 ∧ w (t + 1) ≠ 0 ∧
            w (t + 1) ≠ t + 2} ⊆ ⋃ j ∈ ({0, t + 2}ᶜ : Set ℕ), A ∩ {w | w (t + 1) = j} := by
          intro w hw; exact Set.mem_biUnion (by simp [hw.2.2.1, hw.2.2.2]) ⟨⟨hw.1, hw.2.1⟩, rfl⟩
        refine measure_mono_null hsub
          ((measure_biUnion_null_iff (Set.to_countable _)).2 fun j hj ↦ ?_)
        rw [chainPointLaw_def, chainLaw_inter_eval_succ _ P hAm j]
        refine tsum_eq_zero_iff.2 fun y ↦ ?_
        by_cases hy : y = t + 1
        · subst hy; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            not_or] at hj
          rw [hstep t, natEscapePMF_apply_eq_zero hj.2 hj.1, mul_zero]
        · have hemp : A ∩ {w | w t = y} = ∅ := by
            ext w; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]; intro h1 h2; exact hy (h1.2.symm.trans h2).symm
          rw [hemp, measure_empty, zero_mul]
      refine measure_mono_null ?_ (measure_union_null (ae_iff.1 ih) hbad2)
      intro w hw; simp only [Set.mem_ofPred_eq, Set.mem_union, not_forall]
      by_cases hwt : w t = t + 1
      · exact Or.inr ⟨fun s hs ↦ hw.1 s (by omega), hwt, hw.1 (t + 1) le_rfl, hw.2⟩
      · exact Or.inl ⟨fun s hs ↦ hw.1 s (by omega), hwt⟩
    exact ae_iff.2 (by convert hbad using 2; ext w; simp)

private lemma geomHalfPMF_sum : ∑' u : ℕ, (1 / 2 : ℝ≥0∞) ^ (u + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, one_div, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma ae_firstHitTime_ne_top_of_isTransientOn {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (π : Policy X U) {E : Set X}
    (hT : IsTransientOn (inducedTransition P_c π) Eᶜ) {i : X} (hi : i ∈ Eᶜ) :
    ∀ᵐ ω ∂mdpPointLaw P_c π i, firstHitTime E (fun n ↦ (ω n).1) ≠ ⊤ := by
  have hnull_w : chainPointLaw (inducedTransition P_c π) i
      {w : ℕ → X | firstHitTime E w = ⊤} = 0 := by
    rw [isTransientOn_iff] at hT
    refine measure_mono_null (fun w hw ↦ Filter.Frequently.of_forall fun t ↦ ?_) (hT i hi)
    by_contra ht
    exact absurd (show w t ∈ E by simpa using ht) (firstHitTime_eq_top_iff.1 hw t)
  have hm_fst : Measurable (fun ω : ℕ → X × U ↦ fun n ↦ (ω n).1) := by fun_prop
  have hm_top : MeasurableSet {w : ℕ → X | firstHitTime E w = ⊤} := by
    have heq : {w : ℕ → X | firstHitTime E w = ⊤} = ⋂ t : ℕ, {w : ℕ → X | w t ∉ E} := by
      ext w; simp [firstHitTime_eq_top_iff]
    rw [heq]
    exact MeasurableSet.iInter fun t ↦
      (DiscreteMeasurableSpace.forall_measurableSet Eᶜ).preimage (measurable_pi_apply t)
  refine ae_iff.2 ?_
  have hpre : {ω : ℕ → X × U | ¬ (firstHitTime E (fun n ↦ (ω n).1) ≠ ⊤)} =
      (fun ω n ↦ (ω n).1) ⁻¹' {w : ℕ → X | firstHitTime E w = ⊤} := by
    ext ω; simp
  rw [hpre, ← Measure.map_apply hm_fst hm_top, mdpPointLaw_map_fst_eq_chainPointLaw, hnull_w]

private lemma sum_neg_one_pow_range (N : ℕ) :
    ∑ t ∈ Finset.range N, (-1 : ℝ) ^ t = if Even N then 0 else 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hN : Even N
    · have hN1 : ¬ Even (N + 1) := Nat.not_even_iff_odd.2 hN.add_one
      simp only [hN, hN1, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hN
      rw [← two_mul, pow_mul]; norm_num
    · have hN1 : Even (N + 1) := (Nat.not_even_iff_odd.1 hN).add_one
      simp only [hN, hN1, ↓reduceIte]
      rw [Nat.not_even_iff_odd] at hN
      obtain ⟨k, rfl⟩ := hN
      rw [pow_add, pow_mul]; norm_num

/-- **Infinite-carrier Proposition 1 counterexamples** (`\label{RelationGreenAndValue}`):
1. On `X = ℕ, U = Unit, E = {0}` with transient chain
   `P(n+1) = (n+1)/(n+2) δ_{n+2} + 1/(n+2) δ_0`:
   (a) for bounded nonnegative `ρ₁ ≥ 0` (`ρ₁ ≡ 1` on `Eᶜ`), `lintegral = ⊤`, the stopped sum is
       not `Integrable`, and `∑' j, G(1, j) R(j)` diverges (`¬ Summable`);
   (b) for bounded alternating `ρ₂` (`|ρ₂| ≤ 1`), the stopped sum is `Integrable` with
       `1 / 2 ≤ stoppedCost`, yet `∑' j, G(1, j) R(j)` is not unconditionally summable and
       `stoppedCost ≠ ∑' j, G(1, j) R(j)`.
2. On `X = Bool, U = ℕ, E = {true}` with 1-step absorption (`IsTransientOn`),
   `π false u = 2^{-(u+1)}`, and nonnegative unbounded `ρ₃ u false = 2^{u+1}` (`0` on `true`),
   `stageCostKernel` diverges (`¬ Summable`), `lintegral = ⊤`, and the stopped sum is not
   `Integrable`. -/
theorem discrepancy_prop1_infinite_counterexample :
    (∃ (P_c : ℕ → Unit → PMF ℕ) (π : Policy ℕ Unit) (ρ₁ ρ₂ : Unit → ℕ → ℝ),
      let E : Set ℕ := {0}; let H := Eᶜ; let i₁ : ↥H := ⟨1, by simp [H, E]⟩
      IsTransientOn (inducedTransition P_c π) H ∧
      (∀ u x, 0 ≤ ρ₁ u x) ∧ (∀ u, ∀ e ∈ E, ρ₁ u e = 0) ∧ (∀ u x, |ρ₁ u x| ≤ 1) ∧
      (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0)
        ∂mdpPointLaw P_c π 1) = ⊤ ∧
      ¬ Integrable (fun ω ↦ ∑' t : ℕ, if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0)
        (mdpPointLaw P_c π 1) ∧
      ¬ Summable (fun j : ↥H ↦ mdpGreenKernel P_c H π i₁ j * stageCostKernel ρ₁ H π j) ∧
      (∀ u, ∀ e ∈ E, ρ₂ u e = 0) ∧ (∀ u x, |ρ₂ u x| ≤ 1) ∧
      Integrable (fun ω ↦ ∑' t : ℕ, if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₂ t ω else 0)
        (mdpPointLaw P_c π 1) ∧
      1 / 2 ≤ stoppedCost P_c ρ₂ E π 1 ∧
      ¬ Summable (fun j : ↥H ↦ mdpGreenKernel P_c H π i₁ j * stageCostKernel ρ₂ H π j) ∧
      stoppedCost P_c ρ₂ E π 1 ≠
        ∑' j : ↥H, mdpGreenKernel P_c H π i₁ j * stageCostKernel ρ₂ H π j) ∧
    (∃ (P_c : Bool → ℕ → PMF Bool) (π : Policy Bool ℕ) (ρ₃ : ℕ → Bool → ℝ),
      let E : Set Bool := {true}; let H := Eᶜ
      (∀ π' : Policy Bool ℕ, IsTransientOn (inducedTransition P_c π') H) ∧
      (∀ u x, 0 ≤ ρ₃ u x) ∧ (∀ u, ∀ e ∈ E, ρ₃ u e = 0) ∧
      ¬ Summable (fun u : ℕ ↦ (π false u).toReal * ρ₃ u false) ∧
      (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0)
        ∂mdpPointLaw P_c π false) = ⊤ ∧
      ¬ Integrable (fun ω ↦ ∑' t : ℕ, if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0)
        (mdpPointLaw P_c π false)) := by
  classical
  refine ⟨?_, ?_⟩
  · let P_c : ℕ → Unit → PMF ℕ := fun x _ ↦ if x = 0 then PMF.pure 0 else natEscapePMF (x - 1)
    let π : Policy ℕ Unit := purePolicy (fun _ ↦ ())
    let ρ₁ : Unit → ℕ → ℝ := fun _ x ↦ if x = 0 then 0 else 1
    let ρ₂ : Unit → ℕ → ℝ := fun _ x ↦ if x = 0 then 0 else if Even x then -1 else 1
    let E : Set ℕ := {0}; let H := Eᶜ; let i₁ : ↥H := ⟨1, by simp [H, E]⟩
    have hP0 : inducedTransition P_c π 0 = PMF.pure 0 := by
      dsimp only [π]; rw [inducedTransition_purePolicy]; simp [P_c]
    have hPn : ∀ n : ℕ, inducedTransition P_c π (n + 1) = natEscapePMF n := fun n ↦ by
      dsimp only [π]; rw [inducedTransition_purePolicy]; simp [P_c]
    have hTab : ∀ (t a : ℕ) (j : ↥H),
        tabooKernelPow (inducedTransition P_c π) H t ⟨a + 1, by dsimp only [H, E]; simp⟩ j =
          if j.1 = a + 1 + t then ((a + 1 : ℝ) / (a + 1 + t)) else 0 :=
      natEscape_tabooKernelPow_eq (inducedTransition P_c π) hPn
    have hTrans : IsTransientOn (inducedTransition P_c π) H := by
      rw [isTransientOn_iff]; intro x hx
      have hx0 : x ≠ 0 := by simpa [H, E] using hx
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
      have hae0 := natEscape_ae_stay_zero (inducedTransition P_c π) hP0 (a + 1)
      have hsub_ae : {w : ℕ → ℕ | ∃ᶠ t in atTop, w t ∈ H} ⊆
          {w | ∀ t : ℕ, w t ∈ H} ∪ {w | ∃ s t : ℕ, s ≤ t ∧ w s = 0 ∧ w t ≠ 0} := by
        intro w hw
        by_cases hstay : ∀ s t : ℕ, s ≤ t → w s = 0 → w t = 0
        · left; intro s; by_contra hs
          have hw0 : w s = 0 := by simpa [H, E] using hs
          obtain ⟨t, ht_ge, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw s
          exact htH (by simp [E, hstay s t ht_ge hw0])
        · right; push Not at hstay; exact hstay
      refine measure_mono_null hsub_ae (measure_union_null ?_ ?_)
      · have hprob_t : ∀ t : ℕ, (chainPointLaw (inducedTransition P_c π) (a + 1)).real
            {w | ∀ t : ℕ, w t ∈ H} ≤ ((a + 1 : ℝ) / (a + 1 + t)) := fun t ↦ by
          have hsub_t : {w : ℕ → ℕ | ∀ s : ℕ, w s ∈ H} ⊆
              {w | (∀ s < t, w s ∈ H) ∧ w t ∈ H} := fun w hw ↦ ⟨fun s _ ↦ hw s, hw t⟩
          have hle := measureReal_mono (μ := chainPointLaw (inducedTransition P_c π) (a + 1)) hsub_t
          have hun : {w : ℕ → ℕ | (∀ s < t, w s ∈ H) ∧ w t ∈ H} =
              ⋃ j : ↥H, {w | (∀ s < t, w s ∈ H) ∧ w t = j.1} := by
            ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨w t, h2⟩, h1, rfl⟩, fun ⟨j, h1, h2⟩ ↦ ⟨h1, h2 ▸ j.2⟩⟩
          have hdisj : Pairwise
              (Disjoint on fun j : ↥H ↦ {w : ℕ → ℕ | (∀ s < t, w s ∈ H) ∧ w t = j.1}) :=
            fun _ _ huv ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ huv (Subtype.ext (h1.2.symm.trans h2.2))
          have hmeas_j : ∀ j : ↥H,
              MeasurableSet {w : ℕ → ℕ | (∀ s < t, w s ∈ H) ∧ w t = j.1} := by
            intro j
            rw [show {w : ℕ → ℕ | (∀ s < t, w s ∈ H) ∧ w t = j.1} =
              (⋂ s ∈ Finset.range t, (fun w : ℕ → ℕ ↦ w s) ⁻¹' H) ∩ (fun w ↦ w t) ⁻¹' {j.1} by
                ext w; simp [Finset.mem_range]]
            exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range t)) fun s _ ↦
              (DiscreteMeasurableSpace.forall_measurableSet H).preimage
                (measurable_pi_apply s)).inter
              ((measurableSet_singleton j.1).preimage (measurable_pi_apply t))
          have hne : ∑' j : ↥H, chainPointLaw (inducedTransition P_c π) (a + 1)
              {w | (∀ s < t, w s ∈ H) ∧ w t = j.1} ≠ ⊤ := by
            rw [← measure_iUnion hdisj hmeas_j]; exact measure_ne_top _ _
          have hhas := ennreal_hasSum_toReal_bc hne
          have hval : (chainPointLaw (inducedTransition P_c π) (a + 1)).real
              {w | (∀ s < t, w s ∈ H) ∧ w t ∈ H} = ((a + 1 : ℝ) / (a + 1 + t)) := by
            rw [measureReal_def, hun, measure_iUnion hdisj hmeas_j, ← hhas.tsum_eq]
            have hconv : (∑' j : ↥H,
                (chainPointLaw (inducedTransition P_c π) (a + 1)
                  {w | (∀ s < t, w s ∈ H) ∧ w t = j.1}).toReal) =
                ∑' j : ↥H, tabooKernelPow (inducedTransition P_c π) H t
                  ⟨a + 1, by dsimp only [H, E]; simp⟩ j :=
              tsum_congr fun j ↦ by
                rw [← measureReal_def]
                exact (tabooKernelPow_def _ _ _ ⟨a + 1, by dsimp only [H, E]; simp⟩ j).symm
            rw [hconv, tsum_congr fun j ↦ hTab t a j,
              tsum_eq_single ⟨a + 1 + t, by dsimp only [H, E]; simp⟩
                (fun j hj ↦ by rw [ite_eq_right (fun h ↦ hj (Subtype.ext h))])]
            dsimp only; rw [ite_eq_left rfl]
          exact hle.trans_eq hval
        have hlim : Tendsto (fun t : ℕ ↦ ((a + 1 : ℝ) / (a + 1 + t))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
        have h0_real : (chainPointLaw (inducedTransition P_c π) (a + 1)).real
            {w | ∀ t : ℕ, w t ∈ H} = 0 :=
          le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hprob_t)) measureReal_nonneg
        exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0_real
      · refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 hae0)
        simpa using hw
    have hG1 : ∀ m : ℕ, mdpGreenKernel P_c H π i₁ ⟨m + 1, by dsimp only [H, E]; simp⟩ =
        1 / (m + 1 : ℝ) := fun m ↦ by
      rw [mdpGreenKernel_def, greenKernel_def]
      have hterm : ∀ t : ℕ,
          tabooKernelPow (inducedTransition P_c π) H t i₁
            ⟨m + 1, by dsimp only [H, E]; simp⟩ =
          if t = m then 1 / (m + 1 : ℝ) else 0 := fun t ↦ by
        have hi₁ : i₁ = ⟨0 + 1, by dsimp only [H, E]; simp⟩ := rfl
        rw [hi₁, hTab t 0 ⟨m + 1, by dsimp only [H, E]; simp⟩]
        by_cases htm : t = m
        · subst htm; simp [add_comm]
        · have hne : m + 1 ≠ 0 + 1 + t := by omega
          simp [htm, hne]
      simp_rw [hterm]
      rw [tsum_eq_single m (fun t ht ↦ by simp [ht])]
      simp
    have hnot_harm : ¬ Summable fun m : ℕ ↦ (1 : ℝ) / (m + 1) := by
      intro hs
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by
        simpa [Nat.cast_add, Nat.cast_one] using hs))
    have hρ₁E : ∀ u, ∀ e ∈ E, ρ₁ u e = 0 := fun _ e he ↦ by
      simp [ρ₁, show e = 0 by simpa [E] using he]
    have hρ₂E : ∀ u, ∀ e ∈ E, ρ₂ u e = 0 := fun _ e he ↦ by
      simp [ρ₂, show e = 0 by simpa [E] using he]
    have hρ₁_nonneg : ∀ u x, 0 ≤ ρ₁ u x := fun _ x ↦ by dsimp only [ρ₁]; split_ifs <;> norm_num
    have hlin₁ : (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0)
        ∂mdpPointLaw P_c π 1) = ⊤ := by
      let A : ℕ → Set (ℕ → ℕ × Unit) := fun t ↦
        {ω | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)}
      have hAm : ∀ t : ℕ, MeasurableSet (A t) := fun t ↦
        (pathFiltration (ℕ × Unit)).le t _ (measurableSet_lt_firstHitTime_fst_bc E t)
      have hfun_eq : ∀ (t : ℕ) (ω : ℕ → ℕ × Unit), ENNReal.ofReal (if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0) =
          (A t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun t ω ↦ by
        rw [stoppedCost_integrand_eq_lt_bc hρ₁E ω t]
        by_cases ht : ω ∈ A t
        · have hlt : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) := ht
          have hne0 : (ω t).1 ≠ 0 := by
            have hmem := lt_firstHitTime_iff.1 hlt t le_rfl
            simpa [E] using hmem
          simp only [hlt, ↓reduceIte, Set.indicator_of_mem ht, rewardProcess_apply]
          simp [ρ₁, hne0]
        · have hnot : ¬ ((t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)) := ht
          simp only [hnot, ↓reduceIte, Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
      simp_rw [hfun_eq]
      rw [lintegral_tsum fun t ↦ (measurable_const.indicator (hAm t)).aemeasurable]
      have hint_A : ∀ t : ℕ,
          (∫⁻ ω, (A t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂mdpPointLaw P_c π 1) =
            mdpPointLaw P_c π 1 (A t) := fun t ↦ by
        rw [lintegral_indicator (hAm t), setLIntegral_const, one_mul]
      simp_rw [hint_A]
      by_contra hnt
      have hsum_A : Summable fun t : ℕ ↦ (mdpPointLaw P_c π 1 (A t)).toReal :=
        (ennreal_hasSum_toReal_bc hnt).summable
      have hle_t : ∀ t : ℕ, (1 : ℝ) / (t + 1) ≤ (mdpPointLaw P_c π 1 (A t)).toReal := fun t ↦ by
        have hm_fst : Measurable (fun ω : ℕ → ℕ × Unit ↦ fun n ↦ (ω n).1) := by fun_prop
        have hm_w : MeasurableSet {w : ℕ → ℕ | (t : WithTop ℕ) < firstHitTime E w} :=
          (pathFiltration ℕ).le t _ ((isStoppingTime_firstHitTime E).measurableSet_gt t)
        have hmap : mdpPointLaw P_c π 1 (A t) =
            chainPointLaw (inducedTransition P_c π) 1
              {w | (t : WithTop ℕ) < firstHitTime E w} := by
          rw [show A t = (fun ω n ↦ (ω n).1) ⁻¹' {w | (t : WithTop ℕ) < firstHitTime E w} from rfl,
            ← Measure.map_apply hm_fst hm_w, mdpPointLaw_map_fst_eq_chainPointLaw]
        rw [hmap, ← measureReal_def]
        have hsub_t : {w : ℕ → ℕ | (∀ s < t, w s ∈ H) ∧ w t = t + 1} ⊆
            {w : ℕ → ℕ | (t : WithTop ℕ) < firstHitTime E w} := fun w hw ↦ by
          dsimp only [Set.mem_ofPred_eq]; rw [lt_firstHitTime_iff]; intro s hs
          rcases hs.eq_or_lt with rfl | hs_lt
          · simp [E, hw.2]
          · exact hw.1 s hs_lt
        have htab_eq : tabooKernelPow (inducedTransition P_c π) H t i₁
            ⟨t + 1, by dsimp only [H, E]; simp⟩ = 1 / (t + 1 : ℝ) := by
          have hi₁ : i₁ = ⟨0 + 1, by dsimp only [H, E]; simp⟩ := rfl
          rw [hi₁, hTab t 0 ⟨t + 1, by dsimp only [H, E]; simp⟩]
          have hadd : t + 1 = 0 + 1 + t := by omega
          simp only [hadd, ↓reduceIte, Nat.cast_zero, zero_add]
          ring
        rw [← htab_eq, tabooKernelPow_def]
        exact measureReal_mono hsub_t
      exact hnot_harm (hsum_A.of_nonneg_of_le (fun _ ↦ by positivity) hle_t)
    have hae_hit : ∀ᵐ ω ∂mdpPointLaw P_c π 1, firstHitTime E (fun n ↦ (ω n).1) ≠ ⊤ :=
      ae_firstHitTime_ne_top_of_isTransientOn P_c π hTrans (by simp [E])
    have hnint₁ : ¬ Integrable (fun ω ↦ ∑' t : ℕ, if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0)
        (mdpPointLaw P_c π 1) := by
      intro hint
      have hae_eq : (fun ω ↦ ‖∑' t : ℕ, if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0‖ₑ)
          =ᵐ[mdpPointLaw P_c π 1]
          fun ω ↦ ∑' t : ℕ, ENNReal.ofReal (if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0) := by
        refine hae_hit.mono fun ω hfin ↦ ?_
        obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.1 hfin
        have hfin_supp : ∀ t ≥ N + 1, (if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0) = 0 := fun t ht ↦ by
          rw [stoppedCost_integrand_eq_lt_bc hρ₁E, ← hN]
          have hnot : ¬ ((t : WithTop ℕ) < (N : WithTop ℕ)) := by
            simp only [Nat.cast_withTop, WithTop.coe_lt_coe, not_lt]; omega
          simp [hnot]
        have hsum_fin : ∑' t : ℕ, (if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0) =
            ∑ t ∈ Finset.range (N + 1), if (t : WithTop ℕ) ≤
              firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0 :=
          tsum_eq_sum fun t ht ↦ hfin_supp t (by simpa [Finset.mem_range] using ht)
        have htsum_fin : ∑' t : ℕ, ENNReal.ofReal (if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0) =
            ∑ t ∈ Finset.range (N + 1), ENNReal.ofReal (if (t : WithTop ℕ) ≤
              firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0) :=
          tsum_eq_sum fun t ht ↦ by
            rw [hfin_supp t (by simpa [Finset.mem_range] using ht), ENNReal.ofReal_zero]
        have h_nonneg : ∀ t : ℕ, 0 ≤ if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0 := fun t ↦ by
          by_cases ht : (t : WithTop ℕ) ≤ firstHitTime E (fun n ↦ (ω n).1)
          · rw [ite_eq_left ht, rewardProcess_apply]; exact hρ₁_nonneg (ω t).2 (ω t).1
          · rw [ite_eq_right ht]
        have hnn_sum : 0 ≤ ∑' t : ℕ, if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0 :=
          tsum_nonneg h_nonneg
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn_sum, hsum_fin, htsum_fin,
          ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ h_nonneg t)]
      have htop : (∫⁻ ω, ‖∑' t : ℕ, if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₁ t ω else 0‖ₑ
          ∂mdpPointLaw P_c π 1) = ⊤ :=
        (lintegral_congr_ae hae_eq).trans hlin₁
      exact hint.2.ne htop
    have hnsum₁ : ¬ Summable fun j : ↥H ↦
        mdpGreenKernel P_c H π i₁ j * stageCostKernel ρ₁ H π j := by
      intro hs
      have hinj : Function.Injective (fun m : ℕ ↦ (⟨m + 1, by dsimp only [H, E]; simp⟩ : ↥H)) :=
        fun _ _ h ↦ by simpa using congrArg Subtype.val h
      have hcomp := hs.comp_injective hinj
      have heq : (fun m : ℕ ↦
          mdpGreenKernel P_c H π i₁ ⟨m + 1, by dsimp only [H, E]; simp⟩ *
          stageCostKernel ρ₁ H π ⟨m + 1, by dsimp only [H, E]; simp⟩) =
          fun m : ℕ ↦ 1 / (m + 1 : ℝ) := by
        ext m
        have hR : stageCostKernel ρ₁ H π ⟨m + 1, by dsimp only [H, E]; simp⟩ = 1 := by
          rw [stageCostKernel_apply, tsum_fintype]
          have hπ1 : (π (m + 1) ()).toReal = 1 := by
            simp [π, purePolicy_apply, PMF.pure_apply]
          simp [hπ1, ρ₁]
        rw [hG1 m, hR, mul_one]
      exact hnot_harm (heq ▸ hcomp)
    let g₂ : (ℕ → ℕ × Unit) → ℝ := fun ω ↦ ∑' t : ℕ,
      if (t : WithTop ℕ) ≤ firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₂ t ω else 0
    have hae_det_w : ∀ᵐ w ∂chainPointLaw (inducedTransition P_c π) 1,
        ∀ t : ℕ, (∀ s ≤ t, w s ≠ 0) → w t = t + 1 :=
      natEscape_ae_det_prefix (inducedTransition P_c π) hPn
    have hae_det : ∀ᵐ ω ∂mdpPointLaw P_c π 1,
        ∀ t : ℕ, (∀ s ≤ t, (ω s).1 ≠ 0) → (ω t).1 = t + 1 := by
      have hm_fst : Measurable (fun ω : ℕ → ℕ × Unit ↦ fun n ↦ (ω n).1) := by fun_prop
      have hm_det : MeasurableSet {w : ℕ → ℕ | ¬ ∀ t : ℕ, (∀ s ≤ t, w s ≠ 0) → w t = t + 1} := by
        have heq : {w : ℕ → ℕ | ¬ ∀ t : ℕ, (∀ s ≤ t, w s ≠ 0) → w t = t + 1} =
            ⋃ t : ℕ, (⋂ s ∈ Finset.Iic t, (fun w : ℕ → ℕ ↦ w s) ⁻¹' {0}ᶜ) ∩
              (fun w ↦ w t) ⁻¹' {t + 1}ᶜ := by
          ext w; simp [Finset.mem_Iic]
        rw [heq]
        exact MeasurableSet.iUnion fun t ↦
          (MeasurableSet.biInter (Finset.countable_toSet (Finset.Iic t)) fun s _ ↦
            (measurableSet_singleton 0).compl.preimage (measurable_pi_apply s)).inter
          ((measurableSet_singleton (t + 1)).compl.preimage (measurable_pi_apply t))
      refine ae_iff.2 ?_
      have hpre : {ω : ℕ → ℕ × Unit | ¬ ∀ t : ℕ, (∀ s ≤ t, (ω s).1 ≠ 0) → (ω t).1 = t + 1} =
          (fun ω n ↦ (ω n).1) ⁻¹'
            {w : ℕ → ℕ | ¬ ∀ t : ℕ, (∀ s ≤ t, w s ≠ 0) → w t = t + 1} := rfl
      rw [hpre, ← Measure.map_apply hm_fst hm_det, mdpPointLaw_map_fst_eq_chainPointLaw]
      exact ae_iff.1 hae_det_w
    have hae_g₂_eval : ∀ᵐ ω ∂mdpPointLaw P_c π 1,
        ∃ N : ℕ, firstHitTime E (fun n ↦ (ω n).1) = (N : WithTop ℕ) ∧
          g₂ ω = if Even N then 0 else 1 := by
      filter_upwards [hae_hit, hae_det] with ω hfin hdet
      obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.1 hfin
      refine ⟨N, hN.symm, ?_⟩
      dsimp only [g₂]
      simp_rw [stoppedCost_integrand_eq_lt_bc hρ₂E, ← hN]
      rw [tsum_eq_sum (s := Finset.range N) fun t ht ↦ by
        have htN : N ≤ t := Nat.not_lt.1 (by simpa [Finset.mem_range] using ht)
        have hnt : ¬ ((t : WithTop ℕ) < (N : WithTop ℕ)) := by
          simp only [Nat.cast_withTop, WithTop.coe_lt_coe, not_lt]; exact htN
        simp [hnt]]
      refine (Finset.sum_congr rfl fun t ht ↦ ?_).trans (sum_neg_one_pow_range N)
      have htN : t < N := Finset.mem_range.1 ht
      have htW : (t : WithTop ℕ) < (N : WithTop ℕ) := by
        simp only [Nat.cast_withTop, WithTop.coe_lt_coe]; exact htN
      have hlt_hit : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) := hN.symm ▸ htW
      have hne0 : ∀ s ≤ t, (ω s).1 ≠ 0 := fun s hs ↦ by
        have hmem := lt_firstHitTime_iff.1 hlt_hit s hs
        simpa [E] using hmem
      have hwt : (ω t).1 = t + 1 := hdet t hne0
      simp only [Nat.cast_withTop, WithTop.coe_lt_coe, htN, ↓reduceIte,
        rewardProcess_apply, hwt]
      dsimp only [ρ₂]
      have hne : t + 1 ≠ 0 := Nat.succ_ne_zero t
      rw [ite_eq_right (fun h ↦ hne h)]
      by_cases hev : Even t
      · have hev1 : ¬ Even (t + 1) := Nat.not_even_iff_odd.2 hev.add_one
        simp only [hev1, ↓reduceIte]
        obtain ⟨k, rfl⟩ := hev
        rw [← two_mul, pow_mul]; norm_num
      · have hev1 : Even (t + 1) := (Nat.not_even_iff_odd.1 hev).add_one
        simp only [hev1, ↓reduceIte]
        rw [Nat.not_even_iff_odd] at hev
        obtain ⟨k, rfl⟩ := hev
        rw [pow_add, pow_mul]; norm_num
    have hint₂ : Integrable g₂ (mdpPointLaw P_c π 1) := by
      let F_part : ℕ → (ℕ → ℕ × Unit) → ℝ := fun n ω ↦
        ∑ t ∈ Finset.range n,
          if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₂ t ω else 0
      have hF_meas : ∀ n : ℕ, Measurable (F_part n) := fun n ↦
        Finset.measurable_sum (Finset.range n) fun t _ ↦ by
          have hAm : MeasurableSet
              {ω : ℕ → ℕ × Unit | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)} :=
            (pathFiltration (ℕ × Unit)).le t _ (measurableSet_lt_firstHitTime_fst_bc E t)
          have hterm_eq :
              (fun ω : ℕ → ℕ × Unit ↦ if (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) then
                rewardProcess ρ₂ t ω else 0) =
              {ω : ℕ → ℕ × Unit | (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)}.indicator
                (fun ω ↦ ρ₂ (ω t).2 (ω t).1) := by
            ext ω; by_cases ht : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)
            · rw [ite_eq_left ht, rewardProcess_apply, Set.indicator_of_mem ht]
            · rw [ite_eq_right ht, Set.indicator_of_notMem ht]
          rw [hterm_eq]
          exact ((measurable_of_countable fun xu : ℕ × Unit ↦ ρ₂ xu.2 xu.1).comp
            (measurable_pi_apply t)).indicator hAm
      have htend_ae : ∀ᵐ ω ∂mdpPointLaw P_c π 1, Tendsto (fun n ↦ F_part n ω) atTop (𝓝 (g₂ ω)) := by
        refine hae_hit.mono fun ω hfin ↦ ?_
        obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.1 hfin
        have hev : ∀ᶠ n in atTop, F_part n ω = g₂ ω := by
          refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
          dsimp only [F_part, g₂]
          simp_rw [stoppedCost_integrand_eq_lt_bc hρ₂E]
          symm
          exact tsum_eq_sum fun t ht ↦ by
            have ht_ge : n ≤ t := Nat.not_lt.1 (by simpa [Finset.mem_range] using ht)
            have hnot : ¬ ((t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)) := by
              rw [← hN]; simp only [Nat.cast_withTop, WithTop.coe_lt_coe, not_lt]; omega
            simp [hnot]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      have haesm : AEStronglyMeasurable g₂ (mdpPointLaw P_c π 1) :=
        aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hF_meas n).aestronglyMeasurable) htend_ae
      refine Integrable.of_bound haesm 1 (hae_g₂_eval.mono fun ω ⟨N, _, hval⟩ ↦ ?_)
      rw [hval, Real.norm_eq_abs]; split_ifs <;> norm_num
    have hlow₂ : 1 / 2 ≤ stoppedCost P_c ρ₂ E π 1 := by
      let B : Set (ℕ → ℕ × Unit) := {ω | (ω 0).1 = 1 ∧ (ω 1).1 = 0}
      have hBm : MeasurableSet B :=
        ((measurableSet_singleton 1).preimage (measurable_fst.comp (measurable_pi_apply 0))).inter
          ((measurableSet_singleton 0).preimage (measurable_fst.comp (measurable_pi_apply 1)))
      have hB_eq : ∀ ω ∈ B, g₂ ω = 1 := fun ω hω ↦ by
        have hhit : firstHitTime E (fun n ↦ (ω n).1) = ((1 : ℕ) : WithTop ℕ) :=
          (firstHitTime_eq_nat_iff (A := E) (t := (1 : ℕ))).2
            ⟨by simpa [E] using hω.2, fun s hs ↦ by rw [Nat.lt_one_iff.1 hs]; simp [E, hω.1]⟩
        dsimp only [g₂]
        simp_rw [stoppedCost_integrand_eq_lt_bc hρ₂E, hhit]
        rw [tsum_eq_single 0 (fun t ht ↦ by
          simp only [Nat.cast_withTop, WithTop.coe_lt_coe]
          exact ite_eq_right (fun h ↦ absurd h (by omega)))]
        simp [rewardProcess_apply, hω.1, ρ₂]
      have hle_ae : B.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[mdpPointLaw P_c π 1] g₂ := by
        refine hae_g₂_eval.mono fun ω ⟨N, _, hval⟩ ↦ ?_
        by_cases hω : ω ∈ B
        · simp [hω, hB_eq ω hω]
        · rw [Set.indicator_of_notMem hω, hval]
          split_ifs <;> norm_num
      have hmeasB : (mdpPointLaw P_c π 1).real B = 1 / 2 := by
        let Bw : Set (ℕ → ℕ) := {w | w 0 = 1 ∧ w 1 = 0}
        have hm_fst : Measurable (fun ω : ℕ → ℕ × Unit ↦ fun n ↦ (ω n).1) := by fun_prop
        have hBwm : MeasurableSet Bw :=
          ((measurableSet_singleton 1).preimage (measurable_pi_apply 0)).inter
            ((measurableSet_singleton 0).preimage (measurable_pi_apply 1))
        have hmapB : mdpPointLaw P_c π 1 B =
            chainPointLaw (inducedTransition P_c π) 1 Bw := by
          rw [show B = (fun ω n ↦ (ω n).1) ⁻¹' Bw from rfl, ← Measure.map_apply hm_fst hBwm,
            mdpPointLaw_map_fst_eq_chainPointLaw]
        have hAw0 : MeasurableSet[pathFiltration ℕ 0] {w : ℕ → ℕ | w 0 = 1} :=
          (adapted_coord ℕ 0) (measurableSet_singleton 1)
        have hvalB : chainPointLaw (inducedTransition P_c π) 1 Bw =
            ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [show Bw = {w : ℕ → ℕ | w 0 = 1} ∩ {w : ℕ → ℕ | w 1 = 0} from rfl,
            chainPointLaw_def, chainLaw_inter_eval_succ _ _ hAw0 0]
          rw [tsum_eq_single 1 (fun y hy ↦ by
            have hemp : {w : ℕ → ℕ | w 0 = 1} ∩ {w : ℕ → ℕ | w 0 = y} = ∅ := by
              ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_and]; intro h1 h2; exact hy (h2.symm.trans h1)
            rw [hemp, measure_empty, zero_mul])]
          have hself : ({w : ℕ → ℕ | w 0 = 1} ∩ {w : ℕ → ℕ | w 0 = 1}) = {w | w 0 = 1} := by
            ext w; simp
          rw [hself, ← chainPointLaw_def, chainPointLaw_def, chainLaw_eval_zero,
            Measure.dirac_apply' 1 (measurableSet_singleton 1), Set.indicator_of_mem rfl,
            Pi.one_apply, one_mul, hPn 0, natEscapePMF_apply_zero]
          norm_num
        rw [measureReal_def, hmapB, hvalB, ENNReal.toReal_ofReal (by positivity)]
      calc
        1 / 2 = ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂mdpPointLaw P_c π 1 := by
          rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one, hmeasB]
        _ ≤ ∫ ω, g₂ ω ∂mdpPointLaw P_c π 1 :=
          integral_mono_ae ((integrable_const (1 : ℝ)).indicator hBm) hint₂ hle_ae
        _ = stoppedCost P_c ρ₂ E π 1 := (stoppedCost_def _ _ _ _ _).symm
    have hnsum₂ : ¬ Summable
        fun j : ↥H ↦ mdpGreenKernel P_c H π i₁ j * stageCostKernel ρ₂ H π j := by
      intro hs
      have hinj : Function.Injective (fun m : ℕ ↦ (⟨m + 1, by dsimp only [H, E]; simp⟩ : ↥H)) :=
        fun _ _ h ↦ by simpa using congrArg Subtype.val h
      have hcomp := hs.norm.comp_injective hinj
      have heq : (fun m : ℕ ↦ ‖mdpGreenKernel P_c H π i₁ ⟨m + 1, by dsimp only [H, E]; simp⟩ *
          stageCostKernel ρ₂ H π ⟨m + 1, by dsimp only [H, E]; simp⟩‖) =
          fun m : ℕ ↦ 1 / (m + 1 : ℝ) := by
        ext m
        have hπ1 : (π (m + 1) ()).toReal = 1 := by
          simp [π, purePolicy_apply, PMF.pure_apply]
        have hR : |stageCostKernel ρ₂ H π ⟨m + 1, by dsimp only [H, E]; simp⟩| = 1 := by
          rw [stageCostKernel_apply, tsum_fintype]
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hπ1, one_mul]
          dsimp only [ρ₂]; rw [ite_eq_right (fun h ↦ Nat.succ_ne_zero m h)]
          split_ifs <;> norm_num
        rw [norm_mul, Real.norm_of_nonneg (mdpGreenKernel_nonneg _ _ _ _ _), Real.norm_eq_abs,
          hG1 m, hR, mul_one]
      exact hnot_harm (heq ▸ hcomp)
    have hneq₂ : stoppedCost P_c ρ₂ E π 1 ≠
        ∑' j : ↥H, mdpGreenKernel P_c H π i₁ j * stageCostKernel ρ₂ H π j := by
      rw [tsum_eq_zero_of_not_summable hnsum₂]
      linarith
    exact ⟨P_c, π, ρ₁, ρ₂, hTrans, hρ₁_nonneg, hρ₁E,
      (fun _ x ↦ by dsimp only [ρ₁]; split_ifs <;> norm_num),
      hlin₁, hnint₁, hnsum₁, hρ₂E,
      (fun _ x ↦ by dsimp only [ρ₂]; split_ifs <;> norm_num),
      hint₂, hlow₂, hnsum₂, hneq₂⟩
  · let geomHalfPMF : PMF ℕ := ⟨fun u ↦ (1 / 2 : ℝ≥0∞) ^ (u + 1), by
      have hhas := (CompleteLattice.summable (f := fun u : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (u + 1))).hasSum
      rwa [geomHalfPMF_sum] at hhas⟩
    let P_c : Bool → ℕ → PMF Bool := fun _ _ ↦ PMF.pure true
    let π : Policy Bool ℕ := fun _ ↦ geomHalfPMF
    let ρ₃ : ℕ → Bool → ℝ := fun u x ↦ if x then 0 else (2 : ℝ) ^ (u + 1)
    let E : Set Bool := {true}; let H := Eᶜ
    have hTrans_all : ∀ π' : Policy Bool ℕ, IsTransientOn (inducedTransition P_c π') H := by
      intro π'; rw [isTransientOn_iff]; intro x _
      have hP_eq : ∀ y : Bool, inducedTransition P_c π' y = PMF.pure true := fun y ↦ by
        ext z; rw [inducedTransition_apply]
        simp [P_c]
      have hnull_succ : ∀ t : ℕ, chainPointLaw (inducedTransition P_c π') x
          {w : ℕ → Bool | w (t + 1) = false} = 0 := fun t ↦ by
        have hstep := chainLaw_inter_eval_succ (PMF.pure x).toMeasure (inducedTransition P_c π')
          (t := t) (A := Set.univ) MeasurableSet.univ false
        have heq : {w : ℕ → Bool | w (t + 1) = false} = Set.univ ∩ {w | w (t + 1) = false} := by
          ext w; simp
        rw [chainPointLaw_def, heq, ← PMF.toMeasure_pure, hstep]
        refine tsum_eq_zero_iff.2 fun y ↦ ?_
        rw [hP_eq y, PMF.pure_apply]; simp
      have hsub : {w : ℕ → Bool | ∃ᶠ t in atTop, w t ∈ H} ⊆
          ⋃ t : ℕ, {w : ℕ → Bool | w (t + 1) = false} := by
        intro w hw
        obtain ⟨t, ht1, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw 1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
        exact Set.mem_iUnion.2 ⟨m, by simpa [H, E] using htH⟩
      exact measure_mono_null hsub (measure_iUnion_null hnull_succ)
    have hρ₃_nn : ∀ u x, 0 ≤ ρ₃ u x := fun u x ↦ by dsimp only [ρ₃]; split_ifs <;> positivity
    have hρ₃E : ∀ u, ∀ e ∈ E, ρ₃ u e = 0 := fun u e he ↦ by
      simp [ρ₃, show e = true by simpa [E] using he]
    have hnsum_stage : ¬ Summable fun u : ℕ ↦ (π false u).toReal * ρ₃ u false := by
      have heq : (fun u : ℕ ↦ (π false u).toReal * ρ₃ u false) = fun _ ↦ (1 : ℝ) := by
        ext u
        have hpow : (((1 / 2 : ℝ≥0∞) ^ (u + 1)).toReal) = (1 / 2 : ℝ) ^ (u + 1) := by
          rw [ENNReal.toReal_pow]; norm_num
        dsimp only [π, geomHalfPMF, ρ₃]
        change (((1 / 2 : ℝ≥0∞) ^ (u + 1)).toReal) * (if false then 0 else (2 : ℝ) ^ (u + 1)) = 1
        rw [ite_eq_right (fun h ↦ Bool.false_ne_true h), hpow, one_div, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
      rw [heq]
      intro hs
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
    have hlin₃ : (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0)
        ∂mdpPointLaw P_c π false) = ⊤ := by
      have h0_le : ∀ ω : ℕ → Bool × ℕ,
          ENNReal.ofReal (rewardProcess ρ₃ 0 ω) ≤
            ∑' t : ℕ, ENNReal.ofReal (if (t : WithTop ℕ) ≤
              firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0) := fun ω ↦ by
        have h0w : ((0 : ℕ) : WithTop ℕ) ≤ firstHitTime E (fun n ↦ (ω n).1) := bot_le
        simpa [h0w] using le_tsum (fun t : ℕ ↦ ENNReal.ofReal (if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0)) 0
      let B : ℕ → Set (ℕ → Bool × ℕ) := fun u ↦ {ω | ω 0 = (false, u)}
      have hBm : ∀ u : ℕ, MeasurableSet (B u) := fun u ↦
        (measurableSet_singleton (false, u)).preimage (measurable_pi_apply 0)
      have hB_meas : ∀ u : ℕ, mdpPointLaw P_c π false (B u) = (1 / 2 : ℝ≥0∞) ^ (u + 1) := fun u ↦ by
        rw [mdpPointLaw_def, mdpPathLaw_def, chainLaw_eval_zero,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mdpInitPMF_apply]
        simp only [PMF.pure_apply, ↓reduceIte, one_mul]
        rfl
      have hge_top : ⊤ ≤ ∫⁻ ω, ENNReal.ofReal (rewardProcess ρ₃ 0 ω) ∂mdpPointLaw P_c π false := by
        have hdisj : Pairwise (Disjoint on B) := fun a b hab ↦ Set.disjoint_left.2 fun _ h1 h2 ↦
          hab (congrArg Prod.snd (h1.symm.trans h2))
        have hsum_B : (∑' u : ℕ, ∫⁻ ω in B u, ENNReal.ofReal (rewardProcess ρ₃ 0 ω)
            ∂mdpPointLaw P_c π false) ≤
            ∫⁻ ω, ENNReal.ofReal (rewardProcess ρ₃ 0 ω) ∂mdpPointLaw P_c π false := by
          rw [← lintegral_iUnion hBm hdisj]
          exact lintegral_mono' Measure.restrict_le_self le_rfl
        have hval_u : ∀ u : ℕ, ∫⁻ ω in B u, ENNReal.ofReal (rewardProcess ρ₃ 0 ω)
            ∂mdpPointLaw P_c π false = 1 := fun u ↦ by
          have hcon : Set.EqOn (fun ω ↦ ENNReal.ofReal (rewardProcess ρ₃ 0 ω))
              (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (u + 1))) (B u) := fun ω hω ↦ by
            have h0 : ω 0 = (false, u) := hω
            simp [rewardProcess_apply, h0, ρ₃]
          rw [setLIntegral_congr_fun (hBm u) hcon, setLIntegral_const, hB_meas u,
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
          rw [← mul_pow, show (2 : ℝ≥0∞) * (1 / 2) = 1 from by
            rw [mul_one_div]; exact ENNReal.div_self (by norm_num) (by norm_num), one_pow]
        simp_rw [hval_u, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hsum_B
        exact hsum_B
      exact eq_top_iff.2 (hge_top.trans (lintegral_mono h0_le))
    have hnint₃ : ¬ Integrable (fun ω ↦ ∑' t : ℕ, if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0)
        (mdpPointLaw P_c π false) := by
      intro hint
      have hae_hit : ∀ᵐ ω ∂mdpPointLaw P_c π false, firstHitTime E (fun n ↦ (ω n).1) ≠ ⊤ :=
        ae_firstHitTime_ne_top_of_isTransientOn P_c π (hTrans_all π) (by simp [E])
      have hae_eq : (fun ω ↦ ‖∑' t : ℕ, if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0‖ₑ)
          =ᵐ[mdpPointLaw P_c π false]
          fun ω ↦ ∑' t : ℕ, ENNReal.ofReal (if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0) := by
        refine hae_hit.mono fun ω hfin ↦ ?_
        obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.1 hfin
        have hfin_supp : ∀ t ≥ N + 1, (if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0) = 0 := fun t ht ↦ by
          rw [stoppedCost_integrand_eq_lt_bc hρ₃E, ← hN]
          have hnot : ¬ ((t : WithTop ℕ) < (N : WithTop ℕ)) := by
            simp only [Nat.cast_withTop, WithTop.coe_lt_coe, not_lt]; omega
          simp [hnot]
        have hsum_fin : ∑' t : ℕ, (if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0) =
            ∑ t ∈ Finset.range (N + 1), if (t : WithTop ℕ) ≤
              firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0 :=
          tsum_eq_sum fun t ht ↦ hfin_supp t (by simpa [Finset.mem_range] using ht)
        have htsum_fin : ∑' t : ℕ, ENNReal.ofReal (if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0) =
            ∑ t ∈ Finset.range (N + 1), ENNReal.ofReal (if (t : WithTop ℕ) ≤
              firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0) :=
          tsum_eq_sum fun t ht ↦ by
            rw [hfin_supp t (by simpa [Finset.mem_range] using ht), ENNReal.ofReal_zero]
        have hnn_sum : 0 ≤ ∑' t : ℕ, if (t : WithTop ℕ) ≤
            firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0 :=
          tsum_nonneg fun t ↦ by
            split_ifs
            · rw [rewardProcess_apply]; exact hρ₃_nn _ _
            · exact le_rfl
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn_sum, hsum_fin, htsum_fin,
          ENNReal.ofReal_sum_of_nonneg]
        intro t _
        split_ifs
        · rw [rewardProcess_apply]; exact hρ₃_nn _ _
        · exact le_rfl
      have htop : (∫⁻ ω, ‖∑' t : ℕ, if (t : WithTop ℕ) ≤
          firstHitTime E (fun n ↦ (ω n).1) then rewardProcess ρ₃ t ω else 0‖ₑ
          ∂mdpPointLaw P_c π false) = ⊤ :=
        (lintegral_congr_ae hae_eq).trans hlin₃
      exact hint.2.ne htop
    exact ⟨P_c, π, ρ₃, hTrans_all, hρ₃_nn, hρ₃E, hnsum_stage, hlin₃, hnint₃⟩

end Prop1InfiniteCounterexamples

end Papers.arxiv_2109_03307

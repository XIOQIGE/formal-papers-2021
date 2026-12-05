module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos A. Astudillo, Ekram Hossain, Nelson
   L. S. da Fonseca, "Random Access Based on Maximum Average Distance Code for Massive MTC in
   Cellular IoT Networks", arXiv:2105.12871 (v1), https://arxiv.org/abs/2105.12871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_12871.AnalyticalModel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expectation of Inferred Valid Codewords in Code-Expanded Random Access

This module formalizes the expectation `𝔼[V]` of the number of inferred valid codewords in
Section III (Theorem 2 and Equation (6)) of Astudillo, Hossain, and da Fonseca, *"Random Access
Based on Maximum Average Distance Code for Massive MTC in Cellular IoT Networks"*
(`arXiv:2105.12871v1`):

1. **Inferred valid codeword expectation and grant utilization bounds**
   (`selectedCodewords_subset_superframeInferredCodewords`, `expectedValidCodewords`,
   `one_le_expectedValidCodewords`, `expectedSelectedCodewords_le_expectedValidCodewords`,
   `expectedGrantUtil_le_one`, `superframe_grantUtil_eq`): inclusion of selected codewords inside
   inferred valid codewords, `1 ≤ 𝔼[V]` for `1 ≤ K`, `𝔼[C] ≤ 𝔼[V]`, `𝔼[η] ≤ 1`, and per-outcome
   `P_alloc` cancellation `(C(ω) * P_alloc) / (V(ω) * P_alloc) = C(ω) / V(ω)`.
2. **General-`n` inclusion-exclusion expectation formula** (`expectedValidCodewords_eq_sum_incExc`):
   exact inclusion-exclusion formula for `𝔼[V]` over nonempty subsets `S ⊆ Fin n`.
3. **Theorem 2 closed-form expectation for `n = 2`** (`nonempty_of_forall_coordProb_eq`,
   `theorem_two_expectedValidCodewords`, `theorem_two_expectedValidCodewords_div`,
   `theorem_two_expectedValidCodewords_subAlphabet`, `optCeRACode_nonempty`, `ceraCode_nonempty`,
   `expectedValidCodewords_optCeRA`, `expectedValidCodewords_cera`, `expectedValidCodewords_zero`,
   `expectedValidCodewords_one`): proof that for any code `C ⊆ Fin 2 → Fin r` (`r ≤ q`) with
   uniform coordinate marginal `π_i(j) = r⁻¹`,
   `𝔼[V] = |C| * (1 - (2 * (1 - r⁻¹)^K - (1 - 2 * r⁻¹ + |C|⁻¹)^K))`, together with explicit
   specializations to `(2, q, k)`-OptCeRA, sub-alphabet `(2, a)`-CeRA, and `K = 0, 1`.

## Main declarations

- `Papers.arxiv_2105_12871.selectedCodewords_subset_superframeInferredCodewords`,
  `Papers.arxiv_2105_12871.expectedValidCodewords`,
  `Papers.arxiv_2105_12871.expectedValidCodewords_def`,
  `Papers.arxiv_2105_12871.one_le_expectedValidCodewords`,
  `Papers.arxiv_2105_12871.expectedSelectedCodewords_le_expectedValidCodewords`,
  `Papers.arxiv_2105_12871.expectedGrantUtil_le_one`,
  `Papers.arxiv_2105_12871.superframe_grantUtil_eq`.
- `Papers.arxiv_2105_12871.expectedValidCodewords_eq_sum_incExc`,
  `Papers.arxiv_2105_12871.nonempty_of_forall_coordProb_eq`,
  `Papers.arxiv_2105_12871.theorem_two_expectedValidCodewords`,
  `Papers.arxiv_2105_12871.theorem_two_expectedValidCodewords_div`,
  `Papers.arxiv_2105_12871.theorem_two_expectedValidCodewords_subAlphabet`,
  `Papers.arxiv_2105_12871.optCeRACode_nonempty`, `Papers.arxiv_2105_12871.ceraCode_nonempty`,
  `Papers.arxiv_2105_12871.expectedValidCodewords_optCeRA`,
  `Papers.arxiv_2105_12871.expectedValidCodewords_cera`,
  `Papers.arxiv_2105_12871.expectedValidCodewords_zero`,
  `Papers.arxiv_2105_12871.expectedValidCodewords_one`.

## Source correspondence

- Section III (Theorem 2 and Eq. (6)): `selectedCodewords_subset_superframeInferredCodewords`,
  `expectedValidCodewords`, `one_le_expectedValidCodewords`,
  `expectedSelectedCodewords_le_expectedValidCodewords`, `expectedGrantUtil_le_one`,
  `superframe_grantUtil_eq`, `expectedValidCodewords_eq_sum_incExc`,
  `theorem_two_expectedValidCodewords`, `theorem_two_expectedValidCodewords_div`,
  `theorem_two_expectedValidCodewords_subAlphabet`, `expectedValidCodewords_optCeRA`,
  `expectedValidCodewords_cera`.
-/

@[expose] public section

namespace Papers.arxiv_2105_12871

open Finset
open scoped BigOperators

/-! ### Expectation of inferred valid codewords -/

section ExpectedValidCodewords

/-- Every selected codeword in `C` is inferred by the base station in superframe outcome `ω`. -/
theorem selectedCodewords_subset_superframeInferredCodewords {K n r : ℕ}
    (C : Finset (Fin n → Fin r)) (ω : Fin K → (Fin n → Fin r)) :
    selectedCodewords C ω ⊆ superframeInferredCodewords C ω := by
  intro c hc
  obtain ⟨hcC, d, rfl⟩ := mem_selectedCodewords_iff.mp hc
  exact mem_superframeInferredCodewords_iff.mpr ⟨hcC, fun _ ↦ ⟨d, rfl⟩⟩

/-- Expected number `𝔼[V]` of valid codewords inferred by the base station in a superframe. -/
noncomputable def expectedValidCodewords (K : ℕ) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) : ℝ :=
  superframeExpectation K C hC (fun ω ↦ ((superframeInferredCodewords C ω).card : ℝ))

/-- Definitional unfolding of `expectedValidCodewords`. -/
lemma expectedValidCodewords_def (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) :
    expectedValidCodewords K C hC =
      superframeExpectation K C hC (fun ω ↦ ((superframeInferredCodewords C ω).card : ℝ)) := rfl

/-- When at least one device transmits (`1 ≤ K`), at least one valid codeword is inferred in
every superframe outcome, so `1 ≤ expectedValidCodewords K C hC`. -/
theorem one_le_expectedValidCodewords {K : ℕ} (hK : 1 ≤ K) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) :
    1 ≤ expectedValidCodewords K C hC := by
  rw [expectedValidCodewords_def, superframeExpectation_eq_sum]; let d₀ : Fin K := ⟨0, hK⟩
  have hle : ∀ ω : Fin K → (Fin n → Fin r),
      (superframePMF K C hC ω).toReal ≤
        (superframePMF K C hC ω).toReal * ((superframeInferredCodewords C ω).card : ℝ) := by
    intro ω; by_cases hmem : ∀ d : Fin K, ω d ∈ C
    · exact le_mul_of_one_le_right ENNReal.toReal_nonneg (Nat.one_le_cast.mpr
        (Finset.card_pos.mpr ⟨ω d₀, transmitted_mem_superframeInferredCodewords hmem d₀⟩))
    · rw [superframePMF_toReal]; simp only [hmem, ↓reduceIte, zero_mul, le_rfl]
  calc (1 : ℝ) = ∑ ω : Fin K → (Fin n → Fin r), (superframePMF K C hC ω).toReal :=
        (sum_toReal_superframePMF K C hC).symm
    _ ≤ ∑ ω : Fin K → (Fin n → Fin r),
        (superframePMF K C hC ω).toReal * ((superframeInferredCodewords C ω).card : ℝ) :=
      Finset.sum_le_sum fun ω _ ↦ hle ω

/-- The expected number of distinct selected codewords never exceeds the expected number of
inferred valid codewords: `𝔼[C] ≤ 𝔼[V]`. -/
theorem expectedSelectedCodewords_le_expectedValidCodewords (K : ℕ) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) :
    expectedSelectedCodewords K C hC ≤ expectedValidCodewords K C hC := by
  rw [expectedSelectedCodewords_def, expectedValidCodewords_def,
    superframeExpectation_eq_sum, superframeExpectation_eq_sum]
  refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact Nat.cast_le.mpr
    (Finset.card_le_card (selectedCodewords_subset_superframeInferredCodewords C ω))

/-- Whenever at least one device transmits (`1 ≤ K`), expected grant utilization
`𝔼[η] = 𝔼[C] / 𝔼[V]` is at most `1`. -/
theorem expectedGrantUtil_le_one {K : ℕ} (hK : 1 ≤ K) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) :
    expectedGrantUtil (expectedSelectedCodewords K C hC) (expectedValidCodewords K C hC) ≤ 1 := by
  rw [expectedGrantUtil_def]
  exact (div_le_one (lt_of_lt_of_le zero_lt_one (one_le_expectedValidCodewords hK C hC))).mpr
    (expectedSelectedCodewords_le_expectedValidCodewords K C hC)

/-- Outcome-wise grant utilization identity `U(ω) / G(ω) = C(ω) / V(ω)` with `U(ω) ≤ G(ω)` when
`1 ≤ K`, `0 < R`, and every device transmits a codeword in `C`. -/
theorem superframe_grantUtil_eq {K : ℕ} (hK : 1 ≤ K) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) (R : ℝ) (hR : 0 < R)
    (ω : Fin K → (Fin n → Fin r)) (hω : ∀ d : Fin K, ω d ∈ C) :
    let pAlloc := resourceAllocProb R (expectedValidCodewords K C hC)
    let cVal : ℝ := (selectedCodewords C ω).card
    let vVal : ℝ := (superframeInferredCodewords C ω).card
    (cVal * pAlloc) / (vVal * pAlloc) = cVal / vVal ∧ (cVal * pAlloc) / (vVal * pAlloc) ≤ 1 := by
  intro pAlloc cVal vVal
  have hp : 0 < pAlloc := resourceAllocProb_pos hR
  have hcancel : (cVal * pAlloc) / (vVal * pAlloc) = cVal / vVal :=
    grantUtil_cancel_resourceAllocProb cVal vVal R (expectedValidCodewords K C hC) hp
  have hvpos : (0 : ℝ) < vVal := by
    have hmem : ω ⟨0, hK⟩ ∈ superframeInferredCodewords C ω :=
      transmitted_mem_superframeInferredCodewords hω ⟨0, hK⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
  have hcv : cVal ≤ vVal := Nat.cast_le.mpr
    (Finset.card_le_card (selectedCodewords_subset_superframeInferredCodewords C ω))
  exact ⟨hcancel, hcancel ▸ (div_le_one hvpos).mpr hcv⟩

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ S ∈ A.powerset, (-1 : ℝ) ^ S.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]; intro t hts hti; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hti
      exact ha (Finset.mem_powerset.mp hts (Finset.mem_insert_self a u))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro u hu v hv heq; ext x
      have hx := Finset.ext_iff.mp heq x; simp only [Finset.mem_insert] at hx
      rcases eq_or_ne x a with rfl | hxa
      · exact ⟨fun h ↦ absurd h (fun h' ↦ ha (Finset.mem_powerset.mp hu h')),
          fun h ↦ absurd h (fun h' ↦ ha (Finset.mem_powerset.mp hv h'))⟩
      · simpa [hxa] using hx
    have hcard : ∀ u ∈ s.powerset,
        (-1 : ℝ) ^ (insert a u).card = - (-1 : ℝ) ^ u.card := fun u hu ↦ by
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hu h)), pow_succ]; ring
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, Finset.sum_congr rfl hcard,
      Finset.sum_neg_distrib, add_neg_cancel]; simp [Finset.insert_ne_empty a s]

private lemma indicator_empty_eq_incExc {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) :
    (if A = ∅ then (1 : ℝ) else 0) =
      1 - ∑ S ∈ U.powerset.erase ∅,
        (-1 : ℝ) ^ (S.card - 1) * (if S ⊆ A then (1 : ℝ) else 0) := by
  have hsub : U.powerset.erase ∅ = (U.powerset \ A.powerset) ∪ (A.powerset.erase ∅) := by
    ext S; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_powerset]
    exact ⟨fun ⟨h1, h2⟩ ↦ if hSA : S ⊆ A then Or.inr ⟨h1, hSA⟩ else Or.inl ⟨h2, hSA⟩,
      fun h ↦ h.elim (fun ⟨h2, hSA⟩ ↦ ⟨fun h0 ↦ hSA (h0 ▸ Finset.empty_subset A), h2⟩)
        fun ⟨h1, hSA⟩ ↦ ⟨h1, hSA.trans hAU⟩⟩
  have hdisj : Disjoint (U.powerset \ A.powerset) (A.powerset.erase ∅) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_erase.mp h2).2
  have hzero : ∑ S ∈ U.powerset \ A.powerset,
      (-1 : ℝ) ^ (S.card - 1) * (if S ⊆ A then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by
      have hnot : ¬ S ⊆ A := fun hSA ↦ (Finset.mem_sdiff.mp hS).2 (Finset.mem_powerset.mpr hSA)
      simp [hnot]
  have hA : ∑ S ∈ A.powerset.erase ∅,
      (-1 : ℝ) ^ (S.card - 1) * (if S ⊆ A then (1 : ℝ) else 0) =
      1 - (if A = ∅ then (1 : ℝ) else 0) := by
    have hterm : ∀ S ∈ A.powerset.erase ∅,
        (-1 : ℝ) ^ (S.card - 1) * (if S ⊆ A then (1 : ℝ) else 0) = - (-1 : ℝ) ^ S.card := by
      intro S hS; obtain ⟨hS0, hSA⟩ := Finset.mem_erase.mp hS
      have hsubSA : S ⊆ A := Finset.mem_powerset.mp hSA; simp only [hsubSA, ↓reduceIte, mul_one]
      have hpow : (-1 : ℝ) ^ S.card = (-1 : ℝ) ^ (S.card - 1) * (-1 : ℝ) := by
        rw [← pow_succ,
          Nat.sub_add_cancel (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0))]
      linarith
    have hpowsum := sum_powerset_neg_one_pow A
    rw [← Finset.insert_erase (Finset.empty_mem_powerset A),
      Finset.sum_insert (Finset.notMem_erase ∅ A.powerset), Finset.card_empty, pow_zero] at hpowsum
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]; linarith
  rw [hsub, Finset.sum_union hdisj, hzero, zero_add, hA]; ring

/-- General-`n` inclusion-exclusion expectation formula for `expectedValidCodewords K C hC`. -/
theorem expectedValidCodewords_eq_sum_incExc (K : ℕ) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) :
    expectedValidCodewords K C hC =
      ∑ c ∈ C, (1 - ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        (-1 : ℝ) ^ (S.card - 1) *
          (((C.filter (fun x ↦ ∀ i ∈ S, x i ≠ c i)).card : ℝ) / (C.card : ℝ)) ^ K) := by
  classical
  rw [expectedValidCodewords_def, superframeExpectation_card_subset K C hC
    (superframeInferredCodewords C) (fun ω ↦ by
      rw [superframeInferredCodewords_def, inferredCodewords_def]; exact Finset.filter_subset _ _)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  let miss : (Fin K → (Fin n → Fin r)) → Finset (Fin n) :=
    fun ω ↦ Finset.univ.filter (fun i : Fin n ↦ ∀ d : Fin K, ω d i ≠ c i)
  have hemp : ∀ ω : Fin K → (Fin n → Fin r),
      c ∈ superframeInferredCodewords C ω ↔ miss ω = ∅ := fun ω ↦ by
    rw [mem_superframeInferredCodewords_iff, and_iff_right hc, Finset.eq_empty_iff_forall_notMem]
    simp [miss]
  simp_rw [hemp, superframeProb_eq_sum]
  have hterm : ∀ ω : Fin K → (Fin n → Fin r),
      (if miss ω = ∅ then (superframePMF K C hC ω).toReal else 0) =
        (superframePMF K C hC ω).toReal -
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
            (-1 : ℝ) ^ (S.card - 1) *
              (if ∀ d : Fin K, ω d ∈ C.filter (fun x ↦ ∀ i ∈ S, x i ≠ c i) then
                (superframePMF K C hC ω).toReal else 0) := by
    intro ω; by_cases hCω : ∀ d : Fin K, ω d ∈ C
    · have hmul := congrArg (· * (superframePMF K C hC ω).toReal)
        (indicator_empty_eq_incExc Finset.univ (miss ω) (Finset.subset_univ _))
      have hsub : ∀ S : Finset (Fin n),
          S ⊆ miss ω ↔ ∀ d : Fin K, ω d ∈ C.filter (fun x ↦ ∀ i ∈ S, x i ≠ c i) := fun S ↦ by
        simp only [miss, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h d ↦ ⟨hCω d, fun i hi ↦ h hi d⟩, fun h i hi d ↦ (h d).2 i hi⟩
      rw [ite_mul, one_mul, zero_mul, sub_mul, Finset.sum_mul] at hmul; rw [hmul]; congr 1
      · exact one_mul _
      · refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hS' : (∀ d : Fin K, ω d ∈ C.filter (fun x ↦ ∀ i ∈ S, x i ≠ c i)) ↔ S ⊆ miss ω :=
          (hsub S).symm
        simp only [hS']; split_ifs <;> simp
    · have hzero : (superframePMF K C hC ω).toReal = 0 := by rw [superframePMF_toReal]; simp [hCω]
      simp [hzero]
  simp_rw [hterm]; rw [Finset.sum_sub_distrib, sum_toReal_superframePMF]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.mul_sum, ← superframeProb_eq_sum, superframeProb_forall_mem, Finset.inter_filter,
    Finset.inter_self, div_pow]

/-- Any code `C ⊆ Fin n → Fin r` with `0 < n`, `0 < r`, and uniform single-coordinate symbol
probabilities `coordProb C i j = r⁻¹` is nonempty. -/
theorem nonempty_of_forall_coordProb_eq {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (C : Finset (Fin n → Fin r))
    (hpi : ∀ (i : Fin n) (j : Fin r), coordProb C i j = (r : ℝ)⁻¹) :
    C.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
  have hzero : coordProb (∅ : Finset (Fin n → Fin r)) ⟨0, hn⟩ ⟨0, hr⟩ = 0 := by
    rw [coordProb_eq_coordSymbolFreq, PaperLib.InformationTheory.coordSymbolFreq_empty]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr hr.ne') (hzero.symm.trans (hpi ⟨0, hn⟩ ⟨0, hr⟩)).symm

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x ↦ ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma filter_coord_eq_card_div {r : ℕ} (hr : 0 < r) (C : Finset (Fin 2 → Fin r))
    (hC : C.Nonempty) (hpi : ∀ (i : Fin 2) (j : Fin r), coordProb C i j = (r : ℝ)⁻¹)
    (i : Fin 2) (j : Fin r) :
    ((C.filter (fun x ↦ x i = j)).card : ℝ) = (C.card : ℝ) * (r : ℝ)⁻¹ := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hfreq : PaperLib.InformationTheory.coordSymbolFreq C i j = (Fintype.card (Fin r) : ℝ)⁻¹ := by
    simpa [coordProb_eq_coordSymbolFreq] using hpi i j
  rw [PaperLib.InformationTheory.coordSymbolFreq_eq_inv_iff hC i j, TauCeti.coordSymbolCount_def,
    Fintype.card_fin] at hfreq
  have hcast : ((C.filter (fun x ↦ x i = j)).card : ℝ) * (r : ℝ) = (C.card : ℝ) :=
    mod_cast hfreq
  rwa [eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.mpr hr.ne')]

/-- Closed-form formula for the expected number of inferred valid codewords `𝔼[V]` when `n = 2`
and every coordinate has uniform symbol distribution `r⁻¹`. -/
theorem theorem_two_expectedValidCodewords {K r : ℕ} (hr : 0 < r)
    (C : Finset (Fin 2 → Fin r))
    (hpi : ∀ (i : Fin 2) (j : Fin r), coordProb C i j = (r : ℝ)⁻¹) :
    let hC := nonempty_of_forall_coordProb_eq (by decide) hr C hpi
    expectedValidCodewords K C hC =
      (C.card : ℝ) *
        (1 - (2 * (1 - (r : ℝ)⁻¹) ^ K - (1 - 2 * (r : ℝ)⁻¹ + (C.card : ℝ)⁻¹) ^ K)) := by
  intro hC; rw [expectedValidCodewords_eq_sum_incExc K C hC]
  have hU : (Finset.univ : Finset (Fin 2)).powerset.erase ∅ =
      ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have hC0 : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have hterm : ∀ c ∈ C,
      (1 - ∑ S ∈ (Finset.univ : Finset (Fin 2)).powerset.erase ∅,
        (-1 : ℝ) ^ (S.card - 1) *
          (((C.filter (fun x ↦ ∀ i ∈ S, x i ≠ c i)).card : ℝ) / (C.card : ℝ)) ^ K) =
        1 - (2 * (1 - (r : ℝ)⁻¹) ^ K - (1 - 2 * (r : ℝ)⁻¹ + (C.card : ℝ)⁻¹) ^ K) := by
    intro c hc
    rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hsingle : ∀ i : Fin 2,
        ((C.filter (fun x ↦ ∀ idx ∈ ({i} : Finset (Fin 2)), x idx ≠ c idx)).card : ℝ) /
          (C.card : ℝ) = 1 - (r : ℝ)⁻¹ := by
      intro i
      have hfilt : C.filter (fun x ↦ ∀ idx ∈ ({i} : Finset (Fin 2)), x idx ≠ c idx) =
          C.filter (fun x ↦ x i ≠ c i) := by ext x; simp
      have hcast : ((C.filter (fun x ↦ x i = c i)).card : ℝ) +
          ((C.filter (fun x ↦ x i ≠ c i)).card : ℝ) = (C.card : ℝ) :=
        mod_cast card_filter_add_card_filter_not C (fun x ↦ x i = c i)
      have hsub : ((C.filter (fun x ↦ x i ≠ c i)).card : ℝ) =
          (C.card : ℝ) - ((C.filter (fun x ↦ x i = c i)).card : ℝ) := by linarith
      rw [hfilt, hsub, filter_coord_eq_card_div hr C hC hpi i (c i)]; field_simp
    have hpair :
        ((C.filter (fun x ↦ ∀ i ∈ ({0, 1} : Finset (Fin 2)), x i ≠ c i)).card : ℝ) /
          (C.card : ℝ) = 1 - 2 * (r : ℝ)⁻¹ + (C.card : ℝ)⁻¹ := by
      set A₀ := C.filter (fun x ↦ x 0 = c 0); set A₁ := C.filter (fun x ↦ x 1 = c 1)
      have hinter : A₀ ∩ A₁ = {c} := by
        ext x; simp only [A₀, A₁, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨⟨_, h0⟩, ⟨_, h1⟩⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
          by rintro rfl; exact ⟨⟨hc, rfl⟩, ⟨hc, rfl⟩⟩⟩
      have hunion_card : (A₀ ∪ A₁).card + 1 = A₀.card + A₁.card := by
        simpa [hinter] using Finset.card_union_add_card_inter A₀ A₁
      have h1 : C.filter (fun x ↦ x 0 = c 0 ∨ x 1 = c 1) = A₀ ∪ A₁ := by
        ext x; simp only [A₀, A₁, Finset.mem_filter, Finset.mem_union]; tauto
      have h2 : C.filter (fun x ↦ ¬ (x 0 = c 0 ∨ x 1 = c 1)) =
          C.filter (fun x ↦ ∀ i ∈ ({0, 1} : Finset (Fin 2)), x i ≠ c i) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq]; tauto
      have hcomp : (A₀ ∪ A₁).card +
          (C.filter (fun x ↦ ∀ i ∈ ({0, 1} : Finset (Fin 2)), x i ≠ c i)).card = C.card := by
        have hp := card_filter_add_card_filter_not C (fun x ↦ x 0 = c 0 ∨ x 1 = c 1)
        rwa [h1, h2] at hp
      have hcast_u : ((A₀ ∪ A₁).card : ℝ) + 1 = (A₀.card : ℝ) + (A₁.card : ℝ) :=
        mod_cast hunion_card
      have hcast_c : ((A₀ ∪ A₁).card : ℝ) +
          ((C.filter (fun x ↦ ∀ i ∈ ({0, 1} : Finset (Fin 2)), x i ≠ c i)).card : ℝ) =
          (C.card : ℝ) := mod_cast hcomp
      have hnum : ((C.filter (fun x ↦ ∀ i ∈ ({0, 1} : Finset (Fin 2)), x i ≠ c i)).card : ℝ) =
          (C.card : ℝ) - (A₀.card : ℝ) - (A₁.card : ℝ) + 1 := by linarith
      rw [hnum, filter_coord_eq_card_div hr C hC hpi 0 (c 0),
        filter_coord_eq_card_div hr C hC hpi 1 (c 1)]; field_simp; ring
    have hc0 : ({0} : Finset (Fin 2)).card = 1 := by decide
    have hc1 : ({1} : Finset (Fin 2)).card = 1 := by decide
    have hc01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    rw [hsingle 0, hsingle 1, hpair, hc0, hc1, hc01]; norm_num; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- Division form of `theorem_two_expectedValidCodewords` with `(1 : ℝ) / r` and `(1 : ℝ) / C.card`.
-/
theorem theorem_two_expectedValidCodewords_div {K r : ℕ} (hr : 0 < r)
    (C : Finset (Fin 2 → Fin r))
    (hpi : ∀ (i : Fin 2) (j : Fin r), coordProb C i j = (r : ℝ)⁻¹) :
    let hC := nonempty_of_forall_coordProb_eq (by decide) hr C hpi
    expectedValidCodewords K C hC =
      (C.card : ℝ) *
        (1 - (2 * (1 - (1 : ℝ) / r) ^ K - (1 - 2 / (r : ℝ) + (1 : ℝ) / C.card) ^ K)) := by
  intro hC; rw [theorem_two_expectedValidCodewords hr C hpi]; simp only [one_div]; ring

private lemma expectedValidCodewords_comp_injective (K n a q : ℕ) (ψ : Fin a → Fin q)
    (hψ : Function.Injective ψ) (C' : Finset (Fin n → Fin a)) (hC' : C'.Nonempty) :
    let φ : (Fin n → Fin a) → (Fin n → Fin q) := fun x i ↦ ψ (x i)
    expectedValidCodewords K (C'.image φ) (hC'.image φ) = expectedValidCodewords K C' hC' := by
  classical
  intro φ
  have hφ : Function.Injective φ := fun _ _ h ↦ funext fun i ↦ hψ (congrFun h i)
  set C := C'.image φ
  let hC : C.Nonempty := hC'.image φ
  change expectedValidCodewords K C hC = expectedValidCodewords K C' hC'
  let Φ : (Fin K → (Fin n → Fin a)) → (Fin K → (Fin n → Fin q)) := fun ω d ↦ φ (ω d)
  have hΦ_inj : Function.Injective Φ := fun ω₁ ω₂ h ↦ funext fun d ↦ hφ (congrFun h d)
  have hcard_inf : ∀ ω : Fin K → (Fin n → Fin a),
      (superframeInferredCodewords C (Φ ω)).card =
        (superframeInferredCodewords C' ω).card := by
    intro ω
    have himg : superframeInferredCodewords C (Φ ω) =
        (superframeInferredCodewords C' ω).image φ := by
      ext y; simp only [mem_superframeInferredCodewords_iff, Finset.mem_image, C]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hdet⟩; refine ⟨x, ⟨hx, fun i ↦ ?_⟩, rfl⟩
        obtain ⟨d, hd⟩ := hdet i
        exact ⟨d, hψ (by simpa [Φ, φ] using hd)⟩
      · rintro ⟨x, ⟨hx, hdet⟩, rfl⟩; refine ⟨⟨x, hx, rfl⟩, fun i ↦ ?_⟩
        obtain ⟨d, hd⟩ := hdet i; exact ⟨d, by simp [Φ, φ, hd]⟩
    rw [himg, Finset.card_image_of_injective _ hφ]
  have himg_univ : (Finset.univ : Finset (Fin K → (Fin n → Fin q))).filter
      (fun ω' ↦ ∀ d : Fin K, ω' d ∈ C) =
      ((Finset.univ : Finset (Fin K → (Fin n → Fin a))).filter
        (fun ω ↦ ∀ d : Fin K, ω d ∈ C')).image Φ := by
    ext ω'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, C]
    constructor
    · intro hmem
      choose g hg using hmem
      exact ⟨g, fun d ↦ (hg d).1, funext fun d ↦ (hg d).2⟩
    · rintro ⟨ω, hωC', rfl⟩ d
      exact ⟨ω d, hωC' d, rfl⟩
  rw [expectedValidCodewords_def, superframeExpectation_eq_sum, expectedValidCodewords_def,
    superframeExpectation_eq_sum]
  have hcard_C : (C.card : ℝ) = (C'.card : ℝ) := by
    rw [show C = C'.image φ from rfl, Finset.card_image_of_injective _ hφ]
  have hpt : ∀ ω' : Fin K → (Fin n → Fin q),
      (superframePMF K C hC ω').toReal *
          ((superframeInferredCodewords C ω').card : ℝ) =
        if ∀ d : Fin K, ω' d ∈ C then (C'.card : ℝ)⁻¹ ^ K *
          ((superframeInferredCodewords C ω').card : ℝ)
        else 0 := fun ω' ↦ by
    rw [superframePMF_toReal, hcard_C]
    split_ifs <;> ring
  have hpt' : ∀ ω : Fin K → (Fin n → Fin a),
      (superframePMF K C' hC' ω).toReal *
          ((superframeInferredCodewords C' ω).card : ℝ) =
        if ∀ d : Fin K, ω d ∈ C' then (C'.card : ℝ)⁻¹ ^ K *
          ((superframeInferredCodewords C' ω).card : ℝ)
        else 0 := fun ω ↦ by
    rw [superframePMF_toReal]
    split_ifs <;> ring
  simp_rw [hpt, hpt', ← Finset.sum_filter]
  rw [himg_univ, Finset.sum_image (fun _ _ _ _ h ↦ hΦ_inj h)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [hcard_inf ω]

/-- Sub-alphabet form of the expected valid codewords formula: if `C ⊆ Fin 2 → Fin q` uses only
preambles in a nonempty `r`-element subset `S : Finset (Fin q)` (`S.card = r`, so `r ≤ q`) and has
uniform coordinate distribution `r⁻¹` over `S`, then `𝔼[V]` satisfies the same closed-form
expression. -/
theorem theorem_two_expectedValidCodewords_subAlphabet {K r q : ℕ} (hr : 0 < r)
    (S : Finset (Fin q)) (hS : S.card = r) (C : Finset (Fin 2 → Fin q))
    (hsub : ∀ c ∈ C, ∀ i : Fin 2, c i ∈ S)
    (hpi : ∀ (i : Fin 2), ∀ j ∈ S, coordProb C i j = (r : ℝ)⁻¹) :
    let hC : C.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hS ▸ hr)
      have h0 : coordProb (∅ : Finset (Fin 2 → Fin q)) 0 j₀ = 0 := by
        rw [coordProb_eq_coordSymbolFreq, PaperLib.InformationTheory.coordSymbolFreq_empty]
      exact inv_ne_zero (Nat.cast_ne_zero.mpr hr.ne') (h0.symm.trans (hpi 0 j₀ hj₀)).symm
    expectedValidCodewords K C hC =
      (C.card : ℝ) *
        (1 - (2 * (1 - (r : ℝ)⁻¹) ^ K - (1 - 2 * (r : ℝ)⁻¹ + (C.card : ℝ)⁻¹) ^ K)) := by
  classical
  intro hC
  let e : S ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hS])
  let ψ : Fin r → Fin q := fun a ↦ (e.symm a).1
  have hψ : Function.Injective ψ := Subtype.val_injective.comp e.symm.injective
  let φ : (Fin 2 → Fin r) → (Fin 2 → Fin q) := fun x i ↦ ψ (x i)
  have hφ : Function.Injective φ := fun x y h ↦ funext fun i ↦ hψ (congrFun h i)
  let C' : Finset (Fin 2 → Fin r) := Finset.univ.filter (fun x ↦ φ x ∈ C)
  have hC_eq : C'.image φ = C := by
    ext c; simp only [C', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hc ↦ ⟨fun i ↦ e ⟨c i, hsub c hc i⟩, ?_⟩⟩
    have hfun : φ (fun i ↦ e ⟨c i, hsub c hc i⟩) = c := funext fun i ↦ by simp [φ, ψ]
    exact ⟨by rw [hfun]; exact hc, hfun⟩
  have hC'_ne : C'.Nonempty := by
    obtain ⟨c, hc⟩ := hC
    have hmem : c ∈ C'.image φ := hC_eq ▸ hc
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hmem
    exact ⟨x, hx⟩
  have hcard_eq : C'.card = C.card := by
    rw [← hC_eq, Finset.card_image_of_injective _ hφ]
  have hpi' : ∀ (i : Fin 2) (a : Fin r), coordProb C' i a = (r : ℝ)⁻¹ := by
    intro i a
    have hfilt_eq : (C'.filter (fun x ↦ x i = a)).card = (C.filter (fun y ↦ y i = ψ a)).card := by
      refine Finset.card_bij (fun x _ ↦ φ x) ?_ (fun _ _ _ _ h ↦ hφ h) ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨(Finset.mem_filter.mp hx.1).2, by simp [φ, hx.2]⟩
      · intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hC_eq ▸ hy.1)
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, hψ hy.2⟩, rfl⟩
    have hcp : ∀ {m : ℕ} (D : Finset (Fin 2 → Fin m)) (i₀ : Fin 2) (j₀ : Fin m),
        coordProb D i₀ j₀ = ((D.filter (fun x ↦ x i₀ = j₀)).card : ℝ) / (D.card : ℝ) := by
      intro m D i₀ j₀
      rw [coordProb_eq_coordSymbolFreq, PaperLib.InformationTheory.coordSymbolFreq_def,
        TauCeti.coordSymbolCount_def]
    rw [hcp C' i a, hfilt_eq, hcard_eq, ← hcp C i (ψ a)]
    exact hpi i (ψ a) (e.symm a).2
  have hcongr : ∀ {D₁ D₂ : Finset (Fin 2 → Fin q)} (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty),
      D₁ = D₂ → expectedValidCodewords K D₁ h₁ = expectedValidCodewords K D₂ h₂ := by
    rintro D _ h₁ h₂ rfl
    rfl
  have hexp_eq : expectedValidCodewords K C hC = expectedValidCodewords K C' hC'_ne := by
    have h1 := expectedValidCodewords_comp_injective K 2 r q ψ hψ C' hC'_ne
    dsimp only at h1
    exact (hcongr (hC'_ne.image φ) hC hC_eq).symm.trans h1
  rw [hexp_eq, theorem_two_expectedValidCodewords hr C' hpi', hcard_eq]

/-- Nonemptiness of the `(n, q, k)`-OptCeRA code when `0 < n`, `0 < q`, and `1 ≤ k ≤ q ^ (n - 1)`.
-/
theorem optCeRACode_nonempty {n q k : ℕ} (hn : 0 < n) (hq : 0 < q) (hk1 : 1 ≤ k)
    (hk2 : k ≤ q ^ (n - 1)) :
    (optCeRACode n q k hq).Nonempty :=
  Finset.card_pos.mp (by rw [card_optCeRACode hn hq hk2]; exact Nat.mul_pos hq hk1)

/-- Nonemptiness of the sub-alphabet CeRA code `ceraCode n a q haq` when `0 < a`. -/
theorem ceraCode_nonempty {n a q : ℕ} (ha : 0 < a) (haq : a ≤ q) :
    (ceraCode n a q haq).Nonempty :=
  Finset.card_pos.mp (by rw [card_ceraCode]; exact Nat.pow_pos ha)

/-- Closed-form expectation `𝔼[V]` for the `(2, q, k)`-OptCeRA code (`0 < q`, `1 ≤ k ≤ q`). -/
theorem expectedValidCodewords_optCeRA (K : ℕ) {q k : ℕ} (hq : 0 < q) (hk1 : 1 ≤ k)
    (hk2 : k ≤ q) :
    let hC : (optCeRACode 2 q k hq).Nonempty :=
      optCeRACode_nonempty (by decide) hq hk1 (by simpa using hk2)
    expectedValidCodewords K (optCeRACode 2 q k hq) hC =
      (q : ℝ) * (k : ℝ) *
        (1 - (2 * (1 - (q : ℝ)⁻¹) ^ K -
          (1 - 2 * (q : ℝ)⁻¹ + ((q : ℝ) * (k : ℝ))⁻¹) ^ K)) := by
  intro hC; have hk2' : k ≤ q ^ (2 - 1) := by simpa using hk2
  have hpi : ∀ (i : Fin 2) (j : Fin q), coordProb (optCeRACode 2 q k hq) i j = (q : ℝ)⁻¹ :=
    coordProb_optCeRACode hq hk1 hk2'
  have hcard : ((optCeRACode 2 q k hq).card : ℝ) = (q : ℝ) * (k : ℝ) :=
    mod_cast card_optCeRACode (by decide) hq hk2'
  simpa only [hcard] using
    theorem_two_expectedValidCodewords (K := K) hq (optCeRACode 2 q k hq) hpi

/-- Closed-form expectation `𝔼[V] = a^2 * (1 - (1 - a⁻¹)^K)^2` for the sub-alphabet CeRA code
`ceraCode 2 a q haq` (`0 < a`, `a ≤ q`). -/
theorem expectedValidCodewords_cera (K : ℕ) {a q : ℕ} (ha : 0 < a) (haq : a ≤ q) :
    let hC : (ceraCode 2 a q haq).Nonempty := ceraCode_nonempty ha haq
    expectedValidCodewords K (ceraCode 2 a q haq) hC =
      (a : ℝ) ^ 2 * (1 - (1 - (a : ℝ)⁻¹) ^ K) ^ 2 := by
  intro hC
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  let ψ : Fin a → Fin q := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt haq⟩
  have hψ : Function.Injective ψ := fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)
  have hexp : expectedValidCodewords K (ceraCode 2 a q haq) hC =
      expectedValidCodewords K (Finset.univ : Finset (Fin 2 → Fin a)) Finset.univ_nonempty := by
    have h1 := expectedValidCodewords_comp_injective K 2 a q ψ hψ
      (Finset.univ : Finset (Fin 2 → Fin a)) Finset.univ_nonempty
    dsimp only at h1
    exact h1
  rw [hexp]
  set U : Finset (Fin 2 → Fin a) := Finset.univ
  have hpi : ∀ (i : Fin 2) (j : Fin a), coordProb U i j = (a : ℝ)⁻¹ := by
    intro i j; rw [coordProb_def]
    rw [Finset.sum_congr rfl fun x hx ↦ codewordProb_of_mem (Finset.mem_filter.mp hx).1,
      Finset.sum_const, nsmul_eq_mul]
    have hcard_filt : (U.filter (fun x : Fin 2 → Fin a ↦ x i = j)).card = a := by
      dsimp only [U]
      rw [(Fintype.card_subtype (fun x : Fin 2 → Fin a ↦ x i = j)).symm]
      fin_cases i
      · let e0 : {x : Fin 2 → Fin a // x 0 = j} ≃ Fin a :=
          ⟨fun x ↦ x.1 1, fun y ↦ ⟨![j, y], rfl⟩,
            fun x ↦ Subtype.ext (funext fun idx ↦ by fin_cases idx <;> [exact x.2.symm; rfl]),
            fun _ ↦ rfl⟩
        exact (Fintype.card_congr e0).trans (Fintype.card_fin a)
      · let e1 : {x : Fin 2 → Fin a // x 1 = j} ≃ Fin a :=
          ⟨fun x ↦ x.1 0, fun y ↦ ⟨![y, j], rfl⟩,
            fun x ↦ Subtype.ext (funext fun idx ↦ by fin_cases idx <;> [rfl; exact x.2.symm]),
            fun _ ↦ rfl⟩
        exact (Fintype.card_congr e1).trans (Fintype.card_fin a)
    rw [hcard_filt]; simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'; push_cast; field_simp
  rw [theorem_two_expectedValidCodewords (K := K) ha U hpi]
  simp only [U, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [(by ring : 1 - 2 * (a : ℝ)⁻¹ + ((a : ℝ) ^ 2)⁻¹ = (1 - (a : ℝ)⁻¹) ^ 2), ← pow_mul,
    mul_comm 2 K, pow_mul]; ring

/-- When `K = 0` devices transmit, `𝔼[V] = 0` under Theorem 2. -/
theorem expectedValidCodewords_zero {r : ℕ} (hr : 0 < r)
    (C : Finset (Fin 2 → Fin r))
    (hpi : ∀ (i : Fin 2) (j : Fin r), coordProb C i j = (r : ℝ)⁻¹) :
    expectedValidCodewords 0 C (nonempty_of_forall_coordProb_eq (by decide) hr C hpi) = 0 := by
  rw [theorem_two_expectedValidCodewords hr C hpi]
  norm_num

/-- When `K = 1` device transmits, `𝔼[V] = 1` under Theorem 2. -/
theorem expectedValidCodewords_one {r : ℕ} (hr : 0 < r)
    (C : Finset (Fin 2 → Fin r))
    (hpi : ∀ (i : Fin 2) (j : Fin r), coordProb C i j = (r : ℝ)⁻¹) :
    expectedValidCodewords 1 C (nonempty_of_forall_coordProb_eq (by decide) hr C hpi) = 1 := by
  have hC := nonempty_of_forall_coordProb_eq (by decide) hr C hpi
  have hC0 : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  rw [theorem_two_expectedValidCodewords hr C hpi]
  simp only [pow_one]
  field_simp
  ring

end ExpectedValidCodewords

end Papers.arxiv_2105_12871

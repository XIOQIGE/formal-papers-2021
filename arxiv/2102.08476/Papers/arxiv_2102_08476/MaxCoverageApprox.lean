module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
public import Papers.arxiv_2102_08476.Sketches
public import Papers.arxiv_2102_08476.TopKKernels
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.MultiPass

import Papers.arxiv_2102_08476.MatchingApprox
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Coverage and Parameterized Set Cover Approximations (Sections 4.2 & 4.4)

This module formalizes Sections 4.2 and 4.4 of McGregor, Tench, and Vu (arXiv:2102.08476):

* **Section 4.2 (`thm:alg6`, `main.tex:450-452`)**: `theorem_alg6_mc`, a one-pass randomized
  `Õ(k² r / ε³)`-space `(1 + ε)`-approximation for `Max Coverage` combining top-`⌈r k / ε⌉`
  maintenance with mergeable `F₀`-sketches.
* **Section 4.2 Remark (`main.tex:454-456`)**: `theorem_alg6_uc_half`, a one-pass randomized
  `Õ(k² r / ε³)`-space `(2 + ε)`-approximation for `Max Unique Coverage` via `topK_uc_half_kernel`.
* **Section 4.4 (`main.tex:489-491`)**: `theorem_param_set_cover`, a multi-pass randomized
  `O(1 / δ)`-pass `Õ(r k² n^δ + n)`-space `O(1 / δ)`-approximation for `Parameterized Set Cover`.
-/

namespace Papers.arxiv_2102_08476

open Finset
open Cslib.Streaming
open Cslib.Probability

public section

/-! ### Section 4.2: `Õ(k² r / ε³)`-Space `(1 + ε)`-Approximation for `MC` (`thm:alg6`) -/

section Alg6MC

private theorem indexedCovered_eq_biUnion_local {β α : Type*} [DecidableEq α]
    (S : β → Finset α) (I : Finset β) :
    indexedCovered S I = I.biUnion S := by
  ext x; simp [mem_indexedCovered]

/-- Lookup a stored `F₀`-sketch by stream index `i` from a top-`L` set of `(idx, card, sketch)`
triples. -/
noncomputable def lookupStoredSketch {n M c : ℕ}
    (kept : Finset (ℕ × ℕ × F0SketchState (Fin n) M c)) (i : ℕ) : F0SketchState (Fin n) M c :=
  if h : ∃ p ∈ kept, p.1 = i then (Classical.choose h).2.2 else fun _ => ∅

/-- Choose a `≤ k`-subset of stored indices maximizing the merged `F₀`-sketch estimate. -/
noncomputable def bestF0IdxSubset {n c : ℕ} (M t k : ℕ)
    (kept : Finset (ℕ × ℕ × F0SketchState (Fin n) M c)) : Finset ℕ :=
  let F := (kept.image Prod.fst).powerset.filter fun (J : Finset ℕ) => J.card ≤ k
  have hne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
  Classical.choose
    (exists_max_image F (fun I => f0Query M t (f0MergeFinset t (lookupStoredSketch kept) I)) hne)

private theorem bestF0IdxSubset_spec {n c : ℕ} (M t k : ℕ)
    (kept : Finset (ℕ × ℕ × F0SketchState (Fin n) M c)) :
    bestF0IdxSubset M t k kept ⊆ kept.image Prod.fst ∧
    (bestF0IdxSubset M t k kept).card ≤ k ∧
    ∀ I ∈ (kept.image Prod.fst).powerset.filter fun (J : Finset ℕ) => J.card ≤ k,
      f0Query M t (f0MergeFinset t (lookupStoredSketch kept) I) ≤
        f0Query M t (f0MergeFinset t (lookupStoredSketch kept) (bestF0IdxSubset M t k kept)) := by
  let F := (kept.image Prod.fst).powerset.filter fun (J : Finset ℕ) => J.card ≤ k
  have hne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
  have hspec := Classical.choose_spec
    (exists_max_image F (fun I => f0Query M t (f0MergeFinset t (lookupStoredSketch kept) I)) hne)
  exact ⟨mem_powerset.mp (mem_filter.mp hspec.1).1, (mem_filter.mp hspec.1).2, hspec.2⟩

/-- Deterministic one-pass top-`L` + `F₀`-sketch algorithm restricted to active universe `U`, for a
fixed hash family `h` and repetition seed `ω`. -/
noncomputable def topKF0Det {n M : ℕ} {ι : Type*} (h : ι → Fin n → Fin M)
    (t r_rep k L : ℕ) (U : Finset (Fin n)) (ω : Fin (2 * r_rep) → ι) :
    Algorithm (TopKState (F0SketchState (Fin n) M (2 * r_rep))) (Finset (Fin n)) (Finset ℕ) where
  init := (0, ∅)
  update st S :=
    let S' := S ∩ U
    topKStep L st S'.card (f0SketchOfSet h t (2 * r_rep) ω S')
  output st := bestF0IdxSubset M t k st.2

private theorem state_topKF0Det {n M : ℕ} {ι : Type*} (h : ι → Fin n → Fin M)
    (t r_rep k L : ℕ) (U : Finset (Fin n)) (ω : Fin (2 * r_rep) → ι) (s : List (Finset (Fin n))) :
    (topKF0Det h t r_rep k L U ω).state s =
      topKMaintain L (s.map fun S => ((S ∩ U).card, f0SketchOfSet h t (2 * r_rep) ω (S ∩ U))) := by
  induction s using List.reverseRecOn with
  | nil => simp [Algorithm.state, Algorithm.stateFrom, topKF0Det, topKMaintain_nil]
  | append_singleton xs S ih =>
    rw [Algorithm.state_append, List.map_append, List.map_singleton, topKMaintain_append_singleton]
    simp only [Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
    change topKStep L ((topKF0Det h t r_rep k L U ω).state xs) (S ∩ U).card
      (f0SketchOfSet h t (2 * r_rep) ω (S ∩ U)) = _
    rw [ih]

private theorem spaceLE_topKF0Det {n M : ℕ} {ι : Type*} (h : ι → Fin n → Fin M)
    (t r_rep k L : ℕ) (U : Finset (Fin n)) (ω : Fin (2 * r_rep) → ι) {m b : ℕ}
    (hb : (m + 1) * (m * (n + 1) ^ (2 * r_rep * t + 1) + 1) ^ L ≤ 2 ^ b) :
    (topKF0Det h t r_rep k L U ω).SpaceLE m b := by
  classical
  obtain ⟨Tf0, hTf0_mem, hTf0_card⟩ := f0Sketch_space_card_le h t (2 * r_rep) ω
  rw [Fintype.card_fin] at hTf0_card
  let itemPool : Finset (ℕ × ℕ × F0SketchState (Fin n) M (2 * r_rep)) :=
    (range m ×ˢ (range (n + 1) ×ˢ Tf0))
  have hpool : itemPool.card ≤ m * (n + 1) ^ (2 * r_rep * t + 1) := by
    calc itemPool.card = m * ((n + 1) * Tf0.card) := by
          simp [itemPool, card_product, card_range]
      _ ≤ m * ((n + 1) * (n + 1) ^ (2 * r_rep * t)) :=
          Nat.mul_le_mul_left m (Nat.mul_le_mul_left (n + 1) hTf0_card)
      _ = m * (n + 1) ^ (2 * r_rep * t + 1) := by rw [pow_succ']
  let validKept : Finset (Finset (ℕ × ℕ × F0SketchState (Fin n) M (2 * r_rep))) :=
    itemPool.powerset.filter fun K => K.card ≤ L
  have hkept : validKept.card ≤ (m * (n + 1) ^ (2 * r_rep * t + 1) + 1) ^ L := by
    calc validKept.card = ∑ j ∈ range (L + 1), itemPool.card.choose j :=
          card_filter_powerset_card_le_eq_sum_choose itemPool L
      _ ≤ (itemPool.card + 1) ^ L := Cslib.sum_range_choose_le_add_one_pow itemPool.card L
      _ ≤ (m * (n + 1) ^ (2 * r_rep * t + 1) + 1) ^ L :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hpool 1) L
  let T : Finset (TopKState (F0SketchState (Fin n) M (2 * r_rep))) :=
    range (m + 1) ×ˢ validKept
  refine Algorithm.spaceLE_of_subset_finset (T := T) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    rw [state_topKF0Det]
    set items := s.map fun S => ((S ∩ U).card, f0SketchOfSet h t (2 * r_rep) ω (S ∩ U))
    have hspec := topKMaintain_spec L items
    refine mem_product.mpr ⟨mem_range.mpr (by rw [hspec.1]; simp [items]; omega), ?_⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp => ?_,
      hspec.2.2.2.1.trans_le (min_le_left _ _)⟩
    obtain ⟨hlt, heq⟩ := hspec.2.1 p hp
    have hlt_s : p.1 < s.length := by simpa [items] using hlt
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [items, List.getElem_map] at h1 h2
    refine mem_product.mpr ⟨mem_range.mpr (by omega), mem_product.mpr ⟨?_, ?_⟩⟩
    · rw [mem_range, h1]
      exact Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
    · rw [h2]; exact hTf0_mem _
  · calc T.card = (m + 1) * validKept.card := by rw [card_product, card_range]
      _ ≤ (m + 1) * (m * (n + 1) ^ (2 * r_rep * t + 1) + 1) ^ L := Nat.mul_le_mul_left _ hkept
      _ ≤ 2 ^ b := hb

/-- Deterministic approximation guarantee for `topKF0Det` whenever `ω` simultaneously gives
`(1 ± ε₀)`-accurate merged `F₀` sketches on all `≤ k`-subsets of stream indices. -/
private theorem topKF0Det_good_approx {n M : ℕ} {ι : Type*} (h : ι → Fin n → Fin M)
    (t r_rep k r L : ℕ) (U : Finset (Fin n)) (ω : Fin (2 * r_rep) → ι)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hLk : k ≤ L) (hLkr : (r : ℝ) * k / ε₀ ≤ L)
    (s : List (Finset (Fin n))) (hmult : StreamMultLE r s)
    (hgood : ∀ I ∈ (range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k,
      |f0Query M t (f0MergeFinset t
          (fun i => f0SketchOfSet h t (2 * r_rep) ω (s.getD i ∅ ∩ U)) I) -
        ((indexedCovered (fun i => s.getD i ∅ ∩ U) I).card : ℝ)| ≤
        ε₀ * ((indexedCovered (fun i => s.getD i ∅ ∩ U) I).card : ℝ)) :
    let Iout := (topKF0Det h t r_rep k L U ω).run s
    (∀ i ∈ Iout, i < s.length) ∧ Iout.card ≤ k ∧
      (1 - ε₀) ^ 2 * (indexedMaxCoverage k (fun i => s.getD i ∅ ∩ U) (range s.length) : ℝ) ≤
        (1 + ε₀) * ((indexedCovered (fun i => s.getD i ∅ ∩ U) Iout).card : ℝ) := by
  set S_U : ℕ → Finset (Fin n) := fun i => s.getD i ∅ ∩ U
  set Ω : Finset ℕ := range s.length
  set items := s.map fun S => ((S ∩ U).card, f0SketchOfSet h t (2 * r_rep) ω (S ∩ U))
  set kept := (topKMaintain L items).2
  have hrun : (topKF0Det h t r_rep k L U ω).run s = bestF0IdxSubset M t k kept := by
    change (topKF0Det h t r_rep k L U ω).output ((topKF0Det h t r_rep k L U ω).state s) = _
    rw [state_topKF0Det]; rfl
  have hspec := topKMaintain_spec L items
  set Kidx := kept.image Prod.fst
  have hKsubΩ : Kidx ⊆ Ω := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    obtain ⟨hlt, _⟩ := hspec.2.1 p hp
    exact mem_range.mpr (by simpa [items] using hlt)
  have hKcard : Kidx.card = min L Ω.card := by
    rw [hspec.2.2.1, hspec.2.2.2.1, card_range]; simp [items]
  have hKlarge : ∀ i ∈ Kidx, ∀ j ∈ Ω \ Kidx, (S_U j).card ≤ (S_U i).card := by
    intro i hi j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    obtain ⟨hjΩ, hjnot⟩ := mem_sdiff.mp hj
    have hjlt : j < s.length := mem_range.mp hjΩ
    have hjlt_it : j < items.length := by simpa [items] using hjlt
    have hle := hspec.2.2.2.2 p hp j hjlt_it hjnot
    obtain ⟨hplt, hpeq⟩ := hspec.2.1 p hp
    have hplt_s : p.1 < s.length := by simpa [items] using hplt
    have hp1 := congrArg Prod.fst hpeq
    simp only [items, List.getElem_map] at hle hp1
    rw [hp1] at hle
    simpa only [S_U, getD_eq_getElem_of_lt _ _ hjlt, getD_eq_getElem_of_lt _ _ hplt_s] using hle
  have hlookup : ∀ i ∈ Kidx,
      lookupStoredSketch kept i = f0SketchOfSet h t (2 * r_rep) ω (S_U i) := by
    intro i hi
    obtain ⟨p₀, hp₀, hp₀1⟩ := mem_image.mp hi
    have hex : ∃ p ∈ kept, p.1 = i := ⟨p₀, hp₀, hp₀1⟩
    unfold lookupStoredSketch
    rw [dite_eq_left hex]
    have hch := Classical.choose_spec hex
    obtain ⟨hlt, heq⟩ := hspec.2.1 (Classical.choose hex) hch.1
    have hlt_s : (Classical.choose hex).1 < s.length := by simpa [items] using hlt
    have h2 := congrArg Prod.snd heq
    simp only [items, List.getElem_map] at h2
    rw [h2, ← getD_eq_getElem_of_lt s ∅ hlt_s, hch.2]
  have hmult_U : ∀ x, indexedMultiplicity S_U Ω x ≤ r := fun x =>
    (indexedMultiplicity_inter_le (fun i => s.getD i ∅) Ω U x).trans
      (indexedMultiplicity_stream_le hmult x)
  have hkern : (1 - ε₀) * (indexedMaxCoverage k S_U Ω : ℝ) ≤ indexedMaxCoverage k S_U Kidx := by
    refine topK_mc_kernel S_U hε₀ hKsubΩ hmult_U hKlarge ?_
    rcases le_total Ω.card L with hle | hle
    · left; exact eq_of_subset_of_card_le hKsubΩ (by rw [hKcard, min_eq_right hle])
    · right
      rw [hKcard, min_eq_left hle]
      exact ⟨hLkr, hLk⟩
  set Iout := bestF0IdxSubset M t k kept
  obtain ⟨hIout_subK, hIout_card, hIout_max⟩ := bestF0IdxSubset_spec M t k kept
  let est : Finset ℕ → ℝ := fun I => f0Query M t (f0MergeFinset t (lookupStoredSketch kept) I)
  have hmerge_congr : ∀ I ⊆ Kidx,
      f0MergeFinset t (lookupStoredSketch kept) I =
        f0MergeFinset t (fun i => f0SketchOfSet h t (2 * r_rep) ω (S_U i)) I := fun I hIK =>
    f0MergeFinset_congr t fun i hi => hlookup i (hIK hi)
  have happK : ∀ I ∈ Kidx.powerset.filter fun (J : Finset ℕ) => J.card ≤ k,
      |est I - ((indexedCovered S_U I).card : ℝ)| ≤ ε₀ * ((indexedCovered S_U I).card : ℝ) := by
    intro I hI
    obtain ⟨hIK, hIk⟩ := mem_filter.mp hI
    rw [mem_powerset] at hIK
    change |f0Query M t (f0MergeFinset t (lookupStoredSketch kept) I) - _| ≤ _
    rw [hmerge_congr I hIK]
    exact hgood I (mem_filter.mpr ⟨mem_powerset.mpr (hIK.trans hKsubΩ), hIk⟩)
  have hIout_inK : Iout ∈ Kidx.powerset.filter fun (J : Finset ℕ) => J.card ≤ k :=
    mem_filter.mpr ⟨mem_powerset.mpr hIout_subK, hIout_card⟩
  have harg := argmax_of_mul_approx_covered S_U Kidx k est happK hIout_inK hIout_max
  dsimp only
  rw [hrun]
  refine ⟨fun i hi => mem_range.mp (hKsubΩ (hIout_subK hi)), hIout_card, ?_⟩
  have h1e : 0 ≤ 1 - ε₀ := by linarith
  calc (1 - ε₀) ^ 2 * (indexedMaxCoverage k S_U Ω : ℝ)
      = (1 - ε₀) * ((1 - ε₀) * (indexedMaxCoverage k S_U Ω : ℝ)) := by ring
    _ ≤ (1 - ε₀) * (indexedMaxCoverage k S_U Kidx : ℝ) := mul_le_mul_of_nonneg_left hkern h1e
    _ ≤ (1 + ε₀) * ((indexedCovered S_U Iout).card : ℝ) := harg

/-- **Theorem (`thm:alg6`, `main.tex:450-452`)**: One-pass randomized `Õ(k² r / ε³)`-space
`(1 + ε)`-approximation algorithm for `Max Coverage` on `StreamMultLE r` streams. -/
theorem theorem_alg6_mc (n m k r : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    {t r_rep b : ℕ}
    (ht : 6 ≤ (t : ℝ) * (min (1 / 4 : ℝ) (ε / (4 * (1 + ε)))) ^ 2)
    (hδ : ((m + 1 : ℝ) ^ k) * (8 / 9 : ℝ) ^ r_rep ≤ δ)
    (hb :
      let ε₀ : ℝ := min (1 / 4 : ℝ) (ε / (4 * (1 + ε)))
      let L : ℕ := max k ⌈(r : ℝ) * k / ε₀⌉₊
      (m + 1) * (m * (n + 1) ^ (2 * r_rep * t + 1) + 1) ^ L ≤ 2 ^ b) :
    ∃ (σ : Type) (μ : Randomized σ (Finset (Fin n)) (Finset ℕ)),
      μ.SpaceLE m b ∧
      μ.Solves δ (MaxCoverageIdxApproxRel k (1 + ε) (StreamMultLE r)) m := by
  classical
  set ε₀ : ℝ := min (1 / 4 : ℝ) (ε / (4 * (1 + ε)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le1 : ε₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hratio : 1 + ε₀ ≤ (1 + ε) * (1 - ε₀) ^ 2 := by
    have hle : ε₀ ≤ ε / (4 * (1 + ε)) := min_le_right _ _
    have hmul : 4 * (1 + ε) * ε₀ ≤ ε := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + ε))).mp hle
      linarith
    have hsq : 0 ≤ (1 + ε) * ε₀ ^ 2 := by positivity
    nlinarith
  set L : ℕ := max k ⌈(r : ℝ) * k / ε₀⌉₊
  obtain ⟨M, ι, _, _, h, hnM, hh⟩ := exists_pairwiseIndependentHash_fin n
  let μ : Randomized (TopKState (F0SketchState (Fin n) M (2 * r_rep)))
      (Finset (Fin n)) (Finset ℕ) :=
    (PMF.uniformOfFintype (Fin (2 * r_rep) → ι)).map (topKF0Det h t r_rep k L Finset.univ)
  refine ⟨_, μ, ?_, ?_⟩
  · intro A hA
    rw [PMF.support_map] at hA
    obtain ⟨ω, -, rfl⟩ := hA
    exact spaceLE_topKF0Det h t r_rep k L Finset.univ ω hb
  · intro s hs
    rw [Randomized.errorProb_map_uniformOfFintype]
    set S : ℕ → Finset (Fin n) := fun i => s.getD i ∅
    have hcard : ∀ I ∈ (range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k,
        (I.biUnion S).card ≤ M := fun I _ => (card_le_univ _).trans (by simpa using hnM)
    have herr := f0Sketch_all_k_subsets_error_le hh hε₀_pos hε₀_le1 ht r_rep k S (range s.length)
      hcard
    rw [card_range] at herr
    have hmono : ((s.length : ℝ) + 1) ^ k * (8 / 9 : ℝ) ^ r_rep ≤ δ := by
      have hsl : (s.length : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hs 1
      calc ((s.length : ℝ) + 1) ^ k * (8 / 9 : ℝ) ^ r_rep
          ≤ ((m : ℝ) + 1) ^ k * (8 / 9 : ℝ) ^ r_rep := by gcongr
        _ ≤ δ := hδ
    refine (NNRat.cast_le.mpr (dens_le_dens ?_)).trans (herr.trans hmono)
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    by_contra hgood
    push Not at hgood
    apply hω
    intro hmult
    have hSU : (fun i => s.getD i ∅ ∩ Finset.univ) = S := by ext i x; simp [S]
    have hSU_i (i : ℕ) : s.getD i ∅ ∩ Finset.univ = S i := inter_univ _
    have hgood' : ∀ I ∈ (range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k,
        |f0Query M t (f0MergeFinset t
            (fun i => f0SketchOfSet h t (2 * r_rep) ω (s.getD i ∅ ∩ Finset.univ)) I) -
          ((indexedCovered (fun i => s.getD i ∅ ∩ Finset.univ) I).card : ℝ)| ≤
          ε₀ * ((indexedCovered (fun i => s.getD i ∅ ∩ Finset.univ) I).card : ℝ) := by
      intro I hI
      simp_rw [hSU_i, indexedCovered_eq_biUnion_local]
      exact hgood I (mem_filter.mp hI)
    have hLk : k ≤ L := le_max_left _ _
    have hLkr : (r : ℝ) * k / ε₀ ≤ L := by
      have hceil : ⌈(r : ℝ) * k / ε₀⌉₊ ≤ L := le_max_right k _
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    obtain ⟨hlt, hcardI, hval⟩ :=
      topKF0Det_good_approx h t r_rep k r L Finset.univ ω hε₀_pos hε₀_le1 hLk hLkr s hmult hgood'
    rw [hSU] at hval
    have hopt_eq : maxCoverage k s.toFinset = indexedMaxCoverage k S (range s.length) := by
      rw [← image_range_getD_eq_toFinset s, indexedMaxCoverage_eq_maxCoverage_image]
    refine ⟨hlt, hcardI, ?_⟩
    rw [hopt_eq, covered_streamSubcollection]
    have hopt_nn : 0 ≤ (indexedMaxCoverage k S (range s.length) : ℝ) := Nat.cast_nonneg _
    have h1e0_pos : 0 < 1 + ε₀ := by linarith
    have hstep1 : (1 + ε₀) * (indexedMaxCoverage k S (range s.length) : ℝ) ≤
        (1 + ε) * ((1 - ε₀) ^ 2 * (indexedMaxCoverage k S (range s.length) : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_right hratio hopt_nn]
    have hstep2 : (1 + ε) * ((1 - ε₀) ^ 2 * (indexedMaxCoverage k S (range s.length) : ℝ)) ≤
        (1 + ε) * ((1 + ε₀) *
          ((indexedCovered S ((topKF0Det h t r_rep k L Finset.univ ω).run s)).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hval (by linarith)
    nlinarith

/-- **Section 4.2 Remark (`main.tex:454-456`)**: One-pass randomized `Õ(k² r / ε³)`-space
`(2 + ε)`-approximation algorithm for `Max Unique Coverage` using the top `⌈r k / ε₁⌉` sets
via `topK_uc_half_kernel` and subsampling (saving a factor of `k` over Section 4.1). -/
theorem theorem_alg6_uc_half (n m k r : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hδ : ((Nat.clog 2 n : ℝ) + 1) * ((m + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ)) ≤ δ)
    {b : ℕ}
    (hb :
      let ε₁ : ℝ := min (1 / 4 : ℝ) (ε / (4 * (2 + ε)))
      let ε' : ℝ := min (1 / 4 : ℝ) ((1 / 2 - ε₁ - 1 / (2 + ε)) / 2)
      let L : ℕ := max k ⌈(r : ℝ) * k / ε₁⌉₊
      (1 + (m + 1) * (m * (n + 1) ^ ⌈8 * (6 * (ℓ : ℝ) / ε' ^ 2)⌉₊ + 1) ^ L) ^
        (Nat.clog 2 n + 1) ≤ 2 ^ b) :
    ∃ (σ : Type) (μ : Randomized σ (Finset (Fin n)) (Finset ℕ)),
      μ.SpaceLE m b ∧
      μ.Solves δ (MaxUniqueCoverageIdxApproxRel k (2 + ε) (StreamMultLE r)) m := by
  classical
  set ε₁ : ℝ := min (1 / 4 : ℝ) (ε / (4 * (2 + ε)))
  have h2e_pos : 0 < 2 + ε := by linarith
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁_le : ε₁ ≤ ε / (4 * (2 + ε)) := min_le_right _ _
  have hgap_pos : 0 < 1 / 2 - ε₁ - 1 / (2 + ε) := by
    have h1 : 1 / 2 - 1 / (2 + ε) = ε / (2 * (2 + ε)) := by field_simp; ring
    have h2 : ε / (4 * (2 + ε)) < ε / (2 * (2 + ε)) := by
      have : 0 < ε / (4 * (2 + ε)) := by positivity
      have heq : ε / (2 * (2 + ε)) = 2 * (ε / (4 * (2 + ε))) := by field_simp; ring
      linarith
    linarith
  set ε' : ℝ := min (1 / 4 : ℝ) ((1 / 2 - ε₁ - 1 / (2 + ε)) / 2)
  have hε'_pos : 0 < ε' := lt_min (by norm_num) (by linarith)
  have hε'_le1 : ε' ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hratio : 1 ≤ (2 + ε) * (1 / 2 - ε₁ - 2 * ε') := by
    have hle : ε' ≤ (1 / 2 - ε₁ - 1 / (2 + ε)) / 2 := min_le_right _ _
    have h1 : 1 / (2 + ε) ≤ 1 / 2 - ε₁ - 2 * ε' := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h2e_pos.le
    rwa [mul_one_div_cancel h2e_pos.ne'] at h2
  set L : ℕ := max k ⌈(r : ℝ) * k / ε₁⌉₊
  obtain ⟨σ, μ, hsp, hsol⟩ := topKSubsampling_core n m k r L (c := 2 + ε) (α := 1 / 2 - ε₁)
    h2e_pos (by linarith [min_le_left (1 / 4 : ℝ) (ε / (4 * (2 + ε)))])
    (by linarith) hε'_pos hε'_le1 hratio hℓ hδ hb
    indexedUniquelyCovered indexedUniquelyCovered_inter indexedUniquelyCovered_empty
    indexedUniquelyCovered_singleton
    (fun {S₁ S₂ I} hEq => by
      ext x
      simp only [mem_indexedUniquelyCovered, indexedMultiplicity_eq_card_filter]
      have hfil : (I.filter fun i => x ∈ S₁ i) = I.filter fun i => x ∈ S₂ i :=
        filter_congr fun i hi => by rw [hEq i hi]
      rw [hfil])
    (fun S Ω K hKsub hmult hlarge hKcard => by
      rw [← indexedMaxUniqueCoverage_eq_sup, ← indexedMaxUniqueCoverage_eq_sup]
      refine topK_uc_half_kernel S hε₁_pos hKsub hmult hlarge ?_
      rcases le_total Ω.card L with hle | hle
      · left; exact eq_of_subset_of_card_le hKsub (by rw [hKcard, min_eq_right hle])
      · right
        rw [hKcard, min_eq_left hle]
        have hceil : ⌈(r : ℝ) * k / ε₁⌉₊ ≤ L := le_max_right k _
        exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hceil), le_max_left k _⟩)
    (fun s I =>
      (∀ i ∈ I, i < s.length) ∧ I.card ≤ k ∧
        (maxUniqueCoverage k s.toFinset : ℝ) ≤
          (2 + ε) * (uniquelyCovered (streamSubcollection s I)).card)
    (fun s I _ hlt hcard hval => by
      have hopt_eq : maxUniqueCoverage k s.toFinset =
          ((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
            fun J => (indexedUniquelyCovered (fun i => s.getD i ∅) J).card := by
        rw [← image_range_getD_eq_toFinset s,
          ← indexedMaxUniqueCoverage_eq_maxUniqueCoverage_image, indexedMaxUniqueCoverage_eq_sup]
      have hdedup : ((indexedUniquelyCovered (fun i => s.getD i ∅) I).card : ℝ) ≤
          (uniquelyCovered (streamSubcollection s I)).card := by
        exact_mod_cast
          card_le_card (indexedUniquelyCovered_subset_uniquelyCovered_streamSubcollection s I)
      refine ⟨hlt, hcard, ?_⟩
      rw [hopt_eq]
      nlinarith)
  exact ⟨σ, μ, hsp, hsol⟩

end Alg6MC

/-! ### Section 4.4: Multi-Pass Parameterized Set Cover (`main.tex:489-491`) -/

section ParamSetCover

/-- State of the `2 * P`-pass Parameterized Set Cover algorithm:
`(U_rem, I_acc, I_pass, round, phase, cnt, topk)`. -/
abbrev PSCState (n M c : ℕ) : Type :=
  Finset (Fin n) × Finset ℕ × Finset ℕ × ℕ × Bool × ℕ × TopKState (F0SketchState (Fin n) M c)

/-- Deterministic `2 * P`-pass Parameterized Set Cover algorithm given independent per-round
`F₀`-sketch seeds `ω : Fin P → Fin (2 * r_rep) → ι`. -/
noncomputable def pscMultiPassDet {n M : ℕ} {ι : Type*} (h : ι → Fin n → Fin M)
    (t r_rep k L P : ℕ) (U : Finset (Fin n)) (ω : Fin P → Fin (2 * r_rep) → ι) :
    MultiPass (PSCState n M (2 * r_rep)) (Finset (Fin n)) (Option (Finset ℕ)) where
  init := (U, ∅, ∅, 0, false, 0, (0, ∅))
  update st S :=
    let (U_rem, I_acc, I_pass, round, phase, cnt, topk) := st
    if phase then
      let U_rem' := if cnt ∈ I_pass then U_rem \ S else U_rem
      (U_rem', I_acc, I_pass, round, true, cnt + 1, topk)
    else
      if hlt : round < P then
        let S' := S ∩ U_rem
        let topk' := topKStep L topk S'.card (f0SketchOfSet h t (2 * r_rep) (ω ⟨round, hlt⟩) S')
        (U_rem, I_acc, I_pass, round, false, cnt + 1, topk')
      else
        (U_rem, I_acc, I_pass, round, false, cnt + 1, topk)
  endPass st :=
    let (U_rem, I_acc, _I_pass, round, phase, _cnt, topk) := st
    if phase then
      (U_rem, I_acc, ∅, round + 1, false, 0, (0, ∅))
    else
      let I_new := bestF0IdxSubset M t k topk.2
      (U_rem, I_acc ∪ I_new, I_new, round, true, 0, (0, ∅))
  output st :=
    let (U_rem, I_acc, _, _, _, _, _) := st
    if U_rem = ∅ then some I_acc else none

private theorem psc_even_stateFrom {n M : ℕ} {ι : Type*} (h : ι → Fin n → Fin M)
    (t r_rep k L P : ℕ) (U : Finset (Fin n)) (ω : Fin P → Fin (2 * r_rep) → ι)
    (U_rem : Finset (Fin n)) (I_acc I_pass : Finset ℕ) (round : ℕ) (hlt : round < P)
    (s : List (Finset (Fin n))) :
    (pscMultiPassDet h t r_rep k L P U ω).toAlgorithm.stateFrom
      (U_rem, I_acc, I_pass, round, false, 0, (0, ∅)) s =
      (U_rem, I_acc, I_pass, round, false, s.length,
        topKMaintain L (s.map fun S =>
          ((S ∩ U_rem).card, f0SketchOfSet h t (2 * r_rep) (ω ⟨round, hlt⟩) (S ∩ U_rem)))) := by
  induction s using List.reverseRecOn with
  | nil => simp [Algorithm.stateFrom, topKMaintain_nil]
  | append_singleton xs S ih =>
    rw [Algorithm.stateFrom_append, ih, Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
    simp [pscMultiPassDet, hlt, List.map_append, topKMaintain_append_singleton]

private theorem psc_odd_stateFrom {n M : ℕ} {ι : Type*} (h : ι → Fin n → Fin M)
    (t r_rep k L P : ℕ) (U : Finset (Fin n)) (ω : Fin P → Fin (2 * r_rep) → ι)
    (U_rem : Finset (Fin n)) (I_acc I_pass : Finset ℕ) (round : ℕ)
    (s : List (Finset (Fin n))) :
    (pscMultiPassDet h t r_rep k L P U ω).toAlgorithm.stateFrom
      (U_rem, I_acc, I_pass, round, true, 0, (0, ∅)) s =
      (U_rem \ indexedCovered (fun i => s.getD i ∅) (I_pass ∩ range s.length),
        I_acc, I_pass, round, true, s.length, (0, ∅)) := by
  induction s using List.reverseRecOn with
  | nil => simp [Algorithm.stateFrom, indexedCovered_empty]
  | append_singleton xs S ih =>
    rw [Algorithm.stateFrom_append, ih, Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
    have hlen : (xs ++ [S]).length = xs.length + 1 := by simp
    simp only [pscMultiPassDet, ite_true, hlen]
    refine Prod.ext ?_ rfl
    ext x
    by_cases hmem : xs.length ∈ I_pass
    · rw [ite_eq_left hmem]
      simp only [mem_sdiff, mem_indexedCovered, mem_inter, mem_range]
      constructor
      · rintro ⟨⟨hxU, hnot1⟩, hxS⟩
        refine ⟨hxU, ?_⟩
        rintro ⟨i, ⟨hiI, hilt⟩, hxi⟩
        have hilt' : i < (xs ++ [S]).length := by omega
        by_cases hix : i < xs.length
        · rw [getD_eq_getElem_of_lt _ _ hilt', List.getElem_append_left hix,
            ← getD_eq_getElem_of_lt xs ∅ hix] at hxi
          exact hnot1 ⟨i, ⟨hiI, hix⟩, hxi⟩
        · have hieq : i = xs.length := by omega
          subst hieq
          rw [getD_eq_getElem_of_lt _ _ hilt'] at hxi
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hxi
          exact hxS hxi
      · rintro ⟨hxU, hnot2⟩
        refine ⟨⟨hxU, fun ⟨i, ⟨hiI, hix⟩, hxi⟩ => hnot2 ⟨i, ⟨hiI, by omega⟩, ?_⟩⟩, fun hxS =>
          hnot2 ⟨xs.length, ⟨hmem, by omega⟩, ?_⟩⟩
        · rw [getD_eq_getElem_of_lt _ _ (by omega : i < (xs ++ [S]).length),
            List.getElem_append_left hix, ← getD_eq_getElem_of_lt xs ∅ hix]; exact hxi
        · rw [getD_eq_getElem_of_lt _ _ (by omega : xs.length < (xs ++ [S]).length)]
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          exact hxS
    · rw [ite_eq_right hmem]
      simp only [mem_sdiff, mem_indexedCovered, mem_inter, mem_range]
      refine and_congr_right fun _ => not_congr ⟨fun ⟨i, ⟨hiI, hix⟩, hxi⟩ =>
        ⟨i, ⟨hiI, by omega⟩, by
          rw [getD_eq_getElem_of_lt _ _ (by omega : i < (xs ++ [S]).length),
            List.getElem_append_left hix, ← getD_eq_getElem_of_lt xs ∅ hix]; exact hxi⟩,
        fun ⟨i, ⟨hiI, hilt⟩, hxi⟩ => by
          have hilt' : i < (xs ++ [S]).length := by omega
          have hix : i < xs.length := by
            by_contra hge
            have hieq : i = xs.length := by omega
            exact hmem (hieq ▸ hiI)
          rw [getD_eq_getElem_of_lt _ _ hilt', List.getElem_append_left hix,
            ← getD_eq_getElem_of_lt xs ∅ hix] at hxi
          exact ⟨i, ⟨hiI, hix⟩, hxi⟩⟩

/-- Recursive evolution of `(U_rem, I_acc)` after `j` full 2-pass rounds (`j ≤ P`). -/
private noncomputable def pscRoundState {n M : ℕ} {ι : Type*} (h : ι → Fin n → Fin M)
    (t r_rep k L P : ℕ) (U : Finset (Fin n)) (ω : Fin P → Fin (2 * r_rep) → ι)
    (s : List (Finset (Fin n))) : ℕ → Finset (Fin n) × Finset ℕ
  | 0 => (U, ∅)
  | j + 1 =>
      let (U_rem, I_acc) := pscRoundState h t r_rep k L P U ω s j
      if hlt : j < P then
        let I_new := (topKF0Det h t r_rep k L U_rem (ω ⟨j, hlt⟩)).run s
        (U_rem \ indexedCovered (fun i => s.getD i ∅) I_new, I_acc ∪ I_new)
      else (U_rem, I_acc)

private theorem pscRoundState_depends_prefix {n M : ℕ} {ι : Type*} (h : ι → Fin n → Fin M)
    (t r_rep k L P : ℕ) (U : Finset (Fin n)) (s : List (Finset (Fin n)))
    (j : ℕ) (ω₁ ω₂ : Fin P → Fin (2 * r_rep) → ι)
    (heq : ∀ r : Fin P, r.val < j → ω₁ r = ω₂ r) :
    pscRoundState h t r_rep k L P U ω₁ s j = pscRoundState h t r_rep k L P U ω₂ s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [pscRoundState]
    rw [ih (fun r hr => heq r (Nat.lt_succ_of_lt hr))]
    split_ifs with hlt
    · rw [heq ⟨j, hlt⟩ (Nat.lt_succ_self j)]
    · rfl

private theorem psc_passes_two_mul {n M : ℕ} {ι : Type*} (h : ι → Fin n → Fin M)
    (t r_rep k L P : ℕ) (U : Finset (Fin n)) (ω : Fin P → Fin (2 * r_rep) → ι)
    (s : List (Finset (Fin n))) :
    ∀ j ≤ P,
      let (U_rem, I_acc) := pscRoundState h t r_rep k L P U ω s j
      (pscMultiPassDet h t r_rep k L P U ω).passes s (2 * j) =
        (U_rem, I_acc, ∅, j, false, 0, (0, ∅)) ∧
      (∀ i ∈ I_acc, i < s.length) ∧
      I_acc.card ≤ j * k ∧
      U_rem = U \ indexedCovered (fun i => s.getD i ∅) I_acc := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [MultiPass.passes_zero, pscMultiPassDet, pscRoundState, indexedCovered_empty]
  | succ j ih =>
    intro hjP
    obtain ⟨hpass, hlt_acc, hcard_acc, hUrem_eq⟩ := ih (Nat.le_of_succ_le hjP)
    have hjlt : j < P := Nat.lt_of_succ_le hjP
    set pr := pscRoundState h t r_rep k L P U ω s j
    have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [h2, MultiPass.passes_succ, MultiPass.passes_succ]
    simp only [MultiPass.pass]
    rw [hpass]
    rw [psc_even_stateFrom h t r_rep k L P U ω pr.1 pr.2 ∅ j hjlt s]
    set items := s.map fun S =>
      ((S ∩ pr.1).card, f0SketchOfSet h t (2 * r_rep) (ω ⟨j, hjlt⟩) (S ∩ pr.1))
    set I_new := bestF0IdxSubset M t k (topKMaintain L items).2
    have hInew_eq : I_new = (topKF0Det h t r_rep k L pr.1 (ω ⟨j, hjlt⟩)).run s := by
      change bestF0IdxSubset M t k (topKMaintain L items).2 =
        (topKF0Det h t r_rep k L pr.1 (ω ⟨j, hjlt⟩)).output
          ((topKF0Det h t r_rep k L pr.1 (ω ⟨j, hjlt⟩)).state s)
      rw [state_topKF0Det]; rfl
    have hInew_spec := bestF0IdxSubset_spec M t k (topKMaintain L items).2
    have hInew_lt : ∀ i ∈ I_new, i < s.length := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (hInew_spec.1 hi)
      obtain ⟨hlt, _⟩ := (topKMaintain_spec L items).2.1 p hp
      simpa [items] using hlt
    have hInew_inter : I_new ∩ range s.length = I_new :=
      inter_eq_left.mpr fun i hi => mem_range.mpr (hInew_lt i hi)
    change (pscMultiPassDet h t r_rep k L P U ω).endPass
      ((pscMultiPassDet h t r_rep k L P U ω).toAlgorithm.stateFrom
        (pr.1, pr.2 ∪ I_new, I_new, j, true, 0, (0, ∅)) s) = _ ∧ _
    rw [psc_odd_stateFrom h t r_rep k L P U ω pr.1 (pr.2 ∪ I_new) I_new j s, hInew_inter]
    simp only [pscMultiPassDet, ite_true, pscRoundState, hjlt, dite_true]
    rw [show pr = pscRoundState h t r_rep k L P U ω s j from rfl, ← hInew_eq]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_union.mp hi with h1 | h2
      · exact hlt_acc i h1
      · exact hInew_lt i h2
    · calc (pr.2 ∪ I_new).card ≤ pr.2.card + I_new.card := card_union_le _ _
        _ ≤ j * k + k := Nat.add_le_add hcard_acc hInew_spec.2.1
        _ = (j + 1) * k := by ring
    · rw [hUrem_eq]
      ext x
      simp only [mem_sdiff, mem_indexedCovered, mem_union]
      constructor
      · rintro ⟨⟨hxU, h1⟩, h2⟩
        refine ⟨hxU, ?_⟩
        rintro ⟨i, hi | hi, hxi⟩
        · exact h1 ⟨i, hi, hxi⟩
        · exact h2 ⟨i, hi, hxi⟩
      · rintro ⟨hxU, hnot⟩
        exact ⟨⟨hxU, fun ⟨i, hi, hxi⟩ => hnot ⟨i, Or.inl hi, hxi⟩⟩,
          fun ⟨i, hi, hxi⟩ => hnot ⟨i, Or.inr hi, hxi⟩⟩

private theorem spaceLE_pscMultiPassDet {n M : ℕ} {ι : Type*} (h : ι → Fin n → Fin M)
    (t r_rep k L P : ℕ) (U : Finset (Fin n)) (ω : Fin P → Fin (2 * r_rep) → ι) {m b : ℕ}
    (hb : 2 ^ n * (m + 1) ^ (P * k) * (m + 1) ^ k * (P + 1) * 2 * (m + 1) *
      ((m + 1) * (m * (n + 1) ^ (2 * r_rep * t + 1) + 1) ^ L) ≤ 2 ^ b) :
    (pscMultiPassDet h t r_rep k L P U ω).SpaceLE (2 * P) m b := by
  classical
  let allU : Finset (Finset (Fin n)) := Finset.univ
  let allAcc : Finset (Finset ℕ) := (range m).powerset.filter fun I => I.card ≤ P * k
  let allPass : Finset (Finset ℕ) := (range m).powerset.filter fun I => I.card ≤ k
  let allRound : Finset ℕ := range (P + 1)
  let allPhase : Finset Bool := Finset.univ
  let allCnt : Finset ℕ := range (m + 1)
  let T_round (j : ℕ) : Finset (TopKState (F0SketchState (Fin n) M (2 * r_rep))) :=
    if hlt : j < P then
      let Tf0 := Classical.choose (f0Sketch_space_card_le h t (2 * r_rep) (ω ⟨j, hlt⟩))
      range (m + 1) ×ˢ ((range m ×ˢ (range (n + 1) ×ˢ Tf0)).powerset.filter fun K => K.card ≤ L)
    else {(0, ∅)}
  have hT_round_card (j : ℕ) :
      (T_round j).card ≤ (m + 1) * (m * (n + 1) ^ (2 * r_rep * t + 1) + 1) ^ L := by
    unfold T_round
    split_ifs with hlt
    · have hspec := Classical.choose_spec (f0Sketch_space_card_le h t (2 * r_rep) (ω ⟨j, hlt⟩))
      set Tf0 := Classical.choose (f0Sketch_space_card_le h t (2 * r_rep) (ω ⟨j, hlt⟩))
      have hTf0_c : Tf0.card ≤ (n + 1) ^ (2 * r_rep * t) := by
        simpa [Fintype.card_fin] using hspec.2
      have hpool : (range m ×ˢ (range (n + 1) ×ˢ Tf0)).card ≤
          m * (n + 1) ^ (2 * r_rep * t + 1) := by
        calc (range m ×ˢ (range (n + 1) ×ˢ Tf0)).card = m * ((n + 1) * Tf0.card) := by
              simp [card_product, card_range]
          _ ≤ m * ((n + 1) * (n + 1) ^ (2 * r_rep * t)) :=
              Nat.mul_le_mul_left m (Nat.mul_le_mul_left _ hTf0_c)
          _ = m * (n + 1) ^ (2 * r_rep * t + 1) := by rw [pow_succ']
      have hkept : ((range m ×ˢ (range (n + 1) ×ˢ Tf0)).powerset.filter
          fun K => K.card ≤ L).card ≤ (m * (n + 1) ^ (2 * r_rep * t + 1) + 1) ^ L := by
        rw [card_filter_powerset_card_le_eq_sum_choose]
        exact (Cslib.sum_range_choose_le_add_one_pow _ L).trans
          (Nat.pow_le_pow_left (Nat.add_le_add_right hpool 1) L)
      rw [card_product, card_range]; exact Nat.mul_le_mul_left _ hkept
    · rw [card_singleton]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  let T : Finset (PSCState n M (2 * r_rep)) :=
    allRound.biUnion fun j =>
      ((allU ×ˢ allAcc ×ˢ allPass) ×ˢ (allPhase ×ˢ allCnt ×ˢ T_round j)).image
        fun x => (x.1.1, x.1.2.1, x.1.2.2, j, x.2.1, x.2.2.1, x.2.2.2)
  refine Algorithm.exists_injOn_of_subset_finset (T := T) ?_ ?_
  · rintro q ⟨s, hs, pass_k, hk_lt, pref, hpref, rfl⟩
    have hpref_len : pref.length ≤ m := (List.IsPrefix.length_le hpref).trans hs
    rcases Nat.even_or_odd' pass_k with ⟨j, rfl | rfl⟩
    · have hjP : j < P := by omega
      obtain ⟨hpass2, hlt_acc, hcard_acc, _⟩ :=
        psc_passes_two_mul h t r_rep k L P U ω s j (Nat.le_of_lt hjP)
      set pr := pscRoundState h t r_rep k L P U ω s j
      rw [hpass2, psc_even_stateFrom h t r_rep k L P U ω pr.1 pr.2 ∅ j hjP pref]
      set items := pref.map fun S =>
        ((S ∩ pr.1).card, f0SketchOfSet h t (2 * r_rep) (ω ⟨j, hjP⟩) (S ∩ pr.1))
      refine mem_biUnion.mpr ⟨j, mem_range.mpr (by omega),
        mem_image.mpr ⟨((pr.1, pr.2, ∅), (false, pref.length, topKMaintain L items)), ?_, rfl⟩⟩
      refine mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨?_, ?_⟩⟩,
        mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr (by dsimp only; omega), ?_⟩⟩⟩
      · exact mem_filter.mpr ⟨mem_powerset.mpr fun i hi =>
            mem_range.mpr ((hlt_acc i hi).trans_le hs),
          hcard_acc.trans (Nat.mul_le_mul_right k (Nat.le_of_lt hjP))⟩
      · exact mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩
      · unfold T_round; rw [dite_eq_left hjP]
        have hspec := topKMaintain_spec L items
        have hTf0 := Classical.choose_spec (f0Sketch_space_card_le h t (2 * r_rep) (ω ⟨j, hjP⟩))
        refine mem_product.mpr ⟨mem_range.mpr (by rw [hspec.1]; simp [items]; omega),
          mem_filter.mpr ⟨mem_powerset.mpr fun p hp => ?_,
            hspec.2.2.2.1.trans_le (min_le_left _ _)⟩⟩
        obtain ⟨hlt, heq⟩ := hspec.2.1 p hp
        have hlt_p : p.1 < pref.length := by simpa [items] using hlt
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        simp only [items, List.getElem_map] at h1 h2
        refine mem_product.mpr ⟨mem_range.mpr (by omega), mem_product.mpr ⟨?_, ?_⟩⟩
        · rw [mem_range, h1]; exact Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
        · rw [h2]; exact hTf0.1 _
    · have hjP : j < P := by omega
      obtain ⟨hpass2, hlt_acc, hcard_acc, _⟩ :=
        psc_passes_two_mul h t r_rep k L P U ω s j (Nat.le_of_lt hjP)
      set pr := pscRoundState h t r_rep k L P U ω s j
      rw [MultiPass.passes_succ, MultiPass.pass, hpass2,
        psc_even_stateFrom h t r_rep k L P U ω pr.1 pr.2 ∅ j hjP s]
      set items := s.map fun S =>
        ((S ∩ pr.1).card, f0SketchOfSet h t (2 * r_rep) (ω ⟨j, hjP⟩) (S ∩ pr.1))
      set I_new := bestF0IdxSubset M t k (topKMaintain L items).2
      have hInew_spec := bestF0IdxSubset_spec M t k (topKMaintain L items).2
      have hInew_lt : ∀ i ∈ I_new, i < s.length := fun i hi => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp (hInew_spec.1 hi)
        obtain ⟨hlt, _⟩ := (topKMaintain_spec L items).2.1 p hp
        simpa [items] using hlt
      change (pscMultiPassDet h t r_rep k L P U ω).toAlgorithm.stateFrom
        (pr.1, pr.2 ∪ I_new, I_new, j, true, 0, (0, ∅)) pref ∈ T
      rw [psc_odd_stateFrom h t r_rep k L P U ω pr.1 (pr.2 ∪ I_new) I_new j pref]
      refine mem_biUnion.mpr ⟨j, mem_range.mpr (by omega),
        mem_image.mpr ⟨((pr.1 \ indexedCovered (fun i => pref.getD i ∅)
          (I_new ∩ range pref.length), pr.2 ∪ I_new, I_new), (true, pref.length, (0, ∅))),
          ?_, rfl⟩⟩
      refine mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨?_, ?_⟩⟩,
        mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr (by dsimp only; omega), ?_⟩⟩⟩
      · refine mem_filter.mpr ⟨mem_powerset.mpr fun i hi => ?_, ?_⟩
        · rcases mem_union.mp hi with h1 | h2
          · exact mem_range.mpr ((hlt_acc i h1).trans_le hs)
          · exact mem_range.mpr ((hInew_lt i h2).trans_le hs)
        · calc (pr.2 ∪ I_new).card ≤ pr.2.card + I_new.card := card_union_le _ _
            _ ≤ j * k + k := Nat.add_le_add hcard_acc hInew_spec.2.1
            _ = (j + 1) * k := by ring
            _ ≤ P * k := Nat.mul_le_mul_right k hjP
      · exact mem_filter.mpr ⟨mem_powerset.mpr fun i hi =>
            mem_range.mpr ((hInew_lt i hi).trans_le hs),
          hInew_spec.2.1⟩
      · unfold T_round; rw [dite_eq_left hjP]
        exact mem_product.mpr ⟨mem_range.mpr (Nat.succ_pos m),
          mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
  · have hU : allU.card = 2 ^ n := by simp [allU, Fintype.card_finset]
    have hAcc : allAcc.card ≤ (m + 1) ^ (P * k) := by
      rw [card_filter_powerset_card_le_eq_sum_choose, card_range]
      exact Cslib.sum_range_choose_le_add_one_pow m (P * k)
    have hPass : allPass.card ≤ (m + 1) ^ k := by
      rw [card_filter_powerset_card_le_eq_sum_choose, card_range]
      exact Cslib.sum_range_choose_le_add_one_pow m k
    calc T.card ≤ ∑ j ∈ allRound,
            (((allU ×ˢ allAcc ×ˢ allPass) ×ˢ (allPhase ×ˢ allCnt ×ˢ T_round j)).image _).card :=
          card_biUnion_le
      _ ≤ ∑ j ∈ allRound,
            (allU.card * (allAcc.card * allPass.card) *
              (allPhase.card * (allCnt.card * (T_round j).card))) :=
          sum_le_sum fun j _ => card_image_le.trans_eq (by simp [card_product])
      _ ≤ ∑ _j ∈ allRound,
            (2 ^ n * ((m + 1) ^ (P * k) * (m + 1) ^ k) *
              (2 * ((m + 1) * ((m + 1) * (m * (n + 1) ^ (2 * r_rep * t + 1) + 1) ^ L)))) := by
          refine sum_le_sum fun j _ => ?_
          rw [hU]; simp only [allPhase, card_univ, Fintype.card_bool, allCnt, card_range]
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul hAcc hPass))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hT_round_card j)))
      _ = 2 ^ n * (m + 1) ^ (P * k) * (m + 1) ^ k * (P + 1) * 2 * (m + 1) *
            ((m + 1) * (m * (n + 1) ^ (2 * r_rep * t + 1) + 1) ^ L) := by
          rw [sum_const, smul_eq_mul, card_range]; ring
      _ ≤ 2 ^ b := hb

/-- Adaptive product-space union bound: if `bad ω j` depends only on `ω 0, ..., ω j` and for every
fixed prefix the conditional failure density over `ω j` is at most `q`, then the total failure
density over `ω : Fin P → Ω₀` is at most `P * q`. -/
private theorem dens_adaptive_union_le {Ω₀ : Type*} [Fintype Ω₀] [Nonempty Ω₀] {P : ℕ}
    (bad : (Fin P → Ω₀) → Fin P → Prop) [∀ ω j, Decidable (bad ω j)]
    {q : ℝ}
    (hstep : ∀ (j : Fin P) (rest : (i : {i : Fin P // i ≠ j}) → Ω₀),
      (dens (Finset.univ.filter fun w : Ω₀ =>
        bad ((Equiv.piSplitAt j (fun _ : Fin P => Ω₀)).symm (w, rest)) j) : ℝ) ≤ q) :
    (dens (Finset.univ.filter fun ω : Fin P → Ω₀ => ∃ j : Fin P, bad ω j) : ℝ) ≤
      (P : ℝ) * q := by
  classical
  let badJ (j : Fin P) : Finset (Fin P → Ω₀) := Finset.univ.filter fun ω => bad ω j
  have hsub : (Finset.univ.filter fun ω : Fin P → Ω₀ => ∃ j : Fin P, bad ω j) ⊆
      (Finset.univ : Finset (Fin P)).biUnion badJ := by
    intro ω hω
    obtain ⟨j, hj⟩ := (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ ω, hj⟩⟩
  have hper (j : Fin P) : (dens (badJ j) : ℝ) ≤ q := by
    let e := Equiv.piSplitAt j (fun _ : Fin P => Ω₀)
    let R_ty := (i : {i : Fin P // i ≠ j}) → Ω₀
    have hcard_eq : (badJ j).card =
        ∑ rest : R_ty, (Finset.univ.filter fun w : Ω₀ => bad (e.symm (w, rest)) j).card := by
      have hbij : (badJ j).card =
          ((Finset.univ : Finset (Ω₀ × R_ty)).filter fun p => bad (e.symm p) j).card := by
        refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
        · intro ω hω
          exact mem_filter.mpr ⟨mem_univ _, by rw [e.symm_apply_apply]; exact (mem_filter.mp hω).2⟩
        · intro _ _ _ _ hEq; exact e.injective hEq
        · intro p hp
          exact ⟨e.symm p, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩
      rw [hbij, card_filter, Fintype.sum_prod_type_right]
      simp_rw [card_filter]
    have htot : (Fintype.card (Fin P → Ω₀) : ℝ) = (Fintype.card R_ty : ℝ) * Fintype.card Ω₀ := by
      have h1 : Fintype.card (Fin P → Ω₀) = Fintype.card (Ω₀ × R_ty) := Fintype.card_congr e
      rw [h1, Fintype.card_prod, Nat.cast_mul, mul_comm]
    have hRpos : (0 : ℝ) < Fintype.card R_ty := Nat.cast_pos.mpr Fintype.card_pos
    have hΩpos : (0 : ℝ) < Fintype.card Ω₀ := Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.nnratCast_dens, htot, hcard_eq, Nat.cast_sum]
    rw [div_le_iff₀ (mul_pos hRpos hΩpos)]
    calc ∑ rest : R_ty, ((Finset.univ.filter fun w : Ω₀ => bad (e.symm (w, rest)) j).card : ℝ)
        ≤ ∑ _rest : R_ty, (q * Fintype.card Ω₀) := by
          refine sum_le_sum fun rest _ => ?_
          have h := hstep j rest
          rw [Finset.nnratCast_dens, div_le_iff₀ hΩpos] at h
          exact h
      _ = q * ((Fintype.card R_ty : ℝ) * Fintype.card Ω₀) := by
          rw [sum_const, nsmul_eq_mul, card_univ]; ring
  calc _ ≤ (dens ((Finset.univ : Finset (Fin P)).biUnion badJ) : ℝ) := by
        exact_mod_cast dens_le_dens hsub
    _ ≤ ∑ j : Fin P, (dens (badJ j) : ℝ) := dens_biUnion_le_sum Finset.univ badJ
    _ ≤ ∑ _j : Fin P, q := sum_le_sum fun j _ => hper j
    _ = (P : ℝ) * q := by simp [Fintype.card_fin]

/-- **Section 4.4 Theorem (`main.tex:489-491`)**: For `0 < δ < 1`, there exists a randomized
`2 * P`-pass (`P = ⌊3 / δ⌋₊ + 1`, i.e., `O(1 / δ)` passes), `Õ(r k² n^δ + n)`-space algorithm
that with error at most `δ_err` finds a `P * k`-size (`O(1 / δ)`-approximate) solution to
`Parameterized Set Cover` on `StreamMultLE r` streams. -/
theorem theorem_param_set_cover (n m k r : ℕ) (U : Finset (Fin n))
    {δ δ_err : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    {t r_rep b : ℕ}
    (ht :
      let ε_pass : ℝ := if n ≤ 1 then 1 else (n : ℝ) ^ (-(δ / 3))
      let ε₀ : ℝ := min (1 / 4 : ℝ) (ε_pass / (4 * (1 + ε_pass)))
      6 ≤ (t : ℝ) * ε₀ ^ 2)
    (hδ_err :
      let P : ℕ := ⌊3 / δ⌋₊ + 1
      (P : ℝ) * (((m + 1 : ℝ) ^ k) * (8 / 9 : ℝ) ^ r_rep) ≤ δ_err)
    (hb :
      let P : ℕ := ⌊3 / δ⌋₊ + 1
      let ε_pass : ℝ := if n ≤ 1 then 1 else (n : ℝ) ^ (-(δ / 3))
      let ε₀ : ℝ := min (1 / 4 : ℝ) (ε_pass / (4 * (1 + ε_pass)))
      let L : ℕ := max k ⌈(r : ℝ) * k / ε₀⌉₊
      2 ^ n * (m + 1) ^ (P * k) * (m + 1) ^ k * (P + 1) * 2 * (m + 1) *
        ((m + 1) * (m * (n + 1) ^ (2 * r_rep * t + 1) + 1) ^ L) ≤ 2 ^ b) :
    let P : ℕ := ⌊3 / δ⌋₊ + 1
    ∃ (σ : Type) (μ : MultiPass.Randomized σ (Finset (Fin n)) (Option (Finset ℕ))),
      μ.SpaceLE (2 * P) m b ∧
      ∀ s : List (Finset (Fin n)), s.length ≤ m →
        (μ.toOuterMeasure {A | ¬ParamSetCoverIdxRel U k (P * k) (StreamMultLE r) s
          (A.run (2 * P) s)}).toReal ≤ δ_err := by
  classical
  set P : ℕ := ⌊3 / δ⌋₊ + 1
  set ε_pass : ℝ := if n ≤ 1 then 1 else (n : ℝ) ^ (-(δ / 3))
  have hεp_pos : 0 < ε_pass := by
    simp only [ε_pass]
    split_ifs with hn1
    · norm_num
    · have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      exact Real.rpow_pos_of_pos this _
  set ε₀ : ℝ := min (1 / 4 : ℝ) (ε_pass / (4 * (1 + ε_pass)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le1 : ε₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hratio : 1 + ε₀ ≤ (1 + ε_pass) * (1 - ε₀) ^ 2 := by
    have hle : ε₀ ≤ ε_pass / (4 * (1 + ε_pass)) := min_le_right _ _
    have hmul : 4 * (1 + ε_pass) * ε₀ ≤ ε_pass := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + ε_pass))).mp hle
      linarith
    have hsq : 0 ≤ (1 + ε_pass) * ε₀ ^ 2 := by positivity
    nlinarith
  set L : ℕ := max k ⌈(r : ℝ) * k / ε₀⌉₊
  obtain ⟨M, ι, _, _, h, hnM, hh⟩ := exists_pairwiseIndependentHash_fin n
  let Ω₀ := Fin (2 * r_rep) → ι
  let μ : MultiPass.Randomized (PSCState n M (2 * r_rep)) (Finset (Fin n)) (Option (Finset ℕ)) :=
    (PMF.uniformOfFintype (Fin P → Ω₀)).map (pscMultiPassDet h t r_rep k L P U)
  refine ⟨_, μ, ?_, ?_⟩
  · intro A hA
    rw [PMF.support_map] at hA
    obtain ⟨ω, -, rfl⟩ := hA
    exact spaceLE_pscMultiPassDet h t r_rep k L P U ω hb
  · intro s hs
    have htoReal :
        (μ.toOuterMeasure {A | ¬ParamSetCoverIdxRel U k (P * k) (StreamMultLE r) s
          (A.run (2 * P) s)}).toReal =
        (dens (Finset.univ.filter fun ω : Fin P → Ω₀ =>
          ¬ParamSetCoverIdxRel U k (P * k) (StreamMultLE r) s
            ((pscMultiPassDet h t r_rep k L P U ω).run (2 * P) s)) : ℝ) := by
      rw [PMF.toOuterMeasure_map_apply, Finset.nnratCast_dens]
      exact PMF.toOuterMeasure_uniformOfFintype_toReal
        {ω : Fin P → Ω₀ | ¬ParamSetCoverIdxRel U k (P * k) (StreamMultLE r) s
          ((pscMultiPassDet h t r_rep k L P U ω).run (2 * P) s)}
    rw [htoReal]
    let badStep (ω : Fin P → Ω₀) (j : Fin P) : Prop :=
      let Uj := (pscRoundState h t r_rep k L P U ω s j.val).1
      ∃ I ∈ (range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k,
        ε₀ * ((indexedCovered (fun i => s.getD i ∅ ∩ Uj) I).card : ℝ) <
          |f0Query M t (f0MergeFinset t
              (fun i => f0SketchOfSet h t (2 * r_rep) (ω j) (s.getD i ∅ ∩ Uj)) I) -
            ((indexedCovered (fun i => s.getD i ∅ ∩ Uj) I).card : ℝ)|
    have hbad_bound :
        (dens (Finset.univ.filter fun ω : Fin P → Ω₀ => ∃ j : Fin P, badStep ω j) : ℝ) ≤
          δ_err := by
      refine (dens_adaptive_union_le badStep
        (q := ((m + 1 : ℝ) ^ k) * (8 / 9 : ℝ) ^ r_rep) ?_).trans hδ_err
      intro j rest
      let e := Equiv.piSplitAt j (fun _ : Fin P => Ω₀)
      let ω_ref : Fin P → Ω₀ := e.symm (fun _ => Classical.arbitrary ι, rest)
      let Uj : Finset (Fin n) := (pscRoundState h t r_rep k L P U ω_ref s j.val).1
      have hUj_eq (w : Ω₀) :
          (pscRoundState h t r_rep k L P U (e.symm (w, rest)) s j.val).1 = Uj := by
        congr 1
        refine pscRoundState_depends_prefix h t r_rep k L P U s j.val _ _ fun r hr => ?_
        have hne : r ≠ j := fun hEq => by subst hEq; exact lt_irrefl _ hr
        simp [e, ω_ref, Equiv.piSplitAt_symm_apply, hne]
      have hw_eq (w : Ω₀) : e.symm (w, rest) j = w := by
        simp [e, Equiv.piSplitAt_symm_apply]
      have hfil_eq : (Finset.univ.filter fun w : Ω₀ => badStep (e.symm (w, rest)) j) =
          Finset.univ.filter fun w : Ω₀ =>
            ∃ I ∈ (range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k,
              ε₀ * ((I.biUnion fun i => s.getD i ∅ ∩ Uj).card : ℝ) <
                |f0Query M t (f0MergeFinset t
                    (fun i => f0SketchOfSet h t (2 * r_rep) w (s.getD i ∅ ∩ Uj)) I) -
                  ((I.biUnion fun i => s.getD i ∅ ∩ Uj).card : ℝ)| := by
        refine filter_congr fun w _ => ?_
        simp only [badStep, hUj_eq w, hw_eq w, indexedCovered_eq_biUnion_local]
      rw [hfil_eq]
      have hcard : ∀ I ∈ (range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k,
          (I.biUnion fun i => s.getD i ∅ ∩ Uj).card ≤ M :=
        fun I _ => (card_le_univ _).trans (by simpa using hnM)
      have herr := f0Sketch_all_k_subsets_error_le hh hε₀_pos hε₀_le1 ht r_rep k
        (fun i => s.getD i ∅ ∩ Uj) (range s.length) hcard
      rw [card_range] at herr
      have hsl : (s.length : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hs 1
      calc _ ≤ ((s.length : ℝ) + 1) ^ k * (8 / 9 : ℝ) ^ r_rep :=
            (NNRat.cast_le.mpr (dens_le_dens fun w hw => by
              simpa only [mem_filter, mem_univ, true_and] using hw)).trans herr
        _ ≤ ((m : ℝ) + 1) ^ k * (8 / 9 : ℝ) ^ r_rep := by gcongr
    refine (NNRat.cast_le.mpr (dens_le_dens ?_)).trans hbad_bound
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    by_contra hgood
    push Not at hgood
    apply hω
    intro hmult
    obtain ⟨hpassP, hlt_acc, hcard_acc, hUrem_eq⟩ :=
      psc_passes_two_mul h t r_rep k L P U ω s P le_rfl
    set prP := pscRoundState h t r_rep k L P U ω s P
    have hrunP : (pscMultiPassDet h t r_rep k L P U ω).run (2 * P) s =
        if prP.1 = ∅ then some prP.2 else none := by
      change (pscMultiPassDet h t r_rep k L P U ω).output
        ((pscMultiPassDet h t r_rep k L P U ω).passes s (2 * P)) = _
      rw [hpassP]; rfl
    rw [hrunP]
    split_ifs with hempty
    · refine ⟨hlt_acc, hcard_acc, ?_⟩
      rw [covered_streamSubcollection]
      exact sdiff_eq_empty_iff_subset.mp (hUrem_eq.symm.trans hempty)
    · rintro ⟨C, hCs, hCk, hUC⟩
      have hshrink : ∀ j ≤ P,
          ((pscRoundState h t r_rep k L P U ω s j).1.card : ℝ) ≤
            (ε_pass / (1 + ε_pass)) ^ j * (U.card : ℝ) := by
        intro j
        induction j with
        | zero => intro _; simp [pscRoundState]
        | succ j ih =>
          intro hjP
          have hjlt : j < P := Nat.lt_of_succ_le hjP
          have hprev := ih (Nat.le_of_succ_le hjP)
          set Uj := (pscRoundState h t r_rep k L P U ω s j).1
          have hUj_sub_U : Uj ⊆ U := by
            have := (psc_passes_two_mul h t r_rep k L P U ω s j (Nat.le_of_lt hjlt)).2.2.2
            dsimp only [Uj]; rw [this]; exact sdiff_subset
          have hopt_Uj : indexedMaxCoverage k (fun i => s.getD i ∅ ∩ Uj) (range s.length) =
              Uj.card := by
            refine le_antisymm ?_ ?_
            · rw [indexedMaxCoverage_eq_sup]
              exact Finset.sup_le fun I _ => card_le_card fun x hx => by
                obtain ⟨i, _, hxi⟩ := mem_indexedCovered.mp hx
                exact (mem_inter.mp hxi).2
            · have hCimg : ∃ I ⊆ range s.length, I.card ≤ k ∧
                  streamSubcollection s I = C := by
                have hex_i : ∀ T ∈ C, ∃ i < s.length, s.getD i ∅ = T := fun T hTC => by
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hCs hTC))
                  exact ⟨i, hi, getD_eq_getElem_of_lt s ∅ hi⟩
                choose f hf_lt hf_eq using hex_i
                let I := C.attach.image fun T => f T.1 T.2
                refine ⟨I, fun i hi => by
                    obtain ⟨T, _, rfl⟩ := mem_image.mp hi; exact mem_range.mpr (hf_lt T.1 T.2),
                  card_image_le.trans (by simpa using hCk), ?_⟩
                ext T
                simp only [mem_streamSubcollection, mem_image, I]
                constructor
                · rintro ⟨_, ⟨⟨T', hT'⟩, _, rfl⟩, rfl⟩; rw [hf_eq T' hT']; exact hT'
                · intro hTC; exact ⟨f T hTC, ⟨⟨T, hTC⟩, mem_attach _ _, rfl⟩, hf_eq T hTC⟩
              obtain ⟨I, hIsub, hIk, hIeq⟩ := hCimg
              have hcov_I : indexedCovered (fun i => s.getD i ∅ ∩ Uj) I = Uj := by
                rw [indexedCovered_inter, ← covered_streamSubcollection, hIeq]
                exact inter_eq_right.mpr (hUj_sub_U.trans hUC)
              have h1 := le_indexedMaxCoverage (S := fun i => s.getD i ∅ ∩ Uj) hIsub hIk
              rwa [hcov_I] at h1
          have hLk : k ≤ L := le_max_left _ _
          have hLkr : (r : ℝ) * k / ε₀ ≤ L := by
            have hceil : ⌈(r : ℝ) * k / ε₀⌉₊ ≤ L := le_max_right k _
            exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
          have hgood_j : ∀ I ∈ (range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k,
              |f0Query M t (f0MergeFinset t
                  (fun i => f0SketchOfSet h t (2 * r_rep) (ω ⟨j, hjlt⟩) (s.getD i ∅ ∩ Uj)) I) -
                ((indexedCovered (fun i => s.getD i ∅ ∩ Uj) I).card : ℝ)| ≤
                ε₀ * ((indexedCovered (fun i => s.getD i ∅ ∩ Uj) I).card : ℝ) := by
            intro I hI
            have h := hgood ⟨j, hjlt⟩
            simp only [badStep] at h
            push Not at h
            exact h I hI
          obtain ⟨_, _, hval⟩ := topKF0Det_good_approx h t r_rep k r L Uj (ω ⟨j, hjlt⟩)
            hε₀_pos hε₀_le1 hLk hLkr s hmult hgood_j
          rw [hopt_Uj] at hval
          set I_new := (topKF0Det h t r_rep k L Uj (ω ⟨j, hjlt⟩)).run s
          have hcov_ge : (Uj.card : ℝ) ≤
              (1 + ε_pass) * ((indexedCovered (fun i => s.getD i ∅) I_new ∩ Uj).card : ℝ) := by
            rw [← indexedCovered_inter]
            have hUj_nn : 0 ≤ (Uj.card : ℝ) := Nat.cast_nonneg _
            have h1e0_pos : 0 < 1 + ε₀ := by linarith
            have hstep1 : (1 + ε₀) * (Uj.card : ℝ) ≤
                (1 + ε_pass) * ((1 - ε₀) ^ 2 * (Uj.card : ℝ)) := by
              nlinarith [mul_le_mul_of_nonneg_right hratio hUj_nn]
            have hstep2 : (1 + ε_pass) * ((1 - ε₀) ^ 2 * (Uj.card : ℝ)) ≤
                (1 + ε_pass) * ((1 + ε₀) *
                  ((indexedCovered (fun i => s.getD i ∅ ∩ Uj) I_new).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hval (by linarith)
            nlinarith
          have hcard_sdiff : (Uj \ indexedCovered (fun i => s.getD i ∅) I_new).card +
              (indexedCovered (fun i => s.getD i ∅) I_new ∩ Uj).card = Uj.card := by
            rw [inter_comm]; exact card_sdiff_add_card_inter Uj _
          have hnext_le : ((Uj \ indexedCovered (fun i => s.getD i ∅) I_new).card : ℝ) ≤
              (ε_pass / (1 + ε_pass)) * (Uj.card : ℝ) := by
            have hcsR : ((Uj \ indexedCovered (fun i => s.getD i ∅) I_new).card : ℝ) +
                ((indexedCovered (fun i => s.getD i ∅) I_new ∩ Uj).card : ℝ) = (Uj.card : ℝ) := by
              exact_mod_cast hcard_sdiff
            have h1p : 0 < 1 + ε_pass := by linarith
            rw [div_mul_eq_mul_div, le_div_iff₀ h1p]
            nlinarith
          simp only [pscRoundState, hjlt, dite_true]
          calc ((Uj \ indexedCovered (fun i => s.getD i ∅) I_new).card : ℝ)
              ≤ (ε_pass / (1 + ε_pass)) * (Uj.card : ℝ) := hnext_le
            _ ≤ (ε_pass / (1 + ε_pass)) * ((ε_pass / (1 + ε_pass)) ^ j * (U.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hprev (by positivity)
            _ = (ε_pass / (1 + ε_pass)) ^ (j + 1) * (U.card : ℝ) := by rw [pow_succ']; ring
      have hfinal := hshrink P le_rfl
      have hprP_pos : (1 : ℝ) ≤ (prP.1.card : ℝ) :=
        Nat.one_le_cast.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hempty))
      have hU_le_n : (U.card : ℝ) ≤ n := by
        exact_mod_cast (card_le_univ U).trans (by simp)
      have hlt_one : (ε_pass / (1 + ε_pass)) ^ P * (U.card : ℝ) < 1 := by
        by_cases hn1 : n ≤ 1
        · have hε1 : ε_pass = 1 := ite_eq_left hn1
          rw [hε1]
          have hP1 : 1 ≤ P := Nat.succ_pos _
          have hpow : ((1 : ℝ) / (1 + 1)) ^ P ≤ 1 / 2 := by
            calc ((1 : ℝ) / (1 + 1)) ^ P ≤ ((1 : ℝ) / (1 + 1)) ^ 1 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hP1
              _ = 1 / 2 := by norm_num
          have hU1 : (U.card : ℝ) ≤ 1 := hU_le_n.trans (by exact_mod_cast hn1)
          nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
        · have hεn : ε_pass = (n : ℝ) ^ (-(δ / 3)) := ite_eq_right hn1
          have hn2 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
          have hn0 : (0 : ℝ) < n := by linarith
          have hfrac_le : ε_pass / (1 + ε_pass) < ε_pass :=
            div_lt_self hεp_pos (by linarith)
          have hP_gt : 3 / δ < (P : ℝ) := by
            simpa only [P, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (3 / δ)
          have hexp_neg : 1 - (P : ℝ) * (δ / 3) < 0 := by
            have h1 := (div_lt_iff₀ hδ0).mp hP_gt
            linarith
          have hpow_eq : ε_pass ^ P * (n : ℝ) = (n : ℝ) ^ (1 - (P : ℝ) * (δ / 3)) := by
            calc ε_pass ^ P * (n : ℝ)
                = ((n : ℝ) ^ (-(δ / 3))) ^ (P : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
                  rw [hεn, Real.rpow_natCast, Real.rpow_one]
              _ = (n : ℝ) ^ (-(δ / 3) * (P : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by
                  rw [← Real.rpow_mul hn0.le]
              _ = (n : ℝ) ^ (-(δ / 3) * (P : ℝ) + 1) := (Real.rpow_add hn0 _ _).symm
              _ = (n : ℝ) ^ (1 - (P : ℝ) * (δ / 3)) := by congr 1; ring
          have hpow_lt1 : (n : ℝ) ^ (1 - (P : ℝ) * (δ / 3)) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg hn2 hexp_neg
          have hle_step : (ε_pass / (1 + ε_pass)) ^ P * (U.card : ℝ) ≤ ε_pass ^ P * (n : ℝ) := by
            have h1 : (ε_pass / (1 + ε_pass)) ^ P ≤ ε_pass ^ P :=
              pow_le_pow_left₀ (by positivity) hfrac_le.le P
            exact mul_le_mul h1 hU_le_n (Nat.cast_nonneg _) (by positivity)
          linarith
      linarith

end ParamSetCover

end

end Papers.arxiv_2102_08476

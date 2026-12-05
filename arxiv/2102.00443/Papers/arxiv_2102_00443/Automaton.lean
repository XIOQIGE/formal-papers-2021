module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Pattern
   occurrences in k-ary words revisited: A few new and old observations", arXiv:2102.00443,
   https://arxiv.org/abs/2102.00443, DOI: https://doi.org/10.1016/j.jcta.2022.105596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00443.Defs

/-!
# Avoidance Detection Automaton, Chain Depth Bound, and Extension Lower Bound

Formalizes the avoidance detection automaton (Algorithm 1, Figure 4 / `\label{alg1}`),
state-space partition `ℰ_k(v) = 𝒱_k(v) ⊔ 𝒪_k(v)`, Lemma 2.1 (`\label{chain-lemma}`,
`\label{upper_depth}`), and Lemma 2.2 (`\label{li_lemma}`, `\label{card_ui2}`, `\label{card_ui}`)
from Section 2 of `main.tex` (`arXiv:2102.00443`) under standard
Lean axioms.

## Main declarations

- `runAvoidanceAutomaton`, `patternStep_eq_self_of_notMem_extendLetters`,
  `runAvoidanceAutomaton_eq_alg1`, `runAvoidanceAutomaton_apply_eq_self_iff_sublist`,
  `reachableStates`, `mem_reachableStates_iff_exists_word`,
  `mem_reachableStates_iff_patternPosetLE`, `hitStates`, `avoidStates`,
  `avoidStates_eq_of_closed`, `patternStep_mem_hitStates`,
  `avoidsWordPattern_iff_runAvoidanceAutomaton_mem_avoidStates`.
- `stateWeight_le_of_mem_avoidStates`, `card_chain_avoidStates_le`,
  `card_extendLetters_ge`, `card_extendLetters_ge_sub`, `extendLetters_emptyState_eq`,
  `card_extendLetters_emptyState`, `extendLetters_eq_univ_of_toFinset_card_eq_one`,
  `card_extendLetters_eq_one_of_toFinset_card_eq`, `automaton_fig_witnesses`,
  `card_avoidStates_fig1`, `card_avoidStates_fig2`, `card_avoidStates_fig3`,
  `fig3_missing_edge_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`) Section 2:
- Figures 1--3 (`\label{fig1}`--`\label{fig3}`, lines 269--360): `avoidStates_eq_of_closed`,
  `card_avoidStates_fig1`, `card_avoidStates_fig2`, `card_avoidStates_fig3`,
  `fig3_missing_edge_witness`.
- Algorithm 1, Figure 4 (`\label{alg1}`, lines 363--385): `runAvoidanceAutomaton`,
  `patternStep_eq_self_of_notMem_extendLetters`, `runAvoidanceAutomaton_eq_alg1`,
  `avoidsWordPattern_iff_runAvoidanceAutomaton_mem_avoidStates`.
- Lemma 2.1 (`\label{chain-lemma}`, `\label{upper_depth}`, lines 387--399):
  `stateWeight_le_of_mem_avoidStates`, `card_chain_avoidStates_le`.
- Lemma 2.2 (`\label{li_lemma}`, `\label{card_ui2}`, `\label{card_ui}`, lines 403--443):
  `card_extendLetters_ge`, `card_extendLetters_ge_sub`, `extendLetters_emptyState_eq`,
  `card_extendLetters_emptyState`, `extendLetters_eq_univ_of_toFinset_card_eq_one`,
  `card_extendLetters_eq_one_of_toFinset_card_eq`.

## Formalization notes

- **Figure 3 Hasse diagram (lines 335--357)**: `card_avoidStates_fig3` verifies all 12 nodes
  `q_0..q_8, q_{10}..q_{12}` in `𝒱_4(132)`, and `fig3_missing_edge_witness` verifies the covering
  edge `q_4 = (1, 1, 1, 2) -> q_{11} = (1, 14, 14, 24)` omitted from the TikZ edge path on
  lines 348--357.
- **Lemma 2.2 proof (lines 437--441)**: `card_extendLetters_ge` proves the stated lower bound
  `#L_{v,k}(ξ) ≥ k - d + 1` directly in full generality via instance realization rather than the
  coordinate-dropping projection in Case 2 of the informal proof.
-/

@[expose] public section

namespace Papers.arxiv_2102_00443

open List

section RankHelpers

variable {α : Type*} [LinearOrder α]

private lemma letterRank_lt_iff {γ : Type*} [LinearOrder γ] {S : Finset γ} {x y : γ}
    (hx : x ∈ S) :
    (S.filter (· < x)).card < (S.filter (· < y)).card ↔ x < y := by
  constructor
  · intro hcard
    by_contra hnot
    rcases le_or_gt y x with hle | hlt
    · have hsub : S.filter (· < y) ⊆ S.filter (· < x) := fun z hz ↦ by
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_of_lt_of_le hz.2 hle⟩
      exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard)
    · exact hnot hlt
  · intro hxy
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩
    · have hmem : x ∈ S.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
      rw [← heq] at hmem
      exact lt_irrefl x (Finset.mem_filter.mp hmem).2

private lemma letterRank_eq_iff {γ : Type*} [LinearOrder γ] {S : Finset γ} {x y : γ}
    (hx : x ∈ S) (hy : y ∈ S) :
    (S.filter (· < x)).card = (S.filter (· < y)).card ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd h ((letterRank_lt_iff hx).mpr hlt).ne
  · rfl
  · exact absurd h.symm ((letterRank_lt_iff hy).mpr hgt).ne

private lemma letterRank_eq_of_isOrderIsomorphic {β : Type*} [LinearOrder β]
    {m : ℕ} {a : Fin m → α} {b : Fin m → β} (hiso : IsOrderIsomorphic a b) (i : Fin m) :
    ((Finset.univ.image a).filter (· < a i)).card =
      ((Finset.univ.image b).filter (· < b i)).card := by
  refine Finset.card_bij
    (fun x hx ↦ b (Classical.choose (Finset.mem_image.mp (Finset.filter_subset _ _ hx))))
    ?_ ?_ ?_
  · intro x hx
    have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hx))
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [← hiso _ i, hspec.2]
    exact (Finset.mem_filter.mp hx).2
  · intro x₁ hx₁ x₂ hx₂ heq
    have h₁ := Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hx₁))
    have h₂ := Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hx₂))
    exact h₁.2.symm.trans (((isOrderIsomorphic_eq_iff hiso _ _).mpr heq).trans h₂.2)
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.filter_subset _ _ hy)
    have haj : a j < a i := (hiso j i).mpr (Finset.mem_filter.mp hy).2
    have hm : a j ∈ (Finset.univ.image a).filter (· < a i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), haj⟩
    refine ⟨a j, hm, ?_⟩
    have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hm))
    exact (isOrderIsomorphic_eq_iff hiso _ j).mp hspec.2

private lemma image_get_eq_toFinset {γ : Type*} [DecidableEq γ] (l : List γ) :
    Finset.univ.image l.get = l.toFinset := by
  ext x; simp [List.mem_toFinset, List.mem_iff_get]


end RankHelpers

section AutomatonAndReachability

variable {α : Type*} [LinearOrder α]

/-- Run the avoidance detection automaton from initial state `emptyState v k` on `w`. -/
def runAvoidanceAutomaton (v : List α) (k : ℕ) (w : List (Fin k)) : PatternState v k :=
  w.foldl (patternStep v k) (emptyState v k)

theorem runAvoidanceAutomaton_def (v : List α) (k : ℕ) (w : List (Fin k)) :
    runAvoidanceAutomaton v k w = w.foldl (patternStep v k) (emptyState v k) := rfl

@[simp, grind =]
theorem runAvoidanceAutomaton_nil (v : List α) (k : ℕ) :
    runAvoidanceAutomaton v k [] = emptyState v k := rfl

theorem runAvoidanceAutomaton_snoc (v : List α) (k : ℕ) (w : List (Fin k)) (a : Fin k) :
    runAvoidanceAutomaton v k (w ++ [a]) = patternStep v k (runAvoidanceAutomaton v k w) a := by
  simp [runAvoidanceAutomaton_def, List.foldl_append]

/-- Non-extensible letters `a ∉ extendLetters v k ξ` leave `ξ` unchanged under `patternStep`. -/
theorem patternStep_eq_self_of_notMem_extendLetters {v : List α} {k : ℕ}
    {ξ : PatternState v k} {a : Fin k} (ha : a ∉ extendLetters v k ξ) :
    patternStep v k ξ a = ξ := by
  simp only [extendLetters_def, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at ha
  exact ha

/-- Exact equivalence between `runAvoidanceAutomaton` and Algorithm 1's conditional loop
updating `ξ` only when the next letter lies in `extendLetters v k ξ`. -/
theorem runAvoidanceAutomaton_eq_alg1 (v : List α) (k : ℕ) (w : List (Fin k)) :
    w.foldl (fun ξ a ↦ if a ∈ extendLetters v k ξ then patternStep v k ξ a else ξ)
      (emptyState v k) = runAvoidanceAutomaton v k w := by
  rw [runAvoidanceAutomaton_def]
  congr 1
  funext ξ a
  split_ifs with ha
  · rfl
  · exact (patternStep_eq_self_of_notMem_extendLetters ha).symm

private lemma foldl_prefix_step_eq_self_iff_sublist {k : ℕ} (u : List (Fin k)) :
    ∀ (p t : List (Fin k)) (w : List (Fin k)),
      p ++ t = u →
      ((w.foldl (fun q a ↦ if q ++ [a] <+: u then q ++ [a] else q) p) = u ↔ t <+ w) := by
  intro p t w hpt
  induction w generalizing p t with
  | nil =>
    rw [List.foldl_nil, List.sublist_nil]
    constructor
    · intro hp
      have hlen := congrArg List.length (hp.trans hpt.symm)
      simp only [List.length_append] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    · rintro rfl
      simpa using hpt
  | cons a w ih =>
    rw [List.foldl_cons]
    cases t with
    | nil =>
      rw [List.append_nil] at hpt
      subst hpt
      have hnot : ¬ (p ++ [a] <+: p) := fun h ↦ by
        have hlen := h.length_le; simp at hlen
      simp only [hnot, ↓reduceIte]
      have ih0 := ih p [] (List.append_nil p)
      simpa using ih0
    | cons b t' =>
      have hpref_iff : p ++ [a] <+: u ↔ a = b := by
        rw [← hpt, List.prefix_append_right_inj]
        constructor
        · intro h
          rcases h with ⟨s, hs⟩
          exact (List.cons.inj hs).1
        · rintro rfl
          exact ⟨t', rfl⟩
      by_cases hab : a = b
      · subst hab
        simp only [hpref_iff.mpr rfl, ↓reduceIte]
        have ih1 := ih (p ++ [a]) t' (by simpa [List.append_assoc] using hpt)
        exact ih1.trans List.cons_sublist_cons.symm
      · simp only [mt hpref_iff.mp hab, ↓reduceIte]
        have ih2 := ih p (b :: t') hpt
        refine ih2.trans ?_
        constructor
        · intro hs; exact List.sublist_cons_of_sublist a hs
        · intro hs
          cases hs with
          | cons _ hs' => exact hs'
          | cons_cons _ _ => exact absurd rfl hab

/-- Coordinate `u` of `runAvoidanceAutomaton v k w` reaches `u` iff `u` is a scattered sublist
of `w`. -/
theorem runAvoidanceAutomaton_apply_eq_self_iff_sublist (v : List α) (k : ℕ) (w : List (Fin k))
    (u : ↥(patternInstances v k)) :
    runAvoidanceAutomaton v k w u = u.1 ↔ u.1 <+ w := by
  have hfold : ∀ (w' : List (Fin k)) (ξ : PatternState v k),
      (w'.foldl (patternStep v k) ξ) u =
        w'.foldl (fun q a ↦ if q ++ [a] <+: u.1 then q ++ [a] else q) (ξ u) := by
    intro w'
    induction w' with
    | nil => intro ξ; rfl
    | cons a w' ih =>
      intro ξ
      simp only [List.foldl_cons]
      rw [ih (patternStep v k ξ a), patternStep_apply]
  rw [runAvoidanceAutomaton_def, hfold w (emptyState v k), emptyState_apply]
  exact foldl_prefix_step_eq_self_iff_sublist u.1 [] u.1 w rfl

/-- A word `w : List (Fin k)` fails to avoid `v` iff some `u ∈ patternInstances v k` is a
scattered sublist of `w`. -/
theorem not_avoidsWordPattern_iff_exists_instance_sublist {v : List α} {k : ℕ}
    {w : List (Fin k)} :
    ¬ AvoidsWordPattern v w ↔ ∃ u : ↥(patternInstances v k), u.1 <+ w := by
  rw [avoidsWordPattern_iff_isEmpty, not_isEmpty_iff]
  constructor
  · rintro ⟨f⟩
    let u : List (Fin k) := List.ofFn fun i : Fin v.length ↦ w.get (f i)
    have hu_len : u.length = v.length := List.length_ofFn
    have hu_mem : u ∈ patternInstances v k := by
      rw [mem_patternInstances_iff_isOrderIsomorphic]
      refine ⟨hu_len, fun i j ↦ ?_⟩
      change u.get (i.cast hu_len.symm) < u.get (j.cast hu_len.symm) ↔ v.get i < v.get j
      simp only [u, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
      exact f.get_apply_lt_iff i j
    have hu_sub : u <+ w := by
      rw [sublist_iff_exists_fin_orderEmbedding_get_eq]
      refine ⟨(Fin.castOrderIso hu_len).toOrderEmbedding.trans f.toOrderEmbedding, fun i ↦ ?_⟩
      simp only [List.get_eq_getElem, u, List.getElem_ofFn]
      exact congrArg (fun j : Fin v.length ↦ w[↑(f j)]) (Fin.ext rfl)
    exact ⟨⟨u, hu_mem⟩, hu_sub⟩
  · rintro ⟨u, hu_sub⟩
    rw [← patternOccCount_pos_iff]
    have hpos : 0 < patternOccCount v u.1 := by
      rw [(mem_patternInstances.mp u.2).2]; decide
    exact lt_of_lt_of_le hpos (patternOccCount_sublist_le hu_sub)

/-- The finite set `ℰ_k(v)` of reachable automaton states from `emptyState v k`. -/
noncomputable def reachableStates (v : List α) (k : ℕ) : Finset (PatternState v k) :=
  (Set.toFinite
    {ξ : PatternState v k | ∃ w : List (Fin k), runAvoidanceAutomaton v k w = ξ}).toFinset

theorem reachableStates_def (v : List α) (k : ℕ) :
    reachableStates v k =
      (Set.toFinite
        {ξ : PatternState v k | ∃ w : List (Fin k), runAvoidanceAutomaton v k w = ξ}).toFinset :=
  rfl

/-- Reachable states `ℰ_k(v)` coincide with `{runAvoidanceAutomaton v k w | w : List (Fin k)}`.
-/
theorem mem_reachableStates_iff_exists_word {v : List α} {k : ℕ} {ξ : PatternState v k} :
    ξ ∈ reachableStates v k ↔ ∃ w : List (Fin k), runAvoidanceAutomaton v k w = ξ := by
  simp [reachableStates_def]

/-- A state `ξ : PatternState v k` is reachable iff `PatternPosetLE v k (emptyState v k) ξ`. -/
theorem mem_reachableStates_iff_patternPosetLE {v : List α} {k : ℕ} {ξ : PatternState v k} :
    ξ ∈ reachableStates v k ↔ PatternPosetLE v k (emptyState v k) ξ := by
  rw [mem_reachableStates_iff_exists_word]
  constructor
  · rintro ⟨w, rfl⟩
    induction w using List.reverseRecOn with
    | nil => exact patternPosetLE_refl _
    | append_singleton w a ih =>
      rw [runAvoidanceAutomaton_snoc]
      exact patternPosetLE_trans ih (patternPosetLE_patternStep _ a)
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨_, a, rfl⟩ := hstep
      exact ⟨w ++ [a], by rw [runAvoidanceAutomaton_snoc, hw]⟩

@[simp]
theorem emptyState_mem_reachableStates (v : List α) (k : ℕ) :
    emptyState v k ∈ reachableStates v k :=
  mem_reachableStates_iff_exists_word.mpr ⟨[], rfl⟩

theorem runAvoidanceAutomaton_mem_reachableStates (v : List α) (k : ℕ) (w : List (Fin k)) :
    runAvoidanceAutomaton v k w ∈ reachableStates v k :=
  mem_reachableStates_iff_exists_word.mpr ⟨w, rfl⟩

theorem patternStep_mem_reachableStates {v : List α} {k : ℕ} {ξ : PatternState v k}
    (hξ : ξ ∈ reachableStates v k) (a : Fin k) :
    patternStep v k ξ a ∈ reachableStates v k := by
  obtain ⟨w, rfl⟩ := mem_reachableStates_iff_exists_word.mp hξ
  exact mem_reachableStates_iff_exists_word.mpr ⟨w ++ [a], runAvoidanceAutomaton_snoc v k w a⟩

/-- The hitting states `𝒪_k(v) := {ξ ∈ ℰ_k(v) | ∃ u ∈ Φ_k(v), ξ_u = u}`. -/
noncomputable def hitStates (v : List α) (k : ℕ) : Finset (PatternState v k) :=
  (reachableStates v k).filter fun ξ ↦ ∃ u : ↥(patternInstances v k), ξ u = u.1

theorem hitStates_def (v : List α) (k : ℕ) :
    hitStates v k =
      (reachableStates v k).filter fun ξ ↦ ∃ u : ↥(patternInstances v k), ξ u = u.1 := rfl

@[simp, grind =]
theorem mem_hitStates {v : List α} {k : ℕ} {ξ : PatternState v k} :
    ξ ∈ hitStates v k ↔ ξ ∈ reachableStates v k ∧ ∃ u : ↥(patternInstances v k), ξ u = u.1 := by
  simp [hitStates_def]

/-- The avoiding poset `𝒱_k(v) := ℰ_k(v) \ 𝒪_k(v)`. -/
noncomputable def avoidStates (v : List α) (k : ℕ) : Finset (PatternState v k) :=
  reachableStates v k \ hitStates v k

theorem avoidStates_def (v : List α) (k : ℕ) :
    avoidStates v k = reachableStates v k \ hitStates v k := rfl

@[simp, grind =]
theorem mem_avoidStates {v : List α} {k : ℕ} {ξ : PatternState v k} :
    ξ ∈ avoidStates v k ↔ ξ ∈ reachableStates v k ∧ ∀ u : ↥(patternInstances v k), ξ u ≠ u.1 := by
  simp only [avoidStates_def, Finset.mem_sdiff, mem_hitStates, not_and, not_exists]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- When `v ≠ []`, the null state `emptyState v k` lies in `avoidStates v k`. -/
theorem emptyState_mem_avoidStates {v : List α} (hv : v ≠ []) (k : ℕ) :
    emptyState v k ∈ avoidStates v k := by
  rw [mem_avoidStates]
  refine ⟨emptyState_mem_reachableStates v k, fun u heq ↦ ?_⟩
  have hlen := congrArg List.length heq
  rw [emptyState_apply, List.length_nil, (mem_patternInstances.mp u.2).1] at hlen
  exact hv (List.length_eq_zero_iff.mp hlen.symm)

/-- Hitting states `𝒪_k(v)` are absorbing under `patternStep`. -/
theorem patternStep_mem_hitStates {v : List α} {k : ℕ} {ξ : PatternState v k}
    (hξ : ξ ∈ hitStates v k) (a : Fin k) :
    patternStep v k ξ a ∈ hitStates v k := by
  obtain ⟨hreach, u, hu⟩ := mem_hitStates.mp hξ
  refine mem_hitStates.mpr ⟨patternStep_mem_reachableStates hreach a, u, ?_⟩
  rw [patternStep_apply, hu]
  have hnot : ¬ (u.1 ++ [a] <+: u.1) := fun h ↦ by
    have hlen := h.length_le; simp at hlen
  simp [hnot]

/-- Once `patternStep` enters `hitStates`, it cannot return to `avoidStates`. -/
theorem patternStep_notMem_avoidStates_of_notMem {v : List α} {k : ℕ} {ξ : PatternState v k}
    (hreach : ξ ∈ reachableStates v k) (hnot : ξ ∉ avoidStates v k) (a : Fin k) :
    patternStep v k ξ a ∉ avoidStates v k := by
  have hhit : ξ ∈ hitStates v k := by
    rw [mem_avoidStates] at hnot
    rw [mem_hitStates]
    push Not at hnot
    exact ⟨hreach, hnot hreach⟩
  have hhit' := patternStep_mem_hitStates hhit a
  intro ha
  exact (Finset.mem_sdiff.mp ha).2 hhit'

/-- Exactness of the avoidance detection automaton: a word `w : List (Fin k)` avoids the pattern
`v` iff `runAvoidanceAutomaton v k w ∈ avoidStates v k`. -/
theorem avoidsWordPattern_iff_runAvoidanceAutomaton_mem_avoidStates {v : List α} {k : ℕ}
    {w : List (Fin k)} :
    AvoidsWordPattern v w ↔ runAvoidanceAutomaton v k w ∈ avoidStates v k := by
  rw [mem_avoidStates, and_iff_right (runAvoidanceAutomaton_mem_reachableStates v k w)]
  constructor
  · intro hav u heq
    have hsub := (runAvoidanceAutomaton_apply_eq_self_iff_sublist v k w u).mp heq
    exact (not_avoidsWordPattern_iff_exists_instance_sublist.mpr ⟨u, hsub⟩) hav
  · intro hne
    by_contra hnot
    obtain ⟨u, hu⟩ := not_avoidsWordPattern_iff_exists_instance_sublist.mp hnot
    exact hne u ((runAvoidanceAutomaton_apply_eq_self_iff_sublist v k w u).mpr hu)

/-- Prefix characterization: `runAvoidanceAutomaton v k w ∈ avoidStates v k` iff every prefix
`w.take m` (`m ≤ w.length`) stays in `avoidStates v k`. -/
theorem runAvoidanceAutomaton_mem_avoidStates_iff_forall_take {v : List α} {k : ℕ}
    {w : List (Fin k)} :
    runAvoidanceAutomaton v k w ∈ avoidStates v k ↔
      ∀ m ≤ w.length, runAvoidanceAutomaton v k (w.take m) ∈ avoidStates v k := by
  constructor
  · intro hw m _
    rw [← avoidsWordPattern_iff_runAvoidanceAutomaton_mem_avoidStates] at hw ⊢
    exact hw.sublist (List.take_prefix m w).sublist
  · intro hall
    simpa [List.take_length] using hall w.length le_rfl

/-- Closed-set characterization of `avoidStates v k`: any finite set `S` of reachable avoiding
states containing `emptyState v k` whose one-step extensions either remain in `S` or hit a
pattern instance coincides with `avoidStates v k`. -/
theorem avoidStates_eq_of_closed {v : List α} {k : ℕ} {S : Finset (PatternState v k)}
    (hinit : emptyState v k ∈ S)
    (hreach : ∀ ξ ∈ S, ξ ∈ reachableStates v k)
    (havoid : ∀ ξ ∈ S, ∀ u : ↥(patternInstances v k), ξ u ≠ u.1)
    (hstep : ∀ ξ ∈ S, ∀ a : Fin k,
      patternStep v k ξ a ∈ S ∨
        ∃ u : ↥(patternInstances v k), patternStep v k ξ a u = u.1) :
    avoidStates v k = S := by
  have hrun : ∀ w : List (Fin k),
      runAvoidanceAutomaton v k w ∈ S ∨
        ∃ u : ↥(patternInstances v k), runAvoidanceAutomaton v k w u = u.1 := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact Or.inl hinit
    | append_singleton w a ih =>
      rw [runAvoidanceAutomaton_snoc]
      rcases ih with hS | ⟨u, hu⟩
      · exact hstep _ hS a
      · refine Or.inr ⟨u, ?_⟩
        rw [patternStep_apply, hu]
        have hnot : ¬ (u.1 ++ [a] <+: u.1) := fun h ↦ by
          have hlen := h.length_le; simp at hlen
        simp [hnot]
  ext ξ
  rw [mem_avoidStates]
  constructor
  · rintro ⟨hξ_reach, hξ_av⟩
    obtain ⟨w, rfl⟩ := mem_reachableStates_iff_exists_word.mp hξ_reach
    rcases hrun w with hS | ⟨u, hu⟩
    · exact hS
    · exact absurd hu (hξ_av u)
  · intro hS
    exact ⟨hreach ξ hS, havoid ξ hS⟩

private def runPrefix {k : ℕ} (u w : List (Fin k)) : List (Fin k) :=
  w.foldl (fun q a ↦ if q ++ [a] <+: u then q ++ [a] else q) []

private lemma runAvoidanceAutomaton_apply_eq_runPrefix {v : List α} {k : ℕ}
    (w : List (Fin k)) (u : ↥(patternInstances v k)) :
    runAvoidanceAutomaton v k w u = runPrefix u.1 w := by
  have hfold : ∀ (w' : List (Fin k)) (ξ : PatternState v k),
      (w'.foldl (patternStep v k) ξ) u =
        w'.foldl (fun q a ↦ if q ++ [a] <+: u.1 then q ++ [a] else q) (ξ u) := by
    intro w'
    induction w' with
    | nil => intro ξ; rfl
    | cons a w' ih =>
      intro ξ
      simp only [List.foldl_cons]
      rw [ih (patternStep v k ξ a), patternStep_apply]
  rw [runAvoidanceAutomaton_def, hfold w (emptyState v k), emptyState_apply, runPrefix]

private lemma runAvoidanceAutomaton_eq_iff_map_runPrefix_eq {v : List α} {k : ℕ}
    {insts : List (List (Fin k))}
    (hinst : ∀ u, u ∈ patternInstances v k ↔ u ∈ insts)
    (w₁ w₂ : List (Fin k)) :
    runAvoidanceAutomaton v k w₁ = runAvoidanceAutomaton v k w₂ ↔
      insts.map (fun u ↦ runPrefix u w₁) = insts.map (fun u ↦ runPrefix u w₂) := by
  rw [PatternState.ext_iff, funext_iff, List.map_inj_left]
  simp_rw [runAvoidanceAutomaton_apply_eq_runPrefix]
  exact ⟨fun h u hu ↦ h ⟨u, (hinst u).mpr hu⟩, fun h u ↦ h u.1 ((hinst u.1).mp u.2)⟩

private lemma card_avoidStates_eq_of_insts {v : List α} {k : ℕ}
    {insts : List (List (Fin k))} {words : Finset (List (Fin k))}
    (hinst : ∀ u, u ∈ patternInstances v k ↔ u ∈ insts)
    (hinit : [] ∈ words)
    (havoid : ∀ w ∈ words, AvoidsWordPattern v w)
    (hstep : ∀ w ∈ words, ∀ a : Fin k,
      (∃ w' ∈ words,
        insts.map (fun u ↦ runPrefix u w') = insts.map (fun u ↦ runPrefix u (w ++ [a]))) ∨
      ¬ AvoidsWordPattern v (w ++ [a]))
    (hinj : ∀ w₁ ∈ words, ∀ w₂ ∈ words,
      insts.map (fun u ↦ runPrefix u w₁) = insts.map (fun u ↦ runPrefix u w₂) → w₁ = w₂) :
    (avoidStates v k).card = words.card := by
  have heq : avoidStates v k = words.image (runAvoidanceAutomaton v k) := by
    refine avoidStates_eq_of_closed
      (Finset.mem_image.mpr ⟨[], hinit, runAvoidanceAutomaton_nil v k⟩)
      (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_) (fun ξ hξ a ↦ ?_)
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hξ
      exact runAvoidanceAutomaton_mem_reachableStates v k w
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hξ
      exact (mem_avoidStates.mp
        (avoidsWordPattern_iff_runAvoidanceAutomaton_mem_avoidStates.mp (havoid w hw))).2
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hξ
      rw [← runAvoidanceAutomaton_snoc]
      rcases hstep w hw a with ⟨w', hw', hsig⟩ | hnot
      · exact Or.inl (Finset.mem_image.mpr
          ⟨w', hw', (runAvoidanceAutomaton_eq_iff_map_runPrefix_eq hinst w' (w ++ [a])).mpr hsig⟩)
      · obtain ⟨u, hu⟩ := not_avoidsWordPattern_iff_exists_instance_sublist.mp hnot
        exact Or.inr ⟨u, (runAvoidanceAutomaton_apply_eq_self_iff_sublist v k (w ++ [a]) u).mpr hu⟩
  rw [heq]
  refine Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ hrun ↦ ?_
  exact hinj w₁ hw₁ w₂ hw₂
    ((runAvoidanceAutomaton_eq_iff_map_runPrefix_eq hinst w₁ w₂).mp hrun)

end AutomatonAndReachability

section ChainAndExtensionBounds

variable {α : Type*} [LinearOrder α]

/-- Every avoiding state `ξ ∈ avoidStates v k` has total prefix weight at most
`(v.length - 1) * k.choose v.toFinset.card`. -/
theorem stateWeight_le_of_mem_avoidStates {v : List α} {k : ℕ} {ξ : PatternState v k}
    (hξ : ξ ∈ avoidStates v k) :
    ξ.stateWeight ≤ (v.length - 1) * k.choose v.toFinset.card := by
  have hne := (mem_avoidStates.mp hξ).2
  rw [PatternState.stateWeight_def]
  calc
    ∑ u : ↥(patternInstances v k), (ξ u).length
      ≤ ∑ _u : ↥(patternInstances v k), (v.length - 1) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hle := ξ.length_le u
        have hlt : (ξ u).length < v.length := by
          refine Nat.lt_of_le_of_ne hle fun heq ↦ hne u ?_
          exact (ξ.isPrefix u).eq_of_length (heq.trans (mem_patternInstances.mp u.2).1.symm)
        omega
    _ = (v.length - 1) * k.choose v.toFinset.card := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe,
        card_patternInstances, mul_comm]

/-- Any `PatternPosetLT`-chain `C ⊆ avoidStates v k` has cardinality at most
`(v.length - 1) * k.choose d + 1`, where `d = v.toFinset.card`, and at most
`v.length * k.choose d` whenever `1 ≤ v.length` and `d ≤ k`. -/
theorem card_chain_avoidStates_le {v : List α} {k : ℕ} {C : Finset (PatternState v k)}
    (hC : C ⊆ avoidStates v k)
    (hchain : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → PatternPosetLT v k x y ∨ PatternPosetLT v k y x) :
    C.card ≤ (v.length - 1) * k.choose v.toFinset.card + 1 ∧
      (1 ≤ v.length → v.toFinset.card ≤ k → C.card ≤ v.length * k.choose v.toFinset.card) := by
  let M := (v.length - 1) * k.choose v.toFinset.card
  have hinj : Set.InjOn PatternState.stateWeight (C : Set (PatternState v k)) := by
    intro x hx y hy hwt
    by_contra hne
    rcases hchain x hx y hy hne with hxy | hyx
    · exact absurd hwt (Nat.ne_of_lt (stateWeight_lt_of_patternPosetLT hxy))
    · exact absurd hwt.symm (Nat.ne_of_lt (stateWeight_lt_of_patternPosetLT hyx))
  have hsub : C.image PatternState.stateWeight ⊆ Finset.range (M + 1) := by
    intro n hn
    obtain ⟨ξ, hξC, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact stateWeight_le_of_mem_avoidStates (hC hξC)
  have hcard : C.card ≤ M + 1 := by
    calc
      C.card = (C.image PatternState.stateWeight).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (M + 1)).card := Finset.card_le_card hsub
      _ = M + 1 := Finset.card_range (M + 1)
  refine ⟨hcard, fun hlen hdk ↦ ?_⟩
  have hpos : 1 ≤ k.choose v.toFinset.card := Nat.choose_pos hdk
  have hmul : M + 1 ≤ v.length * k.choose v.toFinset.card := by
    dsimp [M]
    calc
      (v.length - 1) * k.choose v.toFinset.card + 1
        ≤ (v.length - 1) * k.choose v.toFinset.card + k.choose v.toFinset.card := by omega
      _ = (v.length - 1 + 1) * k.choose v.toFinset.card := by rw [add_one_mul]
      _ = v.length * k.choose v.toFinset.card := by rw [Nat.sub_add_cancel hlen]
  exact hcard.trans hmul

/-- For any pattern `v : List α` and any state `ξ : PatternState v k` with `ξ u ≠ u.1` for all
`u : ↥(patternInstances v k)`, the number of extensible letters satisfies
`k + 1 ≤ v.toFinset.card + (extendLetters v k ξ).card`. -/
theorem card_extendLetters_ge {v : List α} {k : ℕ} {ξ : PatternState v k}
    (hξ : ∀ u : ↥(patternInstances v k), ξ u ≠ u.1) :
    k + 1 ≤ v.toFinset.card + (extendLetters v k ξ).card := by
  let B : Finset (Fin k) := Finset.univ \ extendLetters v k ξ
  have hB_lt : B.card < v.toFinset.card := by
    by_contra hge
    have hle : v.toFinset.card ≤ B.card := not_lt.mp hge
    obtain ⟨S, hSB, hScard⟩ := Finset.exists_subset_card_eq hle
    obtain ⟨u, hu_mem, hu_set⟩ := exists_mem_patternInstances_toFinset_eq v hScard
    let u' : ↥(patternInstances v k) := ⟨u, hu_mem⟩
    have hne := hξ u'
    have hpref := ξ.isPrefix u'
    have hlen_lt : (ξ u').length < u.length :=
      Nat.lt_of_le_of_ne hpref.length_le fun heq ↦ hne (hpref.eq_of_length heq)
    have htake : u.take (ξ u').length = ξ u' := (List.prefix_iff_eq_take.mp hpref).symm
    let a : Fin k := u[(ξ u').length]
    have ha_pref : ξ u' ++ [a] <+: u := by
      have htake1 : u.take ((ξ u').length + 1) = ξ u' ++ [a] := by
        rw [List.take_add_one, htake, List.getElem?_eq_getElem hlen_lt]; rfl
      exact htake1 ▸ List.take_prefix ((ξ u').length + 1) u
    have ha_ext : a ∈ extendLetters v k ξ := mem_extendLetters.mpr ⟨u', ha_pref⟩
    have ha_S : a ∈ S := hu_set ▸ List.mem_toFinset.mpr (List.getElem_mem hlen_lt)
    exact (Finset.mem_sdiff.mp (hSB ha_S)).2 ha_ext
  have hsum : B.card + (extendLetters v k ξ).card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : (extendLetters v k ξ).card ≤ k :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    omega
  omega

/-- For every avoiding state `ξ ∈ avoidStates v k` with `v.toFinset.card ≤ k`, at least
`k - v.toFinset.card + 1` letters extend `ξ`. -/
theorem card_extendLetters_ge_sub {v : List α} {k : ℕ} (hdk : v.toFinset.card ≤ k)
    {ξ : PatternState v k} (hξ : ξ ∈ avoidStates v k) :
    k - v.toFinset.card + 1 ≤ (extendLetters v k ξ).card := by
  have h := card_extendLetters_ge (mem_avoidStates.mp hξ).2
  omega

/-- When `v` uses a single distinct letter (`v.toFinset.card = 1`), every letter in `Fin k`
extends any avoiding state `ξ ∈ avoidStates v k`: `extendLetters v k ξ = Finset.univ`. -/
theorem extendLetters_eq_univ_of_toFinset_card_eq_one {v : List α} {k : ℕ}
    (hd1 : v.toFinset.card = 1) {ξ : PatternState v k} (hξ : ξ ∈ avoidStates v k) :
    extendLetters v k ξ = Finset.univ := by
  have hge := card_extendLetters_ge (mem_avoidStates.mp hξ).2
  rw [hd1] at hge
  refine Finset.eq_univ_of_card _ ?_
  have hle : (extendLetters v k ξ).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  rw [Fintype.card_fin]
  omega

/-- When `v ≠ []` and `k = v.toFinset.card`, every avoiding state `ξ ∈ avoidStates v k` has
exactly one extensible letter: `(extendLetters v k ξ).card = 1`. -/
theorem card_extendLetters_eq_one_of_toFinset_card_eq {v : List α} (hv : v ≠ []) {k : ℕ}
    (hkd : k = v.toFinset.card) {ξ : PatternState v k} (hξ : ξ ∈ avoidStates v k) :
    (extendLetters v k ξ).card = 1 := by
  have hge := card_extendLetters_ge (mem_avoidStates.mp hξ).2
  have hcard : (patternInstances v k).card = 1 := by
    rw [card_patternInstances, hkd, Nat.choose_self]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
  have hkpos : 0 < k := by
    rw [hkd]
    exact Finset.card_pos.mpr ⟨v[0], List.mem_toFinset.mpr (List.getElem_mem hvpos)⟩
  have hu_mem : u ∈ patternInstances v k := hu ▸ Finset.mem_singleton_self u
  let u' : ↥(patternInstances v k) := ⟨u, hu_mem⟩
  let dflt : Fin k := ⟨0, hkpos⟩
  have hsub : extendLetters v k ξ ⊆ {u[(ξ u').length]?.getD dflt} := by
    intro a ha
    obtain ⟨w, hw⟩ := mem_extendLetters_iff_getElem?.mp ha
    have hwu : w = u' := Subtype.ext (Finset.mem_singleton.mp (hu ▸ w.2))
    rw [hwu] at hw
    have hget : u[(ξ u').length]? = some a := hw.2
    rw [Finset.mem_singleton, hget]
    rfl
  have hle : (extendLetters v k ξ).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

/-- For `v ≠ []` and `v.toFinset.card ≤ k`, `extendLetters v k (emptyState v k)` consists of all
`a : Fin k` with `r ≤ a.val ≤ k - v.toFinset.card + r`, where `r` is the 0-based rank of `v[0]`
in `v.toFinset`. -/
theorem extendLetters_emptyState_eq {v : List α} (hv : v ≠ []) {k : ℕ} (hdk : v.toFinset.card ≤ k) :
    let r := (v.toFinset.filter (· < v[0]'(List.length_pos_of_ne_nil hv))).card
    extendLetters v k (emptyState v k) =
      Finset.univ.filter fun a : Fin k ↦ r ≤ a.val ∧ a.val ≤ k - v.toFinset.card + r := by
  intro r
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
  let d := v.toFinset.card
  have hr_lt : r < d := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hmem : v[0] ∈ v.toFinset := List.mem_toFinset.mpr (List.getElem_mem hvpos)
    rw [← heq] at hmem
    exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
  ext a
  simp only [mem_extendLetters_iff_getElem?, emptyState_apply, List.length_nil, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu_len, hu_get⟩
    have hu_get0 : u.1.get ⟨0, hu_len⟩ = a := by
      simpa [List.get_eq_getElem] using (List.getElem?_eq_some_iff.mp hu_get).2
    obtain ⟨hlen, hiso⟩ := mem_patternInstances_iff_isOrderIsomorphic.mp u.2
    have hr_eq := letterRank_eq_of_isOrderIsomorphic hiso ⟨0, hvpos⟩
    have himg_u : Finset.univ.image (fun i : Fin v.length ↦ u.1.get (i.cast hlen.symm)) =
        u.1.toFinset := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_iff_get]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.cast hlen.symm, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t.cast hlen, by simpa using ht⟩⟩
    rw [image_get_eq_toFinset, himg_u] at hr_eq
    simp only [List.get_eq_getElem, Fin.val_cast] at hr_eq
    have hr_eq' : (u.1.toFinset.filter (· < u.1[0]'hu_len)).card = r := by
      simpa only [r] using hr_eq
    have hu0_eq : u.1[0]'hu_len = a := by simpa [List.get_eq_getElem] using hu_get0
    have hr_u : (u.1.toFinset.filter (· < a)).card = r := hu0_eq ▸ hr_eq'
    have hcard_lt : (u.1.toFinset.filter (· < a)).card ≤ (Finset.univ.filter (· < a)).card :=
      Finset.card_le_card fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    have hu_card : u.1.toFinset.card = d := card_toFinset_of_mem_patternInstances u.2
    have ha_mem : a ∈ u.1.toFinset := hu_get0 ▸ List.mem_toFinset.mpr (List.get_mem _ _)
    have hsplit_u : (u.1.toFinset.filter (· < a)).card + 1 +
        (u.1.toFinset.filter (a < ·)).card = d := by
      have hpart : u.1.toFinset = insert a (u.1.toFinset.filter (· ≠ a)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_filter, ne_eq]
        constructor
        · intro hx; exact (eq_or_ne x a).elim Or.inl fun hne ↦ Or.inr ⟨hx, hne⟩
        · rintro (rfl | ⟨hx, _⟩)
          · exact ha_mem
          · exact hx
      have hne_a : a ∉ u.1.toFinset.filter (· ≠ a) := by simp
      have hpart2 : u.1.toFinset.filter (· ≠ a) =
          u.1.toFinset.filter (· < a) ∪ u.1.toFinset.filter (a < ·) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union, ne_eq]
        exact ⟨fun ⟨hx, hne⟩ ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨hx, h⟩)
          (fun h ↦ Or.inr ⟨hx, h⟩),
          fun h ↦ h.elim (fun ⟨hx, hl⟩ ↦ ⟨hx, hl.ne⟩) (fun ⟨hx, hg⟩ ↦ ⟨hx, hg.ne'⟩)⟩
      have hdisj : _root_.Disjoint (u.1.toFinset.filter (· < a)) (u.1.toFinset.filter (a < ·)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact lt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      have hc := congrArg Finset.card hpart
      rw [Finset.card_insert_of_notMem hne_a, hpart2, Finset.card_union_of_disjoint hdisj] at hc
      omega
    have hcard_gt : (u.1.toFinset.filter (a < ·)).card ≤ (Finset.univ.filter (a < ·)).card :=
      Finset.card_le_card fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    have hlt_a : (Finset.univ.filter (· < a)).card = a.val := by
      have heq : Finset.univ.filter (· < a) = Finset.Iio a := by ext x; simp
      rw [heq, Fin.card_Iio]
    have hgt_a : (Finset.univ.filter (a < ·)).card = k - 1 - a.val := by
      have heq : Finset.univ.filter (a < ·) = Finset.Ioi a := by ext x; simp
      rw [heq, Fin.card_Ioi]
    rw [hr_u, hlt_a] at hcard_lt; rw [hgt_a] at hcard_gt
    omega
  · rintro ⟨hra, har⟩
    let S_lt : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦ x.val < r
    let S_gt : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦ k - (d - 1 - r) ≤ x.val
    let T : Finset (Fin k) := S_lt ∪ ({a} ∪ S_gt)
    have ha_notin_lt : a ∉ S_lt := by simp [S_lt, hra]
    have ha_notin_gt : a ∉ S_gt := by simp [S_gt]; omega
    have hdisj_lg : _root_.Disjoint S_lt ({a} ∪ S_gt) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hz_lt : z.val < r := (Finset.mem_filter.mp hz1).2
      rcases Finset.mem_union.mp hz2 with haeq | hz_gt
      · exact ha_notin_lt ((Finset.mem_singleton.mp haeq) ▸ hz1)
      · have hz_ge : k - (d - 1 - r) ≤ z.val := (Finset.mem_filter.mp hz_gt).2
        omega
    have hSlt_card : S_lt.card = r := by
      have heq : S_lt = Finset.Iio ⟨r, by omega⟩ := by ext x; simp [S_lt, Fin.lt_def]
      rw [heq, Fin.card_Iio]
    have hSgt_card : S_gt.card = d - 1 - r := by
      by_cases h0 : d - 1 - r = 0
      · have hemp : S_gt = ∅ := by
          ext x; simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.card_empty, h0]
      · have heq : S_gt = Finset.Ici ⟨k - (d - 1 - r), by omega⟩ := by
          ext x; simp [S_gt, Fin.le_def]
        rw [heq, Fin.card_Ici]
        dsimp only
        omega
    have hTcard : T.card = d := by
      rw [Finset.card_union_of_disjoint hdisj_lg, Finset.card_union_of_disjoint
        (Finset.disjoint_singleton_left.mpr ha_notin_gt), Finset.card_singleton, hSlt_card,
        hSgt_card]
      omega
    obtain ⟨u, hu_mem, hu_set⟩ := exists_mem_patternInstances_toFinset_eq v hTcard
    have hu_len : u.length = v.length := (mem_patternInstances.mp hu_mem).1
    have hu_pos : 0 < u.length := hu_len ▸ hvpos
    refine ⟨⟨u, hu_mem⟩, hu_pos, ?_⟩
    rw [List.getElem?_eq_getElem hu_pos, Option.some.injEq]
    obtain ⟨hlen, hiso⟩ := mem_patternInstances_iff_isOrderIsomorphic.mp hu_mem
    have hr_eq := letterRank_eq_of_isOrderIsomorphic hiso ⟨0, hvpos⟩
    have himg_u : Finset.univ.image (fun i : Fin v.length ↦ u.get (i.cast hlen.symm)) =
        u.toFinset := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_iff_get]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.cast hlen.symm, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t.cast hlen, by simpa using ht⟩⟩
    rw [image_get_eq_toFinset, himg_u, hu_set] at hr_eq
    simp only [List.get_eq_getElem, Fin.val_cast] at hr_eq
    have ha_mem_T : a ∈ T :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_singleton_self a))))
    have h_lt_T : T.filter (· < a) = S_lt := by
      ext w
      simp only [T, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Fin.lt_def]
      constructor
      · rintro ⟨hw_lt | rfl | hw_gt, hwa⟩
        · exact hw_lt
        · exact absurd hwa (lt_irrefl _)
        · have hw_ge : k - (d - 1 - r) ≤ w.val := (Finset.mem_filter.mp hw_gt).2
          omega
      · intro hw
        exact ⟨Or.inl hw, (Finset.mem_filter.mp hw).2.trans_le hra⟩
    have ha_rank : (T.filter (· < a)).card = r := by rw [h_lt_T, hSlt_card]
    have hu0_mem : u[0] ∈ T := hu_set ▸ List.mem_toFinset.mpr (List.getElem_mem hu_pos)
    have hu0_rank : (T.filter (· < u[0])).card = r := by simpa only [r] using hr_eq
    exact (letterRank_eq_iff hu0_mem ha_mem_T).mp (hu0_rank.trans ha_rank.symm)

/-- For `v ≠ []` and `v.toFinset.card ≤ k`, the initial state `emptyState v k` has exactly
`k - v.toFinset.card + 1` extensible letters. -/
theorem card_extendLetters_emptyState {v : List α} (hv : v ≠ []) {k : ℕ}
    (hdk : v.toFinset.card ≤ k) :
    (extendLetters v k (emptyState v k)).card = k - v.toFinset.card + 1 := by
  have heq := extendLetters_emptyState_eq hv hdk
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
  dsimp only at heq
  rw [heq]
  let r := (v.toFinset.filter (· < v[0]'hvpos)).card
  have hr_lt : r < v.toFinset.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro h
    have hmem : v[0] ∈ v.toFinset := List.mem_toFinset.mpr (List.getElem_mem hvpos)
    rw [← h] at hmem
    exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
  let φ : Fin (k - v.toFinset.card + 1) →
      {a : Fin k // r ≤ a.val ∧ a.val ≤ k - v.toFinset.card + r} := fun i ↦
    ⟨⟨r + i.1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun i j hij ↦ Fin.ext ?_, fun ⟨a, ha1, ha2⟩ ↦ ?_⟩
    · have hval := congrArg (fun x : {a : Fin k // _} ↦ x.1.val) hij
      dsimp [φ] at hval; omega
    · refine ⟨⟨a.val - r, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      dsimp [φ]; omega
  calc
    (Finset.univ.filter fun a : Fin k ↦ r ≤ a.val ∧ a.val ≤ k - v.toFinset.card + r).card
      = Fintype.card {a : Fin k // r ≤ a.val ∧ a.val ≤ k - v.toFinset.card + r} :=
        (Fintype.card_subtype _).symm
    _ = Fintype.card (Fin (k - v.toFinset.card + 1)) := (Fintype.card_of_bijective hbij).symm
    _ = k - v.toFinset.card + 1 := Fintype.card_fin _

/-- Concrete `k = 4` witnesses for `[0, 1, 2] : List (Fin 3)`: an avoiding run in `avoidStates`,
a hitting run in `hitStates`, and extensible-letter counts at `emptyState` and after `[0, 1]`. -/
theorem automaton_fig_witnesses :
    AvoidsWordPattern ([0, 1, 2] : List (Fin 3)) ([3, 2, 1, 0] : List (Fin 4)) ∧
      runAvoidanceAutomaton ([0, 1, 2] : List (Fin 3)) 4 [3, 2, 1, 0] ∈
        avoidStates ([0, 1, 2] : List (Fin 3)) 4 ∧
      ¬ AvoidsWordPattern ([0, 1, 2] : List (Fin 3)) ([0, 2, 1, 3] : List (Fin 4)) ∧
      runAvoidanceAutomaton ([0, 1, 2] : List (Fin 3)) 4 [0, 2, 1, 3] ∈
        hitStates ([0, 1, 2] : List (Fin 3)) 4 ∧
      (extendLetters ([0, 1, 2] : List (Fin 3)) 4
        (emptyState ([0, 1, 2] : List (Fin 3)) 4)).card = 2 ∧
      (extendLetters ([0, 1, 2] : List (Fin 3)) 4
        (runAvoidanceAutomaton ([0, 1, 2] : List (Fin 3)) 4 [0, 1])).card ≥ 2 := by
  have hav : AvoidsWordPattern ([0, 1, 2] : List (Fin 3)) ([3, 2, 1, 0] : List (Fin 4)) := by
    decide
  have hhit : ¬ AvoidsWordPattern ([0, 1, 2] : List (Fin 3)) ([0, 2, 1, 3] : List (Fin 4)) := by
    decide
  have hrun_av : runAvoidanceAutomaton ([0, 1, 2] : List (Fin 3)) 4 [3, 2, 1, 0] ∈
      avoidStates ([0, 1, 2] : List (Fin 3)) 4 := by
    rw [← avoidsWordPattern_iff_runAvoidanceAutomaton_mem_avoidStates]
    exact hav
  have hrun_hit : runAvoidanceAutomaton ([0, 1, 2] : List (Fin 3)) 4 [0, 2, 1, 3] ∈
      hitStates ([0, 1, 2] : List (Fin 3)) 4 := by
    have hreach := runAvoidanceAutomaton_mem_reachableStates ([0, 1, 2] : List (Fin 3)) 4
      [0, 2, 1, 3]
    have hnot : runAvoidanceAutomaton ([0, 1, 2] : List (Fin 3)) 4 [0, 2, 1, 3] ∉
        avoidStates ([0, 1, 2] : List (Fin 3)) 4 := by
      rw [← avoidsWordPattern_iff_runAvoidanceAutomaton_mem_avoidStates]
      exact hhit
    rw [mem_avoidStates] at hnot
    push Not at hnot
    obtain ⟨u, hu⟩ := hnot hreach
    exact mem_hitStates.mpr ⟨hreach, u, hu⟩
  have hv_ne : ([0, 1, 2] : List (Fin 3)) ≠ [] := by decide
  have hdk : ([0, 1, 2] : List (Fin 3)).toFinset.card ≤ 4 := by decide
  have hinit : (extendLetters ([0, 1, 2] : List (Fin 3)) 4
      (emptyState ([0, 1, 2] : List (Fin 3)) 4)).card = 2 := by
    have hcard := card_extendLetters_emptyState hv_ne hdk
    have hd : ([0, 1, 2] : List (Fin 3)).toFinset.card = 3 := by decide
    rw [hd] at hcard; exact hcard
  have h01 : runAvoidanceAutomaton ([0, 1, 2] : List (Fin 3)) 4 [0, 1] ∈
      avoidStates ([0, 1, 2] : List (Fin 3)) 4 := by
    rw [← avoidsWordPattern_iff_runAvoidanceAutomaton_mem_avoidStates, avoidsWordPattern_def]
    exact patternOccCount_eq_zero_of_length_lt (by decide)
  have h01_ge : (extendLetters ([0, 1, 2] : List (Fin 3)) 4
      (runAvoidanceAutomaton ([0, 1, 2] : List (Fin 3)) 4 [0, 1])).card ≥ 2 := by
    have hge := card_extendLetters_ge_sub hdk h01
    have hd : ([0, 1, 2] : List (Fin 3)).toFinset.card = 3 := by decide
    rw [hd] at hge; exact hge
  exact ⟨hav, hrun_av, hhit, hrun_hit, hinit, h01_ge⟩

private lemma patternInstances_fig1 :
    ∀ u, u ∈ patternInstances ([0, 1, 2] : List (Fin 3)) 4 ↔
      u ∈ ([[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]] : List (List (Fin 4))) := by
  intro u
  rw [mem_patternInstances_iff_isOrderIsomorphic]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hlen, hiso⟩
    have h01 := (hiso 0 1).mpr (by decide)
    have h12 := (hiso 1 2).mpr (by decide)
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
    dsimp [List.get] at h01 h12
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;>
      refine ⟨rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

private lemma patternInstances_fig2 :
    ∀ u, u ∈ patternInstances ([1, 0, 2] : List (Fin 3)) 4 ↔
      u ∈ ([[1, 0, 2], [1, 0, 3], [2, 0, 3], [2, 1, 3]] : List (List (Fin 4))) := by
  intro u
  rw [mem_patternInstances_iff_isOrderIsomorphic]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hlen, hiso⟩
    have h10 := (hiso 1 0).mpr (by decide)
    have h02 := (hiso 0 2).mpr (by decide)
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
    dsimp [List.get] at h10 h02
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;>
      refine ⟨rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

private lemma patternInstances_fig3 :
    ∀ u, u ∈ patternInstances ([0, 2, 1] : List (Fin 3)) 4 ↔
      u ∈ ([[0, 2, 1], [0, 3, 1], [0, 3, 2], [1, 3, 2]] : List (List (Fin 4))) := by
  intro u
  rw [mem_patternInstances_iff_isOrderIsomorphic]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hlen, hiso⟩
    have h02 := (hiso 0 2).mpr (by decide)
    have h21 := (hiso 2 1).mpr (by decide)
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
    dsimp [List.get] at h02 h21
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;>
      refine ⟨rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- Figure 1 (`\label{fig1}`): the avoiding poset `𝒱_4(123)` (`v = [0, 1, 2]`, `k = 4`) has
exact cardinality `12`. -/
theorem card_avoidStates_fig1 :
    (avoidStates ([0, 1, 2] : List (Fin 3)) 4).card = 12 := by
  let words : Finset (List (Fin 4)) :=
    {[], [0], [1], [0, 1], [0, 2], [0, 2, 1], [1, 0], [1, 2],
      [1, 0, 2], [1, 0, 2, 1], [1, 2, 0], [1, 2, 0, 1]}
  have hcard : words.card = 12 := by decide
  exact (card_avoidStates_eq_of_insts patternInstances_fig1
    (by decide) (by decide) (by decide) (by decide)).trans hcard

/-- Figure 2 (`\label{fig2}`): the avoiding poset `𝒱_4(213)` (`v = [1, 0, 2]`, `k = 4`) has
exact cardinality `10`. -/
theorem card_avoidStates_fig2 :
    (avoidStates ([1, 0, 2] : List (Fin 3)) 4).card = 10 := by
  let words : Finset (List (Fin 4)) :=
    {[], [1], [2], [1, 0], [1, 2], [1, 2, 0], [2, 0], [2, 1], [2, 0, 1], [2, 0, 1, 0]}
  have hcard : words.card = 10 := by decide
  exact (card_avoidStates_eq_of_insts patternInstances_fig2
    (by decide) (by decide) (by decide) (by decide)).trans hcard

/-- Figure 3 (`\label{fig3}`): the avoiding poset `𝒱_4(132)` (`v = [0, 2, 1]`, `k = 4`) has
exact cardinality `12`, accounting for all twelve nodes `q_0..q_8, q_{10}..q_{12}` in Figure 3.
-/
theorem card_avoidStates_fig3 :
    (avoidStates ([0, 2, 1] : List (Fin 3)) 4).card = 12 := by
  let words : Finset (List (Fin 4)) :=
    {[], [0], [1], [0, 1], [0, 2], [0, 2, 3], [0, 3], [0, 1, 2],
      [1, 3], [1, 3, 0], [0, 1, 3], [0, 1, 2, 3]}
  have hcard : words.card = 12 := by decide
  exact (card_avoidStates_eq_of_insts patternInstances_fig3
    (by decide) (by decide) (by decide) (by decide)).trans hcard

/-- Figure 3 (`\label{fig3}`, `main.tex:348--357`) omitted covering edge: extending
`q_4 = (1, 1, 1, 2)` (reached by `[0, 1]`) by letter `3` (`4` in 1-based indexing) reaches
`q_{11} = (1, 14, 14, 24)` (reached by `[0, 1, 3]`) in one step. -/
theorem fig3_missing_edge_witness :
    PatternStepRel ([0, 2, 1] : List (Fin 3)) 4
      (runAvoidanceAutomaton ([0, 2, 1] : List (Fin 3)) 4 [0, 1])
      (runAvoidanceAutomaton ([0, 2, 1] : List (Fin 3)) 4 [0, 1, 3]) := by
  refine ⟨fun heq ↦ ?_, 3, ?_⟩
  · have hsig := (runAvoidanceAutomaton_eq_iff_map_runPrefix_eq patternInstances_fig3
      [0, 1] [0, 1, 3]).mp heq
    exact absurd hsig (by decide)
  · exact (runAvoidanceAutomaton_snoc ([0, 2, 1] : List (Fin 3)) 4 [0, 1] 3).symm

end ChainAndExtensionBounds

end Papers.arxiv_2102_00443

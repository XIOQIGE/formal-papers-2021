module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Towards a Practical,
   Budget-Oblivious Algorithm for the Adwords Problem under Small Bids", arXiv:2107.10777,
   https://arxiv.org/abs/2107.10777, DOI: https://doi.org/10.1007/s00453-026-01369-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10777.Defs

/-!
# Online Bipartite Matching: RANKING Execution and Economic Decomposition

Formalization of the permutation-view and economic-view RANKING algorithms for Online Bipartite
Matching (`OBM`), their
distributional equivalence via `sortPerm`, online causality/measurability (`IsOnlineOBMAlg`),
and the utility–revenue decomposition from `arXiv:2107.10777`:

1. **Online greedy step and prefix execution**: `rankingStep` and `rankingPrefixState`, with
   matching invariants, prefix causality, and discrete measurability.
2. **Permutation and economic RANKING algorithms**: `rankingPermStep`, `rankingPermRunAt`,
   `rankingPermRun` and `rankingEconStep`, `rankingEconRunAt`,
   `rankingEconRun`, `rankingCanonicalRun`, `IsOnlineOBMAlg`
   verification, and almost-sure / expectation equivalence under `rankMeasure S` and
   `uniformOn (Set.univ : Set (Equiv.Perm S))`.
3. **Buyer utility, good revenue, and additivity**: `obmUtility` ($u_i$) and `obmRevenue`
   ($r_j$), range bounds, measurability, integrability, and `\label{lem.add}`.

## Main declarations

- `rankingStep`, `rankingPrefixState`, `rankingPrefixState_invariant`.
- `rankingEconStep`, `rankingEconRunAt`, `rankingEconRun`, `rankingCanonicalRun`,
  `isOnlineOBMAlg_rankingEconRun`.
- `rankingPermStep`, `rankingPermRunAt`, `rankingPermRun`, `isOnlineOBMAlg_rankingPermRun`.
- `rankingEconRun_orderTie_eq_rankingPermRun`, `rankingEconRun_eq_rankingPermRun_of_injective`,
  `rankingEconRun_integral_card_eq_rankingPermRun`.
- `obmUtility`, `obmRevenue`, `rankingEconRun_card_eq_sum_obmUtility_add_obmRevenue`,
  `rankingEconRun_integral_card_eq_sum_utility_add_revenue`.

## Source correspondence

- `\label{sec.bipartite}`, `\label{alg.Ranking2}` (`Online.tex`,
  lines 6–28, 62–82): `rankingPermStep`, `rankingPermRunAt`, `rankingPermRun`,
  `rankingEconStep`, `rankingEconRunAt`, `rankingEconRun`, `isOnlineOBMAlg_rankingEconRun`,
  `isOnlineOBMAlg_rankingPermRun`, `rankingEconRun_eq_rankingPermRun_of_injective`,
  `rankingEconRun_integral_card_eq_rankingPermRun`.
- `\label{sec.analysis}`, `\label{lem.add}` (`Online.tex`, lines 33–55): `obmUtility`,
  `obmRevenue`, `obmUtility_mem_Icc`, `rankingEconRun_card_eq_sum_obmUtility_add_obmRevenue`,
  `rankingEconRun_integral_card_eq_sum_utility_add_revenue`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

/-! ### Generic Online Greedy Step and Prefix Execution -/

section StepAndPrefix

variable {B S : Type*} [Fintype S]

/-- Single online greedy step on `(M, T)` for arriving buyer `i` via `chooseBest tie · score`. -/
def rankingStep (tie : S → ℕ) (score : S → ℝ) (E : Set (B × S)) (i : B)
    (st : Finset (B × S) × Finset S) : Finset (B × S) × Finset S :=
  match chooseBest tie {k : S | (i, k) ∈ E ∧ k ∈ st.2} score with
  | none => st
  | some j =>
      (@dite (Finset (B × S)) ((i, j) ∈ st.1) (Classical.propDecidable _)
        (fun _ ↦ st.1) (fun h ↦ st.1.cons (i, j) h),
       @Finset.filter S (· ≠ j) (Classical.decPred _) st.2)

/-- Definitional unfolding of `rankingStep`. -/
theorem rankingStep_def (tie : S → ℕ) (score : S → ℝ) (E : Set (B × S)) (i : B)
    (st : Finset (B × S) × Finset S) :
    rankingStep tie score E i st =
      match chooseBest tie {k : S | (i, k) ∈ E ∧ k ∈ st.2} score with
      | none => st
      | some j =>
          (@dite (Finset (B × S)) ((i, j) ∈ st.1) (Classical.propDecidable _)
            (fun _ ↦ st.1) (fun h ↦ st.1.cons (i, j) h),
           @Finset.filter S (· ≠ j) (Classical.decPred _) st.2) := by rfl

/-- Edge-membership characterization after a single `rankingStep`. -/
theorem mem_rankingStep_fst_iff {tie : S → ℕ} {score : S → ℝ} {E : Set (B × S)}
    {i : B} {st : Finset (B × S) × Finset S} {e : B × S} :
    e ∈ (rankingStep tie score E i st).1 ↔
      e ∈ st.1 ∨
        ∃ j : S, chooseBest tie {k : S | (i, k) ∈ E ∧ k ∈ st.2} score = some j ∧ e = (i, j) := by
  rw [rankingStep_def]
  rcases chooseBest tie {k : S | (i, k) ∈ E ∧ k ∈ st.2} score with _ | j
  · simp
  · dsimp only
    split_ifs with hmem
    · exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hj', he⟩ ↦ by cases hj'; exact he ▸ hmem⟩
    · rw [Finset.mem_cons]
      exact ⟨fun h ↦ h.elim (fun he ↦ Or.inr ⟨j, rfl, he⟩) Or.inl,
        fun h ↦ h.elim Or.inr fun ⟨_, hj', he⟩ ↦ Or.inl (by cases hj'; exact he)⟩

/-- Available-good membership characterization after a single `rankingStep`. -/
theorem mem_rankingStep_snd_iff {tie : S → ℕ} {score : S → ℝ} {E : Set (B × S)}
    {i : B} {st : Finset (B × S) × Finset S} {k : S} :
    k ∈ (rankingStep tie score E i st).2 ↔
      k ∈ st.2 ∧
        ∀ j : S, chooseBest tie {m : S | (i, m) ∈ E ∧ m ∈ st.2} score = some j → k ≠ j := by
  rw [rankingStep_def]
  rcases chooseBest tie {m : S | (i, m) ∈ E ∧ m ∈ st.2} score with _ | j
  · simp
  · dsimp only
    rw [@Finset.mem_filter]
    simp

section PrefixExecution

variable [Fintype B]

/-- State `(M, T)` after processing the first `k ≤ Fintype.card B` arrivals along `ρ` from `s₀`. -/
def rankingPrefixState (tie : S → ℕ) (score : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (s₀ : Finset (B × S) × Finset S)
    (k : ℕ) (hk : k ≤ Fintype.card B) : Finset (B × S) × Finset S :=
  Fin.foldl k (fun st t ↦ rankingStep tie score E (ρ (Fin.castLE hk t)) st) s₀

/-- Definitional unfolding of `rankingPrefixState`. -/
theorem rankingPrefixState_def (tie : S → ℕ) (score : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (s₀ : Finset (B × S) × Finset S) (k : ℕ)
    (hk : k ≤ Fintype.card B) :
    rankingPrefixState tie score E ρ s₀ k hk =
      Fin.foldl k (fun st t ↦ rankingStep tie score E (ρ (Fin.castLE hk t)) st) s₀ := by rfl

/-- At `k = 0`, `rankingPrefixState` returns the initial state `s₀`. -/
@[simp]
theorem rankingPrefixState_zero (tie : S → ℕ) (score : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (s₀ : Finset (B × S) × Finset S)
    (hk : 0 ≤ Fintype.card B) :
    rankingPrefixState tie score E ρ s₀ 0 hk = s₀ := by
  rw [rankingPrefixState_def, Fin.foldl_zero]

/-- One-step unfolding of `rankingPrefixState` at step `k + 1`. -/
theorem rankingPrefixState_succ (tie : S → ℕ) (score : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (s₀ : Finset (B × S) × Finset S)
    {k : ℕ} (hk : k + 1 ≤ Fintype.card B) :
    rankingPrefixState tie score E ρ s₀ (k + 1) hk =
      rankingStep tie score E (ρ ⟨k, hk⟩)
        (rankingPrefixState tie score E ρ s₀ k (Nat.le_of_succ_le hk)) := by
  rw [rankingPrefixState_def, Fin.foldl_succ_last, rankingPrefixState_def]
  rfl

/-- The available-good set shrinks monotonically across online arrival steps. -/
theorem rankingPrefixState_snd_subset (tie : S → ℕ) (score : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (s₀ : Finset (B × S) × Finset S)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ Fintype.card B) :
    (rankingPrefixState tie score E ρ s₀ k₂ hk₂).2 ⊆
      (rankingPrefixState tie score E ρ s₀ k₁ (h12.trans hk₂)).2 := by
  induction k₂ with
  | zero =>
      obtain rfl := Nat.le_zero.mp h12
      exact Finset.Subset.rfl
  | succ m ih =>
      rcases Nat.lt_or_eq_of_le h12 with hlt | rfl
      · exact Finset.Subset.trans (fun _ ha ↦ by
          rw [rankingPrefixState_succ] at ha
          exact (mem_rankingStep_snd_iff.mp ha).1)
          (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hk₂))
      · exact Finset.Subset.rfl

/-- Matching, prefix-buyer, and unmatched-good invariants of `rankingPrefixState` starting from
`(∅, Finset.univ)`. -/
theorem rankingPrefixState_invariant (tie : S → ℕ) (score : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (k : ℕ) (hk : k ≤ Fintype.card B) :
    let st := rankingPrefixState tie score E ρ (∅, Finset.univ) k hk
    IsBipartiteMatching E st.1 ∧
      (∀ e ∈ st.1, ∃ t : Fin (Fintype.card B), t.val < k ∧ e.1 = ρ t) ∧
      (∀ j : S, j ∈ st.2 ↔ ∀ e ∈ st.1, e.2 ≠ j) := by
  induction k with
  | zero =>
      dsimp only
      rw [rankingPrefixState_zero]
      exact ⟨isBipartiteMatching_empty E, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  | succ m ih =>
      obtain ⟨hMatch, hPre, hT⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hME, hM1, hM2⟩ := isBipartiteMatching_iff.mp hMatch
      dsimp only; rw [rankingPrefixState_succ]
      let st := rankingPrefixState tie score E ρ (∅, Finset.univ) m (Nat.le_of_succ_le hk)
      rcases hopt : chooseBest tie {k' : S | (ρ ⟨m, hk⟩, k') ∈ E ∧ k' ∈ st.2} score with _ | j₀
      · rw [rankingStep_def, hopt]
        exact ⟨hMatch,
          fun e he ↦ let ⟨t, ht, het⟩ := hPre e he; ⟨t, Nat.lt_succ_of_lt ht, het⟩, hT⟩
      · have hj₀ := mem_of_chooseBest_eq_some hopt
        have hnot1 : ∀ e ∈ st.1, e.1 ≠ ρ ⟨m, hk⟩ := fun e he h1 ↦ by
          obtain ⟨t, ht, het⟩ := hPre e he
          have : t = ⟨m, hk⟩ := ρ.injective (het.symm.trans h1); rw [this] at ht
          exact Nat.lt_irrefl m ht
        have hnot2 : ∀ e ∈ st.1, e.2 ≠ j₀ := (hT j₀).mp hj₀.2
        have hstep : ∀ e ∈ (rankingStep tie score E (ρ ⟨m, hk⟩) st).1,
            e ∈ st.1 ∨ e = (ρ ⟨m, hk⟩, j₀) := fun e he ↦
          (mem_rankingStep_fst_iff.mp he).elim Or.inl fun ⟨j', hj', h⟩ ↦
            Or.inr (by rw [hopt] at hj'; cases hj'; exact h)
        refine ⟨?_, fun e he ↦ (hstep e he).elim
          (fun he' ↦ let ⟨t, ht, het⟩ := hPre e he'; ⟨t, Nat.lt_succ_of_lt ht, het⟩)
          (fun h ↦ ⟨⟨m, hk⟩, Nat.lt_succ_self m, congrArg Prod.fst h⟩), fun k' ↦ ?_⟩
        · rw [isBipartiteMatching_iff]
          refine ⟨fun e he ↦ (hstep e he).elim (hME e) (fun h ↦ h ▸ hj₀.1),
            fun e₁ he₁ e₂ he₂ h1 ↦ ?_, fun e₁ he₁ e₂ he₂ h2 ↦ ?_⟩
          · rcases hstep e₁ he₁ with h₁ | rfl <;> rcases hstep e₂ he₂ with h₂ | rfl <;> first
              | exact hM1 e₁ h₁ e₂ h₂ h1 | exact absurd h1 (hnot1 e₁ h₁)
              | exact absurd h1.symm (hnot1 e₂ h₂) | rfl
          · rcases hstep e₁ he₁ with h₁ | rfl <;> rcases hstep e₂ he₂ with h₂ | rfl <;> first
              | exact hM2 e₁ h₁ e₂ h₂ h2 | exact absurd h2 (hnot2 e₁ h₁)
              | exact absurd h2.symm (hnot2 e₂ h₂) | rfl
        · rw [mem_rankingStep_snd_iff, hT k']
          refine ⟨fun ⟨hk', hne⟩ e he ↦ (mem_rankingStep_fst_iff.mp he).elim (hk' e)
            (fun ⟨j', hj', heq⟩ ↦ heq ▸ (hne j' hj').symm),
            fun hall ↦ ⟨fun e he ↦ hall e (mem_rankingStep_fst_iff.mpr (Or.inl he)),
              fun j' hj' ↦ (hall (ρ ⟨m, hk⟩, j')
                (mem_rankingStep_fst_iff.mpr (Or.inr ⟨j', hj', rfl⟩))).symm⟩⟩

/-- Matches of buyers `ρ t` with `t.val < k` remain unchanged at all later steps `s ≥ k`. -/
theorem rankingPrefixState_mem_fst_future_iff (tie : S → ℕ) (score : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (s₀ : Finset (B × S) × Finset S)
    {k s : ℕ} (hks : k ≤ s) (hs : s ≤ Fintype.card B) (t : Fin (Fintype.card B))
    (ht : t.val < k) (j : S) :
    (ρ t, j) ∈ (rankingPrefixState tie score E ρ s₀ s hs).1 ↔
      (ρ t, j) ∈ (rankingPrefixState tie score E ρ s₀ k (hks.trans hs)).1 := by
  induction s with
  | zero => obtain rfl := Nat.le_zero.mp hks; rfl
  | succ m ih =>
      rcases Nat.lt_or_eq_of_le hks with hlt | rfl
      · have ht_ne : ρ ⟨m, hs⟩ ≠ ρ t := fun h ↦ by
          have : m = t.val := congrArg Fin.val (ρ.injective h); omega
        rw [rankingPrefixState_succ, mem_rankingStep_fst_iff]
        exact (or_iff_left fun ⟨_, _, h⟩ ↦ ht_ne (Prod.mk.inj h).1.symm).trans
          (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hs))
      · rfl

/-- Buyer `ρ t` (`t.val < k`) is matched to `j` in `rankingPrefixState` iff `chooseBest` selects
`some j` at arrival step `t.val`. -/
theorem rankingPrefixState_mem_fst_iff_chooseBest (tie : S → ℕ) (score : S → ℝ)
    (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) {k : ℕ} (hk : k ≤ Fintype.card B)
    (t : Fin (Fintype.card B)) (ht : t.val < k) (j : S) :
    (ρ t, j) ∈ (rankingPrefixState tie score E ρ (∅, Finset.univ) k hk).1 ↔
      chooseBest tie {m : S | (ρ t, m) ∈ E ∧
        m ∈ (rankingPrefixState tie score E ρ (∅, Finset.univ) t.val t.isLt.le).2} score =
        some j := by
  have h1 : t.val + 1 ≤ k := ht
  rw [rankingPrefixState_mem_fst_future_iff tie score E ρ (∅, Finset.univ) h1 hk t
    (Nat.lt_succ_self t.val) j, rankingPrefixState_succ, mem_rankingStep_fst_iff]
  have hnot : (ρ t, j) ∉ (rankingPrefixState tie score E ρ (∅, Finset.univ) t.val t.isLt.le).1 :=
    fun hm ↦ by
      obtain ⟨t', ht', hfst⟩ :=
        (rankingPrefixState_invariant tie score E ρ t.val t.isLt.le).2.1 (ρ t, j) hm
      have : t = t' := ρ.injective hfst
      rw [← this] at ht'
      exact Nat.lt_irrefl t.val ht'
  simp only [hnot, false_or, show (⟨t.val, h1.trans hk⟩ : Fin (Fintype.card B)) = t from rfl]
  exact ⟨fun ⟨j', hj', heq⟩ ↦ (Prod.mk.inj heq).2 ▸ hj', fun hb ↦ ⟨j, hb, rfl⟩⟩

private lemma rankingPrefixState_isDiscreteMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (tie : S → ℕ) (score : Ω → S → ℝ) (hscore : ∀ s : S, Measurable (fun ω ↦ score ω s))
    (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) (s₀ : Finset (B × S) × Finset S) (k : ℕ)
    (hk : k ≤ Fintype.card B) :
    IsDiscreteMeasurable (fun ω ↦ rankingPrefixState tie (score ω) E ρ s₀ k hk) := by
  have hfin : ∀ (t : Fin k) (st : Finset (B × S) × Finset S),
      IsDiscreteMeasurable (fun ω ↦ rankingStep tie (score ω) E (ρ (Fin.castLE hk t)) st) := by
    intro t st
    let f : Option S → Finset (B × S) × Finset S := fun o ↦ match o with
      | none => st
      | some j =>
          (@dite (Finset (B × S)) ((ρ (Fin.castLE hk t), j) ∈ st.1)
            (Classical.propDecidable _) (fun _ ↦ st.1)
            (fun h ↦ st.1.cons (ρ (Fin.castLE hk t), j) h),
           @Finset.filter S (· ≠ j) (Classical.decPred _) st.2)
    exact IsDiscreteMeasurable.comp f <| (IsDiscreteMeasurable.const (Ω := Ω) ()).chooseBest tie
      (fun _ ↦ {m : S | (ρ (Fin.castLE hk t), m) ∈ E ∧ m ∈ st.2}) (fun _ ω m ↦ score ω m)
      (fun _ m ↦ hscore m)
  simpa [rankingPrefixState_def] using IsDiscreteMeasurable.finFoldl k
    (fun ω t st ↦ rankingStep tie (score ω) E (ρ (Fin.castLE hk t)) st) s₀ hfin

private lemma rankingPrefixState_full_prefix_causal (tie : S → ℕ) (score : S → ℝ)
    {E₁ E₂ : Set (B × S)} {ρ₁ ρ₂ : Fin (Fintype.card B) ≃ B} {k : ℕ}
    (hpref : ∀ t : Fin (Fintype.card B), t.val < k →
      ρ₁ t = ρ₂ t ∧ ∀ j : S, ((ρ₁ t, j) ∈ E₁ ↔ (ρ₂ t, j) ∈ E₂))
    {t : Fin (Fintype.card B)} (ht : t.val < k) (j : S) :
    (ρ₁ t, j) ∈ (rankingPrefixState tie score E₁ ρ₁ (∅, Finset.univ) (Fintype.card B) le_rfl).1 ↔
      (ρ₂ t, j) ∈
        (rankingPrefixState tie score E₂ ρ₂ (∅, Finset.univ) (Fintype.card B) le_rfl).1 := by
  have hprefix : ∀ (m : ℕ) (hm₁ : m ≤ Fintype.card B) (_hm₂ : m ≤ k),
      rankingPrefixState tie score E₁ ρ₁ (∅, Finset.univ) m hm₁ =
        rankingPrefixState tie score E₂ ρ₂ (∅, Finset.univ) m hm₁ := fun m hm₁ hm₂ ↦ by
    induction m with
    | zero => rw [rankingPrefixState_zero, rankingPrefixState_zero]
    | succ r ih =>
        rw [rankingPrefixState_succ, rankingPrefixState_succ,
          ih (Nat.le_of_succ_le hm₁) (Nat.le_of_succ_le hm₂)]
        obtain ⟨hρ, hE⟩ := hpref ⟨r, hm₁⟩ hm₂
        let st := rankingPrefixState tie score E₂ ρ₂ (∅, Finset.univ) r (Nat.le_of_succ_le hm₁)
        have hcb := chooseBest_congr tie (avail₁ := {m' | (ρ₁ ⟨r, hm₁⟩, m') ∈ E₁ ∧ m' ∈ st.2})
          (avail₂ := {m' | (ρ₂ ⟨r, hm₁⟩, m') ∈ E₂ ∧ m' ∈ st.2}) (score₁ := score)
          (score₂ := score) (fun m' ↦ by
            simp only [Set.mem_ofPred_eq]; exact and_congr (hE m') Iff.rfl) fun _ _ ↦ rfl
        rw [rankingStep_def, rankingStep_def, hcb, hρ]
  let m := min k (Fintype.card B)
  have htm : t.val < m := lt_min ht t.isLt
  rw [rankingPrefixState_mem_fst_future_iff tie score E₁ ρ₁ _ (min_le_right _ _) le_rfl t htm j,
    rankingPrefixState_mem_fst_future_iff tie score E₂ ρ₂ _ (min_le_right _ _) le_rfl t htm j,
    (hpref t ht).1, hprefix m (min_le_right _ _) (min_le_left _ _)]

/-- Stepwise `chooseBest` congruence lifts to `rankingPrefixState` equality at every step `k`. -/
theorem rankingPrefixState_congr_chooseBest (tie₁ tie₂ : S → ℕ)
    (score₁ score₂ : S → ℝ) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B)
    (hcb : ∀ (t : Fin (Fintype.card B)) (T : Finset S),
      chooseBest tie₁ {s : S | (ρ t, s) ∈ E ∧ s ∈ T} score₁ =
        chooseBest tie₂ {s : S | (ρ t, s) ∈ E ∧ s ∈ T} score₂) :
    ∀ (k : ℕ) (hk : k ≤ Fintype.card B),
      rankingPrefixState tie₁ score₁ E ρ (∅, Finset.univ) k hk =
        rankingPrefixState tie₂ score₂ E ρ (∅, Finset.univ) k hk := fun k hk ↦ by
  induction k with
  | zero => rw [rankingPrefixState_zero, rankingPrefixState_zero]
  | succ m ih =>
      rw [rankingPrefixState_succ, rankingPrefixState_succ,
        ih (Nat.le_of_succ_le hk), rankingStep_def, rankingStep_def, hcb ⟨m, hk⟩ _]

end PrefixExecution

end StepAndPrefix

/-! ### Algorithms: Economic View (`alg.Ranking2`) and Permutation View (`alg.Ranking`) -/

section Algorithms

variable {B S : Type*} [Fintype S]

/-- Single online arrival step of economic-view RANKING, maximizing
buyer utility `1 - rankPrice w j`. -/
def rankingEconStep (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S)) (i : B)
    (st : Finset (B × S) × Finset S) : Finset (B × S) × Finset S :=
  rankingStep tie (fun j ↦ 1 - rankPrice w j) E i st

/-- Definitional unfolding of `rankingEconStep`. -/
theorem rankingEconStep_def (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S)) (i : B)
    (st : Finset (B × S) × Finset S) :
    rankingEconStep tie w E i st = rankingStep tie (fun j ↦ 1 - rankPrice w j) E i st := by rfl

/-- Single online arrival step of permutation-view RANKING, matching the
arriving buyer to the earliest unmatched neighbor under `π`. -/
def rankingPermStep [LinearOrder S] (π : Equiv.Perm S) (E : Set (B × S)) (i : B)
    (st : Finset (B × S) × Finset S) : Finset (B × S) × Finset S :=
  rankingStep (fun j ↦ orderTie S (π j)) (fun _ ↦ 0) E i st

/-- Definitional unfolding of `rankingPermStep`. -/
theorem rankingPermStep_def [LinearOrder S] (π : Equiv.Perm S) (E : Set (B × S)) (i : B)
    (st : Finset (B × S) × Finset S) :
    rankingPermStep π E i st =
      rankingStep (fun j ↦ orderTie S (π j)) (fun _ ↦ 0) E i st := by rfl

section Runs

variable [Fintype B]

/-- Prefix state `(M, T)` of economic-view RANKING after `k` arrivals. -/
def rankingEconRunAt (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (k : ℕ) (hk : k ≤ Fintype.card B) :
    Finset (B × S) × Finset S :=
  rankingPrefixState tie (fun j ↦ 1 - rankPrice w j) E ρ (∅, Finset.univ) k hk

/-- Definitional unfolding of `rankingEconRunAt`. -/
theorem rankingEconRunAt_def (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (k : ℕ) (hk : k ≤ Fintype.card B) :
    rankingEconRunAt tie w E ρ k hk =
      rankingPrefixState tie (fun j ↦ 1 - rankPrice w j) E ρ (∅, Finset.univ) k hk := by rfl

/-- Initial state of `rankingEconRunAt` at `k = 0`. -/
@[simp]
theorem rankingEconRunAt_zero (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (hk : 0 ≤ Fintype.card B) :
    rankingEconRunAt tie w E ρ 0 hk = (∅, Finset.univ) := by
  rw [rankingEconRunAt_def, rankingPrefixState_zero]

/-- Step transition of `rankingEconRunAt` at `k + 1`. -/
theorem rankingEconRunAt_succ (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) {k : ℕ} (hk : k + 1 ≤ Fintype.card B) :
    rankingEconRunAt tie w E ρ (k + 1) hk =
      rankingEconStep tie w E (ρ ⟨k, hk⟩)
        (rankingEconRunAt tie w E ρ k (Nat.le_of_succ_le hk)) := by
  rw [rankingEconRunAt_def, rankingPrefixState_succ, rankingEconStep_def, rankingEconRunAt_def]

/-- Economic-view RANKING algorithm: outputs the matching found after
all `Fintype.card B` online buyer arrivals. -/
def rankingEconRun (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) : Finset (B × S) :=
  (rankingEconRunAt tie w E ρ (Fintype.card B) le_rfl).1

/-- Definitional unfolding of `rankingEconRun`. -/
theorem rankingEconRun_def (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) :
    rankingEconRun tie w E ρ = (rankingEconRunAt tie w E ρ (Fintype.card B) le_rfl).1 := by rfl

/-- Representation of `rankingEconRun` as the first component of `rankingPrefixState`. -/
theorem rankingEconRun_eq_rankingPrefixState (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) :
    rankingEconRun tie w E ρ =
      (rankingPrefixState tie (fun j ↦ 1 - rankPrice w j) E ρ
        (∅, Finset.univ) (Fintype.card B) le_rfl).1 := by rfl

/-- Canonical specialization of `rankingEconRun` using `canonicalTie S`. -/
def rankingCanonicalRun (w : S → ℝ) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) :
    Finset (B × S) := rankingEconRun (canonicalTie S) w E ρ

/-- Definitional unfolding of `rankingCanonicalRun`. -/
theorem rankingCanonicalRun_def (w : S → ℝ) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) :
    rankingCanonicalRun w E ρ = rankingEconRun (canonicalTie S) w E ρ := by rfl

/-- Every run of `rankingEconRun` produces a valid bipartite matching in `E`. -/
theorem rankingEconRun_isBipartiteMatching (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) : IsBipartiteMatching E (rankingEconRun tie w E ρ) :=
  rankingEconRun_eq_rankingPrefixState tie w E ρ ▸
    (rankingPrefixState_invariant tie _ E ρ (Fintype.card B) le_rfl).1

/-- For fixed `tie`, `E`, and `ρ`, `w ↦ rankingEconRun tie w E ρ` is discrete-measurable. -/
theorem rankingEconRun_isDiscreteMeasurable (tie : S → ℕ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) :
    IsDiscreteMeasurable (fun w : S → ℝ ↦ rankingEconRun tie w E ρ) :=
  IsDiscreteMeasurable.comp Prod.fst <| rankingPrefixState_isDiscreteMeasurable tie
    (fun (w : S → ℝ) (j : S) ↦ 1 - rankPrice w j)
    (fun j ↦ measurable_const.sub (measurable_rankPrice j))
    E ρ (∅, Finset.univ) (Fintype.card B) le_rfl

/-- `rankingEconRun` satisfies the causal randomized online algorithm interface `IsOnlineOBMAlg`. -/
theorem isOnlineOBMAlg_rankingEconRun (tie : S → ℕ) :
    IsOnlineOBMAlg (fun (w : S → ℝ) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) ↦
      rankingEconRun tie w E ρ) :=
  isOnlineOBMAlg_iff.mpr ⟨fun w E ρ ↦ rankingEconRun_isBipartiteMatching tie w E ρ,
    fun w _ _ _ _ _ hpref _ ht j ↦ rankingPrefixState_full_prefix_causal tie
      (fun s ↦ 1 - rankPrice w s) hpref ht j,
    fun E ρ ↦ (rankingEconRun_isDiscreteMeasurable tie E ρ).measurable_real
      (F := fun M _ ↦ (M.card : ℝ)) fun _ ↦ measurable_const⟩

/-- For distinct ranks (`Function.Injective w`), `rankingEconRun` is independent of `tie`. -/
theorem rankingEconRun_congr_tie_of_injective (tie₁ tie₂ : S → ℕ) {w : S → ℝ}
    (hw : Function.Injective w) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) :
    rankingEconRun tie₁ w E ρ = rankingEconRun tie₂ w E ρ := by
  rw [rankingEconRun_eq_rankingPrefixState, rankingEconRun_eq_rankingPrefixState]
  refine congrArg Prod.fst (rankingPrefixState_congr_chooseBest tie₁ tie₂ _ _ E ρ (fun t T ↦ ?_)
    (Fintype.card B) le_rfl)
  let avail : Set S := {s : S | (ρ t, s) ∈ E ∧ s ∈ T}
  rcases h1 : chooseBest tie₁ avail (fun s ↦ 1 - rankPrice w s) with _ | j
  · rw [chooseBest_eq_none_iff] at h1; symm; rw [chooseBest_eq_none_iff]; exact h1
  · refine (chooseBest_eq_some_of_forall_lt tie₂ (mem_of_chooseBest_eq_some h1) ?_).symm
    intro k' hk' hne; have hle := score_le_of_chooseBest_eq_some h1 hk'
    exact lt_of_le_of_ne hle fun heq ↦
      hne (hw ((rankPrice_eq_iff w k' j).mp (by linarith)))

section PermView

variable [LinearOrder S]

/-- Prefix state `(M, T)` of permutation-view RANKING after `k` arrivals. -/
def rankingPermRunAt (π : Equiv.Perm S) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (k : ℕ) (hk : k ≤ Fintype.card B) :
    Finset (B × S) × Finset S :=
  rankingPrefixState (fun j ↦ orderTie S (π j)) (fun _ ↦ 0) E ρ (∅, Finset.univ) k hk

/-- Definitional unfolding of `rankingPermRunAt`. -/
theorem rankingPermRunAt_def (π : Equiv.Perm S) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (k : ℕ) (hk : k ≤ Fintype.card B) :
    rankingPermRunAt π E ρ k hk =
      rankingPrefixState (fun j ↦ orderTie S (π j)) (fun _ ↦ 0) E ρ (∅, Finset.univ) k hk := by
  rfl

/-- Initial state of `rankingPermRunAt` at `k = 0`. -/
@[simp]
theorem rankingPermRunAt_zero (π : Equiv.Perm S) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (hk : 0 ≤ Fintype.card B) :
    rankingPermRunAt π E ρ 0 hk = (∅, Finset.univ) := by
  rw [rankingPermRunAt_def, rankingPrefixState_zero]

/-- Step transition of `rankingPermRunAt` at `k + 1`. -/
theorem rankingPermRunAt_succ (π : Equiv.Perm S) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) {k : ℕ} (hk : k + 1 ≤ Fintype.card B) :
    rankingPermRunAt π E ρ (k + 1) hk =
      rankingPermStep π E (ρ ⟨k, hk⟩) (rankingPermRunAt π E ρ k (Nat.le_of_succ_le hk)) := by
  rw [rankingPermRunAt_def, rankingPrefixState_succ, rankingPermStep_def, rankingPermRunAt_def]

/-- Permutation-view RANKING algorithm: outputs the matching found after
all `Fintype.card B` online buyer arrivals under permutation `π`. -/
def rankingPermRun (π : Equiv.Perm S) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) : Finset (B × S) :=
  (rankingPermRunAt π E ρ (Fintype.card B) le_rfl).1

/-- Definitional unfolding of `rankingPermRun`. -/
theorem rankingPermRun_def (π : Equiv.Perm S) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) :
    rankingPermRun π E ρ = (rankingPermRunAt π E ρ (Fintype.card B) le_rfl).1 := by rfl

/-- Representation of `rankingPermRun` as the first component of `rankingPrefixState`. -/
theorem rankingPermRun_eq_rankingPrefixState (π : Equiv.Perm S) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) :
    rankingPermRun π E ρ =
      (rankingPrefixState (fun j ↦ orderTie S (π j)) (fun _ ↦ 0) E ρ
        (∅, Finset.univ) (Fintype.card B) le_rfl).1 := by rfl

/-- Characterization of single-step candidate choice in `rankingPermRun`. -/
theorem rankingPermChoice_eq_some_iff (π : Equiv.Perm S) (avail : Set S) (j : S) :
    chooseBest (fun s ↦ orderTie S (π s)) avail (fun _ ↦ (0 : ℝ)) = some j ↔
      j ∈ avail ∧ ∀ k ∈ avail, π j ≤ π k := by
  rw [chooseBest_eq_some_iff (show Function.Injective (fun s ↦ orderTie S (π s)) from
    (orderTie_injective S).comp π.injective)]; simp [orderTie_le_iff]

/-- Every run of `rankingPermRun` produces a valid bipartite matching in `E`. -/
theorem rankingPermRun_isBipartiteMatching (π : Equiv.Perm S) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) : IsBipartiteMatching E (rankingPermRun π E ρ) :=
  rankingPermRun_eq_rankingPrefixState π E ρ ▸
    (rankingPrefixState_invariant (fun j ↦ orderTie S (π j)) (fun _ ↦ 0) E ρ
      (Fintype.card B) le_rfl).1

/-- `rankingPermRun` satisfies the causal randomized online algorithm interface `IsOnlineOBMAlg`. -/
theorem isOnlineOBMAlg_rankingPermRun :
    @IsOnlineOBMAlg B S (Equiv.Perm S) _ ⊤
      (fun (π : Equiv.Perm S) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) ↦
        rankingPermRun π E ρ) := by
  let _ : MeasurableSpace (Equiv.Perm S) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm S) := ⟨fun _ ↦ trivial⟩
  exact isOnlineOBMAlg_iff.mpr ⟨fun π E ρ ↦ rankingPermRun_isBipartiteMatching π E ρ,
    fun π _ _ _ _ _ hpref _ ht j ↦ rankingPrefixState_full_prefix_causal
      (fun s ↦ orderTie S (π s)) (fun _ ↦ 0) hpref ht j,
    fun _ _ ↦ measurable_of_countable _⟩

/-- Pointwise equivalence between economic RANKING (`orderTie S`) and permutation RANKING
(`sortPerm w`). -/
theorem rankingEconRun_orderTie_eq_rankingPermRun (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) :
    rankingEconRun (orderTie S) w E ρ = rankingPermRun (sortPerm w) E ρ := by
  rw [rankingEconRun_eq_rankingPrefixState, rankingPermRun_eq_rankingPrefixState]
  refine congrArg Prod.fst (rankingPrefixState_congr_chooseBest (orderTie S)
    (fun j ↦ orderTie S (sortPerm w j)) _ (fun _ ↦ 0) E ρ (fun t T ↦ ?_)
    (Fintype.card B) le_rfl)
  let avail : Set S := {s : S | (ρ t, s) ∈ E ∧ s ∈ T}
  have hiff : ∀ j : S,
      chooseBest (orderTie S) avail (fun s ↦ 1 - rankPrice w s) = some j ↔
        chooseBest (fun s ↦ orderTie S (sortPerm w s)) avail (fun _ ↦ 0) = some j := fun j ↦ by
    rw [chooseBest_eq_some_iff (orderTie_injective S), rankingPermChoice_eq_some_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun k' _ ↦ ?_
    rw [sortPerm_le_iff, orderTie_le_iff]
    exact ⟨fun h ↦ h.elim
      (fun hlt ↦ Or.inl ((rankPrice_lt_iff w j k').mp (by linarith)))
      (fun ⟨heq, hle⟩ ↦ Or.inr ⟨((rankPrice_eq_iff w k' j).mp (by linarith)).symm, hle⟩),
      fun h ↦ h.elim (fun hlt ↦ by
        have := (rankPrice_lt_iff w j k').mpr hlt; exact Or.inl (by linarith))
      (fun ⟨heq, hle⟩ ↦ Or.inr ⟨by rw [rankPrice_def, rankPrice_def, heq], hle⟩)⟩
  rcases hL : chooseBest (orderTie S) avail (fun s ↦ 1 - rankPrice w s) with _ | j
  · rw [chooseBest_eq_none_iff] at hL; symm; rw [chooseBest_eq_none_iff]; exact hL
  · exact ((hiff j).mp hL).symm

/-- Under distinct ranks (`Function.Injective w`), `rankingEconRun` with any tie-breaker `tie`
coincides with `rankingPermRun (sortPerm w)` (`Online.tex`, line 8). -/
theorem rankingEconRun_eq_rankingPermRun_of_injective (tie : S → ℕ) {w : S → ℝ}
    (hw : Function.Injective w) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) :
    rankingEconRun tie w E ρ = rankingPermRun (sortPerm w) E ρ :=
  (rankingEconRun_congr_tie_of_injective tie (orderTie S) hw E ρ).trans
    (rankingEconRun_orderTie_eq_rankingPermRun w E ρ)

/-- Equivalence of expected matching sizes between `rankingEconRun` under `rankMeasure S` and
`rankingPermRun` under `uniformOn Set.univ`. -/
theorem rankingEconRun_integral_card_eq_rankingPermRun (tie : S → ℕ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) :
    ∫ w, ((rankingEconRun tie w E ρ).card : ℝ) ∂rankMeasure S =
      @MeasureTheory.integral (Equiv.Perm S) ℝ _ _ _
        (@uniformOn (Equiv.Perm S) ⊤ Set.univ)
        (fun π ↦ ((rankingPermRun π E ρ).card : ℝ)) := by
  rw [integral_congr_ae (by
    filter_upwards [ae_rankMeasure_injective] with w hw
    rw [rankingEconRun_eq_rankingPermRun_of_injective tie hw E ρ] :
    (fun w : S → ℝ ↦ ((rankingEconRun tie w E ρ).card : ℝ)) =ᵐ[rankMeasure S]
      fun w ↦ ((rankingPermRun (sortPerm w) E ρ).card : ℝ))]
  let _ : MeasurableSpace (Equiv.Perm S) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm S) := ⟨fun _ ↦ trivial⟩
  exact integral_sortPerm_rankMeasure ⊤ fun π ↦ ((rankingPermRun π E ρ).card : ℝ)

end PermView

end Runs

end Algorithms

/-! ### Buyer Utility, Good Revenue, and Additivity -/

section UtilityAndRevenue

variable {B S : Type*} [Fintype B] [Fintype S]

/-- Utility $u_i$ of buyer `i` in `rankingEconRun tie w E ρ`. -/
def obmUtility (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) : ℝ :=
  ∑ e ∈ rankingEconRun tie w E ρ,
    @ite ℝ (e.1 = i) (Classical.propDecidable _) (1 - rankPrice w e.2) 0

/-- Definitional unfolding of `obmUtility`. -/
theorem obmUtility_def (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) :
    obmUtility tie w E ρ i =
      ∑ e ∈ rankingEconRun tie w E ρ,
        @ite ℝ (e.1 = i) (Classical.propDecidable _) (1 - rankPrice w e.2) 0 := by rfl

/-- When `(i, j) ∈ rankingEconRun tie w E ρ`, `obmUtility` equals `1 - rankPrice w j`. -/
theorem obmUtility_eq_of_mem {tie : S → ℕ} {w : S → ℝ} {E : Set (B × S)}
    {ρ : Fin (Fintype.card B) ≃ B} {i : B} {j : S} (hij : (i, j) ∈ rankingEconRun tie w E ρ) :
    obmUtility tie w E ρ i = 1 - rankPrice w j := by
  classical
  obtain ⟨_, hM1, _⟩ := isBipartiteMatching_iff.mp (rankingEconRun_isBipartiteMatching tie w E ρ)
  rw [obmUtility_def]
  refine (Finset.sum_eq_single (i, j) ?_ fun h ↦ absurd hij h).trans (by simp)
  exact fun e he hne ↦ by simp [show e.1 ≠ i from fun h1 ↦ hne (hM1 e he (i, j) hij h1)]

/-- When buyer `i` is unmatched in `rankingEconRun tie w E ρ`, `obmUtility` is `0`. -/
theorem obmUtility_eq_zero_of_unmatched {tie : S → ℕ} {w : S → ℝ} {E : Set (B × S)}
    {ρ : Fin (Fintype.card B) ≃ B} {i : B} (hunm : ∀ j : S, (i, j) ∉ rankingEconRun tie w E ρ) :
    obmUtility tie w E ρ i = 0 := by
  classical
  rw [obmUtility_def]
  exact Finset.sum_eq_zero fun e _ ↦ by
    simp [show e.1 ≠ i from fun h1 ↦ hunm e.2 (h1 ▸ Prod.eta e ▸ by assumption)]

/-- For rank vectors in `[0, 1]^S`, buyer utility lies in `[0, 1 - e⁻¹]`. -/
theorem obmUtility_mem_Icc (tie : S → ℕ) {w : S → ℝ} (hw : ∀ k : S, w k ∈ Set.Icc (0 : ℝ) 1)
    (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) (i : B) :
    obmUtility tie w E ρ i ∈ Set.Icc (0 : ℝ) (1 - (Real.exp 1)⁻¹) := by
  by_cases hmat : ∃ j : S, (i, j) ∈ rankingEconRun tie w E ρ
  · obtain ⟨j, hj⟩ := hmat; rw [obmUtility_eq_of_mem hj, Set.mem_Icc]
    have hp := rankPrice_mem_Icc_of_mem_Icc (hw j)
    rw [Set.mem_Icc, Real.exp_neg] at hp; exact ⟨by linarith, by linarith⟩
  · push Not at hmat; rw [obmUtility_eq_zero_of_unmatched hmat, Set.mem_Icc]
    exact ⟨le_rfl, by have := inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one); linarith⟩

/-- Measurability of `w ↦ obmUtility tie w E ρ i`. -/
@[fun_prop]
theorem obmUtility_measurable (tie : S → ℕ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) :
    Measurable (fun w : S → ℝ ↦ obmUtility tie w E ρ i) := by
  classical
  refine (rankingEconRun_isDiscreteMeasurable tie E ρ).measurable_real
    (F := fun M w ↦ ∑ e ∈ M, @ite ℝ (e.1 = i) (Classical.propDecidable _)
      (1 - rankPrice w e.2) 0) fun M ↦ Finset.measurable_sum M fun e _ ↦ ?_
  by_cases h : e.1 = i
  · simp only [h, ↓reduceIte]; exact measurable_const.sub (measurable_rankPrice e.2)
  · simp [h]

/-- Integrability of `w ↦ obmUtility tie w E ρ i` under `rankMeasure S`. -/
theorem obmUtility_integrable (tie : S → ℕ) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B)
    (i : B) : Integrable (fun w : S → ℝ ↦ obmUtility tie w E ρ i) (rankMeasure S) := by
  refine integrable_rankMeasure_of_ae_bound (obmUtility_measurable tie E ρ i) 1 ?_
  filter_upwards [ae_rankMeasure_mem_Ioc] with w hw
  have hm := obmUtility_mem_Icc tie (fun k ↦ Set.Ioc_subset_Icc_self (hw k)) E ρ i
  rw [Real.norm_of_nonneg hm.1]; have := inv_pos.mpr (Real.exp_pos 1); linarith [hm.2]

/-- Expected utility of each buyer is nonnegative under `rankMeasure S`. -/
theorem obmUtility_integral_nonneg (tie : S → ℕ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) :
    0 ≤ ∫ w, obmUtility tie w E ρ i ∂rankMeasure S := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_rankMeasure_mem_Ioc] with w hw
  exact (obmUtility_mem_Icc tie (fun k ↦ Set.Ioc_subset_Icc_self (hw k)) E ρ i).1

/-- Revenue $r_j$ of good `j` in `rankingEconRun tie w E ρ`. -/
def obmRevenue (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (j : S) : ℝ :=
  ∑ e ∈ rankingEconRun tie w E ρ,
    @ite ℝ (e.2 = j) (Classical.propDecidable _) (rankPrice w e.2) 0

/-- Definitional unfolding of `obmRevenue`. -/
theorem obmRevenue_def (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (j : S) :
    obmRevenue tie w E ρ j =
      ∑ e ∈ rankingEconRun tie w E ρ,
        @ite ℝ (e.2 = j) (Classical.propDecidable _) (rankPrice w e.2) 0 := by rfl

/-- When `(i, j) ∈ rankingEconRun tie w E ρ`, `obmRevenue` equals `rankPrice w j`. -/
theorem obmRevenue_eq_of_mem {tie : S → ℕ} {w : S → ℝ} {E : Set (B × S)}
    {ρ : Fin (Fintype.card B) ≃ B} {i : B} {j : S} (hij : (i, j) ∈ rankingEconRun tie w E ρ) :
    obmRevenue tie w E ρ j = rankPrice w j := by
  classical
  obtain ⟨_, _, hM2⟩ := isBipartiteMatching_iff.mp (rankingEconRun_isBipartiteMatching tie w E ρ)
  rw [obmRevenue_def]
  refine (Finset.sum_eq_single (i, j) ?_ fun h ↦ absurd hij h).trans (by simp)
  exact fun e he hne ↦ by simp [show e.2 ≠ j from fun h2 ↦ hne (hM2 e he (i, j) hij h2)]

/-- When good `j` is unmatched in `rankingEconRun tie w E ρ`, `obmRevenue` is `0`. -/
theorem obmRevenue_eq_zero_of_unmatched {tie : S → ℕ} {w : S → ℝ} {E : Set (B × S)}
    {ρ : Fin (Fintype.card B) ≃ B} {j : S} (hunm : ∀ i : B, (i, j) ∉ rankingEconRun tie w E ρ) :
    obmRevenue tie w E ρ j = 0 := by
  classical
  rw [obmRevenue_def]
  exact Finset.sum_eq_zero fun e _ ↦ by
    simp [show e.2 ≠ j from fun h2 ↦ hunm e.1 (h2 ▸ Prod.eta e ▸ by assumption)]

/-- Good revenue is always nonnegative. -/
theorem obmRevenue_nonneg (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (j : S) : 0 ≤ obmRevenue tie w E ρ j := by
  rw [obmRevenue_def]; refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs <;> [exact (rankPrice_pos w e.2).le; exact le_rfl]

/-- Measurability of `w ↦ obmRevenue tie w E ρ j`. -/
@[fun_prop]
theorem obmRevenue_measurable (tie : S → ℕ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (j : S) :
    Measurable (fun w : S → ℝ ↦ obmRevenue tie w E ρ j) := by
  classical
  refine (rankingEconRun_isDiscreteMeasurable tie E ρ).measurable_real
    (F := fun M w ↦ ∑ e ∈ M, @ite ℝ (e.2 = j) (Classical.propDecidable _)
      (rankPrice w e.2) 0) fun M ↦ Finset.measurable_sum M fun e _ ↦ ?_
  by_cases h : e.2 = j
  · simp only [h, ↓reduceIte]; exact measurable_rankPrice j
  · simp [h]

/-- Integrability of `w ↦ obmRevenue tie w E ρ j` under `rankMeasure S`. -/
theorem obmRevenue_integrable (tie : S → ℕ) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B)
    (j : S) : Integrable (fun w : S → ℝ ↦ obmRevenue tie w E ρ j) (rankMeasure S) := by
  refine integrable_rankMeasure_of_ae_bound (obmRevenue_measurable tie E ρ j) 1 ?_
  filter_upwards [ae_rankMeasure_mem_Ioc] with w hw
  rw [Real.norm_of_nonneg (obmRevenue_nonneg tie w E ρ j)]
  by_cases hmat : ∃ i : B, (i, j) ∈ rankingEconRun tie w E ρ
  · obtain ⟨i, hi⟩ := hmat; rw [obmRevenue_eq_of_mem hi]
    exact rankPrice_le_one_of_le_one (hw j).2
  · push Not at hmat; rw [obmRevenue_eq_zero_of_unmatched hmat]; exact zero_le_one

/-- Expected revenue of each good is nonnegative under `rankMeasure S`. -/
theorem obmRevenue_integral_nonneg (tie : S → ℕ) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B)
    (j : S) : 0 ≤ ∫ w, obmRevenue tie w E ρ j ∂rankMeasure S :=
  integral_nonneg fun w ↦ obmRevenue_nonneg tie w E ρ j

/-- Pointwise decomposition of matching size into total buyer utility plus total good revenue. -/
theorem rankingEconRun_card_eq_sum_obmUtility_add_obmRevenue (tie : S → ℕ) (w : S → ℝ)
    (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) :
    ((rankingEconRun tie w E ρ).card : ℝ) =
      (∑ i : B, obmUtility tie w E ρ i) + (∑ j : S, obmRevenue tie w E ρ j) := by
  classical
  have hU : ∑ i : B, obmUtility tie w E ρ i =
      ∑ e ∈ rankingEconRun tie w E ρ, (1 - rankPrice w e.2) := by
    simp_rw [obmUtility_def]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hR : ∑ j : S, obmRevenue tie w E ρ j =
      ∑ e ∈ rankingEconRun tie w E ρ, rankPrice w e.2 := by
    simp_rw [obmRevenue_def]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hU, hR, ← Finset.sum_add_distrib]; simp

/-- Expected size identity: expected matching size equals the sum of expected
buyer utilities and expected good revenues. -/
theorem rankingEconRun_integral_card_eq_sum_utility_add_revenue (tie : S → ℕ)
    (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) :
    ∫ w, ((rankingEconRun tie w E ρ).card : ℝ) ∂rankMeasure S =
      (∑ i : B, ∫ w, obmUtility tie w E ρ i ∂rankMeasure S) +
        (∑ j : S, ∫ w, obmRevenue tie w E ρ j ∂rankMeasure S) := by
  simp_rw [rankingEconRun_card_eq_sum_obmUtility_add_obmRevenue tie _ E ρ]
  rw [integral_add (integrable_finsetSum _ fun _ _ ↦ obmUtility_integrable tie E ρ _)
      (integrable_finsetSum _ fun _ _ ↦ obmRevenue_integrable tie E ρ _),
    integral_finsetSum _ (fun _ _ ↦ obmUtility_integrable tie E ρ _),
    integral_finsetSum _ (fun _ _ ↦ obmRevenue_integrable tie E ρ _)]

end UtilityAndRevenue

end Papers.arxiv_2107_10777

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, Kenneth Edwards,
   "Connections between two classes of generalized Fibonacci numbers squared and permanents of
   (0,1) Toeplitz matrices", arXiv:2107.02589, https://arxiv.org/abs/2107.02589, DOI:
   https://doi.org/10.1080/03081087.2022.2107979. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02589.AdjacentCombs

/-!
# Section 4 Interior Digraph Walks and Comb-Metatile Bijection

This module formalizes the Section 4 (`\label{s:II}`, *Tiling with `(1/2, 1/2; m+1)`- and
`(1/2, 1/2; m+2)`-combs where `m ≥ 1`*) interior-comb digraph walk automaton and the
comb-to-digraph-walk half of Lemma 4.3 of Michael A. Allen and Kenneth
Edwards, *Connections between two classes of generalized Fibonacci numbers squared and permanents
of (0,1) Toeplitz matrices* (`arXiv:2107.02589`,
`GenFibSqr_04.tex`), building on
`Papers.arxiv_2107_02589.AdjacentCombs`.

## Main declarations

* `IsValidSection4WalkFrom`, `isValidSection4WalkFrom_def`, `isValidSection4WalkFrom_nil`,
  `isValidSection4WalkFrom_cons_false`, `isValidSection4WalkFrom_cons_true`: state-indexed
  predicate for Section 4 interior digraph walks (`List Bool`) of remaining fence-tile length `n`.
* `IsValidSection4Walk`, `isValidSection4Walk_def`, `isValidSection4Walk_iff`: initial-node
  (`p = 0`) predicate for valid Section 4 interior digraph walks of fence-tile length `n`
  (`2 * n` half-cell comb slots).
* `mixedCombMetatileToWalkEquiv`: explicit bijection between length-`(n + 2 * m + 3)` mixed
  `(m + 1, m + 2)`-comb metatiles starting with `Cc` (`1 ≤ m`) and valid Section 4 digraph walks
  `IsValidSection4Walk m n`.
* `adjacentWalks_witness_one`: concrete `m = 1` non-vacuity checks at `n = 0` (`l = 5`) and
  `n = 1` (`l = 6`).

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`, Section 4):
* Interior-comb digraph automaton (lines 593–620, Fig. 4 `\label{f:mm+1-digraphs}`):
  `IsValidSection4WalkFrom`, `IsValidSection4Walk`.
* Lemma 4.3 (`\label{L:bijII}`, comb-to-digraph-walk half): `mixedCombMetatileToWalkEquiv`.

## Formalization Notes

None (the Section 4 OEIS A080013 note discrepancy and `2 * P_n^{\{-2,-1,2\}}` repair are
formalized downstream together with Theorem 4.4 and Identities 4.5–4.6).
-/

public section

namespace Papers.arxiv_2107_02589

open Finset

private lemma combCells_two_mem_mod {a k x : ℕ} (hx : x ∈ combCells 2 a k) :
    x % 2 = a % 2 ∧ a ≤ x ∧ x ≤ a + 2 * (k - 1) := by
  rcases mem_combCells_iff.mp hx with ⟨j, hj, rfl⟩
  have : j ≤ k - 1 := by omega
  exact ⟨by omega, by omega, by omega⟩

private lemma mem_parts_twoComb_succ_add_two {m l : ℕ} {T : Finpartition (Finset.range (2 * l))}
    (hT : IsTwoCombTiling (m + 1) (m + 2) l T) {I : Finset ℕ} (hI : I ∈ T.parts) :
    ∃ a k : ℕ, (k = m + 1 ∨ k = m + 2) ∧ I = combCells 2 a k := by
  rcases (isTwoCombTiling_iff.mp hT) I hI with ⟨a, rfl | rfl⟩
  · exact ⟨a, m + 1, Or.inl rfl, rfl⟩
  · exact ⟨a, m + 2, Or.inr rfl, rfl⟩

private noncomputable def partitionOfParts {N : ℕ} (P : Finset (Finset ℕ))
    (hbi : P.biUnion id = Finset.range N) (hdisj : (P : Set (Finset ℕ)).PairwiseDisjoint id)
    (hne : ∀ I ∈ P, I.Nonempty) : Finpartition (Finset.range N) :=
  Finpartition.ofExistsUnique P (fun I hI x hx ↦ hbi ▸ Finset.mem_biUnion.mpr ⟨I, hI, hx⟩)
    (fun x hx ↦ by
      rcases Finset.mem_biUnion.mp (hbi.symm ▸ hx) with ⟨I, hI, hxI⟩
      exact ⟨I, ⟨hI, hxI⟩, fun J ⟨hJ, hxJ⟩ ↦ by
        by_contra hneIJ; exact Finset.disjoint_left.mp (hdisj hJ hI hneIJ) hxJ hxI⟩)
    (fun h ↦ by rcases hne ∅ h with ⟨x, hx⟩; exact Finset.notMem_empty x hx)

private lemma parts_partitionOfParts {N : ℕ} (P : Finset (Finset ℕ))
    (hbi : P.biUnion id = Finset.range N) (hdisj : (P : Set (Finset ℕ)).PairwiseDisjoint id)
    (hne : ∀ I ∈ P, I.Nonempty) : (partitionOfParts P hbi hdisj hne).parts = P :=
  Finpartition.ofExistsUnique_parts _ _ _ _

private lemma pairwiseDisjoint_union_of {A B : Finset (Finset ℕ)}
    (hA : (A : Set (Finset ℕ)).PairwiseDisjoint id)
    (hB : (B : Set (Finset ℕ)).PairwiseDisjoint id)
    (hAB : Disjoint (A.biUnion id) (B.biUnion id)) :
    ((A ∪ B : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro X hX Y hY hne
  dsimp only [Function.onFun]
  simp only [Finset.mem_coe, Finset.mem_union] at hX hY
  rcases hX with hXA | hXB <;> rcases hY with hYA | hYB
  · exact hA hXA hYA hne
  · exact hAB.mono (Finset.subset_biUnion_of_mem id hXA) (Finset.subset_biUnion_of_mem id hYB)
  · exact (hAB.mono (Finset.subset_biUnion_of_mem id hYA)
      (Finset.subset_biUnion_of_mem id hXB)).symm
  · exact hB hXB hYB hne

/-! ### Digraph Walk Automaton and Comb-Metatile Bijection -/

/-- Auxiliary state-indexed predicate for valid Section 4 interior walks: `p` is the current
node index (`0 ≤ p ≤ m`) and `n` is the remaining fence-tile length (`List Bool`: `false` for
`c`/`f`, `true` for `C`/`F`). -/
@[expose] def IsValidSection4WalkFrom (m : ℕ) : ℕ → ℕ → List Bool → Prop
  | p, n, [] => p = 0 ∧ n = 0
  | p, n, false :: bs =>
    p < m ∧ p + 1 ≤ n ∧ IsValidSection4WalkFrom m (m - 1 - p) (n - (p + 1)) bs
  | p, n, true :: bs =>
    p ≤ m ∧ p + 1 ≤ n ∧ IsValidSection4WalkFrom m (m - p) (n - (p + 1)) bs

theorem isValidSection4WalkFrom_def (m p n : ℕ) (w : List Bool) :
    IsValidSection4WalkFrom m p n w = match w with
      | [] => p = 0 ∧ n = 0
      | false :: bs =>
        p < m ∧ p + 1 ≤ n ∧ IsValidSection4WalkFrom m (m - 1 - p) (n - (p + 1)) bs
      | true :: bs =>
        p ≤ m ∧ p + 1 ≤ n ∧ IsValidSection4WalkFrom m (m - p) (n - (p + 1)) bs := by
  cases w with
  | nil => rfl
  | cons b bs => cases b <;> rfl

@[simp]
theorem isValidSection4WalkFrom_nil (m p n : ℕ) :
    IsValidSection4WalkFrom m p n [] ↔ p = 0 ∧ n = 0 := Iff.rfl

@[simp]
theorem isValidSection4WalkFrom_cons_false (m p n : ℕ) (bs : List Bool) :
    IsValidSection4WalkFrom m p n (false :: bs) ↔
      p < m ∧ p + 1 ≤ n ∧ IsValidSection4WalkFrom m (m - 1 - p) (n - (p + 1)) bs := Iff.rfl

@[simp]
theorem isValidSection4WalkFrom_cons_true (m p n : ℕ) (bs : List Bool) :
    IsValidSection4WalkFrom m p n (true :: bs) ↔
      p ≤ m ∧ p + 1 ≤ n ∧ IsValidSection4WalkFrom m (m - p) (n - (p + 1)) bs := Iff.rfl

/-- Valid Section 4 interior walk predicate for `n`-board `{-2, m - 1, m}`-fence tilings and
length-`(n + 2 * m + 3)` mixed `(m + 1, m + 2)`-comb metatiles (`1 ≤ m`). -/
@[expose] def IsValidSection4Walk (m n : ℕ) (w : List Bool) : Prop :=
  IsValidSection4WalkFrom m 0 n w

theorem isValidSection4Walk_def (m n : ℕ) (w : List Bool) :
    IsValidSection4Walk m n w = IsValidSection4WalkFrom m 0 n w := rfl

@[simp, grind =]
theorem isValidSection4Walk_iff {m n : ℕ} {w : List Bool} :
    IsValidSection4Walk m n w ↔ IsValidSection4WalkFrom m 0 n w := Iff.rfl

private def walkCombSlots (m : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then m + 2 else m + 1) + walkCombSlots m bs

private lemma section4Walk_potential {m : ℕ} :
    ∀ {p n : ℕ} {w : List Bool}, p ≤ m → IsValidSection4WalkFrom m p n w →
      2 * n = walkCombSlots m w + p := by
  intro p n w hp hw
  induction w generalizing p n with
  | nil =>
    rcases (isValidSection4WalkFrom_nil m p n).mp hw with ⟨rfl, rfl⟩
    simp [walkCombSlots]
  | cons b bs ih =>
    cases b
    · rcases (isValidSection4WalkFrom_cons_false m p n bs).mp hw with ⟨hpm, hpn, hrest⟩
      have hih := ih (by omega) hrest
      simp only [walkCombSlots, Bool.false_eq_true, ↓reduceIte]
      omega
    · rcases (isValidSection4WalkFrom_cons_true m p n bs).mp hw with ⟨hpm, hpn, hrest⟩
      have hih := ih (by omega) hrest
      simp only [walkCombSlots, ↓reduceIte]
      omega

private def combExtra (p s : ℕ) : ℕ :=
  if s % 2 = 0 then p + 1 else p

private def combAdvance (p s : ℕ) : ℕ :=
  s + 2 * combExtra p s + 1

private noncomputable def combFrontier (p s : ℕ) : Finset ℕ :=
  Finset.range s ∪ combCells 2 (s + 1) (combExtra p s)

private lemma mem_combFrontier_iff {p s x : ℕ} :
    x ∈ combFrontier p s ↔
      x < s ∨ (x % 2 = (s + 1) % 2 ∧ s + 1 ≤ x ∧ x < s + 1 + 2 * combExtra p s) := by
  simp only [combFrontier, Finset.mem_union, Finset.mem_range, mem_combCells_iff]
  constructor
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro (h | ⟨hm, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(x - (s + 1)) / 2, by omega, by omega⟩

private lemma not_mem_combFrontier_self (p s : ℕ) : s ∉ combFrontier p s := by
  rw [mem_combFrontier_iff]; omega

private lemma card_combFrontier (p s : ℕ) : #(combFrontier p s) = s + combExtra p s := by
  have hdisj : Disjoint (Finset.range s) (combCells 2 (s + 1) (combExtra p s)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    have := combCells_two_mem_mod hx2
    omega
  rw [combFrontier, Finset.card_union_of_disjoint hdisj, Finset.card_range,
    card_combCells (by omega : 0 < 2)]

private lemma combFrontier_step {m p s : ℕ} (_hm : 1 ≤ m) (hp : p ≤ m) (b : Bool)
    (hb : b = false → p < m) :
    let k := if b then m + 2 else m + 1
    let p' := if b then m - p else m - 1 - p
    let s' := combAdvance p s
    Disjoint (combFrontier p s) (combCells 2 s k) ∧
      combFrontier p s ∪ combCells 2 s k = combFrontier p' s' ∧
      s < s' ∧ s' % 2 ≠ s % 2 := by
  intro k p' s'
  have hlt : combExtra p s < k := by
    cases b
    · have := hb rfl
      simp only [combExtra, k, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
    · simp only [combExtra, k, ↓reduceIte]; split_ifs <;> omega
  have hs'_mod : s' % 2 = (s + 1) % 2 := by simp only [s', combAdvance]; omega
  have he' : combExtra p' s' = k - 1 - combExtra p s := by
    cases b
    · have := hb rfl
      simp only [combExtra, hs'_mod, p', k, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
    · simp only [combExtra, hs'_mod, p', k, ↓reduceIte]; split_ifs <;> omega
  refine ⟨?_, ?_, by simp only [s', combAdvance]; omega, by omega⟩
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [mem_combFrontier_iff] at hx1; have := combCells_two_mem_mod hx2; omega
  · ext x
    simp only [Finset.mem_union, mem_combFrontier_iff, mem_combCells_iff]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · rcases h with h | ⟨hm, h1, h2⟩ <;> exact Or.inl (by simp only [s', combAdvance]; omega)
      · rcases Nat.lt_or_ge j (combExtra p s + 1) with hj1 | hj1
        · exact Or.inl (by simp only [s', combAdvance]; omega)
        · refine Or.inr ⟨by omega, by simp only [s', combAdvance]; omega, ?_⟩
          rw [he']; simp only [s', combAdvance]; omega
    · rintro (h | ⟨hm, h1, h2⟩)
      · rcases Nat.lt_or_ge x s with hx | hx
        · exact Or.inl (Or.inl hx)
        · by_cases hmod : x % 2 = s % 2
          · refine Or.inr ⟨(x - s) / 2, ?_, ?_⟩ <;> (simp only [s', combAdvance] at h; omega)
          · refine Or.inl (Or.inr ⟨by omega, by omega, ?_⟩)
            simp only [s', combAdvance] at h; omega
      · rw [he'] at h2
        refine Or.inr ⟨(x - s) / 2, ?_, ?_⟩ <;>
          (simp only [s', combAdvance, combExtra] at hlt hm h1 h2; split_ifs at hlt h2 <;> omega)

private noncomputable def combTilesAux (m s p : ℕ) : List Bool → Finset (Finset ℕ)
  | [] => ∅
  | b :: bs =>
    insert (combCells 2 s (if b then m + 2 else m + 1))
      (combTilesAux m (combAdvance p s) (if b then m - p else m - 1 - p) bs)

private def combEndPos (m s p : ℕ) : List Bool → ℕ
  | [] => s
  | b :: bs => combEndPos m (combAdvance p s) (if b then m - p else m - 1 - p) bs

private lemma combTilesAux_invariants {m : ℕ} (hm : 1 ≤ m) :
    ∀ (w : List Bool) {s p n : ℕ}, p ≤ m → IsValidSection4WalkFrom m p n w →
      (∀ I ∈ combTilesAux m s p w, ∃ a k, s ≤ a ∧ (k = m + 1 ∨ k = m + 2) ∧
        I = combCells 2 a k) ∧
      (combTilesAux m s p w : Set (Finset ℕ)).PairwiseDisjoint id ∧
      Disjoint (combFrontier p s) ((combTilesAux m s p w).biUnion id) ∧
      combFrontier p s ∪ (combTilesAux m s p w).biUnion id =
        combFrontier 0 (combEndPos m s p w) ∧
      combEndPos m s p w + combExtra 0 (combEndPos m s p w) =
        s + combExtra p s + walkCombSlots m w ∧
      s ≤ combEndPos m s p w := by
  intro w
  induction w with
  | nil =>
    intro s p n hp hw
    rcases (isValidSection4WalkFrom_nil m p n).mp hw with ⟨rfl, rfl⟩
    simp [combTilesAux, combEndPos, walkCombSlots]
  | cons b bs ih =>
    intro s p n hp hw
    have hb : b = false → p < m := fun h ↦ by
      subst h; exact (isValidSection4WalkFrom_cons_false m p n bs).mp hw |>.1
    have hp' : (if b then m - p else m - 1 - p) ≤ m := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hw' : IsValidSection4WalkFrom m (if b then m - p else m - 1 - p) (n - (p + 1)) bs := by
      cases b
      · exact (isValidSection4WalkFrom_cons_false m p n bs).mp hw |>.2.2
      · exact (isValidSection4WalkFrom_cons_true m p n bs).mp hw |>.2.2
    obtain ⟨hstep_disj, hstep_eq, hs_lt, _⟩ := combFrontier_step hm hp b hb
    obtain ⟨hmem, hpw, hdisj, heq, hsum, hle⟩ := ih hp' hw'
    let I₀ := combCells 2 s (if b then m + 2 else m + 1)
    have hI₀_disj : ∀ J ∈ combTilesAux m (combAdvance p s) (if b then m - p else m - 1 - p) bs,
        Disjoint I₀ J := by
      intro J hJ
      rcases hmem J hJ with ⟨a, k, ha, _, rfl⟩
      rw [Finset.disjoint_left]; intro x hxI hxJ
      have hx1 : x ∈ combFrontier (if b then m - p else m - 1 - p) (combAdvance p s) :=
        hstep_eq ▸ Finset.mem_union_right _ hxI
      exact Finset.disjoint_left.mp hdisj hx1 (Finset.mem_biUnion.mpr ⟨combCells 2 a k, hJ, hxJ⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ'
      · exact ⟨s, _, le_rfl, by cases b <;> simp, rfl⟩
      · rcases hmem J hJ' with ⟨a, k, ha, hk, rfl⟩
        exact ⟨a, k, le_trans (le_of_lt hs_lt) ha, hk, rfl⟩
    · rw [combTilesAux, Finset.coe_insert]
      exact Set.pairwiseDisjoint_insert.mpr ⟨hpw, fun J hJ _ ↦ hI₀_disj J hJ⟩
    · rw [combTilesAux, Finset.biUnion_insert, id_eq, Finset.disjoint_union_right]
      exact ⟨hstep_disj, hdisj.mono_left (hstep_eq ▸ Finset.subset_union_left)⟩
    · rw [combTilesAux, combEndPos, Finset.biUnion_insert, id_eq, ← Finset.union_assoc,
        hstep_eq, heq]
    · have hc_step : #(combFrontier p s ∪ I₀) = #(combFrontier p s) + #I₀ :=
        Finset.card_union_of_disjoint hstep_disj
      rw [hstep_eq, card_combFrontier, card_combFrontier, card_combCells (by omega)] at hc_step
      simp only [combEndPos, walkCombSlots]
      have : #I₀ = if b then m + 2 else m + 1 := card_combCells (by omega)
      omega
    · exact le_trans (le_of_lt hs_lt) hle

private noncomputable def walkToCombParts (m : ℕ) (w : List Bool) : Finset (Finset ℕ) :=
  let s_end := combEndPos m (2 * m + 3) 0 w
  let c_end := s_end + if s_end % 2 = 0 then 3 else 1
  {combCells 2 0 (m + 2), combCells 2 1 (m + 1),
      combCells 2 s_end (m + 2), combCells 2 c_end (m + 1)} ∪
    combTilesAux m (2 * m + 3) 0 w

private lemma combCells_two_init_union (m : ℕ) :
    combCells 2 0 (m + 2) ∪ combCells 2 1 (m + 1) = Finset.range (2 * m + 3) := by
  ext x
  simp only [Finset.mem_union, mem_combCells_iff, Finset.mem_range]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  · intro hx
    rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, by omega, by omega⟩
    · exact Or.inr ⟨k, by omega, by omega⟩

private lemma combFrontier_union_end_eq {m l s_end : ℕ} (hm : 1 ≤ m) (hl : 2 * m + 3 ≤ l)
    (hs_end : s_end = if s_end % 2 = 0 then 2 * l - 2 * m - 4 else 2 * l - 2 * m - 3) :
    let JC := combCells 2 s_end (m + 2)
    let Jc := combCells 2 (s_end + if s_end % 2 = 0 then 3 else 1) (m + 1)
    Disjoint (combFrontier 0 s_end) (JC ∪ Jc) ∧
      combFrontier 0 s_end ∪ (JC ∪ Jc) = Finset.range (2 * l) ∧
      2 * l - 2 ∈ JC ∪ Jc ∧ 2 * l - 1 ∈ JC ∪ Jc := by
  intro JC Jc
  rcases eq_or_ne (s_end % 2) 0 with hmod | hmod
  · have hse' : s_end = 2 * l - 2 * m - 4 := by
      conv_lhs => rw [hs_end]
      exact ite_eq_left hmod
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hxf hxe
      rw [mem_combFrontier_iff] at hxf
      rcases Finset.mem_union.mp hxe with hxC | hxc <;>
        rcases mem_combCells_iff.mp ‹_› with ⟨j, hj, rfl⟩ <;>
        simp only [combExtra, hmod, ↓reduceIte] at hxf ⊢ <;> omega
    · ext x
      simp only [Finset.mem_union, mem_combFrontier_iff, mem_combCells_iff, Finset.mem_range,
        combExtra, JC, Jc, hmod, ↓reduceIte]
      constructor
      · rintro ((h | ⟨_, _, h2⟩) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)) <;> omega
      · intro hx; by_cases hx_lt : x < s_end
        · exact Or.inl (Or.inl hx_lt)
        · by_cases hx1 : x = s_end + 1
          · exact Or.inl (Or.inr ⟨by omega, by omega, by omega⟩)
          · by_cases hxm : x % 2 = 0
            · exact Or.inr (Or.inl ⟨(x - s_end) / 2, by omega, by omega⟩)
            · exact Or.inr (Or.inr ⟨(x - (s_end + 3)) / 2, by omega, by omega⟩)
    · exact Finset.mem_union_left _ (mem_combCells_iff.mpr ⟨m + 1, by omega, by omega⟩)
    · exact Finset.mem_union_right _
        (mem_combCells_iff.mpr ⟨m, by omega, by simp only [hmod, ↓reduceIte]; omega⟩)
  · have hse' : s_end = 2 * l - 2 * m - 3 := by
      conv_lhs => rw [hs_end]
      exact ite_eq_right hmod
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hxf hxe
      rw [mem_combFrontier_iff] at hxf
      rcases Finset.mem_union.mp hxe with hxC | hxc <;>
        rcases mem_combCells_iff.mp ‹_› with ⟨j, hj, rfl⟩ <;>
        simp only [combExtra, hmod, ↓reduceIte] at hxf ⊢ <;> omega
    · ext x
      simp only [Finset.mem_union, mem_combFrontier_iff, mem_combCells_iff, Finset.mem_range,
        combExtra, JC, Jc, hmod, ↓reduceIte]
      constructor
      · rintro ((h | ⟨_, _, h2⟩) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)) <;> omega
      · intro hx; by_cases hx_lt : x < s_end
        · exact Or.inl (Or.inl hx_lt)
        · by_cases hxm : x % 2 = s_end % 2
          · exact Or.inr (Or.inl ⟨(x - s_end) / 2, by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨(x - (s_end + 1)) / 2, by omega, by omega⟩)
    · exact Finset.mem_union_right _
        (mem_combCells_iff.mpr ⟨m, by omega, by simp only [hmod, ↓reduceIte]; omega⟩)
    · exact Finset.mem_union_left _ (mem_combCells_iff.mpr ⟨m + 1, by omega, by omega⟩)

private lemma walkToCombParts_spec {m n : ℕ} (hm : 1 ≤ m) {w : List Bool}
    (hw : IsValidSection4Walk m n w) :
    let l := n + 2 * m + 3
    let P := walkToCombParts m w
    P.biUnion id = Finset.range (2 * l) ∧
      (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ I ∈ P, I.Nonempty := by
  intro l P
  let s_end := combEndPos m (2 * m + 3) 0 w
  let c_end := s_end + if s_end % 2 = 0 then 3 else 1
  let C₀ := combCells 2 0 (m + 2); let c₀ := combCells 2 1 (m + 1)
  let JC := combCells 2 s_end (m + 2); let Jc := combCells 2 c_end (m + 1)
  let M := combTilesAux m (2 * m + 3) 0 w
  obtain ⟨hmemM, hpwM, hdisjM, heqM, hsumM, _⟩ :=
    combTilesAux_invariants hm w (s := 2 * m + 3) (Nat.zero_le m) hw
  have hpot := section4Walk_potential (Nat.zero_le m) hw
  simp only [add_zero] at hpot
  have hfront0 : combFrontier 0 (2 * m + 3) = Finset.range (2 * m + 3) := by
    simp [combFrontier, combExtra]
  have hs_end_eq : s_end = if s_end % 2 = 0 then 2 * l - 2 * m - 4 else 2 * l - 2 * m - 3 := by
    dsimp only [s_end, l]; simp only [combExtra] at hsumM ⊢; split_ifs at hsumM ⊢ <;> omega
  have hc0_eq : C₀ ∪ c₀ = combFrontier 0 (2 * m + 3) :=
    (combCells_two_init_union m).trans hfront0.symm
  have hdisj_init : Disjoint C₀ c₀ := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have := combCells_two_mem_mod hx1; have := combCells_two_mem_mod hx2; omega
  have hdisj_end : Disjoint JC Jc := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have := combCells_two_mem_mod hx1; have := combCells_two_mem_mod hx2
    simp only [c_end] at *; split_ifs at * <;> omega
  obtain ⟨hdisj_front_end, hfull_end, _, _⟩ :=
    combFrontier_union_end_eq hm (l := l) (by omega) hs_end_eq
  have hbi_pair : ∀ A B : Finset ℕ, ({A, B} : Finset (Finset ℕ)).biUnion id = A ∪ B :=
    fun A B ↦ by ext; simp
  have hbi_quad : ∀ A B C D : Finset ℕ,
      ({A, B, C, D} : Finset (Finset ℕ)).biUnion id = (A ∪ B) ∪ (C ∪ D) :=
    fun A B C D ↦ by ext; simp
  have hbi : P.biUnion id = Finset.range (2 * l) := by
    dsimp only [P, walkToCombParts]
    rw [Finset.union_biUnion, hbi_quad, Finset.union_assoc (C₀ ∪ c₀),
      Finset.union_comm (JC ∪ Jc) (M.biUnion id), ← Finset.union_assoc (C₀ ∪ c₀),
      hc0_eq, heqM, hfull_end]
  have hpw_pair : ∀ {A B : Finset ℕ}, Disjoint A B →
      (({A, B} : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint id :=
    fun hAB X hX Y hY hne ↦ by
      dsimp [Function.onFun]
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
        first | exact (hne rfl).elim | exact hAB | exact hAB.symm
  have hpw_initM : (({C₀, c₀} ∪ M : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint id :=
    pairwiseDisjoint_union_of (hpw_pair hdisj_init) hpwM (by rw [hbi_pair, hc0_eq]; exact hdisjM)
  have hdisj_fe :
      Disjoint (({C₀, c₀} ∪ M).biUnion id) (({JC, Jc} : Finset (Finset ℕ)).biUnion id) := by
    rw [Finset.union_biUnion, hbi_pair, hbi_pair, hc0_eq, heqM]
    exact hdisj_front_end
  have hP_eq : P = ({C₀, c₀} ∪ M) ∪ {JC, Jc} := by
    ext X; simp only [P, walkToCombParts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨hbi, hP_eq ▸ pairwiseDisjoint_union_of hpw_initM (hpw_pair hdisj_end) hdisj_fe,
    fun I hI ↦ ?_⟩
  simp only [P, walkToCombParts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with (rfl | rfl | rfl | rfl) | hIM
  · exact combCells_nonempty (by omega)
  · exact combCells_nonempty (by omega)
  · exact combCells_nonempty (by omega)
  · exact combCells_nonempty (by omega)
  · rcases hmemM I hIM with ⟨_, k, _, hk, rfl⟩
    exact combCells_nonempty (by rcases hk with rfl | rfl <;> omega)

private noncomputable def walkToCombPartition {m n : ℕ} (hm : 1 ≤ m) {w : List Bool}
    (hw : IsValidSection4Walk m n w) :
    Finpartition (Finset.range (2 * (n + 2 * m + 3))) :=
  partitionOfParts (walkToCombParts m w)
    (walkToCombParts_spec hm hw).1 (walkToCombParts_spec hm hw).2.1 (walkToCombParts_spec hm hw).2.2

private lemma isMixedCombMetatile_walkToCombPartition {m n : ℕ} (hm : 1 ≤ m) {w : List Bool}
    (hw : IsValidSection4Walk m n w) :
    IsMixedCombMetatile (m + 1) (m + 2) (n + 2 * m + 3) (walkToCombPartition hm hw) ∧
      combCells 2 0 (m + 2) ∈ (walkToCombPartition hm hw).parts := by
  let T := walkToCombPartition hm hw
  have hparts : T.parts = walkToCombParts m w := parts_partitionOfParts _ _ _ _
  have hC0 : combCells 2 0 (m + 2) ∈ T.parts := by rw [hparts]; simp [walkToCombParts]
  have hc0 : combCells 2 1 (m + 1) ∈ T.parts := by rw [hparts]; simp [walkToCombParts]
  have hJC : combCells 2 (combEndPos m (2 * m + 3) 0 w) (m + 2) ∈ T.parts := by
    rw [hparts]; simp [walkToCombParts]
  obtain ⟨hmemM, _, _, _, _, _⟩ := combTilesAux_invariants hm w (s := 2 * m + 3) (Nat.zero_le m) hw
  have htwo : IsTwoCombTiling (m + 1) (m + 2) (n + 2 * m + 3) T := fun I hI ↦ by
    rw [hparts] at hI
    simp only [walkToCombParts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with (rfl | rfl | rfl | rfl) | hIM
    · exact ⟨0, Or.inr rfl⟩
    · exact ⟨1, Or.inl rfl⟩
    · exact ⟨_, Or.inr rfl⟩
    · exact ⟨_, Or.inl rfl⟩
    · rcases hmemM I hIM with ⟨a, k, _, rfl | rfl, rfl⟩
      · exact ⟨a, Or.inl rfl⟩
      · exact ⟨a, Or.inr rfl⟩
  have hnosplit : ∀ j : ℕ, ¬ IsSplittableAt T j := by
    intro j hj; rcases isSplittableAt_iff.mp hj with ⟨hj0, hjl, hsp⟩
    have hfront0 : ∀ x ∈ combFrontier 0 (2 * m + 3), x < 2 * j := by
      have hc0_lt : ∀ x ∈ combCells 2 0 (m + 2), x < 2 * j := by
        rcases hsp _ hC0 with hlt | hge
        · exact hlt
        · have := hge 0 (start_mem_combCells (by omega)); omega
      have h2m2 := hc0_lt (2 * m + 2) (mem_combCells_iff.mpr ⟨m + 1, by omega, by omega⟩)
      have hfront0_eq : combFrontier 0 (2 * m + 3) = Finset.range (2 * m + 3) := by
        simp [combFrontier, combExtra]
      intro x hx; rw [hfront0_eq, Finset.mem_range] at hx; omega
    have hwalk_lt : ∀ (w' : List Bool) {s p u : ℕ}, p ≤ m → IsValidSection4WalkFrom m p u w' →
        (∀ I ∈ combTilesAux m s p w', I ∈ T.parts) →
        (∀ x ∈ combFrontier p s, x < 2 * j) →
        ∀ x ∈ combFrontier 0 (combEndPos m s p w'), x < 2 * j := by
      intro w'; induction w' with
      | nil =>
        intro s p u hp hw' _ hfs
        rcases (isValidSection4WalkFrom_nil m p u).mp hw' with ⟨rfl, rfl⟩; exact hfs
      | cons b bs ih =>
        intro s p u hp hw' hsub hfs
        have hb : b = false → p < m := fun h ↦ by
          subst h; exact (isValidSection4WalkFrom_cons_false m p u bs).mp hw' |>.1
        have hs_lt : s < 2 * j := by
          by_contra hge
          have hle : 2 * j ≤ s := Nat.le_of_not_lt hge
          have hs_le : s ≤ 2 * j := by
            by_cases hs0 : s = 0
            · omega
            · have := hfs (s - 1) (mem_combFrontier_iff.mpr (Or.inl (by omega))); omega
          have hseq : s = 2 * j := le_antisymm hs_le hle
          have hex : 1 ≤ combExtra p s := by simp [combExtra, show s % 2 = 0 by omega]
          have := hfs (s + 1) (mem_combFrontier_iff.mpr (Or.inr ⟨rfl, le_rfl, by omega⟩)); omega
        have hI_lt : ∀ x ∈ combCells 2 s (if b then m + 2 else m + 1), x < 2 * j := by
          rcases hsp _ (hsub _ (Finset.mem_insert_self _ _)) with hlt | hge
          · exact hlt
          · have := hge s (start_mem_combCells (by split_ifs <;> omega)); omega
        obtain ⟨_, hstep_eq, _, _⟩ := combFrontier_step (s := s) hm hp b hb
        refine ih (by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
          (by cases b <;> exact hw'.2.2) (fun I hI ↦ hsub I (Finset.mem_insert_of_mem hI)) ?_
        intro x hx; rw [← hstep_eq, Finset.mem_union] at hx
        exact hx.elim (hfs x) (hI_lt x)
    have hhend := hwalk_lt w (Nat.zero_le m) hw
      (fun I hI ↦ by rw [hparts]; exact Finset.mem_union_right _ hI) hfront0
    let s_end := combEndPos m (2 * m + 3) 0 w
    have hpot := section4Walk_potential (Nat.zero_le m) hw
    simp only [add_zero] at hpot
    obtain ⟨_, _, _, _, hsumM, hs_le⟩ :=
      combTilesAux_invariants hm w (s := 2 * m + 3) (Nat.zero_le m) hw
    have hs_end_pos : 1 ≤ s_end := by dsimp only [s_end]; omega
    have hs_end_lt : s_end < 2 * j := by
      have hs_le' : s_end ≤ 2 * j := by
        have := hhend (s_end - 1) (mem_combFrontier_iff.mpr (Or.inl (by omega))); omega
      by_cases hmod : s_end % 2 = 0
      · have hs1_mem : s_end + 1 ∈ combFrontier 0 (combEndPos m (2 * m + 3) 0 w) := by
          change s_end + 1 ∈ combFrontier 0 s_end
          rw [mem_combFrontier_iff]; right
          refine ⟨rfl, le_rfl, ?_⟩
          simp only [combExtra, hmod, ↓reduceIte]; omega
        have := hhend (s_end + 1) hs1_mem
        omega
      · omega
    have hJC_lt : ∀ x ∈ combCells 2 s_end (m + 2), x < 2 * j := by
      rcases hsp _ hJC with hlt | hge
      · exact hlt
      · have := hge s_end (start_mem_combCells (by omega)); omega
    have hmax := hJC_lt (s_end + 2 * (m + 1)) (mem_combCells_iff.mpr ⟨m + 1, by omega, by omega⟩)
    simp only [combExtra] at hsumM; split_ifs at hsumM <;> omega
  refine ⟨isMixedCombMetatile_iff.mpr ⟨isCombMetatile_iff.mpr ⟨by omega, htwo, hnosplit⟩,
    ⟨_, hc0, 1, rfl⟩, ⟨_, hC0, 0, rfl⟩⟩, hC0⟩

private noncomputable def combPeelAux (m s p : ℕ) (R : Finset (Finset ℕ)) : List Bool :=
  if combCells 2 s (m + 2) ∈ R then
    true :: combPeelAux m (combAdvance p s) (m - p) (R.erase (combCells 2 s (m + 2)))
  else if combCells 2 s (m + 1) ∈ R then
    false :: combPeelAux m (combAdvance p s) (m - 1 - p) (R.erase (combCells 2 s (m + 1)))
  else []
termination_by R.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem ‹_›
  · exact Finset.card_erase_lt_of_mem ‹_›

private lemma combPeelAux_combTilesAux {m : ℕ} (hm : 1 ≤ m) :
    ∀ (w : List Bool) {s p n : ℕ}, p ≤ m → IsValidSection4WalkFrom m p n w →
      combPeelAux m s p (combTilesAux m s p w) = w := by
  intro w
  induction w with
  | nil =>
    intro s p n _ hw
    simp [combTilesAux, combPeelAux]
  | cons b bs ih =>
    intro s p n hp hw
    have hb : b = false → p < m := fun h ↦ by
      subst h; exact (isValidSection4WalkFrom_cons_false m p n bs).mp hw |>.1
    have hp' : (if b then m - p else m - 1 - p) ≤ m := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hw' : IsValidSection4WalkFrom m (if b then m - p else m - 1 - p) (n - (p + 1)) bs := by
      cases b
      · exact (isValidSection4WalkFrom_cons_false m p n bs).mp hw |>.2.2
      · exact (isValidSection4WalkFrom_cons_true m p n bs).mp hw |>.2.2
    obtain ⟨_, _, hs_lt, _⟩ := combFrontier_step (s := s) hm hp b hb
    obtain ⟨hmem, _, _, _, _, _⟩ := combTilesAux_invariants hm bs hp' hw'
    have hnot_ge : ∀ k, 0 < k →
        combCells 2 s k ∉ combTilesAux m (combAdvance p s)
          (if b then m - p else m - 1 - p) bs := by
      intro k hk hmem'
      rcases hmem _ hmem' with ⟨a, k', ha, hk', heq⟩
      have := (combCells_inj (by omega) hk (by rcases hk' with rfl | rfl <;> omega) heq).1
      omega
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp' hw' hnot_ge
      have hnotC : combCells 2 s (m + 2) ∉ combTilesAux m s p (false :: bs) := by
        simp only [combTilesAux, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, not_or]
        exact ⟨fun heq ↦ by have := (combCells_inj (by omega) (by omega) (by omega) heq).2; omega,
          hnot_ge (m + 2) (by omega)⟩
      have hc_mem : combCells 2 s (m + 1) ∈ combTilesAux m s p (false :: bs) := by
        simp [combTilesAux]
      rw [combPeelAux, ite_eq_right hnotC, ite_eq_left hc_mem]
      have herase : (combTilesAux m s p (false :: bs)).erase (combCells 2 s (m + 1)) =
          combTilesAux m (combAdvance p s) (m - 1 - p) bs := by
        simp only [combTilesAux, Bool.false_eq_true, ↓reduceIte]
        exact Finset.erase_insert (hnot_ge (m + 1) (by omega))
      rw [herase, ih hp' hw']
    · simp only [↓reduceIte] at hp' hw' hnot_ge
      have hC_mem : combCells 2 s (m + 2) ∈ combTilesAux m s p (true :: bs) := by
        simp [combTilesAux]
      rw [combPeelAux, ite_eq_left hC_mem]
      have herase : (combTilesAux m s p (true :: bs)).erase (combCells 2 s (m + 2)) =
          combTilesAux m (combAdvance p s) (m - p) bs := by
        simp only [combTilesAux, ↓reduceIte]
        exact Finset.erase_insert (hnot_ge (m + 2) (by omega))
      rw [herase, ih hp' hw']

private lemma combPeelAux_of_parts {m n s_end : ℕ} (hm : 1 ≤ m)
    {T : Finpartition (Finset.range (2 * (n + 2 * m + 3)))}
    (hT : IsMixedCombMetatile (m + 1) (m + 2) (n + 2 * m + 3) T)
    (hs_end : s_end = if s_end % 2 = 0 then 2 * (n + 2 * m + 3) - 2 * m - 4 else
      2 * (n + 2 * m + 3) - 2 * m - 3)
    {JC Jc : Finset ℕ} (hJC_eq : JC = combCells 2 s_end (m + 2))
    (hJc_eq : Jc = combCells 2 (s_end + if s_end % 2 = 0 then 3 else 1) (m + 1)) :
    ∀ (k : ℕ) (R : Finset (Finset ℕ)) (s p u : ℕ),
      R.card = k → R ⊆ T.parts → p ≤ m → s ≤ s_end →
      s_end + combExtra 0 s_end + p = s + combExtra p s + 2 * u →
      (∀ I ∈ R, ∃ a q, s ≤ a ∧ (q = m + 1 ∨ q = m + 2) ∧ I = combCells 2 a q) →
      Disjoint (combFrontier p s) (R.biUnion id) →
      combFrontier p s ∪ R.biUnion id = combFrontier 0 s_end →
      (∀ J ∈ T.parts, J ⊆ combFrontier p s ∨ J ∈ R ∨ J = JC ∨ J = Jc) →
      IsValidSection4WalkFrom m p u (combPeelAux m s p R) ∧
        combTilesAux m s p (combPeelAux m s p R) = R ∧
        combEndPos m s p (combPeelAux m s p R) = s_end := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro R s p u hk hRsub hp hle_s hsum hparts hdisj hcov hTsplit
    by_cases hR : R = ∅
    · subst hR
      rw [Finset.biUnion_empty, Finset.union_empty] at hcov
      have hs_eq : s = s_end := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact not_mem_combFrontier_self p s (hcov ▸ mem_combFrontier_iff.mpr (Or.inl hlt))
        · exact not_mem_combFrontier_self 0 s_end
            (hcov.symm ▸ mem_combFrontier_iff.mpr (Or.inl hgt))
      subst hs_eq
      have hp0 : p = 0 := by
        have hc := congrArg Finset.card hcov
        rw [card_combFrontier, card_combFrontier] at hc
        simp only [combExtra] at hc
        split_ifs at hc <;> omega
      subst hp0
      have hu0 : u = 0 := by omega
      subst hu0
      have hnC : combCells 2 s (m + 2) ∉ (∅ : Finset (Finset ℕ)) := Finset.notMem_empty _
      have hnc : combCells 2 s (m + 1) ∉ (∅ : Finset (Finset ℕ)) := Finset.notMem_empty _
      rw [combPeelAux, ite_eq_right hnC, ite_eq_right hnc]
      simp [combTilesAux, combEndPos]
    · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
      have hs_lt : s < s_end := by
        rcases eq_or_lt_of_le hle_s with rfl | hlt
        · exfalso
          rcases hRne with ⟨I, hI⟩
          rcases hparts I hI with ⟨a, q, hsa, hq, rfl⟩
          have ha_mem : a ∈ combCells 2 a q :=
            start_mem_combCells (by rcases hq with rfl | rfl <;> omega)
          have ha_se : a ∈ combFrontier 0 s :=
            hcov ▸ Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨combCells 2 a q, hI, ha_mem⟩)
          have ha_p : a ∈ combFrontier p s := by
            have hex_le : combExtra 0 s ≤ combExtra p s := by
              simp only [combExtra]; split_ifs <;> omega
            rw [mem_combFrontier_iff] at ha_se ⊢
            rcases ha_se with h | ⟨hm1, h1, h2⟩
            · exact Or.inl h
            · exact Or.inr ⟨hm1, h1, lt_of_lt_of_le h2 (by omega)⟩
          exact Finset.disjoint_left.mp hdisj ha_p
            (Finset.mem_biUnion.mpr ⟨combCells 2 a q, hI, ha_mem⟩)
        · exact hlt
      have hs_cov : s ∈ R.biUnion id :=
        (Finset.mem_union.mp (hcov ▸ mem_combFrontier_iff.mpr (Or.inl hs_lt))).resolve_left
          (not_mem_combFrontier_self p s)
      rcases Finset.mem_biUnion.mp hs_cov with ⟨I, hIR, hsI⟩
      rcases hparts I hIR with ⟨a, q, hsa, hq, rfl⟩
      have ha_eq : a = s := by have := combCells_two_mem_mod hsI; omega
      subst a
      have hstep : ∀ (b : Bool), (b = true → q = m + 2) → (b = false → q = m + 1) →
          (b = false → p < m) →
          let p' := if b then m - p else m - 1 - p
          let s' := combAdvance p s
          let R' := R.erase (combCells 2 s q)
          IsValidSection4WalkFrom m p u (b :: combPeelAux m s' p' R') ∧
            combTilesAux m s p (b :: combPeelAux m s' p' R') = R ∧
            combEndPos m s p (b :: combPeelAux m s' p' R') = s_end := by
        intro b hbT hbF hbm p' s' R'
        have hqpos : 0 < q := by cases hq <;> omega
        have hq_eq : q = if b then m + 2 else m + 1 := by cases b <;> [exact hbF rfl; exact hbT rfl]
        have hp' : p' ≤ m := by
          cases b <;> simp only [p', Bool.false_eq_true, ↓reduceIte] <;> omega
        have hR'_card : R'.card < k := by rw [← hk]; exact Finset.card_erase_lt_of_mem hIR
        have hstep_f := combFrontier_step (s := s) hm hp b hbm
        rw [← hq_eq] at hstep_f
        obtain ⟨hstep_disj, hstep_eq, hs'_gt, _⟩ := hstep_f
        have hdisj' : Disjoint (combFrontier p' s') (R'.biUnion id) := by
          rw [← hstep_eq, Finset.disjoint_union_left]
          refine ⟨hdisj.mono_right
            (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)), ?_⟩
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_biUnion.mp hx2 with ⟨J, hJ, hxJ⟩
          rcases Finset.mem_erase.mp hJ with ⟨hJne, hJR⟩
          exact Finset.disjoint_left.mp (T.disjoint (hRsub hIR) (hRsub hJR) hJne.symm) hx1 hxJ
        have hcov' : combFrontier p' s' ∪ R'.biUnion id = combFrontier 0 s_end := by
          have hRu : combCells 2 s q ∪ R'.biUnion id = R.biUnion id := by
            simpa only [R', id_eq] using
              (Finset.biUnion_insert (s := R') (t := id) (a := combCells 2 s q)).symm.trans
                (by rw [Finset.insert_erase hIR])
          rw [← hstep_eq, Finset.union_assoc, hRu, hcov]
        have hle_s' : s' ≤ s_end := by
          by_contra hlt'
          exact not_mem_combFrontier_self 0 s_end
            (hcov' ▸ Finset.mem_union_left _
              (mem_combFrontier_iff.mpr (Or.inl (Nat.lt_of_not_le hlt'))))
        have hparts' : ∀ J ∈ R', ∃ a' q', s' ≤ a' ∧ (q' = m + 1 ∨ q' = m + 2) ∧
            J = combCells 2 a' q' := by
          intro J hJ
          rcases hparts J (Finset.erase_subset _ _ hJ) with ⟨a', q', _, hq', rfl⟩
          refine ⟨a', q', ?_, hq', rfl⟩
          by_contra hlt'
          exact Finset.disjoint_left.mp hdisj'
            (mem_combFrontier_iff.mpr (Or.inl (Nat.lt_of_not_le hlt')))
            (Finset.mem_biUnion.mpr
              ⟨combCells 2 a' q', hJ, start_mem_combCells (by cases hq' <;> omega)⟩)
        have hcard_f : s' + combExtra p' s' = s + combExtra p s + q := by
          have hc := congrArg Finset.card hstep_eq
          rw [Finset.card_union_of_disjoint hstep_disj, card_combFrontier, card_combFrontier,
            card_combCells (by omega)] at hc
          exact hc.symm
        have hle_sum : s' + combExtra p' s' ≤ s_end + combExtra 0 s_end := by
          have hc := Finset.card_le_card (hcov' ▸ Finset.subset_union_left :
            combFrontier p' s' ⊆ combFrontier 0 s_end)
          rwa [card_combFrontier, card_combFrontier] at hc
        have hpu : p + 1 ≤ u := by
          cases b <;> [have := hbm rfl; skip] <;>
            simp only [Bool.false_eq_true, ↓reduceIte] at hq_eq <;> omega
        have hsum' : s_end + combExtra 0 s_end + p' = s' + combExtra p' s' + 2 * (u - (p + 1)) := by
          obtain ⟨u', hu'⟩ := Nat.exists_eq_add_of_le' hpu
          rw [hu', Nat.add_sub_cancel]
          rw [hu'] at hsum
          rw [hq_eq] at hcard_f
          cases b
          · have := hbm rfl
            dsimp only [p'] at hcard_f ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hcard_f ⊢
            omega
          · dsimp only [p'] at hcard_f ⊢
            simp only [↓reduceIte] at hcard_f ⊢
            omega
        have hTsplit' : ∀ J ∈ T.parts, J ⊆ combFrontier p' s' ∨ J ∈ R' ∨ J = JC ∨ J = Jc := by
          intro J hJ
          rcases hTsplit J hJ with h1 | h2 | rfl | rfl
          · exact Or.inl (h1.trans (hstep_eq ▸ Finset.subset_union_left))
          · by_cases hJI : J = combCells 2 s q
            · exact Or.inl (hJI ▸ (hstep_eq ▸ Finset.subset_union_right))
            · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hJI, h2⟩))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        obtain ⟨hw', htiles', hend'⟩ := ih R'.card hR'_card R' s' p' (u - (p + 1)) rfl
          ((Finset.erase_subset _ _).trans hRsub) hp' hle_s' hsum' hparts' hdisj' hcov' hTsplit'
        refine ⟨?_, ?_, ?_⟩
        · cases b
          · exact (isValidSection4WalkFrom_cons_false m p u _).mpr ⟨hbm rfl, hpu, hw'⟩
          · exact (isValidSection4WalkFrom_cons_true m p u _).mpr ⟨hp, hpu, hw'⟩
        · simp only [combTilesAux, ← hq_eq]; rw [htiles']; exact Finset.insert_erase hIR
        · simpa [combEndPos] using hend'
      rcases hq with rfl | rfl
      · have hpm : p < m := by
          by_contra hge
          have hpeq : p = m := le_antisymm hp (Nat.le_of_not_lt hge)
          subst p
          let S_cut := s + 2 * m + if s % 2 = 0 then 2 else 1
          have hcut_eq : combFrontier m s ∪ combCells 2 s (m + 1) = Finset.range S_cut := by
            ext x; simp only [Finset.mem_union, mem_combFrontier_iff, mem_combCells_iff,
              Finset.mem_range, combExtra, S_cut]
            constructor
            · rintro ((h | ⟨hm1, h1, h2⟩) | ⟨j, hj, rfl⟩) <;> split_ifs at * <;> omega
            · intro hx; rcases Nat.lt_or_ge x s with hx1 | hx1
              · exact Or.inl (Or.inl hx1)
              · by_cases hxm : x % 2 = s % 2
                · exact Or.inr ⟨(x - s) / 2, by split_ifs at hx <;> omega, by omega⟩
                · exact Or.inl (Or.inr ⟨by omega, by omega, by split_ifs at hx ⊢ <;> omega⟩)
          have hcut_sub : Finset.range S_cut ⊆ combFrontier 0 s_end := by
            rw [← hcut_eq, ← hcov]
            exact Finset.union_subset Finset.subset_union_left
              ((Finset.subset_biUnion_of_mem id hIR).trans Finset.subset_union_right)
          have hcut_le : S_cut ≤ s_end := by
            by_contra hlt'
            exact not_mem_combFrontier_self 0 s_end
              (hcut_sub (Finset.mem_range.mpr (Nat.lt_of_not_le hlt')))
          have hS2 : 2 * (S_cut / 2) = S_cut := by dsimp only [S_cut]; split_ifs <;> omega
          have hse_ub : s_end ≤ 2 * (n + 2 * m + 3) - 2 * m - 3 := by
            conv_lhs => rw [hs_end]
            split_ifs <;> omega
          have hS_pos : 0 < S_cut / 2 := by dsimp only [S_cut]; split_ifs <;> omega
          have hS_lt : S_cut / 2 < n + 2 * m + 3 := by rw [← hS2] at hcut_le; omega
          have hnosplit := (isMixedCombMetatile_iff.mp hT).1.2.2 (S_cut / 2)
          refine hnosplit (isSplittableAt_iff.mpr ⟨hS_pos, hS_lt, fun J hJ ↦ ?_⟩)
          rcases hTsplit J hJ with h1 | h2 | rfl | rfl
          · exact Or.inl fun x hx ↦ Finset.mem_range.mp
              (hS2.symm ▸ (hcut_eq ▸ Finset.mem_union_left _ (h1 hx)))
          · by_cases hJI : J = combCells 2 s (m + 1)
            · exact Or.inl fun x hx ↦ Finset.mem_range.mp
                (hS2.symm ▸ (hcut_eq ▸ Finset.mem_union_right _ (hJI ▸ hx)))
            · refine Or.inr fun x hx ↦ ?_
              have hdisj_J : Disjoint J (Finset.range S_cut) := by
                rw [← hcut_eq, Finset.disjoint_union_right]
                exact ⟨hdisj.symm.mono_left (Finset.subset_biUnion_of_mem id h2),
                  T.disjoint hJ (hRsub hIR) hJI⟩
              have hnot := Finset.disjoint_left.mp hdisj_J hx
              rw [Finset.mem_range] at hnot; omega
          · refine Or.inr fun x hx ↦ ?_
            have := combCells_two_mem_mod (hJC_eq ▸ hx); omega
          · refine Or.inr fun x hx ↦ ?_
            have := combCells_two_mem_mod (hJc_eq ▸ hx)
            split_ifs at this <;> omega
        have hnC : combCells 2 s (m + 2) ∉ R := fun hC ↦ by
          have heq := T.eq_of_mem_parts (hRsub hIR) (hRsub hC) (start_mem_combCells (by omega))
            (start_mem_combCells (by omega))
          have := (combCells_inj (by omega) (by omega) (by omega) heq).2; omega
        rw [combPeelAux, ite_eq_right hnC, ite_eq_left hIR]
        exact hstep false (fun h ↦ by cases h) (fun _ ↦ rfl) (fun _ ↦ hpm)
      · rw [combPeelAux, ite_eq_left hIR]
        exact hstep true (fun _ ↦ rfl) (fun h ↦ by cases h) (fun h ↦ by cases h)

private noncomputable def interiorCombParts (m l : ℕ)
    (T : Finpartition (Finset.range (2 * l))) : Finset (Finset ℕ) :=
  T.parts.filter fun I ↦ (∀ x ∈ I, 2 * m + 3 ≤ x) ∧ 2 * l - 2 ∉ I ∧ 2 * l - 1 ∉ I

private lemma interiorCombParts_walkToCombPartition {m n : ℕ} (hm : 1 ≤ m) {w : List Bool}
    (hw : IsValidSection4Walk m n w) :
    interiorCombParts m (n + 2 * m + 3) (walkToCombPartition hm hw) =
      combTilesAux m (2 * m + 3) 0 w := by
  let l := n + 2 * m + 3; let s_end := combEndPos m (2 * m + 3) 0 w
  let c_end := s_end + if s_end % 2 = 0 then 3 else 1
  obtain ⟨hmemM, _, hdisjM, heqM, hsumM, _⟩ :=
    combTilesAux_invariants hm w (s := 2 * m + 3) (Nat.zero_le m) hw
  have hpot := section4Walk_potential (Nat.zero_le m) hw; simp only [add_zero] at hpot
  have hs_end_eq : s_end = if s_end % 2 = 0 then 2 * l - 2 * m - 4 else 2 * l - 2 * m - 3 := by
    dsimp only [s_end, l]; simp only [combExtra] at hsumM ⊢; split_ifs at hsumM ⊢ <;> omega
  ext I
  dsimp only [interiorCombParts, walkToCombPartition]
  rw [Finset.mem_filter, parts_partitionOfParts, walkToCombParts]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl | rfl | rfl | rfl) | hIM, hge, h2, h1⟩
    · exfalso; have := hge 0 (start_mem_combCells (by omega)); omega
    · exfalso; have := hge 1 (start_mem_combCells (by omega)); omega
    · exfalso; rcases eq_or_ne (s_end % 2) 0 with hmod | hmod
      · change 2 * l - 2 ∉ combCells 2 s_end (m + 2) at h2
        rw [hs_end_eq, ite_eq_left hmod] at h2
        exact h2 (mem_combCells_iff.mpr ⟨m + 1, by omega, by omega⟩)
      · change 2 * l - 1 ∉ combCells 2 s_end (m + 2) at h1
        rw [hs_end_eq, ite_eq_right hmod] at h1
        exact h1 (mem_combCells_iff.mpr ⟨m + 1, by omega, by omega⟩)
    · exfalso; rcases eq_or_ne (s_end % 2) 0 with hmod | hmod
      · change 2 * l - 1 ∉ combCells 2 (s_end + if s_end % 2 = 0 then 3 else 1) (m + 1) at h1
        rw [ite_eq_left hmod, hs_end_eq, ite_eq_left hmod] at h1
        exact h1 (mem_combCells_iff.mpr ⟨m, by omega, by omega⟩)
      · change 2 * l - 2 ∉ combCells 2 (s_end + if s_end % 2 = 0 then 3 else 1) (m + 1) at h2
        rw [ite_eq_right hmod, hs_end_eq, ite_eq_right hmod] at h2
        exact h2 (mem_combCells_iff.mpr ⟨m, by omega, by omega⟩)
    · exact hIM
  · intro hIM
    refine ⟨Or.inr hIM, ?_, ?_, ?_⟩
    · intro x hx; rcases hmemM I hIM with ⟨a, k, ha, _, rfl⟩
      have := combCells_two_mem_mod hx; omega
    · intro h2
      have h2f : 2 * l - 2 ∈ combFrontier 0 s_end :=
        heqM ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨I, hIM, h2⟩)
      rw [mem_combFrontier_iff] at h2f; simp only [combExtra] at h2f
      split_ifs at h2f with hmod
      · rw [hs_end_eq, ite_eq_left hmod] at h2f; omega
      · rw [hs_end_eq, ite_eq_right hmod] at h2f; omega
    · intro h1
      have h1f : 2 * l - 1 ∈ combFrontier 0 s_end :=
        heqM ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨I, hIM, h1⟩)
      rw [mem_combFrontier_iff] at h1f; simp only [combExtra] at h1f
      split_ifs at h1f with hmod
      · rw [hs_end_eq, ite_eq_left hmod] at h1f; omega
      · rw [hs_end_eq, ite_eq_right hmod] at h1f; omega

private lemma mixedCombMetatile_peel_spec {m n : ℕ} (hm : 1 ≤ m)
    {T : Finpartition (Finset.range (2 * (n + 2 * m + 3)))}
    (hT : IsMixedCombMetatile (m + 1) (m + 2) (n + 2 * m + 3) T)
    (hC0 : combCells 2 0 (m + 2) ∈ T.parts) :
    let w := combPeelAux m (2 * m + 3) 0 (interiorCombParts m (n + 2 * m + 3) T)
    IsValidSection4Walk m n w ∧ walkToCombParts m w = T.parts := by
  let l := n + 2 * m + 3; let C₀ := combCells 2 0 (m + 2); let c₀ := combCells 2 1 (m + 1)
  rcases mixedCombMetatile_succ_add_two_start_end hm hT with ⟨_, hstart, hend⟩
  have hc0 : c₀ ∈ T.parts := by
    rcases hstart with ⟨_, hc⟩ | ⟨hc0', _⟩
    · exact hc
    · exfalso; have := (combCells_inj (by omega) (by omega) (by omega)
        (T.eq_of_mem_parts hC0 hc0' (start_mem_combCells (by omega))
          (start_mem_combCells (by omega)))).2; omega
  let s_end := if combCells 2 (2 * l - 2 * m - 4) (m + 2) ∈ T.parts then
    2 * l - 2 * m - 4 else 2 * l - 2 * m - 3
  let JC := combCells 2 s_end (m + 2)
  let Jc := combCells 2 (s_end + if s_end % 2 = 0 then 3 else 1) (m + 1)
  have hs_end_eq : s_end = if s_end % 2 = 0 then 2 * l - 2 * m - 4 else 2 * l - 2 * m - 3 := by
    dsimp only [s_end]; split_ifs <;> omega
  have hJCc : JC ∈ T.parts ∧ Jc ∈ T.parts := by
    rcases hend with ⟨hC, hc⟩ | ⟨hC, hc⟩
    · have hse : s_end = 2 * l - 2 * m - 4 := ite_eq_left hC
      refine ⟨by change combCells 2 s_end (m + 2) ∈ T.parts; rw [hse]; exact hC, ?_⟩
      change combCells 2 (s_end + if s_end % 2 = 0 then 3 else 1) (m + 1) ∈ T.parts
      rw [hse, ite_eq_left (by omega), show 2 * l - 2 * m - 4 + 3 = 2 * l - 2 * m - 1 by omega]
      exact hc
    · by_cases hC' : combCells 2 (2 * l - 2 * m - 4) (m + 2) ∈ T.parts
      · exfalso
        have h2e : 2 * l - 2 ∈ combCells 2 (2 * l - 2 * m - 4) (m + 2) :=
          mem_combCells_iff.mpr ⟨m + 1, by omega, by omega⟩
        have h2o : 2 * l - 2 ∈ combCells 2 (2 * l - 2 * m - 2) (m + 1) :=
          mem_combCells_iff.mpr ⟨m, by omega, by omega⟩
        have := (combCells_inj (by omega) (by omega) (by omega)
          (T.eq_of_mem_parts hC' hc h2e h2o)).2; omega
      · have hse : s_end = 2 * l - 2 * m - 3 := ite_eq_right hC'
        refine ⟨by change combCells 2 s_end (m + 2) ∈ T.parts; rw [hse]; exact hC, ?_⟩
        change combCells 2 (s_end + if s_end % 2 = 0 then 3 else 1) (m + 1) ∈ T.parts
        rw [hse, ite_eq_right (by omega), show 2 * l - 2 * m - 3 + 1 = 2 * l - 2 * m - 2 by omega]
        exact hc
  rcases hJCc with ⟨hJC, hJc⟩
  have hc0_range : C₀ ∪ c₀ = Finset.range (2 * m + 3) := combCells_two_init_union m
  have hfront0 : combFrontier 0 (2 * m + 3) = Finset.range (2 * m + 3) := by
    simp [combFrontier, combExtra]
  have hs_end_ge : 2 * m + 3 ≤ s_end := by
    have hne0 : JC ≠ C₀ := fun h ↦ by
      have := (combCells_inj (by omega) (by omega) (by omega) h).1
      dsimp only [s_end] at this; split_ifs at this <;> omega
    have hne1 : JC ≠ c₀ := fun h ↦ by
      have := (combCells_inj (by omega) (by omega) (by omega) h).2; omega
    have hnot : s_end ∉ Finset.range (2 * m + 3) := by
      rw [← hc0_range, Finset.mem_union, not_or]
      exact ⟨Finset.disjoint_left.mp (T.disjoint hJC hC0 hne0) (start_mem_combCells (by omega)),
        Finset.disjoint_left.mp (T.disjoint hJC hc0 hne1) (start_mem_combCells (by omega))⟩
    rw [Finset.mem_range] at hnot; omega
  obtain ⟨hdisj_end_f, hfull_end_f, h2l2, h2l1⟩ :=
    combFrontier_union_end_eq hm (l := l) (by omega) hs_end_eq
  let R₀ := interiorCombParts m l T
  have hR₀_sub : R₀ ⊆ T.parts := Finset.filter_subset _ _
  have hparts₀ : ∀ I ∈ R₀, ∃ a q, 2 * m + 3 ≤ a ∧ (q = m + 1 ∨ q = m + 2) ∧
      I = combCells 2 a q := fun I hI ↦ by
    rcases Finset.mem_filter.mp hI with ⟨hIT, hge, _, _⟩
    rcases mem_parts_twoComb_succ_add_two (isMixedCombMetatile_iff.mp hT).1.2.1 hIT with
      ⟨a, q, hq, rfl⟩
    exact ⟨a, q, hge a (start_mem_combCells (by rcases hq with rfl | rfl <;> omega)), hq, rfl⟩
  have hdisj₀ : Disjoint (combFrontier 0 (2 * m + 3)) (R₀.biUnion id) := by
    rw [hfront0, Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_range] at hx1
    rcases Finset.mem_biUnion.mp hx2 with ⟨I, hI, hxI⟩
    have := (Finset.mem_filter.mp hI).2.1 x hxI; omega
  have hTsplit₀ : ∀ J ∈ T.parts,
      J ⊆ combFrontier 0 (2 * m + 3) ∨ J ∈ R₀ ∨ J = JC ∨ J = Jc := by
    intro J hJ
    by_cases hJ0 : J = C₀
    · exact Or.inl (hJ0 ▸ hfront0 ▸ hc0_range ▸ Finset.subset_union_left)
    · by_cases hJ1 : J = c₀
      · exact Or.inl (hJ1 ▸ hfront0 ▸ hc0_range ▸ Finset.subset_union_right)
      · by_cases h2 : 2 * l - 2 ∈ J
        · rcases Finset.mem_union.mp h2l2 with h2C | h2c
          · exact Or.inr (Or.inr (Or.inl (T.eq_of_mem_parts hJ hJC h2 h2C)))
          · exact Or.inr (Or.inr (Or.inr (T.eq_of_mem_parts hJ hJc h2 h2c)))
        · by_cases h1 : 2 * l - 1 ∈ J
          · rcases Finset.mem_union.mp h2l1 with h1C | h1c
            · exact Or.inr (Or.inr (Or.inl (T.eq_of_mem_parts hJ hJC h1 h1C)))
            · exact Or.inr (Or.inr (Or.inr (T.eq_of_mem_parts hJ hJc h1 h1c)))
          · refine Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hJ, fun x hxJ ↦ ?_, h2, h1⟩))
            by_contra hlt
            have hxr : x ∈ C₀ ∪ c₀ := hc0_range.symm ▸ Finset.mem_range.mpr (Nat.lt_of_not_le hlt)
            rcases Finset.mem_union.mp hxr with hxC | hxc
            · exact hJ0 (T.eq_of_mem_parts hJ hC0 hxJ hxC)
            · exact hJ1 (T.eq_of_mem_parts hJ hc0 hxJ hxc)
  have hcov₀ : combFrontier 0 (2 * m + 3) ∪ R₀.biUnion id = combFrontier 0 s_end := by
    ext x; constructor
    · intro hx
      have hxr : x ∈ Finset.range (2 * l) := by
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rw [hfront0, Finset.mem_range] at hx1; rw [Finset.mem_range]; omega
        · rcases Finset.mem_biUnion.mp hx2 with ⟨I, hI, hxI⟩; exact T.subset (hR₀_sub hI) hxI
      have hne_end : x ∉ JC ∪ Jc := by
        intro hxe
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rw [hfront0, Finset.mem_range] at hx1
          exact Finset.disjoint_left.mp hdisj_end_f (mem_combFrontier_iff.mpr (Or.inl (by omega)))
            hxe
        · rcases Finset.mem_biUnion.mp hx2 with ⟨I, hI, hxI⟩
          have hI_ne : ∀ {J : Finset ℕ}, (2 * l - 2 ∈ J ∨ 2 * l - 1 ∈ J) → I ≠ J :=
            fun hJ hIJ ↦ hJ.elim (fun h2 ↦ (Finset.mem_filter.mp hI).2.2.1 (hIJ ▸ h2))
              (fun h1 ↦ (Finset.mem_filter.mp hI).2.2.2 (hIJ ▸ h1))
          have hJC_end : 2 * l - 2 ∈ JC ∨ 2 * l - 1 ∈ JC := by
            rcases eq_or_ne (s_end % 2) 0 with hmod | hmod
            · exact Or.inl (mem_combCells_iff.mpr ⟨m + 1, by omega, by
                rw [hs_end_eq, ite_eq_left hmod]; omega⟩)
            · exact Or.inr (mem_combCells_iff.mpr ⟨m + 1, by omega, by
                rw [hs_end_eq, ite_eq_right hmod]; omega⟩)
          have hJc_end : 2 * l - 2 ∈ Jc ∨ 2 * l - 1 ∈ Jc := by
            rcases eq_or_ne (s_end % 2) 0 with hmod | hmod
            · exact Or.inr (mem_combCells_iff.mpr ⟨m, by omega, by
                rw [ite_eq_left hmod, hs_end_eq, ite_eq_left hmod]; omega⟩)
            · exact Or.inl (mem_combCells_iff.mpr ⟨m, by omega, by
                rw [ite_eq_right hmod, hs_end_eq, ite_eq_right hmod]; omega⟩)
          rcases Finset.mem_union.mp hxe with hxC | hxc
          · exact Finset.disjoint_left.mp (T.disjoint (hR₀_sub hI) hJC (hI_ne hJC_end)) hxI hxC
          · exact Finset.disjoint_left.mp (T.disjoint (hR₀_sub hI) hJc (hI_ne hJc_end)) hxI hxc
      rw [← hfull_end_f, Finset.mem_union] at hxr; exact hxr.resolve_right hne_end
    · intro hxf
      have hxl : x ∈ Finset.range (2 * l) := hfull_end_f ▸ Finset.mem_union_left _ hxf
      have hxne : x ∉ JC ∪ Jc := Finset.disjoint_left.mp hdisj_end_f hxf
      rcases hTsplit₀ (T.part x) (T.part_mem.mpr hxl) with hsub | hR | hC | hc
      · exact Finset.mem_union_left _ (hsub (T.mem_part hxl))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hR, T.mem_part hxl⟩)
      · exact (hxne (Finset.mem_union_left _ (hC ▸ T.mem_part hxl))).elim
      · exact (hxne (Finset.mem_union_right _ (hc ▸ T.mem_part hxl))).elim
  obtain ⟨hw, htiles, hendpos⟩ := combPeelAux_of_parts hm hT hs_end_eq rfl rfl R₀.card R₀
    (2 * m + 3) 0 n rfl hR₀_sub (Nat.zero_le m) hs_end_ge
    (by simp only [combExtra, add_zero]; split_ifs at hs_end_eq ⊢ <;> omega)
    hparts₀ hdisj₀ hcov₀ hTsplit₀
  refine ⟨hw, ?_⟩
  rw [walkToCombParts, hendpos, htiles]
  ext J; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl | rfl | rfl) | hJR)
    · exact hC0
    · exact hc0
    · exact hJC
    · exact hJc
    · exact hR₀_sub hJR
  · intro hJ
    rcases hTsplit₀ J hJ with hsub | hJR | rfl | rfl
    · rcases T.nonempty_of_mem_parts hJ with ⟨x, hx⟩
      rcases Finset.mem_union.mp (hc0_range.symm ▸ (hfront0 ▸ hsub hx)) with hxC | hxc
      · exact Or.inl (Or.inl (T.eq_of_mem_parts hJ hC0 hx hxC))
      · exact Or.inl (Or.inr (Or.inl (T.eq_of_mem_parts hJ hc0 hx hxc)))
    · exact Or.inr hJR
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))

/-- Bijection between length-`(n + 2 * m + 3)` mixed `(m + 1, m + 2)`-comb metatiles starting
with `Cc` (`1 ≤ m`) and valid Section 4 digraph walks `IsValidSection4Walk m n`. -/
noncomputable def mixedCombMetatileToWalkEquiv {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    { T : Finpartition (Finset.range (2 * (n + 2 * m + 3))) //
        IsMixedCombMetatile (m + 1) (m + 2) (n + 2 * m + 3) T ∧
          combCells 2 0 (m + 2) ∈ T.parts } ≃
      { w : List Bool // IsValidSection4Walk m n w } :=
  { toFun := fun ⟨T, hT, hC0⟩ ↦
      ⟨combPeelAux m (2 * m + 3) 0 (interiorCombParts m (n + 2 * m + 3) T),
        (mixedCombMetatile_peel_spec hm hT hC0).1⟩
    invFun := fun ⟨w, hw⟩ ↦
      ⟨walkToCombPartition hm hw, isMixedCombMetatile_walkToCombPartition hm hw⟩
    left_inv := fun ⟨T, hT, hC0⟩ ↦ by
      ext1; exact Finpartition.ext (by
        dsimp only [walkToCombPartition]
        rw [parts_partitionOfParts]
        exact (mixedCombMetatile_peel_spec hm hT hC0).2)
    right_inv := fun ⟨w, hw⟩ ↦ by
      ext1; dsimp only
      rw [interiorCombParts_walkToCombPartition hm hw]
      exact combPeelAux_combTilesAux hm w (Nat.zero_le m) hw }

/-! ### Concrete Non-Vacuity Witnesses (`m = 1`) -/

/-- Concrete non-vacuity checks at `m = 1`: `[]` (`n = 0`, `l = 5`) and `[false]` (`n = 1`, `l = 6`)
are valid Section 4 walks yielding mixed `(2, 3)`-comb metatiles starting with `Cc`. -/
theorem adjacentWalks_witness_one :
    IsValidSection4Walk 1 0 [] ∧ IsValidSection4Walk 1 1 [false] ∧
      (∃ T₀ : Finpartition (Finset.range (2 * 5)),
        IsMixedCombMetatile 2 3 5 T₀ ∧ combCells 2 0 3 ∈ T₀.parts) ∧
      (∃ T₁ : Finpartition (Finset.range (2 * 6)),
        IsMixedCombMetatile 2 3 6 T₁ ∧ combCells 2 0 3 ∈ T₁.parts) := by
  have hw0 : IsValidSection4Walk 1 0 [] := by simp
  have hw1 : IsValidSection4Walk 1 1 [false] := by simp
  let T₀ := (mixedCombMetatileToWalkEquiv (by omega : 1 ≤ 1) 0).symm ⟨[], hw0⟩
  let T₁ := (mixedCombMetatileToWalkEquiv (by omega : 1 ≤ 1) 1).symm ⟨[false], hw1⟩
  exact ⟨hw0, hw1, ⟨T₀.1, T₀.2⟩, ⟨T₁.1, T₁.2⟩⟩

end Papers.arxiv_2107_02589

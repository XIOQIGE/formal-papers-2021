module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl, "Convex
   $(0,1)$-Matrices and Their Epitopes", arXiv:2101.04148 (v1),
   https://arxiv.org/abs/2101.04148. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04148.Defs

/-!
# Reconstruction Algorithm for Convex `(0,1)`-Matrices (`lem:alg-works`)

Formalizes the reconstruction algorithm of Brualdi and Dahl (`arXiv:2101.04148v1`, Section 2,
lines 465–509) and Theorem `\ref{lem:alg-works}` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_04148.ReconstructState`, `ReconstructState.undetermined`,
  `ReconstructState.minimalUndetermined`, `ReconstructState.step1a`,
  `ReconstructState.fillCompletedLines`, `ReconstructState.step1b`: state and transitions.
* `Papers.arxiv_2101_04148.reconstructStep`, `reconstructLoop`, `reconstructSteps`,
  `reconstructFromRankedEss`, `reconstructFromRankedEssSteps`: loop and reconstruction.
* `Papers.arxiv_2101_04148.reconstructStep_undetermined_card_lt`, `reconstructSteps_le_card`,
  `reconstructLoop_steps_le`, `reconstructFromRankedEssSteps_le`: `≤ m * n + 1` ($O(mn)$) bounds.
* `Papers.arxiv_2101_04148.reconstructFromRankedEss_eq`,
  `Papers.arxiv_2101_04148.rankedEssentialSet_injOn_convexClass`: Theorem `\ref{lem:alg-works}`.

## Source correspondence & formalization notes

Corresponds to Section 2 (``, lines 465–509) of
`main.tex` (`arXiv:2101.04148v1`). Formalization notes: None.
-/

public section

namespace Papers.arxiv_2101_04148

open Finset

variable {m n : ℕ}

/-! ### 1. Southeast diagram paths and the blocking lemma -/

private def SEPathInDiagram (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) : Prop :=
  Relation.ReflTransGen
    (fun x y : Fin m × Fin n ↦ inDiagram A x ∧ inDiagram A y ∧
      ((x.1 = y.1 ∧ x.2.1 + 1 = y.2.1) ∨ (x.2 = y.2 ∧ x.1.1 + 1 = y.1.1))) p q

private lemma le_of_sePathInDiagram {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : SEPathInDiagram A p q) : p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail _ hstep ih =>
    rcases hstep.2.2 with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · exact ⟨hr ▸ ih.1, le_trans ih.2 (Fin.le_iff_val_le_val.mpr (by omega))⟩
    · exact ⟨le_trans ih.1 (Fin.le_iff_val_le_val.mpr (by omega)), hc ▸ ih.2⟩

private lemma exists_sePathInDiagram_to_essentialSet {A : Matrix (Fin m) (Fin n) ℕ}
    {p : Fin m × Fin n} (hp : inDiagram A p) :
    ∃ u : Fin m × Fin n, inEssentialSet A u ∧ SEPathInDiagram A p u := by
  have aux : ∀ k : ℕ, ∀ x : Fin m × Fin n, (m - 1 - x.1.1) + (n - 1 - x.2.1) = k →
      inDiagram A x → ∃ u : Fin m × Fin n, inEssentialSet A u ∧ SEPathInDiagram A x u := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hk hx
      by_cases hd : ∃ h : x.1.1 + 1 < m, inDiagram A (⟨x.1.1 + 1, h⟩, x.2)
      · obtain ⟨h, hxd⟩ := hd
        obtain ⟨u, hu, hp⟩ := ih _ (by dsimp; omega) (⟨x.1.1 + 1, h⟩, x.2) rfl hxd
        exact ⟨u, hu, Relation.ReflTransGen.head ⟨hx, hxd, Or.inr ⟨rfl, rfl⟩⟩ hp⟩
      · by_cases hr : ∃ h : x.2.1 + 1 < n, inDiagram A (x.1, ⟨x.2.1 + 1, h⟩)
        · obtain ⟨h, hxr⟩ := hr
          obtain ⟨u, hu, hp⟩ := ih _ (by dsimp; omega) (x.1, ⟨x.2.1 + 1, h⟩) rfl hxr
          exact ⟨u, hu, Relation.ReflTransGen.head ⟨hx, hxr, Or.inl ⟨rfl, rfl⟩⟩ hp⟩
        · push Not at hd hr
          exact ⟨x, (inEssentialSet_iff A x).mpr ⟨hx, hd, hr⟩, Relation.ReflTransGen.refl⟩
  exact aux _ p rfl hp

private lemma lt_of_sePathInDiagram_of_eq_one {A : Matrix (Fin m) (Fin n) ℕ}
    {p u : Fin m × Fin n} (hp : inDiagram A p) (hpath : SEPathInDiagram A p u)
    {i : Fin m} {j : Fin n} (hiu : i ≤ u.1) (hju : j ≤ u.2) (h1 : A i j = 1) :
    i < p.1 ∧ j < p.2 := by
  have hind : ∀ {x y : Fin m × Fin n}, SEPathInDiagram A x y → inDiagram A x →
      ∀ i : Fin m, ∀ j : Fin n, i ≤ y.1 → j ≤ y.2 → A i j = 1 → i < x.1 ∧ j < x.2 := by
    intro x y hxy; induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hy i j hiy hjy h1ij; rw [inDiagram_iff] at hy
      exact ⟨lt_of_le_of_ne hiy fun hi ↦ hy.1 j hjy (hi ▸ h1ij),
        lt_of_le_of_ne hjy fun hj ↦ hy.2 i hiy (hj ▸ h1ij)⟩
    | @head a b hstep _ ih =>
      intro ha i j hiy hjy h1ij; have hltb := ih hstep.2.1 i j hiy hjy h1ij
      rw [inDiagram_iff] at ha
      rcases hstep.2.2 with ⟨hr, hc⟩ | ⟨hc, hr⟩
      · have hi_lt : i < a.1 := hr ▸ hltb.1
        have hj_le : j ≤ a.2 := Fin.le_iff_val_le_val.mpr (by have : j.1 < b.2.1 := hltb.2; omega)
        exact ⟨hi_lt, lt_of_le_of_ne hj_le fun hj ↦ ha.2 i hi_lt.le (hj ▸ h1ij)⟩
      · have hj_lt : j < a.2 := hc ▸ hltb.2
        have hi_le : i ≤ a.1 := Fin.le_iff_val_le_val.mpr (by have : i.1 < b.1.1 := hltb.1; omega)
        exact ⟨lt_of_le_of_ne hi_le fun hi ↦ ha.1 j hj_lt.le (hi ▸ h1ij), hj_lt⟩
  exact hind hpath hp i j hiu hju h1

/-! ### 2. Reconstruction state, steps, and API -/

/-- Partial state of the reconstruction algorithm on an `m × n` grid. -/
@[ext] structure ReconstructState (m n : ℕ) where
  /-- Positions already assigned `1`. -/
  ones : Finset (Fin m × Fin n)
  /-- Positions already assigned `0`. -/
  zeros : Finset (Fin m × Fin n)
  /-- Active essential-set positions paired with their remaining northwest rank. -/
  remEss : Finset (Fin m × Fin n × ℕ)
  deriving DecidableEq

/-- Positions not yet assigned `1` or `0` in `st`. -/
@[expose] def ReconstructState.undetermined (st : ReconstructState m n) :
    Finset (Fin m × Fin n) :=
  univ.filter fun p ↦ p ∉ st.ones ∧ p ∉ st.zeros

lemma ReconstructState.undetermined_def (st : ReconstructState m n) :
    st.undetermined = univ.filter fun p ↦ p ∉ st.ones ∧ p ∉ st.zeros := rfl

@[simp] lemma ReconstructState.mem_undetermined_iff (st : ReconstructState m n)
    (p : Fin m × Fin n) : p ∈ st.undetermined ↔ p ∉ st.ones ∧ p ∉ st.zeros := by
  simp [undetermined_def]

/-- Minimal undetermined positions in entrywise partial order `(q.1 ≤ p.1 ∧ q.2 ≤ p.2)`. -/
@[expose] def ReconstructState.minimalUndetermined (st : ReconstructState m n) :
    Finset (Fin m × Fin n) :=
  st.undetermined.filter fun p ↦ ∀ q ∈ st.undetermined, q.1 ≤ p.1 → q.2 ≤ p.2 → q = p

lemma ReconstructState.minimalUndetermined_def (st : ReconstructState m n) :
    st.minimalUndetermined = st.undetermined.filter fun p ↦
      ∀ q ∈ st.undetermined, q.1 ≤ p.1 → q.2 ≤ p.2 → q = p := rfl

@[simp] lemma ReconstructState.mem_minimalUndetermined_iff (st : ReconstructState m n)
    (p : Fin m × Fin n) : p ∈ st.minimalUndetermined ↔
      p ∈ st.undetermined ∧ ∀ q ∈ st.undetermined, q.1 ≤ p.1 → q.2 ≤ p.2 → q = p := by
  simp [minimalUndetermined_def]

/-- Step 1a: fill `0`s northwest of rank-`0` essential positions and remove them from `remEss`. -/
@[expose] def ReconstructState.step1a (st : ReconstructState m n) : ReconstructState m n :=
  ⟨st.ones, st.zeros ∪ univ.filter (fun p : Fin m × Fin n ↦ p ∉ st.ones ∧
    ∃ u ∈ (st.remEss.filter fun t ↦ t.2.2 = 0).image fun t ↦ (t.1, t.2.1),
      p.1 ≤ u.1 ∧ p.2 ≤ u.2), st.remEss.filter fun t ↦ t.2.2 ≠ 0⟩

lemma ReconstructState.step1a_def (st : ReconstructState m n) : st.step1a =
    ⟨st.ones, st.zeros ∪ univ.filter (fun p : Fin m × Fin n ↦ p ∉ st.ones ∧
      ∃ u ∈ (st.remEss.filter fun t ↦ t.2.2 = 0).image fun t ↦ (t.1, t.2.1),
        p.1 ≤ u.1 ∧ p.2 ≤ u.2), st.remEss.filter fun t ↦ t.2.2 ≠ 0⟩ := rfl

@[simp] lemma ReconstructState.step1a_ones (st : ReconstructState m n) :
    st.step1a.ones = st.ones := rfl

@[simp] lemma ReconstructState.mem_step1a_zeros_iff (st : ReconstructState m n)
    (p : Fin m × Fin n) : p ∈ st.step1a.zeros ↔ p ∈ st.zeros ∨
      (p ∉ st.ones ∧ ∃ t ∈ st.remEss, t.2.2 = 0 ∧ p.1 ≤ t.1 ∧ p.2 ≤ t.2.1) := by
  simp only [step1a_def, mem_union, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro (hz | ⟨hpno, u, ⟨t, ⟨ht, htrk⟩, rfl⟩, hp1, hp2⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨hpno, t, ht, htrk, hp1, hp2⟩
  · rintro (hz | ⟨hpno, t, ht, htrk, hp1, hp2⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨hpno, (t.1, t.2.1), ⟨t, ⟨ht, htrk⟩, rfl⟩, hp1, hp2⟩

@[simp] lemma ReconstructState.mem_step1a_remEss_iff (st : ReconstructState m n)
    (t : Fin m × Fin n × ℕ) : t ∈ st.step1a.remEss ↔ t ∈ st.remEss ∧ t.2.2 ≠ 0 := by
  simp [step1a_def]

/-- Close out lines whose `1`-count reaches `R i` or `S j` by filling remaining entries with
`0`. -/
@[expose] def ReconstructState.fillCompletedLines (R : Fin m → ℕ) (S : Fin n → ℕ)
    (st : ReconstructState m n) : ReconstructState m n :=
  ⟨st.ones, st.zeros ∪ univ.filter (fun p : Fin m × Fin n ↦ p ∉ st.ones ∧
    (p.1 ∈ univ.filter (fun i : Fin m ↦ (st.ones.filter fun q ↦ q.1 = i).card = R i) ∨
     p.2 ∈ univ.filter (fun j : Fin n ↦ (st.ones.filter fun q ↦ q.2 = j).card = S j))),
    st.remEss⟩

lemma ReconstructState.fillCompletedLines_def (R : Fin m → ℕ) (S : Fin n → ℕ)
    (st : ReconstructState m n) : st.fillCompletedLines R S =
    ⟨st.ones, st.zeros ∪ univ.filter (fun p : Fin m × Fin n ↦ p ∉ st.ones ∧
      (p.1 ∈ univ.filter (fun i : Fin m ↦ (st.ones.filter fun q ↦ q.1 = i).card = R i) ∨
       p.2 ∈ univ.filter (fun j : Fin n ↦ (st.ones.filter fun q ↦ q.2 = j).card = S j))),
      st.remEss⟩ := rfl

@[simp] lemma ReconstructState.fillCompletedLines_ones (R : Fin m → ℕ) (S : Fin n → ℕ)
    (st : ReconstructState m n) : (st.fillCompletedLines R S).ones = st.ones := rfl

@[simp] lemma ReconstructState.fillCompletedLines_remEss (R : Fin m → ℕ) (S : Fin n → ℕ)
    (st : ReconstructState m n) : (st.fillCompletedLines R S).remEss = st.remEss := rfl

@[simp] lemma ReconstructState.mem_fillCompletedLines_zeros_iff (R : Fin m → ℕ) (S : Fin n → ℕ)
    (st : ReconstructState m n) (p : Fin m × Fin n) : p ∈ (st.fillCompletedLines R S).zeros ↔
      p ∈ st.zeros ∨ (p ∉ st.ones ∧ ((st.ones.filter fun q ↦ q.1 = p.1).card = R p.1 ∨
        (st.ones.filter fun q ↦ q.2 = p.2).card = S p.2)) := by
  simp [fillCompletedLines_def]

/-- Step 1b: set minimal undetermined positions `mins` to `1`, decrement active essential ranks
weakly southeast of `mins` (returning `none` on underflow), and fill completed lines with `0`s. -/
@[expose] def ReconstructState.step1b (R : Fin m → ℕ) (S : Fin n → ℕ)
    (st : ReconstructState m n) : Option (ReconstructState m n) :=
  let mins := st.minimalUndetermined
  if ∀ t ∈ st.remEss, (mins.filter fun p ↦ p.1 ≤ t.1 ∧ p.2 ≤ t.2.1).card ≤ t.2.2 then
    some (ReconstructState.fillCompletedLines R S ⟨st.ones ∪ mins, st.zeros, st.remEss.image
      fun t ↦ (t.1, t.2.1, t.2.2 - (mins.filter fun p ↦ p.1 ≤ t.1 ∧ p.2 ≤ t.2.1).card)⟩)
  else none

lemma ReconstructState.step1b_def (R : Fin m → ℕ) (S : Fin n → ℕ) (st : ReconstructState m n) :
    st.step1b R S = let mins := st.minimalUndetermined
      if ∀ t ∈ st.remEss, (mins.filter fun p ↦ p.1 ≤ t.1 ∧ p.2 ≤ t.2.1).card ≤ t.2.2 then
        some (ReconstructState.fillCompletedLines R S ⟨st.ones ∪ mins, st.zeros, st.remEss.image
          fun t ↦ (t.1, t.2.1, t.2.2 - (mins.filter fun p ↦ p.1 ≤ t.1 ∧ p.2 ≤ t.2.1).card)⟩)
      else none := rfl

/-- One combined iteration (`fillCompletedLines`, `step1a`, then `step1b`) of the algorithm. -/
@[expose] def reconstructStep (R : Fin m → ℕ) (S : Fin n → ℕ)
    (st : ReconstructState m n) : Option (ReconstructState m n) :=
  let st1 := (st.fillCompletedLines R S).step1a
  if st1.undetermined = ∅ then some st1 else st1.step1b R S

lemma reconstructStep_def (R : Fin m → ℕ) (S : Fin n → ℕ) (st : ReconstructState m n) :
    reconstructStep R S st = let st1 := (st.fillCompletedLines R S).step1a
      if st1.undetermined = ∅ then some st1 else st1.step1b R S := rfl

/-- Bounded loop executing `reconstructStep` until all entries are determined or `k` steps
elapse. -/
@[expose] def reconstructLoop (R : Fin m → ℕ) (S : Fin n → ℕ) :
    ℕ → ReconstructState m n → Option (ReconstructState m n)
  | 0, st => if st.undetermined = ∅ then some st else none
  | k + 1, st => if st.undetermined = ∅ then some st else match reconstructStep R S st with
    | none => none | some st' => reconstructLoop R S k st'

@[simp] lemma reconstructLoop_zero (R : Fin m → ℕ) (S : Fin n → ℕ) (st : ReconstructState m n) :
    reconstructLoop R S 0 st = if st.undetermined = ∅ then some st else none := rfl

@[simp] lemma reconstructLoop_succ (R : Fin m → ℕ) (S : Fin n → ℕ) (k : ℕ)
    (st : ReconstructState m n) : reconstructLoop R S (k + 1) st =
    if st.undetermined = ∅ then some st else match reconstructStep R S st with
      | none => none | some st' => reconstructLoop R S k st' := rfl

/-- Exact number of outer `reconstructStep` iterations executed by `reconstructLoop R S k st`. -/
@[expose] def reconstructSteps (R : Fin m → ℕ) (S : Fin n → ℕ) :
    ℕ → ReconstructState m n → ℕ
  | 0, _ => 0
  | k + 1, st => if st.undetermined = ∅ then 0 else match reconstructStep R S st with
    | none => 1 | some st' => 1 + reconstructSteps R S k st'

@[simp] lemma reconstructSteps_zero (R : Fin m → ℕ) (S : Fin n → ℕ) (st : ReconstructState m n) :
    reconstructSteps R S 0 st = 0 := rfl

@[simp] lemma reconstructSteps_succ (R : Fin m → ℕ) (S : Fin n → ℕ) (k : ℕ)
    (st : ReconstructState m n) : reconstructSteps R S (k + 1) st =
    if st.undetermined = ∅ then 0 else match reconstructStep R S st with
      | none => 1 | some st' => 1 + reconstructSteps R S k st' := rfl

/-- Reconstruction algorithm of Brualdi and Dahl: given `(R, S)` and a candidate ranked
essential set `E`, returns `some A` on completion and `none` on contradiction/underflow. -/
@[expose] def reconstructFromRankedEss (R : Fin m → ℕ) (S : Fin n → ℕ)
    (E : Finset (Fin m × Fin n × ℕ)) : Option (Matrix (Fin m) (Fin n) ℕ) :=
  match reconstructLoop R S (m * n + 1) (ReconstructState.fillCompletedLines R S ⟨∅, ∅, E⟩) with
  | none => none
  | some final => if final.undetermined = ∅ then
      some (Matrix.of fun i j ↦ if (i, j) ∈ final.ones then 1 else 0) else none

lemma reconstructFromRankedEss_def (R : Fin m → ℕ) (S : Fin n → ℕ)
    (E : Finset (Fin m × Fin n × ℕ)) : reconstructFromRankedEss R S E =
    match reconstructLoop R S (m * n + 1) (ReconstructState.fillCompletedLines R S ⟨∅, ∅, E⟩) with
    | none => none
    | some final => if final.undetermined = ∅ then
        some (Matrix.of fun i j ↦ if (i, j) ∈ final.ones then 1 else 0) else none := rfl

/-- Exact outer-step count executed by `reconstructFromRankedEss R S E`. -/
@[expose] def reconstructFromRankedEssSteps (R : Fin m → ℕ) (S : Fin n → ℕ)
    (E : Finset (Fin m × Fin n × ℕ)) : ℕ :=
  reconstructSteps R S (m * n + 1) (ReconstructState.fillCompletedLines R S ⟨∅, ∅, E⟩)

lemma reconstructFromRankedEssSteps_def (R : Fin m → ℕ) (S : Fin n → ℕ)
    (E : Finset (Fin m × Fin n × ℕ)) : reconstructFromRankedEssSteps R S E =
    reconstructSteps R S (m * n + 1) (ReconstructState.fillCompletedLines R S ⟨∅, ∅, E⟩) := rfl

/-! ### 3. Step-count and $O(mn)$ termination bounds -/

private lemma minimalUndetermined_nonempty {st : ReconstructState m n}
    (hne : st.undetermined.Nonempty) : st.minimalUndetermined.Nonempty := by
  obtain ⟨q, hq⟩ := hne
  have haux : ∀ k : ℕ, ∀ p ∈ st.undetermined, p.1.1 + p.2.1 = k →
      st.minimalUndetermined.Nonempty := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp hk
      by_cases hm : p ∈ st.minimalUndetermined
      · exact ⟨p, hm⟩
      · simp only [ReconstructState.mem_minimalUndetermined_iff, hp, true_and, not_forall] at hm
        obtain ⟨q', hq'u, hq'1, hq'2, hq'ne⟩ := hm
        have hlt : q'.1.1 + q'.2.1 < k := by
          have h1le : q'.1.1 ≤ p.1.1 := hq'1; have h2le : q'.2.1 ≤ p.2.1 := hq'2
          have hneq : q'.1.1 ≠ p.1.1 ∨ q'.2.1 ≠ p.2.1 := by
            by_contra hboth; push Not at hboth
            exact hq'ne (Prod.ext (Fin.ext hboth.1) (Fin.ext hboth.2))
          omega
        exact ih _ hlt q' hq'u rfl
  exact haux _ q hq rfl

private lemma card_undetermined_step1b_lt {st st' : ReconstructState m n}
    (R : Fin m → ℕ) (S : Fin n → ℕ) (hne : st.undetermined.Nonempty)
    (hstep : st.step1b R S = some st') : st'.undetermined.card < st.undetermined.card := by
  obtain ⟨p₀, hp₀⟩ := minimalUndetermined_nonempty hne
  have hp₀u : p₀ ∈ st.undetermined :=
    ((ReconstructState.mem_minimalUndetermined_iff st p₀).mp hp₀).1
  have hsub : st'.undetermined ⊂ st.undetermined := by
    rw [ReconstructState.step1b_def] at hstep; dsimp only at hstep
    split_ifs at hstep with hcond
    injection hstep with hst'
    rw [← hst', ssubset_iff_of_subset]
    · refine ⟨p₀, hp₀u, ?_⟩
      simp only [ReconstructState.mem_undetermined_iff,
        ReconstructState.fillCompletedLines_ones, mem_union, not_or]
      exact fun h ↦ h.1.2 hp₀
    · intro q hq
      simp only [ReconstructState.mem_undetermined_iff,
        ReconstructState.fillCompletedLines_ones,
        ReconstructState.mem_fillCompletedLines_zeros_iff, mem_union, not_or] at hq ⊢
      exact ⟨hq.1.1, hq.2.1⟩
  exact card_lt_card hsub

/-- Every successful outer step `reconstructStep` on a nonempty undetermined set strictly
decreases `st.undetermined.card`. -/
theorem reconstructStep_undetermined_card_lt {R : Fin m → ℕ} {S : Fin n → ℕ}
    {st st' : ReconstructState m n} (hne : st.undetermined.Nonempty)
    (hstep : reconstructStep R S st = some st') :
    st'.undetermined.card < st.undetermined.card := by
  rw [reconstructStep_def] at hstep; dsimp only at hstep
  let st1 := (st.fillCompletedLines R S).step1a
  have hsub1 : st1.undetermined ⊆ st.undetermined := fun q hq ↦ by
    simp only [st1, ReconstructState.mem_undetermined_iff, ReconstructState.step1a_ones,
      ReconstructState.fillCompletedLines_ones, ReconstructState.mem_step1a_zeros_iff,
      ReconstructState.mem_fillCompletedLines_zeros_iff, not_or] at hq ⊢
    exact ⟨hq.1, hq.2.1.1⟩
  change (if st1.undetermined = ∅ then some st1 else st1.step1b R S) = some st' at hstep
  by_cases h1 : st1.undetermined = ∅
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hstep
    rw [← hstep, h1, card_empty]; exact card_pos.mpr hne
  · simp only [h1, ↓reduceIte] at hstep
    exact lt_of_lt_of_le (card_undetermined_step1b_lt R S (nonempty_iff_ne_empty.mpr h1) hstep)
      (card_le_card hsub1)

/-- The outer loop never performs more than `st.undetermined.card` steps, regardless of `k`. -/
theorem reconstructSteps_le_card (R : Fin m → ℕ) (S : Fin n → ℕ) (k : ℕ)
    (st : ReconstructState m n) : reconstructSteps R S k st ≤ st.undetermined.card := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
    rw [reconstructSteps_succ]
    by_cases hdone : st.undetermined = ∅
    · simp [hdone]
    · simp only [hdone, ↓reduceIte]
      have hne : st.undetermined.Nonempty := nonempty_iff_ne_empty.mpr hdone
      cases hstep : reconstructStep R S st with
      | none => exact card_pos.mpr hne
      | some st' =>
        have hlt := reconstructStep_undetermined_card_lt hne hstep
        exact (Nat.add_le_add_left (ih st') 1).trans (by rw [add_comm]; exact hlt)

/-- **Complexity bound (`\ref{lem:alg-works}`):** `reconstructLoop` performs at most `m * n + 1`
outer steps (`O(mn)` iterations) because each step resolves at least one entry. -/
theorem reconstructLoop_steps_le (R : Fin m → ℕ) (S : Fin n → ℕ) (k : ℕ)
    (st : ReconstructState m n) : reconstructSteps R S k st ≤ m * n + 1 := by
  have hle : st.undetermined.card ≤ (univ : Finset (Fin m × Fin n)).card := card_filter_le _ _
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hle
  exact (reconstructSteps_le_card R S k st).trans (hle.trans (Nat.le_succ _))

/-- `reconstructFromRankedEss` performs at most `m * n + 1` outer steps (`O(mn)`). -/
theorem reconstructFromRankedEssSteps_le (R : Fin m → ℕ) (S : Fin n → ℕ)
    (E : Finset (Fin m × Fin n × ℕ)) : reconstructFromRankedEssSteps R S E ≤ m * n + 1 :=
  reconstructLoop_steps_le R S _ _

/-! ### 4. Soundness invariant and `\ref{lem:alg-works}` -/

private def ValidStateFor (A : Matrix (Fin m) (Fin n) ℕ) (st : ReconstructState m n) : Prop :=
  (∀ p ∈ st.ones, A p.1 p.2 = 1) ∧ (∀ p ∈ st.zeros, A p.1 p.2 = 0) ∧ Disjoint st.ones st.zeros ∧
  (∀ u ∈ essentialSet A, (∃ rk, (u.1, u.2, rk) ∈ st.remEss ∧
      rk = (st.undetermined.filter fun q ↦ q.1 ≤ u.1 ∧ q.2 ≤ u.2 ∧ A q.1 q.2 = 1).card) ∨
    (∀ q : Fin m × Fin n, q.1 ≤ u.1 → q.2 ≤ u.2 → q ∉ st.undetermined)) ∧
  (∀ t ∈ st.remEss, inEssentialSet A (t.1, t.2.1) ∧
    t.2.2 = (st.undetermined.filter fun q ↦ q.1 ≤ t.1 ∧ q.2 ≤ t.2.1 ∧ A q.1 q.2 = 1).card)

private lemma validStateFor_init {A : Matrix (Fin m) (Fin n) ℕ} :
    ValidStateFor A { ones := ∅, zeros := ∅, remEss := rankedEssentialSet A } := by
  refine ⟨by simp, by simp, by simp, ?_, ?_⟩
  · intro u hu; left
    refine ⟨nwRank A u, mem_rankedEssentialSet_iff.mpr ⟨mem_essentialSet_iff.mp hu, rfl⟩, ?_⟩
    rw [nwRank_def]; congr 1; ext q; simp
  · intro t ht; rw [mem_rankedEssentialSet_iff] at ht
    refine ⟨ht.1, ?_⟩; rw [ht.2, nwRank_def]; congr 1; ext q; simp

private lemma row_eq_zero_of_full_ones {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    {ones : Finset (Fin m × Fin n)} (h1 : ∀ q ∈ ones, A q.1 q.2 = 1) {p : Fin m × Fin n}
    (hpno : p ∉ ones) (hfull : (ones.filter fun q ↦ q.1 = p.1).card = A.rowSum p.1) :
    A p.1 p.2 = 0 := by
  apply eq_zero_of_ne_one hzo; intro hp1
  have hsub : (ones.filter fun q ↦ q.1 = p.1).image Prod.snd ⊂
      univ.filter fun j : Fin n ↦ A p.1 j = 1 := by
    rw [ssubset_iff_of_subset]
    · refine ⟨p.2, mem_filter.mpr ⟨mem_univ _, hp1⟩, ?_⟩
      simp only [mem_image, mem_filter]; rintro ⟨⟨_, _⟩, ⟨hq1, rfl⟩, rfl⟩; exact hpno hq1
    · intro j hj; simp only [mem_image, mem_filter, mem_univ, true_and] at hj ⊢
      rcases hj with ⟨q, ⟨hq1, hqr⟩, rfl⟩; exact hqr ▸ h1 q hq1
  have hlt := card_lt_card hsub
  rw [card_image_of_injOn (fun a ha b hb hab ↦ by
    simp only [mem_coe, mem_filter] at ha hb; exact Prod.ext (ha.2.trans hb.2.symm) hab),
    hfull, rowSum_eq_card_filter hzo] at hlt
  exact lt_irrefl _ hlt

private lemma col_eq_zero_of_full_ones {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    {ones : Finset (Fin m × Fin n)} (h1 : ∀ q ∈ ones, A q.1 q.2 = 1) {p : Fin m × Fin n}
    (hpno : p ∉ ones) (hfull : (ones.filter fun q ↦ q.2 = p.2).card = A.colSum p.2) :
    A p.1 p.2 = 0 := by
  apply eq_zero_of_ne_one hzo; intro hp1
  have hsub : (ones.filter fun q ↦ q.2 = p.2).image Prod.fst ⊂
      univ.filter fun i : Fin m ↦ A i p.2 = 1 := by
    rw [ssubset_iff_of_subset]
    · refine ⟨p.1, mem_filter.mpr ⟨mem_univ _, hp1⟩, ?_⟩
      simp only [mem_image, mem_filter]; rintro ⟨⟨_, _⟩, ⟨hq1, rfl⟩, rfl⟩; exact hpno hq1
    · intro i hi; simp only [mem_image, mem_filter, mem_univ, true_and] at hi ⊢
      rcases hi with ⟨q, ⟨hq1, hqc⟩, rfl⟩; exact hqc ▸ h1 q hq1
  have hlt := card_lt_card hsub
  rw [card_image_of_injOn (fun a ha b hb hab ↦ by
    simp only [mem_coe, mem_filter] at ha hb; exact Prod.ext hab (ha.2.trans hb.2.symm)),
    hfull, colSum_eq_card_filter hzo] at hlt
  exact lt_irrefl _ hlt

private lemma validStateFor_addZeros {A : Matrix (Fin m) (Fin n) ℕ}
    {st st' : ReconstructState m n} (hst : ValidStateFor A st)
    (hones : st'.ones = st.ones) (hz_sub : st.zeros ⊆ st'.zeros)
    (h0' : ∀ p ∈ st'.zeros, A p.1 p.2 = 0) (hdisj' : Disjoint st'.ones st'.zeros)
    (hcov' : ∀ u ∈ essentialSet A,
      (∃ rk, (u.1, u.2, rk) ∈ st.remEss ∧
        rk = (st.undetermined.filter fun q ↦ q.1 ≤ u.1 ∧ q.2 ≤ u.2 ∧ A q.1 q.2 = 1).card) →
      (∃ rk, (u.1, u.2, rk) ∈ st'.remEss ∧
        rk = (st.undetermined.filter fun q ↦ q.1 ≤ u.1 ∧ q.2 ≤ u.2 ∧ A q.1 q.2 = 1).card) ∨
      (∀ q : Fin m × Fin n, q.1 ≤ u.1 → q.2 ≤ u.2 → q ∉ st'.undetermined))
    (hrem' : ∀ t ∈ st'.remEss, t ∈ st.remEss) : ValidStateFor A st' := by
  rcases hst with ⟨h1, _, _, hcov, hrem⟩
  have hfilt : ∀ u : Fin m × Fin n,
      (st'.undetermined.filter fun q ↦ q.1 ≤ u.1 ∧ q.2 ≤ u.2 ∧ A q.1 q.2 = 1) =
      (st.undetermined.filter fun q ↦ q.1 ≤ u.1 ∧ q.2 ≤ u.2 ∧ A q.1 q.2 = 1) := by
    intro u; ext q; simp only [mem_filter, ReconstructState.mem_undetermined_iff, hones]
    exact ⟨fun ⟨⟨hq1, hq2⟩, h⟩ ↦ ⟨⟨hq1, fun hz ↦ hq2 (hz_sub hz)⟩, h⟩,
      fun ⟨⟨hq1, _⟩, h1q, h2q, h3q⟩ ↦
        ⟨⟨hq1, fun hz ↦ by have := h0' q hz; omega⟩, h1q, h2q, h3q⟩⟩
  have hsub : st'.undetermined ⊆ st.undetermined := fun q hq ↦ by
    simp only [ReconstructState.mem_undetermined_iff, hones] at hq ⊢
    exact ⟨hq.1, fun hz ↦ hq.2 (hz_sub hz)⟩
  refine ⟨fun p hp ↦ h1 p (hones ▸ hp), h0', hdisj', ?_, ?_⟩
  · intro u hu
    rcases hcov u hu with hc | hdone
    · rcases hcov' u hu hc with ⟨rk, hrk, hcard⟩ | hdone'
      · exact Or.inl ⟨rk, hrk, by rw [hfilt u, hcard]⟩
      · exact Or.inr hdone'
    · exact Or.inr fun q hq1 hq2 hqu ↦ hdone q hq1 hq2 (hsub hqu)
  · intro t ht; obtain ⟨hess, hcard⟩ := hrem t (hrem' t ht)
    exact ⟨hess, by rw [hfilt (t.1, t.2.1), hcard]⟩

private lemma validStateFor_fillCompletedLines {A : Matrix (Fin m) (Fin n) ℕ}
    (hzo : A.IsZeroOneValued) {st : ReconstructState m n} (hst : ValidStateFor A st) :
    ValidStateFor A (st.fillCompletedLines A.rowSum A.colSum) := by
  refine validStateFor_addZeros hst (ReconstructState.fillCompletedLines_ones _ _ st)
    (fun p hp ↦ (ReconstructState.mem_fillCompletedLines_zeros_iff _ _ st p).mpr (Or.inl hp))
    ?_ ?_ (fun _ _ h ↦ Or.inl h) (fun _ ht ↦ ht)
  · intro p hp; rw [ReconstructState.mem_fillCompletedLines_zeros_iff] at hp
    rcases hp with hpz | ⟨hpno, hrow | hcol⟩
    · exact hst.2.1 p hpz
    · exact row_eq_zero_of_full_ones hzo hst.1 hpno hrow
    · exact col_eq_zero_of_full_ones hzo hst.1 hpno hcol
  · rw [disjoint_left]; intro p hp1 hpz
    rw [ReconstructState.fillCompletedLines_ones] at hp1
    rw [ReconstructState.mem_fillCompletedLines_zeros_iff] at hpz
    rcases hpz with hpz | ⟨hpno, _⟩
    · exact disjoint_left.mp hst.2.2.1 hp1 hpz
    · exact hpno hp1

private lemma validStateFor_step1a {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    {st : ReconstructState m n} (hst : ValidStateFor A st) : ValidStateFor A st.step1a := by
  refine validStateFor_addZeros hst (ReconstructState.step1a_ones st)
    (fun p hp ↦ (ReconstructState.mem_step1a_zeros_iff st p).mpr (Or.inl hp)) ?_ ?_
    (fun u _ ⟨rk, hrk, hcard⟩ ↦ ?_)
    (fun t ht ↦ ((ReconstructState.mem_step1a_remEss_iff st t).mp ht).1)
  · intro p hp; rw [ReconstructState.mem_step1a_zeros_iff] at hp
    rcases hp with hpz | ⟨hpno, t, ht, htrk, hp1, hp2⟩
    · exact hst.2.1 p hpz
    · obtain ⟨_, hcard⟩ := hst.2.2.2.2 t ht; rw [htrk] at hcard
      by_cases hpz : p ∈ st.zeros
      · exact hst.2.1 p hpz
      · apply eq_zero_of_ne_one hzo; intro h1p
        have hmem : p ∈ st.undetermined.filter
            fun q ↦ q.1 ≤ t.1 ∧ q.2 ≤ t.2.1 ∧ A q.1 q.2 = 1 :=
          mem_filter.mpr ⟨(ReconstructState.mem_undetermined_iff st p).mpr ⟨hpno, hpz⟩,
            hp1, hp2, h1p⟩
        have := card_pos.mpr ⟨p, hmem⟩; omega
  · rw [disjoint_left]; intro p hp1 hpz
    rw [ReconstructState.step1a_ones] at hp1; rw [ReconstructState.mem_step1a_zeros_iff] at hpz
    rcases hpz with hpz | ⟨hpno, _⟩
    · exact disjoint_left.mp hst.2.2.1 hp1 hpz
    · exact hpno hp1
  · by_cases hrk0 : rk = 0
    · refine Or.inr fun q hq1 hq2 hqu ↦ ?_
      simp only [ReconstructState.mem_undetermined_iff, ReconstructState.step1a_ones,
        ReconstructState.mem_step1a_zeros_iff, not_or] at hqu
      exact hqu.2.2 ⟨hqu.1, (u.1, u.2, rk), hrk, hrk0, hq1, hq2⟩
    · exact Or.inl ⟨rk, (ReconstructState.mem_step1a_remEss_iff _ _).mpr ⟨hrk, hrk0⟩, hcard⟩

private lemma fillCompletedLines_idem (R : Fin m → ℕ) (S : Fin n → ℕ)
    (st : ReconstructState m n) :
    (st.fillCompletedLines R S).fillCompletedLines R S = st.fillCompletedLines R S := by
  ext p <;> simp

private lemma step1a_idem (st : ReconstructState m n) : st.step1a.step1a = st.step1a := by
  ext p
  · simp
  · simp only [ReconstructState.mem_step1a_zeros_iff, ReconstructState.step1a_ones,
      ReconstructState.mem_step1a_remEss_iff]
    refine ⟨?_, fun h ↦ Or.inl h⟩
    rintro ((h | h) | ⟨hp, t, ⟨ht, _⟩, h0, h1, h2⟩)
    exacts [Or.inl h, Or.inr h, Or.inr ⟨hp, t, ht, h0, h1, h2⟩]
  · simp only [ReconstructState.mem_step1a_remEss_iff]; tauto

private lemma step1a_fillCompletedLines_closed (R : Fin m → ℕ) (S : Fin n → ℕ)
    {st : ReconstructState m n} (hclosed : st.fillCompletedLines R S = st) :
    st.step1a.fillCompletedLines R S = st.step1a := by
  ext p <;> simp only [ReconstructState.fillCompletedLines_ones,
    ReconstructState.fillCompletedLines_remEss, ReconstructState.mem_fillCompletedLines_zeros_iff,
    ReconstructState.step1a_ones, ReconstructState.mem_step1a_zeros_iff]
  refine ⟨?_, fun h ↦ Or.inl h⟩
  rintro ((h | h) | h)
  exacts [Or.inl h, Or.inr h,
    Or.inl (by rw [← hclosed, ReconstructState.mem_fillCompletedLines_zeros_iff]; exact Or.inr h)]

private lemma exists_row_undet_one {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    {st : ReconstructState m n} (h1 : ∀ q ∈ st.ones, A q.1 q.2 = 1)
    (h0 : ∀ q ∈ st.zeros, A q.1 q.2 = 0) {i : Fin m}
    (hnotfull : (st.ones.filter fun q ↦ q.1 = i).card ≠ A.rowSum i) :
    ∃ j : Fin n, (i, j) ∈ st.undetermined ∧ A i j = 1 := by
  by_contra hnone; push Not at hnone
  have heq : (st.ones.filter fun q ↦ q.1 = i).image Prod.snd =
      univ.filter fun j : Fin n ↦ A i j = 1 := by
    ext j; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨q, ⟨hq1, hqr⟩, rfl⟩; exact hqr ▸ h1 q hq1, fun hj ↦ ?_⟩
    have hnot0 : (i, j) ∉ st.zeros := fun hz ↦ by have := h0 (i, j) hz; simp only at this; omega
    by_cases hmem : (i, j) ∈ st.ones
    · exact ⟨(i, j), ⟨hmem, rfl⟩, rfl⟩
    · exact absurd hj (hnone j ((ReconstructState.mem_undetermined_iff _ _).mpr ⟨hmem, hnot0⟩))
  exact hnotfull (by
    rw [rowSum_eq_card_filter hzo, ← heq, card_image_of_injOn fun a ha b hb hab ↦ by
      simp only [mem_coe, mem_filter] at ha hb; exact Prod.ext (ha.2.trans hb.2.symm) hab])

private lemma exists_col_undet_one {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    {st : ReconstructState m n} (h1 : ∀ q ∈ st.ones, A q.1 q.2 = 1)
    (h0 : ∀ q ∈ st.zeros, A q.1 q.2 = 0) {j : Fin n}
    (hnotfull : (st.ones.filter fun q ↦ q.2 = j).card ≠ A.colSum j) :
    ∃ i : Fin m, (i, j) ∈ st.undetermined ∧ A i j = 1 := by
  by_contra hnone; push Not at hnone
  have heq : (st.ones.filter fun q ↦ q.2 = j).image Prod.fst =
      univ.filter fun i : Fin m ↦ A i j = 1 := by
    ext i; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨q, ⟨hq1, hqc⟩, rfl⟩; exact hqc ▸ h1 q hq1, fun hi ↦ ?_⟩
    have hnot0 : (i, j) ∉ st.zeros := fun hz ↦ by have := h0 (i, j) hz; simp only at this; omega
    by_cases hmem : (i, j) ∈ st.ones
    · exact ⟨(i, j), ⟨hmem, rfl⟩, rfl⟩
    · exact absurd hi (hnone i ((ReconstructState.mem_undetermined_iff _ _).mpr ⟨hmem, hnot0⟩))
  exact hnotfull (by
    rw [colSum_eq_card_filter hzo, ← heq, card_image_of_injOn fun a ha b hb hab ↦ by
      simp only [mem_coe, mem_filter] at ha hb; exact Prod.ext hab (ha.2.trans hb.2.symm)])

private lemma minimalUndetermined_eq_one {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {st : ReconstructState m n} (hst : ValidStateFor A st)
    (hclosed : st.fillCompletedLines A.rowSum A.colSum = st) (h1a : st.step1a = st)
    {p : Fin m × Fin n} (hp : p ∈ st.minimalUndetermined) : A p.1 p.2 = 1 := by
  rcases hst with ⟨h1, h0, _, hcov, _⟩
  have hzo := hA.isZeroOneValued; obtain ⟨hrowc, hcolc⟩ := (isConvex_iff A).mp hA
  have hrc := ((isRowConvex_iff A).mp hrowc).2; have hcc := ((isColConvex_iff A).mp hcolc).2
  obtain ⟨hpu, hpmin⟩ := (ReconstructState.mem_minimalUndetermined_iff st p).mp hp
  have hpu' := (ReconstructState.mem_undetermined_iff st p).mp hpu
  have hrow_ne : (st.ones.filter fun q ↦ q.1 = p.1).card ≠ A.rowSum p.1 := fun hfull ↦ by
    have hm : p ∈ (st.fillCompletedLines A.rowSum A.colSum).zeros :=
      (ReconstructState.mem_fillCompletedLines_zeros_iff _ _ st p).mpr
        (Or.inr ⟨hpu'.1, Or.inl hfull⟩)
    rw [hclosed] at hm; exact hpu'.2 hm
  have hcol_ne : (st.ones.filter fun q ↦ q.2 = p.2).card ≠ A.colSum p.2 := fun hfull ↦ by
    have hm : p ∈ (st.fillCompletedLines A.rowSum A.colSum).zeros :=
      (ReconstructState.mem_fillCompletedLines_zeros_iff _ _ st p).mpr
        (Or.inr ⟨hpu'.1, Or.inr hfull⟩)
    rw [hclosed] at hm; exact hpu'.2 hm
  by_contra hne1; have hp0 : A p.1 p.2 = 0 := eq_zero_of_ne_one hzo hne1
  by_cases hdiag : inDiagram A p
  · obtain ⟨u, hu, hpath⟩ := exists_sePathInDiagram_to_essentialSet hdiag
    have hle := le_of_sePathInDiagram hpath
    rcases hcov u (mem_essentialSet_iff.mpr hu) with ⟨rk, hrk, hcard⟩ | hdone
    · have hrk_ne0 : rk ≠ 0 := fun hrk0 ↦ by
        have hm : (u.1, u.2, rk) ∉ st.step1a.remEss := by
          rw [ReconstructState.mem_step1a_remEss_iff]; exact fun h ↦ h.2 hrk0
        rw [h1a] at hm; exact hm hrk
      have hpos : 0 < (st.undetermined.filter fun q ↦
          q.1 ≤ u.1 ∧ q.2 ≤ u.2 ∧ A q.1 q.2 = 1).card := by omega
      obtain ⟨q, hq⟩ := card_pos.mp hpos; simp only [mem_filter] at hq
      have hlt := lt_of_sePathInDiagram_of_eq_one hdiag hpath hq.2.1 hq.2.2.1 hq.2.2.2
      exact lt_irrefl q.1 ((hpmin q hq.1 hlt.1.le hlt.2.le) ▸ hlt.1)
    · exact hdone p hle.1 hle.2 hpu
  · simp only [inDiagram_iff, not_and, not_forall, not_not] at hdiag
    by_cases hwest : ∃ j0 ≤ p.2, A p.1 j0 = 1
    · obtain ⟨j0, hj0le, hj0⟩ := hwest
      obtain ⟨q', hq'u, hq'1⟩ := exists_row_undet_one hzo h1 h0 hrow_ne
      have hne : q' ≠ p.2 := fun h ↦ by rw [h] at hq'1; omega
      have hlt : p.2 < q' := by
        by_contra hle; exact hne (congrArg Prod.snd (hpmin (p.1, q') hq'u le_rfl (not_lt.mp hle)))
      have := hrc p.1 j0 p.2 q' hj0le hlt.le hj0 hq'1; omega
    · have hnw : ∀ j' ≤ p.2, A p.1 j' ≠ 1 := fun j' hj' h1j ↦ hwest ⟨j', hj', h1j⟩
      obtain ⟨i0, hi0le, hi0⟩ := hdiag hnw
      obtain ⟨p', hp'u, hp'1⟩ := exists_col_undet_one hzo h1 h0 hcol_ne
      have hne : p' ≠ p.1 := fun h ↦ by rw [h] at hp'1; omega
      have hlt : p.1 < p' := by
        by_contra hle; exact hne (congrArg Prod.fst (hpmin (p', p.2) hp'u (not_lt.mp hle) le_rfl))
      have := hcc p.2 i0 p.1 p' hi0le hlt.le hi0 hp'1; omega

private lemma validStateFor_step1b {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {st : ReconstructState m n} (hst : ValidStateFor A st)
    (hclosed : st.fillCompletedLines A.rowSum A.colSum = st) (h1a : st.step1a = st) :
    ∃ st', st.step1b A.rowSum A.colSum = some st' ∧ ValidStateFor A st' := by
  have hmins1 : ∀ p ∈ st.minimalUndetermined, A p.1 p.2 = 1 :=
    fun p hp ↦ minimalUndetermined_eq_one hA hst hclosed h1a hp
  rcases hst with ⟨h1, h0, hdisj, hcov, hrem⟩
  have hmins_sub : st.minimalUndetermined ⊆ st.undetermined :=
    fun p hp ↦ ((ReconstructState.mem_minimalUndetermined_iff st p).mp hp).1
  have hcond : ∀ t ∈ st.remEss,
      (st.minimalUndetermined.filter fun p ↦ p.1 ≤ t.1 ∧ p.2 ≤ t.2.1).card ≤ t.2.2 := by
    intro t ht; obtain ⟨_, hcard⟩ := hrem t ht; rw [hcard]
    refine card_le_card fun p hp ↦ ?_; simp only [mem_filter] at hp ⊢
    exact ⟨hmins_sub hp.1, hp.2.1, hp.2.2, hmins1 p hp.1⟩
  rw [ReconstructState.step1b_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  refine ⟨_, rfl, validStateFor_fillCompletedLines hA.isZeroOneValued ?_⟩
  have h1' : ∀ p ∈ st.ones ∪ st.minimalUndetermined, A p.1 p.2 = 1 :=
    fun _ hp ↦ (mem_union.mp hp).elim (h1 _) (hmins1 _)
  have hdisj' : Disjoint (st.ones ∪ st.minimalUndetermined) st.zeros := by
    rw [disjoint_left]; intro p hp1 hp0
    rcases mem_union.mp hp1 with hp1 | hpm
    · exact disjoint_left.mp hdisj hp1 hp0
    · exact ((ReconstructState.mem_undetermined_iff st p).mp (hmins_sub hpm)).2 hp0
  have hsub_sdiff : ∀ u : Fin m × Fin n,
      (st.minimalUndetermined.filter fun p ↦ p.1 ≤ u.1 ∧ p.2 ≤ u.2) ⊆
      (st.undetermined.filter fun q ↦ q.1 ≤ u.1 ∧ q.2 ≤ u.2 ∧ A q.1 q.2 = 1) := by
    intro u p hp; simp only [mem_filter] at hp ⊢
    exact ⟨hmins_sub hp.1, hp.2.1, hp.2.2, hmins1 p hp.1⟩
  have hcard_new : ∀ u : Fin m × Fin n,
      (({ ones := st.ones ∪ st.minimalUndetermined, zeros := st.zeros,
          remEss := st.remEss.image fun t ↦ (t.1, t.2.1,
            t.2.2 - (st.minimalUndetermined.filter fun p ↦ p.1 ≤ t.1 ∧ p.2 ≤ t.2.1).card) } :
          ReconstructState m n).undetermined.filter
        fun q ↦ q.1 ≤ u.1 ∧ q.2 ≤ u.2 ∧ A q.1 q.2 = 1).card =
      (st.undetermined.filter fun q ↦ q.1 ≤ u.1 ∧ q.2 ≤ u.2 ∧ A q.1 q.2 = 1).card -
        (st.minimalUndetermined.filter fun p ↦ p.1 ≤ u.1 ∧ p.2 ≤ u.2).card := by
    intro u; rw [← card_sdiff_of_subset (hsub_sdiff u)]; congr 1; ext q
    simp only [mem_sdiff, mem_filter, ReconstructState.mem_undetermined_iff, mem_union, not_or]
    tauto
  refine ⟨h1', h0, hdisj', ?_, ?_⟩
  · intro u hu
    rcases hcov u hu with ⟨rk, hrk, hcard⟩ | hdone
    · exact Or.inl ⟨rk - (st.minimalUndetermined.filter fun p ↦ p.1 ≤ u.1 ∧ p.2 ≤ u.2).card,
        mem_image.mpr ⟨(u.1, u.2, rk), hrk, rfl⟩, by rw [hcard_new u, hcard]⟩
    · refine Or.inr fun q hq1 hq2 hqu ↦ ?_
      simp only [ReconstructState.mem_undetermined_iff, mem_union, not_or] at hqu
      exact hdone q hq1 hq2 ((ReconstructState.mem_undetermined_iff st q).mpr ⟨hqu.1.1, hqu.2⟩)
  · intro t ht; simp only [mem_image] at ht; obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨hess, hcard⟩ := hrem s hs
    exact ⟨hess, by rw [hcard_new (s.1, s.2.1), hcard]⟩

/-- **Theorem (`\ref{lem:alg-works}`):** Running `reconstructFromRankedEss` on the line sums and
ranked essential set of any convex `(0,1)`-matrix `A` terminates in at most `m * n + 1` steps and
reconstructs `some A`. -/
theorem reconstructFromRankedEss_eq {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A) :
    reconstructFromRankedEss A.rowSum A.colSum (rankedEssentialSet A) = some A := by
  have hloop : ∀ k : ℕ, ∀ st : ReconstructState m n,
      ValidStateFor A st → st.undetermined.card < k →
      ∃ final, reconstructLoop A.rowSum A.colSum k st = some final ∧
        final.undetermined = ∅ ∧ ValidStateFor A final := by
    intro k; induction k with
    | zero => intro _ _ hk; omega
    | succ k ih =>
      intro st hst hk; rw [reconstructLoop_succ]
      by_cases hdone : st.undetermined = ∅
      · exact ⟨st, by simp [hdone], hdone, hst⟩
      · simp only [hdone, ↓reduceIte]
        let stf := st.fillCompletedLines A.rowSum A.colSum
        let st1 := stf.step1a
        have hstf := validStateFor_fillCompletedLines hA.isZeroOneValued hst
        have hst1 := validStateFor_step1a hA.isZeroOneValued hstf
        have hsub1 : st1.undetermined ⊆ st.undetermined := fun q hq ↦ by
          simp only [st1, stf, ReconstructState.mem_undetermined_iff,
            ReconstructState.step1a_ones, ReconstructState.fillCompletedLines_ones,
            ReconstructState.mem_step1a_zeros_iff,
            ReconstructState.mem_fillCompletedLines_zeros_iff, not_or] at hq ⊢
          exact ⟨hq.1, hq.2.1.1⟩
        have hclosed1 := step1a_fillCompletedLines_closed A.rowSum A.colSum
          (fillCompletedLines_idem A.rowSum A.colSum st)
        by_cases hdone1 : st1.undetermined = ∅
        · have hstep : reconstructStep A.rowSum A.colSum st = some st1 := by
            rw [reconstructStep_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hdone1 h
          rw [hstep]
          have hpos : 0 < st.undetermined.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hdone)
          exact ih st1 hst1 (by rw [hdone1, card_empty]; omega)
        · obtain ⟨st2, hst2eq, hst2⟩ := validStateFor_step1b hA hst1 hclosed1 (step1a_idem stf)
          have hstep : reconstructStep A.rowSum A.colSum st = some st2 := by
            rw [reconstructStep_def]; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdone1]; exact hst2eq
          rw [hstep]
          have hlt2 := card_undetermined_step1b_lt A.rowSum A.colSum
            (nonempty_iff_ne_empty.mpr hdone1) hst2eq
          have hle1 := card_le_card hsub1
          exact ih st2 hst2 (by omega)
  rw [reconstructFromRankedEss_def]
  let init : ReconstructState m n :=
    ReconstructState.fillCompletedLines A.rowSum A.colSum ⟨∅, ∅, rankedEssentialSet A⟩
  have hcard : init.undetermined.card < m * n + 1 := by
    have hle : init.undetermined.card ≤ (univ : Finset (Fin m × Fin n)).card := card_filter_le _ _
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hle; omega
  obtain ⟨final, hrun, hdone, hfinal⟩ := hloop (m * n + 1) init
    (validStateFor_fillCompletedLines hA.isZeroOneValued validStateFor_init) hcard
  rw [hrun]; dsimp only; simp only [hdone, ↓reduceIte]; congr 1; ext i j
  simp only [Matrix.of_apply]
  split_ifs with h1
  · exact (hfinal.1 (i, j) h1).symm
  · have hz : (i, j) ∈ final.zeros := by
      by_contra hnz
      have hm := (ReconstructState.mem_undetermined_iff final (i, j)).mpr ⟨h1, hnz⟩
      rw [hdone] at hm; simp at hm
    exact (hfinal.2.1 (i, j) hz).symm

/-- **Theorem (`\ref{lem:alg-works}`):** On any class $\mathcal{C}_{m,n}(R, S)$ of convex
`m × n` `(0,1)`-matrices with row sums `R` and column sums `S`, `rankedEssentialSet` is
injective. -/
theorem rankedEssentialSet_injOn_convexClass (R : Fin m → ℕ) (S : Fin n → ℕ) :
    Set.InjOn rankedEssentialSet (convexClass R S) := by
  intro A hA B hB hE; rw [mem_convexClass] at hA hB
  have ha := reconstructFromRankedEss_eq hA.1
  have hb := reconstructFromRankedEss_eq hB.1
  rw [hA.2.1, hA.2.2, hE, ← hB.2.1, ← hB.2.2, hb] at ha
  exact Option.some.inj ha.symm

/-- If `reconstructFromRankedEss R S E` returns `none`, no matrix in $\mathcal{C}_{m,n}(R, S)$
has ranked essential set `E`. -/
theorem not_exists_convexClass_of_reconstructFromRankedEss_eq_none
    {R : Fin m → ℕ} {S : Fin n → ℕ} {E : Finset (Fin m × Fin n × ℕ)}
    (hnone : reconstructFromRankedEss R S E = none) :
    ¬ ∃ A ∈ convexClass R S, rankedEssentialSet A = E := by
  rintro ⟨A, hA, hE⟩; rw [mem_convexClass] at hA
  have hsome := reconstructFromRankedEss_eq hA.1
  rw [hA.2.1, hA.2.2, hE, hnone] at hsome; cases hsome

/-- Any matrix `A ∈ \mathcal{C}_{m,n}(R, S)` with `rankedEssentialSet A = E` must coincide
with the output `B` of `reconstructFromRankedEss R S E`. -/
theorem eq_of_reconstructFromRankedEss_eq_some
    {R : Fin m → ℕ} {S : Fin n → ℕ} {E : Finset (Fin m × Fin n × ℕ)}
    {A B : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ convexClass R S)
    (hE : rankedEssentialSet A = E)
    (hsome : reconstructFromRankedEss R S E = some B) : A = B := by
  rw [mem_convexClass] at hA
  have ha := reconstructFromRankedEss_eq hA.1
  rw [hA.2.1, hA.2.2, hE, hsome] at ha; exact Option.some.inj ha.symm

/-! ### 5. Concrete benchmark checks -/

/-- Concrete benchmark: `reconstructFromRankedEss` recovers a `3 × 3` convex `(0,1)`-matrix
(`some A`) from its line sums and ranked essential set, in at most `3 * 3 + 1` steps. -/
theorem bench_reconstructFromRankedEss_some :
    let A : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j ↦
      if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ 1 ≤ j.1) then 1 else 0
    IsConvex A ∧
      reconstructFromRankedEss A.rowSum A.colSum (rankedEssentialSet A) = some A ∧
      reconstructFromRankedEssSteps A.rowSum A.colSum (rankedEssentialSet A) ≤ 3 * 3 + 1 := by
  decide

/-- Concrete benchmark: `reconstructFromRankedEss` returns `none` on an invalid rank witness
forcing negative rank in Step 1b. -/
theorem bench_reconstructFromRankedEss_none :
    reconstructFromRankedEss
      (fun _ : Fin 3 ↦ 1) (fun _ : Fin 3 ↦ 1)
      ({(⟨0, by decide⟩, ⟨0, by decide⟩, 0), (⟨1, by decide⟩, ⟨1, by decide⟩, 1)} :
        Finset (Fin 3 × Fin 3 × ℕ)) = none := by
  decide

end Papers.arxiv_2101_04148

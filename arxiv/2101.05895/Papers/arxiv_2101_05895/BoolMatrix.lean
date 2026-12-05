module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaël Jecker, "A Ramsey Theorem for Finite
   Monoids", arXiv:2101.05895, https://arxiv.org/abs/2101.05895. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2101_05895.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases

/-!
# Regular `𝒟`-Length of the Monoid of Boolean Matrices

Formalization of Section 4 (`sec:reglength`, `main.tex:1931–2915`), Theorem 2 (`thm:JLength`,
`main.tex:625–630`), and Appendix C (`app:mat`, `main.tex:3353–3473`) of Ismaël Jecker's
*A Ramsey Theorem for Finite Monoids* (`arXiv:2101.05895`):

- `BoolMatrix`: the monoid `B_n` of `n × n` Boolean matrices under Boolean matrix multiplication,
  with `|B_n| = 2^(n^2)`.
- Appendix C: `isStable_of_isIdempotentElem` (`lemma:characterisation_idempotent`),
  `positiveSet_disjoint`, `refRel_refl`, and `refRel_of_entry_eq_true`.
- Formalization note on `main.tex:2080–2090`: `refRel_of_col_zero`, `refRel_of_row_zero`, and
  concrete `3 × 3` counterexamples (`refRel_row_zero_counterexample`,
  `refRel_col_zero_counterexample`) for the swapped row/column remark.
- Section 4.1: `positiveSet_contains_of_absorb` (`lemma:clique_containment`),
  `freePair_of_absorb` (`lemma:incomparable_containment`), `eq_of_absorb_of_counts_eq`
  (`prop::upper_bound`), and the upper bound `L(B_n) ≤ (n^2 + n + 2) / 2`.
- Section 4.2: explicit lexicographic/row-erasing embedding `H_{(n^2 + n + 2) / 2} ↪ B_n`
  and **Theorem 2** (`regularDLength_boolMatrix`, `thm:JLength`):
  `L(B_n) = (n^2 + n + 2) / 2`.
-/

public section

namespace Papers.arxiv_2101_05895

section BoolMatrixDef

/-- The full monoid `B_n` of `n × n` Boolean matrices under Boolean matrix multiplication
(Sections 1.1 and 4, `main.tex:1935–1950`). -/
@[ext]
structure BoolMatrix (n : ℕ) where
  /-- The underlying `n × n` Boolean matrix. -/
  entry : Matrix (Fin n) (Fin n) Bool
  deriving DecidableEq

instance (n : ℕ) : Fintype (BoolMatrix n) :=
  Fintype.ofEquiv (Fin n → Fin n → Bool)
    ⟨fun f ↦ ⟨Matrix.of f⟩, fun A i j ↦ A.entry i j, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Table entry (`main.tex:571`): `|B_n| = 2 ^ (n ^ 2)`. -/
theorem card_boolMatrix (n : ℕ) : Fintype.card (BoolMatrix n) = 2 ^ (n ^ 2) := by
  rw [Fintype.card_congr
      ⟨fun A : BoolMatrix n ↦ fun i j ↦ A.entry i j, fun f ↦ ⟨Matrix.of f⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, sq]

instance (n : ℕ) : Monoid (BoolMatrix n) where
  one := ⟨Matrix.of fun i j ↦ decide (i = j)⟩
  mul A B := ⟨Matrix.of fun i k ↦ decide (∃ j : Fin n, A.entry i j = true ∧ B.entry j k = true)⟩
  mul_assoc A B C := by
    apply BoolMatrix.ext
    apply Matrix.ext
    intro i l
    change decide (∃ k : Fin n,
        decide (∃ j : Fin n, A.entry i j = true ∧ B.entry j k = true) = true ∧
        C.entry k l = true) =
      decide (∃ j : Fin n, A.entry i j = true ∧
        decide (∃ k : Fin n, B.entry j k = true ∧ C.entry k l = true) = true)
    simp only [decide_eq_true_eq, decide_eq_decide]
    constructor
    · rintro ⟨k, ⟨j, hij, hjk⟩, hkl⟩
      exact ⟨j, hij, k, hjk, hkl⟩
    · rintro ⟨j, hij, k, hjk, hkl⟩
      exact ⟨k, ⟨j, hij, hjk⟩, hkl⟩
  one_mul A := by
    apply BoolMatrix.ext
    apply Matrix.ext
    intro i k
    change decide (∃ j : Fin n, decide (i = j) = true ∧ A.entry j k = true) = A.entry i k
    simp only [decide_eq_true_eq]
    cases h : A.entry i k with
    | false =>
      simp [h]
    | true =>
      simp [h]
  mul_one A := by
    apply BoolMatrix.ext
    apply Matrix.ext
    intro i k
    change decide (∃ j : Fin n, A.entry i j = true ∧ decide (j = k) = true) = A.entry i k
    simp only [decide_eq_true_eq]
    cases h : A.entry i k with
    | false =>
      simp [h]
    | true =>
      simp [h]

/-- Characterization of a `true` entry in the identity Boolean matrix. -/
@[simp]
theorem BoolMatrix.one_entry_eq_true {n : ℕ} (i j : Fin n) :
    (1 : BoolMatrix n).entry i j = true ↔ i = j := by
  change decide (i = j) = true ↔ i = j
  exact decide_eq_true_iff

/-- Characterization of a `true` entry in a product of two Boolean matrices. -/
theorem BoolMatrix.mul_entry_eq_true {n : ℕ} (A B : BoolMatrix n) (i k : Fin n) :
    (A * B).entry i k = true ↔ ∃ j : Fin n, A.entry i j = true ∧ B.entry j k = true := by
  change decide (∃ j : Fin n, A.entry i j = true ∧ B.entry j k = true) = true ↔ _
  exact decide_eq_true_iff

/-- Entrywise equality criterion for Boolean matrices. -/
theorem BoolMatrix.ext_entry_eq_true {n : ℕ} {A B : BoolMatrix n}
    (h : ∀ i j : Fin n, A.entry i j = true ↔ B.entry i j = true) : A = B := by
  apply BoolMatrix.ext
  ext i j
  cases hA : A.entry i j <;> cases hB : B.entry i j
  · rfl
  · exact absurd ((h i j).mpr hB) (by simp [hA])
  · exact absurd ((h i j).mp hA) (by simp [hB])
  · rfl

end BoolMatrixDef

section AppendixCProperties

/-- A Boolean matrix `A ∈ B_n` is *stable* (`main.tex:1974–1981`) if for every entry
`A_{ik} = 1` there exists `j` with `A_{ij} = A_{jj} = A_{jk} = 1`. -/
def IsStable {n : ℕ} (A : BoolMatrix n) : Prop :=
  ∀ i k : Fin n, A.entry i k = true →
    ∃ j : Fin n, A.entry i j = true ∧ A.entry j j = true ∧ A.entry j k = true

/-- **Lemma `lemma:characterisation_idempotent`** (Appendix C, `main.tex:3359–3406`):
every idempotent Boolean matrix is stable. -/
theorem isStable_of_isIdempotentElem {n : ℕ} {A : BoolMatrix n} (hA : IsIdempotentElem A) :
    IsStable A := by
  intro i k hik
  -- Construct `seq : (m : ℕ) → Fin n` inductively with `A_{i, seq m} = 1` and
  -- `A_{seq s, seq t} = 1` for all `t < s`.
  have hstep : ∀ x : Fin n, A.entry i x = true →
      ∃ y : Fin n, A.entry i y = true ∧ A.entry y x = true := by
    intro x hx
    have hmul : (A * A).entry i x = true := by rw [hA.eq]; exact hx
    exact (BoolMatrix.mul_entry_eq_true A A i x).mp hmul
  let next : { x : Fin n // A.entry i x = true } → { x : Fin n // A.entry i x = true } :=
    fun p ↦ ⟨(hstep p.val p.property).choose, (hstep p.val p.property).choose_spec.1⟩
  have hnext_edge : ∀ p : { x : Fin n // A.entry i x = true },
      A.entry (next p).val p.val = true := fun p ↦ (hstep p.val p.property).choose_spec.2
  let seqSub : ℕ → { x : Fin n // A.entry i x = true } :=
    fun m ↦ Nat.rec ⟨k, hik⟩ (fun _ cur ↦ next cur) m
  let seq : ℕ → Fin n := fun m ↦ (seqSub m).val
  have hseq_i : ∀ m : ℕ, A.entry i (seq m) = true := fun m ↦ (seqSub m).property
  have hseq_step : ∀ m : ℕ, A.entry (seq (m + 1)) (seq m) = true := fun m ↦ hnext_edge (seqSub m)
  have hseq_trans : ∀ s t : ℕ, t < s → A.entry (seq s) (seq t) = true := by
    intro s
    induction s with
    | zero => intro t ht; omega
    | succ s ih =>
      intro t ht
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt
      · exact hseq_step t
      · have hmul : (A * A).entry (seq (s + 1)) (seq t) = true :=
          (BoolMatrix.mul_entry_eq_true A A _ _).mpr ⟨seq s, hseq_step s, ih t hlt⟩
        rwa [hA.eq] at hmul
  -- By pigeonhole on `Fin (n + 1) → Fin n`, there exist `s < t ≤ n` with `seq s = seq t`.
  have hnotinj : ¬ Function.Injective (fun m : Fin (n + 1) ↦ seq m.val) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle
    omega
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab_eq.symm (Ne.symm hab_ne)
      (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hab_ne (Fin.ext h.symm)))
  refine ⟨seq b.val, hseq_i b.val, ?_, ?_⟩
  · have hbt : A.entry (seq b.val) (seq a.val) = true := hseq_trans b.val a.val hlt
    rwa [hab_eq] at hbt
  · have hb0 : 0 < b.val := by omega
    exact hseq_trans b.val 0 hb0

/-- A (maximal) *positive set* of a Boolean matrix `A ∈ B_n` (`main.tex:2032–2048`, `2335`):
a non-empty subset `I ⊆ Fin n` on which all entries of `A` are `true`, maximal in the sense that
every `k ∉ I` fails to have `A_{ik} = A_{ki} = 1` for some `i ∈ I`. -/
def IsPositiveSet {n : ℕ} (A : BoolMatrix n) (I : Finset (Fin n)) : Prop :=
  I.Nonempty ∧
  (∀ i ∈ I, ∀ j ∈ I, A.entry i j = true) ∧
  (∀ k : Fin n, k ∉ I → ∃ i ∈ I, A.entry i k = false ∨ A.entry k i = false)

/-- **Lemma (Appendix C, `main.tex:3408–3433`)**: the positive sets of an idempotent Boolean matrix
are pairwise disjoint (equivalently, any two positive sets with a common element are equal). -/
theorem positiveSet_disjoint {n : ℕ} {A : BoolMatrix n} (hA : IsIdempotentElem A)
    {I J : Finset (Fin n)} (hI : IsPositiveSet A I) (hJ : IsPositiveSet A J)
    (hne : (I ∩ J).Nonempty) : I = J := by
  obtain ⟨k, hk⟩ := hne
  rw [Finset.mem_inter] at hk
  have hIJ : ∀ i ∈ I, ∀ j ∈ J, A.entry i j = true ∧ A.entry j i = true := by
    intro i hi j hj
    constructor
    · have hmul : (A * A).entry i j = true :=
        (BoolMatrix.mul_entry_eq_true A A i j).mpr ⟨k, hI.2.1 i hi k hk.1, hJ.2.1 k hk.2 j hj⟩
      rwa [hA.eq] at hmul
    · have hmul : (A * A).entry j i = true :=
        (BoolMatrix.mul_entry_eq_true A A j i).mpr ⟨k, hJ.2.1 j hj k hk.2, hI.2.1 k hk.1 i hi⟩
      rwa [hA.eq] at hmul
  apply Finset.Subset.antisymm
  · intro i hi
    by_contra hni
    obtain ⟨j, hj, hbad⟩ := hJ.2.2 i hni
    have ⟨hij, hji⟩ := hIJ i hi j hj
    rcases hbad with h1 | h2
    · rw [hji] at h1; cases h1
    · rw [hij] at h2; cases h2
  · intro j hj
    by_contra hnj
    obtain ⟨i, hi, hbad⟩ := hI.2.2 j hnj
    have ⟨hij, hji⟩ := hIJ i hi j hj
    rcases hbad with h1 | h2
    · rw [hij] at h1; cases h1
    · rw [hji] at h2; cases h2

/-- Every diagonal `1`-entry `A_{jj} = 1` of an idempotent matrix `A` belongs to a positive set of
`A`. -/
theorem exists_positiveSet_mem {n : ℕ} {A : BoolMatrix n} (hA : IsIdempotentElem A)
    {j : Fin n} (hjj : A.entry j j = true) :
    ∃ I : Finset (Fin n), IsPositiveSet A I ∧ j ∈ I := by
  let I : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦
    A.entry j k = true ∧ A.entry k j = true
  have hjI : j ∈ I := by simp [I, hjj]
  refine ⟨I, ⟨⟨j, hjI⟩, ?_, ?_⟩, hjI⟩
  · intro a ha b hb
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hmul : (A * A).entry a b = true :=
      (BoolMatrix.mul_entry_eq_true A A a b).mpr ⟨j, ha.2, hb.1⟩
    rwa [hA.eq] at hmul
  · intro k hk
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hk
    refine ⟨j, hjI, ?_⟩
    cases hjk : A.entry j k with
    | false => exact Or.inl rfl
    | true =>
      have hkj : A.entry k j ≠ true := hk hjk
      exact Or.inr (Bool.eq_false_iff.mpr hkj)

/-- The `Finset` of all positive sets of a Boolean matrix `A`. -/
noncomputable def positiveSets {n : ℕ} (A : BoolMatrix n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (IsPositiveSet A)

/-- Membership in `positiveSets A`. -/
theorem mem_positiveSets_iff {n : ℕ} {A : BoolMatrix n} {I : Finset (Fin n)} :
    I ∈ positiveSets A ↔ IsPositiveSet A I := by
  classical
  simp [positiveSets]

/-- An idempotent `n × n` Boolean matrix has at most `n` positive sets (`main.tex:2047`). -/
theorem card_positiveSets_le {n : ℕ} {A : BoolMatrix n} (hA : IsIdempotentElem A) :
    (positiveSets A).card ≤ n := by
  let pick : positiveSets A → Fin n := fun I ↦ (mem_positiveSets_iff.mp I.property).1.choose
  have hpick_mem : ∀ I : positiveSets A, pick I ∈ I.val := fun I ↦
    (mem_positiveSets_iff.mp I.property).1.choose_spec
  have hpick_inj : Function.Injective pick := by
    intro I J hIJ
    apply Subtype.ext
    refine positiveSet_disjoint hA (mem_positiveSets_iff.mp I.property)
      (mem_positiveSets_iff.mp J.property) ⟨pick I, Finset.mem_inter.mpr ⟨hpick_mem I, ?_⟩⟩
    rw [hIJ]
    exact hpick_mem J
  have hle := Fintype.card_le_of_injective pick hpick_inj
  simpa using hle

/-- The induced relation `i →_A j` (`\refrel_A`, `main.tex:2051–2060`):
`∀ i₂ j₂, A_{i₂ i} = 1 → A_{j j₂} = 1 → A_{i₂ j₂} = 1`. -/
def refRel {n : ℕ} (A : BoolMatrix n) (i j : Fin n) : Prop :=
  ∀ i₂ j₂ : Fin n, A.entry i₂ i = true → A.entry j j₂ = true → A.entry i₂ j₂ = true

/-- **Lemma (Appendix C, `main.tex:3435–3453`)**: for every idempotent Boolean matrix `A`, the
relation `refRel A` is reflexive. -/
theorem refRel_refl {n : ℕ} {A : BoolMatrix n} (hA : IsIdempotentElem A) (j : Fin n) :
    refRel A j j := by
  intro i₂ j₂ hi hj
  have hmul : (A * A).entry i₂ j₂ = true :=
    (BoolMatrix.mul_entry_eq_true A A i₂ j₂).mpr ⟨j, hi, hj⟩
  rwa [hA.eq] at hmul

/-- **Lemma (Appendix C, `main.tex:3455–3473`)**: for every idempotent Boolean matrix `A`,
`A_{ij} = 1` implies `i →_A j`. -/
theorem refRel_of_entry_eq_true {n : ℕ} {A : BoolMatrix n} (hA : IsIdempotentElem A)
    {i j : Fin n} (hij : A.entry i j = true) : refRel A i j := by
  intro i₂ j₂ hi hj
  have h1 : (A * A).entry i₂ j = true :=
    (BoolMatrix.mul_entry_eq_true A A i₂ j).mpr ⟨i, hi, hij⟩
  rw [hA.eq] at h1
  have h2 : (A * A).entry i₂ j₂ = true :=
    (BoolMatrix.mul_entry_eq_true A A i₂ j₂).mpr ⟨j, h1, hj⟩
  rwa [hA.eq] at h2

/-- Sharp repair of the first half of the observation at `main.tex:2080–2090`:
if the `i`-th *column* of `A` contains no `1`, then `i →_A j` for every `j`. -/
theorem refRel_of_col_zero {n : ℕ} {A : BoolMatrix n} {i : Fin n}
    (hcol : ∀ k : Fin n, A.entry k i = false) (j : Fin n) : refRel A i j := by
  intro i₂ _ hi _
  rw [hcol i₂] at hi
  cases hi

/-- Sharp repair of the second half of the observation at `main.tex:2080–2090`:
if the `j`-th *row* of `A` contains no `1`, then `i →_A j` for every `i`. -/
theorem refRel_of_row_zero {n : ℕ} {A : BoolMatrix n} {j : Fin n}
    (hrow : ∀ k : Fin n, A.entry j k = false) (i : Fin n) : refRel A i j := by
  intro _ j₂ _ hj
  rw [hrow j₂] at hj
  cases hj

/-- Counterexample to the literal row-zero observation at `main.tex:2080–2085`:
there exists an idempotent `3 × 3` Boolean matrix `A` whose `0`-th row is all zeros yet
`¬ refRel A 0 2`. -/
theorem refRel_row_zero_counterexample :
    ∃ A : BoolMatrix 3,
      IsIdempotentElem A ∧ (∀ k : Fin 3, A.entry 0 k = false) ∧ ¬ refRel A 0 2 := by
  let A : BoolMatrix 3 :=
    ⟨Matrix.of fun i j ↦ (i == 1 && (j == 0 || j == 1)) || (i == 2 && j == 2)⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [isIdempotentElem_iff]
    apply BoolMatrix.ext_entry_eq_true
    intro i j
    rw [BoolMatrix.mul_entry_eq_true]
    fin_cases i <;> fin_cases j <;> decide
  · decide
  · intro href
    have h10 : A.entry 1 0 = true := by decide
    have h22 : A.entry 2 2 = true := by decide
    have h12 : A.entry 1 2 = true := href 1 2 h10 h22
    have h12f : A.entry 1 2 = false := by decide
    rw [h12f] at h12
    cases h12

/-- Counterexample to the literal column-zero observation at `main.tex:2086–2090`:
there exists an idempotent `3 × 3` Boolean matrix `A` whose `0`-th column is all zeros yet
`¬ refRel A 2 0`. -/
theorem refRel_col_zero_counterexample :
    ∃ A : BoolMatrix 3,
      IsIdempotentElem A ∧ (∀ k : Fin 3, A.entry k 0 = false) ∧ ¬ refRel A 2 0 := by
  let A : BoolMatrix 3 :=
    ⟨Matrix.of fun i j ↦ (j == 1 && (i == 0 || i == 1)) || (i == 2 && j == 2)⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [isIdempotentElem_iff]
    apply BoolMatrix.ext_entry_eq_true
    intro i j
    rw [BoolMatrix.mul_entry_eq_true]
    fin_cases i <;> fin_cases j <;> decide
  · decide
  · intro href
    have h22 : A.entry 2 2 = true := by decide
    have h01 : A.entry 0 1 = true := by decide
    have h21 : A.entry 2 1 = true := href 2 1 h22 h01
    have h21f : A.entry 2 1 = false := by decide
    rw [h21f] at h21
    cases h21

/-- A *free pair* of a Boolean matrix `A ∈ B_n` (`main.tex:2061–2068`): a 2-element subset
`{i, j} ⊆ Fin n` (`i ≠ j`) incomparable under `refRel A`. -/
def IsFreePair {n : ℕ} (A : BoolMatrix n) (s : Finset (Fin n)) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ s = {i, j} ∧ ¬ refRel A i j ∧ ¬ refRel A j i

/-- The `Finset` of all free pairs of a Boolean matrix `A`. -/
noncomputable def freePairs {n : ℕ} (A : BoolMatrix n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (IsFreePair A)

/-- Membership in `freePairs A`. -/
theorem mem_freePairs_iff {n : ℕ} {A : BoolMatrix n} {s : Finset (Fin n)} :
    s ∈ freePairs A ↔ IsFreePair A s := by
  classical
  simp [freePairs]

/-- Every `n × n` Boolean matrix has at most `n.choose 2` (`n * (n - 1) / 2`) free pairs
(`main.tex:2067`). -/
theorem card_freePairs_le {n : ℕ} (A : BoolMatrix n) :
    (freePairs A).card ≤ n.choose 2 := by
  have hsub : freePairs A ⊆ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) := by
    intro s hs
    obtain ⟨i, j, hij, rfl, _, _⟩ := mem_freePairs_iff.mp hs
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hij⟩
  calc
    (freePairs A).card ≤ (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card :=
      Finset.card_le_card hsub
    _ = n.choose 2 := by simp

end AppendixCProperties

section UpperBound

/-- **Lemma `lemma:clique_containment`** (`main.tex:2315–2372`):
if `A, B ∈ B_n` are idempotent and `A * B = B = B * A`, then every positive set of `B` contains
a positive set of `A`. -/
theorem positiveSet_contains_of_absorb {n : ℕ} {A B : BoolMatrix n}
    (hA : IsIdempotentElem A) (hB : IsIdempotentElem B)
    (hAB : A * B = B) (hBA : B * A = B)
    {I : Finset (Fin n)} (hI : IsPositiveSet B I) :
    ∃ J : Finset (Fin n), IsPositiveSet A J ∧ J ⊆ I := by
  obtain ⟨i, hi⟩ := hI.1
  have hBii : B.entry i i = true := hI.2.1 i hi i hi
  have hBAii : (B * A).entry i i = true := by rw [hBA]; exact hBii
  obtain ⟨k, hBik, hAki⟩ := (BoolMatrix.mul_entry_eq_true B A i i).mp hBAii
  obtain ⟨j, hAkj, hAjj, hAji⟩ := isStable_of_isIdempotentElem hA k i hAki
  obtain ⟨J, hJ, hjJ⟩ := exists_positiveSet_mem hA hAjj
  refine ⟨J, hJ, ?_⟩
  -- For every `i₂ ∈ I` and `j₂, j₃ ∈ J`, `B_{j₂ i₂} = B_{i₂ j₃} = B_{j₂ j₃} = 1`.
  have hB_ji : ∀ i₂ ∈ I, ∀ j₂ ∈ J, B.entry j₂ i₂ = true := by
    intro i₂ hi₂ j₂ hj₂
    have h1 : (A * A).entry j₂ i = true :=
      (BoolMatrix.mul_entry_eq_true A A j₂ i).mpr ⟨j, hJ.2.1 j₂ hj₂ j hjJ, hAji⟩
    rw [hA.eq] at h1
    have h2 : (A * B).entry j₂ i₂ = true :=
      (BoolMatrix.mul_entry_eq_true A B j₂ i₂).mpr ⟨i, h1, hI.2.1 i hi i₂ hi₂⟩
    rwa [hAB] at h2
  have hB_ij : ∀ i₂ ∈ I, ∀ j₃ ∈ J, B.entry i₂ j₃ = true := by
    intro i₂ hi₂ j₃ hj₃
    have h1 : (B * B).entry i₂ k = true :=
      (BoolMatrix.mul_entry_eq_true B B i₂ k).mpr ⟨i, hI.2.1 i₂ hi₂ i hi, hBik⟩
    rw [hB.eq] at h1
    have h2 : (A * A).entry k j₃ = true :=
      (BoolMatrix.mul_entry_eq_true A A k j₃).mpr ⟨j, hAkj, hJ.2.1 j hjJ j₃ hj₃⟩
    rw [hA.eq] at h2
    have h3 : (B * A).entry i₂ j₃ = true :=
      (BoolMatrix.mul_entry_eq_true B A i₂ j₃).mpr ⟨k, h1, h2⟩
    rwa [hBA] at h3
  intro j₂ hj₂
  by_contra hnotI
  obtain ⟨i₂, hi₂, hbad⟩ := hI.2.2 j₂ hnotI
  rcases hbad with h1 | h2
  · rw [hB_ij i₂ hi₂ j₂ hj₂] at h1; cases h1
  · rw [hB_ji i₂ hi₂ j₂ hj₂] at h2; cases h2

/-- Contrapositive form of Lemma `lemma:incomparable_containment`:
if `B` is idempotent and `A * B = B = B * A`, then `i →_A j` implies `i →_B j`. -/
theorem refRel_mono_of_absorb {n : ℕ} {A B : BoolMatrix n} (hB : IsIdempotentElem B)
    (hAB : A * B = B) (hBA : B * A = B) {i j : Fin n} (h : refRel A i j) : refRel B i j := by
  intro i₂ j₂ hBi₂i hBjj₂
  have hBA' : (B * A).entry i₂ i = true := by rw [hBA]; exact hBi₂i
  obtain ⟨i₁, hBi₂i₁, hAi₁i⟩ := (BoolMatrix.mul_entry_eq_true B A i₂ i).mp hBA'
  have hAB' : (A * B).entry j j₂ = true := by rw [hAB]; exact hBjj₂
  obtain ⟨j₁, hAjj₁, hBj₁j₂⟩ := (BoolMatrix.mul_entry_eq_true A B j j₂).mp hAB'
  have hAi₁j₁ : A.entry i₁ j₁ = true := h i₁ j₁ hAi₁i hAjj₁
  have h1 : (A * B).entry i₁ j₂ = true :=
    (BoolMatrix.mul_entry_eq_true A B i₁ j₂).mpr ⟨j₁, hAi₁j₁, hBj₁j₂⟩
  rw [hAB] at h1
  have h2 : (B * B).entry i₂ j₂ = true :=
    (BoolMatrix.mul_entry_eq_true B B i₂ j₂).mpr ⟨i₁, hBi₂i₁, h1⟩
  rwa [hB.eq] at h2

/-- **Lemma `lemma:incomparable_containment`** (`main.tex:2374–2477`):
if `A, B ∈ B_n` are idempotent and `A * B = B = B * A`, then every free pair of `B` is a free pair
of `A`. -/
theorem freePair_of_absorb {n : ℕ} {A B : BoolMatrix n} (hB : IsIdempotentElem B)
    (hAB : A * B = B) (hBA : B * A = B) {s : Finset (Fin n)} (hs : IsFreePair B s) :
    IsFreePair A s := by
  obtain ⟨i, j, hij, rfl, h1, h2⟩ := hs
  exact ⟨i, j, hij, rfl, fun h ↦ h1 (refRel_mono_of_absorb hB hAB hBA h),
    fun h ↦ h2 (refRel_mono_of_absorb hB hAB hBA h)⟩

/-- Monotonicity of positive-set count along `A * B = B = B * A`. -/
theorem card_positiveSets_le_of_absorb {n : ℕ} {A B : BoolMatrix n}
    (hA : IsIdempotentElem A) (hB : IsIdempotentElem B)
    (hAB : A * B = B) (hBA : B * A = B) :
    (positiveSets B).card ≤ (positiveSets A).card := by
  let f : positiveSets B → positiveSets A := fun I ↦
    ⟨(positiveSet_contains_of_absorb hA hB hAB hBA (mem_positiveSets_iff.mp I.property)).choose,
     mem_positiveSets_iff.mpr
       (positiveSet_contains_of_absorb hA hB hAB hBA
         (mem_positiveSets_iff.mp I.property)).choose_spec.1⟩
  have hf_sub : ∀ I : positiveSets B, (f I).val ⊆ I.val := fun I ↦
    (positiveSet_contains_of_absorb hA hB hAB hBA
      (mem_positiveSets_iff.mp I.property)).choose_spec.2
  have hf_inj : Function.Injective f := by
    intro I₁ I₂ hfeq
    apply Subtype.ext
    obtain ⟨x, hx⟩ := (mem_positiveSets_iff.mp (f I₁).property).1
    have hx₁ : x ∈ I₁.val := hf_sub I₁ hx
    have hx₂ : x ∈ I₂.val := hf_sub I₂ (hfeq ▸ hx)
    exact positiveSet_disjoint hB (mem_positiveSets_iff.mp I₁.property)
      (mem_positiveSets_iff.mp I₂.property) ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩
  have hle := Fintype.card_le_of_injective f hf_inj
  simpa using hle

/-- Monotonicity of free-pair count along `A * B = B = B * A`. -/
theorem card_freePairs_le_of_absorb {n : ℕ} {A B : BoolMatrix n} (hB : IsIdempotentElem B)
    (hAB : A * B = B) (hBA : B * A = B) :
    (freePairs B).card ≤ (freePairs A).card := by
  apply Finset.card_le_card
  intro s hs
  exact mem_freePairs_iff.mpr (freePair_of_absorb hB hAB hBA (mem_freePairs_iff.mp hs))

/-- **Lemma `prop::upper_bound`** (`main.tex:2480–2613`):
if `A, B ∈ B_n` are idempotent, `A * B = B = B * A`, and `A` and `B` have the same number of
positive sets and the same number of free pairs, then `A = B`. -/
theorem eq_of_absorb_of_counts_eq {n : ℕ} {A B : BoolMatrix n}
    (hA : IsIdempotentElem A) (hB : IsIdempotentElem B)
    (hAB : A * B = B) (hBA : B * A = B)
    (hpos : (positiveSets A).card = (positiveSets B).card)
    (hfree : (freePairs A).card = (freePairs B).card) : A = B := by
  -- Construct the injection `f : positiveSets B → positiveSets A` choosing `J ⊆ I`.
  let f : positiveSets B → positiveSets A := fun I ↦
    ⟨(positiveSet_contains_of_absorb hA hB hAB hBA (mem_positiveSets_iff.mp I.property)).choose,
     mem_positiveSets_iff.mpr
       (positiveSet_contains_of_absorb hA hB hAB hBA
         (mem_positiveSets_iff.mp I.property)).choose_spec.1⟩
  have hf_sub : ∀ I : positiveSets B, (f I).val ⊆ I.val := fun I ↦
    (positiveSet_contains_of_absorb hA hB hAB hBA
      (mem_positiveSets_iff.mp I.property)).choose_spec.2
  have hf_inj : Function.Injective f := by
    intro I₁ I₂ hfeq
    apply Subtype.ext
    obtain ⟨x, hx⟩ := (mem_positiveSets_iff.mp (f I₁).property).1
    exact positiveSet_disjoint hB (mem_positiveSets_iff.mp I₁.property)
      (mem_positiveSets_iff.mp I₂.property)
      ⟨x, Finset.mem_inter.mpr ⟨hf_sub I₁ hx, hf_sub I₂ (hfeq ▸ hx)⟩⟩
  have hcard_eq : Fintype.card (positiveSets B) = Fintype.card (positiveSets A) := by
    simp [hpos]
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
  -- Claim 1: every positive set of `A` is contained in a positive set of `B`.
  have hClaim1 : ∀ J : Finset (Fin n), IsPositiveSet A J →
      ∃ I : Finset (Fin n), IsPositiveSet B I ∧ J ⊆ I := by
    intro J hJ
    obtain ⟨I, hIf⟩ := hf_surj ⟨J, mem_positiveSets_iff.mpr hJ⟩
    have hval : (f I).val = J := congrArg Subtype.val hIf
    exact ⟨I.val, mem_positiveSets_iff.mp I.property, hval ▸ hf_sub I⟩
  -- Claim 2: any two positive sets of `A` contained in the same positive set of `B` are equal.
  have hClaim2 : ∀ I J₁ J₂ : Finset (Fin n),
      IsPositiveSet B I → IsPositiveSet A J₁ → IsPositiveSet A J₂ →
      J₁ ⊆ I → J₂ ⊆ I → J₁ = J₂ := by
    intro I J₁ J₂ hI hJ₁ hJ₂ hsub₁ hsub₂
    obtain ⟨I₁, hI₁f⟩ := hf_surj ⟨J₁, mem_positiveSets_iff.mpr hJ₁⟩
    obtain ⟨I₂, hI₂f⟩ := hf_surj ⟨J₂, mem_positiveSets_iff.mpr hJ₂⟩
    have hval₁ : (f I₁).val = J₁ := congrArg Subtype.val hI₁f
    have hval₂ : (f I₂).val = J₂ := congrArg Subtype.val hI₂f
    obtain ⟨x₁, hx₁⟩ := hJ₁.1
    obtain ⟨x₂, hx₂⟩ := hJ₂.1
    have hI₁_eq : I₁.val = I := positiveSet_disjoint hB (mem_positiveSets_iff.mp I₁.property) hI
      ⟨x₁, Finset.mem_inter.mpr ⟨hf_sub I₁ (hval₁.symm ▸ hx₁), hsub₁ hx₁⟩⟩
    have hI₂_eq : I₂.val = I := positiveSet_disjoint hB (mem_positiveSets_iff.mp I₂.property) hI
      ⟨x₂, Finset.mem_inter.mpr ⟨hf_sub I₂ (hval₂.symm ▸ hx₂), hsub₂ hx₂⟩⟩
    have hI12 : I₁ = I₂ := Subtype.ext (hI₁_eq.trans hI₂_eq.symm)
    have hJ12 : (⟨J₁, mem_positiveSets_iff.mpr hJ₁⟩ : positiveSets A) =
        ⟨J₂, mem_positiveSets_iff.mpr hJ₂⟩ := by
      rw [← hI₁f, ← hI₂f, hI12]
    exact congrArg Subtype.val hJ12
  -- Claim 3: `freePairs A = freePairs B`.
  have hClaim3 : freePairs A = freePairs B := by
    have hsub : freePairs B ⊆ freePairs A := fun s hs ↦
      mem_freePairs_iff.mpr (freePair_of_absorb hB hAB hBA (mem_freePairs_iff.mp hs))
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hfree)).symm
  -- Now prove `A_{ik} = 1 ↔ B_{ik} = 1` for all `i, k`.
  apply BoolMatrix.ext_entry_eq_true
  intro i k
  constructor
  · -- Direction 1: `A_{ik} = 1 → B_{ik} = 1`.
    intro hAik
    obtain ⟨j, hAij, hAjj, hAjk⟩ := isStable_of_isIdempotentElem hA i k hAik
    obtain ⟨J, hJ, hjJ⟩ := exists_positiveSet_mem hA hAjj
    obtain ⟨I, hI, hJI⟩ := hClaim1 J hJ
    have hBjj : B.entry j j = true := hI.2.1 j (hJI hjJ) j (hJI hjJ)
    have h1 : (A * B).entry i j = true :=
      (BoolMatrix.mul_entry_eq_true A B i j).mpr ⟨j, hAij, hBjj⟩
    rw [hAB] at h1
    have h2 : (B * A).entry i k = true :=
      (BoolMatrix.mul_entry_eq_true B A i k).mpr ⟨j, h1, hAjk⟩
    rwa [hBA] at h2
  · -- Direction 2: `B_{ik} = 1 → A_{ik} = 1`.
    intro hBik
    have hABA : (A * B * A).entry i k = true := by rw [hAB, hBA]; exact hBik
    obtain ⟨k₂, hABik₂, hAk₂k⟩ := (BoolMatrix.mul_entry_eq_true (A * B) A i k).mp hABA
    obtain ⟨i₂, hAii₂, hBi₂k₂⟩ := (BoolMatrix.mul_entry_eq_true A B i k₂).mp hABik₂
    obtain ⟨i₁, hAii₁, hAi₁i₁, hAi₁i₂⟩ := isStable_of_isIdempotentElem hA i i₂ hAii₂
    obtain ⟨j₁, hAk₂j₁, hAj₁j₁, hAj₁k⟩ := isStable_of_isIdempotentElem hA k₂ k hAk₂k
    have hBi₁j₁ : B.entry i₁ j₁ = true := by
      have h1 : (A * B).entry i₁ k₂ = true :=
        (BoolMatrix.mul_entry_eq_true A B i₁ k₂).mpr ⟨i₂, hAi₁i₂, hBi₂k₂⟩
      rw [hAB] at h1
      have h2 : (B * A).entry i₁ j₁ = true :=
        (BoolMatrix.mul_entry_eq_true B A i₁ j₁).mpr ⟨k₂, h1, hAk₂j₁⟩
      rwa [hBA] at h2
    have hrefB : refRel B i₁ j₁ := refRel_of_entry_eq_true hB hBi₁j₁
    have hcompA : refRel A i₁ j₁ ∨ refRel A j₁ i₁ := by
      by_cases heq : i₁ = j₁
      · subst heq; exact Or.inl (refRel_refl hA i₁)
      · by_contra hneither
        push Not at hneither
        have hfreeA : ({i₁, j₁} : Finset (Fin n)) ∈ freePairs A :=
          mem_freePairs_iff.mpr ⟨i₁, j₁, heq, rfl, hneither.1, hneither.2⟩
        rw [hClaim3] at hfreeA
        obtain ⟨u, v, huv, hpair, hnuv, hnvu⟩ := mem_freePairs_iff.mp hfreeA
        have hi₁_mem : i₁ ∈ ({u, v} : Finset (Fin n)) := hpair ▸ (by simp)
        have hj₁_mem : j₁ ∈ ({u, v} : Finset (Fin n)) := hpair ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁_mem hj₁_mem
        rcases hi₁_mem with rfl | rfl <;> rcases hj₁_mem with rfl | rfl
        · exact heq rfl
        · exact hnuv hrefB
        · exact hnvu hrefB
        · exact heq rfl
    have hAi₁j₁ : A.entry i₁ j₁ = true := by
      rcases hcompA with h1 | h2
      · exact h1 i₁ j₁ hAi₁i₁ hAj₁j₁
      · have hAj₁i₁ : A.entry j₁ i₁ = true := h2 j₁ i₁ hAj₁j₁ hAi₁i₁
        have hBj₁i₁ : B.entry j₁ i₁ = true := by
          have h3 : (A * B).entry j₁ j₁ = true :=
            (BoolMatrix.mul_entry_eq_true A B j₁ j₁).mpr ⟨i₁, hAj₁i₁, hBi₁j₁⟩
          rw [hAB] at h3
          have h4 : (B * A).entry j₁ i₁ = true :=
            (BoolMatrix.mul_entry_eq_true B A j₁ i₁).mpr ⟨j₁, h3, hAj₁i₁⟩
          rwa [hBA] at h4
        have hBi₁i₁ : B.entry i₁ i₁ = true := by
          have h3 : (B * B).entry i₁ i₁ = true :=
            (BoolMatrix.mul_entry_eq_true B B i₁ i₁).mpr ⟨j₁, hBi₁j₁, hBj₁i₁⟩
          rwa [hB.eq] at h3
        obtain ⟨I, hI, hi₁I⟩ := exists_positiveSet_mem hB hBi₁i₁
        have hj₁I : j₁ ∈ I := by
          by_contra hnot
          obtain ⟨w, hwI, hbad⟩ := hI.2.2 j₁ hnot
          have hBwj₁ : B.entry w j₁ = true := by
            have hm : (B * B).entry w j₁ = true :=
              (BoolMatrix.mul_entry_eq_true B B w j₁).mpr ⟨i₁, hI.2.1 w hwI i₁ hi₁I, hBi₁j₁⟩
            rwa [hB.eq] at hm
          have hBj₁w : B.entry j₁ w = true := by
            have hm : (B * B).entry j₁ w = true :=
              (BoolMatrix.mul_entry_eq_true B B j₁ w).mpr ⟨i₁, hBj₁i₁, hI.2.1 i₁ hi₁I w hwI⟩
            rwa [hB.eq] at hm
          rcases hbad with h1 | h2
          · rw [hBwj₁] at h1; cases h1
          · rw [hBj₁w] at h2; cases h2
        obtain ⟨J₁, hJ₁, hi₁J₁⟩ := exists_positiveSet_mem hA hAi₁i₁
        obtain ⟨J₂, hJ₂, hj₁J₂⟩ := exists_positiveSet_mem hA hAj₁j₁
        obtain ⟨I₁, hI₁, hJ₁I₁⟩ := hClaim1 J₁ hJ₁
        obtain ⟨I₂, hI₂, hJ₂I₂⟩ := hClaim1 J₂ hJ₂
        have hI₁_eq : I₁ = I := positiveSet_disjoint hB hI₁ hI
          ⟨i₁, Finset.mem_inter.mpr ⟨hJ₁I₁ hi₁J₁, hi₁I⟩⟩
        have hI₂_eq : I₂ = I := positiveSet_disjoint hB hI₂ hI
          ⟨j₁, Finset.mem_inter.mpr ⟨hJ₂I₂ hj₁J₂, hj₁I⟩⟩
        have hJ_eq : J₁ = J₂ :=
          hClaim2 I J₁ J₂ hI hJ₁ hJ₂ (hI₁_eq ▸ hJ₁I₁) (hI₂_eq ▸ hJ₂I₂)
        exact hJ₁.2.1 i₁ hi₁J₁ j₁ (hJ_eq ▸ hj₁J₂)
    have h1 : (A * A).entry i j₁ = true :=
      (BoolMatrix.mul_entry_eq_true A A i j₁).mpr ⟨i₁, hAii₁, hAi₁j₁⟩
    rw [hA.eq] at h1
    have h2 : (A * A).entry i k = true :=
      (BoolMatrix.mul_entry_eq_true A A i k).mpr ⟨j₁, h1, hAj₁k⟩
    rwa [hA.eq] at h2

/-- Arithmetic identity `n + n.choose 2 + 1 = (n^2 + n + 2) / 2` for all `n ∈ ℕ`. -/
theorem nat_add_choose_two_add_one (n : ℕ) :
    n + n.choose 2 + 1 = (n ^ 2 + n + 2) / 2 := by
  rw [Nat.choose_two_right]
  cases n with
  | zero => decide
  | succ m =>
    rw [Nat.add_sub_cancel]
    have hmul : (m + 1) * m = 2 * ((m + 1) * m / 2) := by
      have heven : Even ((m + 1) * m) := Nat.even_mul_pred_self (m + 1)
      obtain ⟨k, hk⟩ := heven
      omega
    have hsq : (m + 1) ^ 2 + (m + 1) + 2 = 2 * ((m + 1) + (m + 1) * m / 2 + 1) := by
      have : (m + 1) ^ 2 = (m + 1) * m + (m + 1) := by
        rw [sq, Nat.mul_succ]
      omega
    omega

/-- Upper bound of Theorem 2 (`main.tex:2253–2312`): `L(B_n) ≤ (n^2 + n + 2) / 2`. -/
theorem regularDLength_boolMatrix_le (n : ℕ) :
    regularDLength (BoolMatrix n) ≤ (n ^ 2 + n + 2) / 2 := by
  rw [regularDLength_le_iff]
  intro m hm
  obtain ⟨hm_nz, φ, hφ⟩ := hm.exists_hom
  -- Potential function `Φ(i) = |positiveSets (φ i)| + |freePairs (φ i)|` is strictly decreasing.
  let pot : Fin m → ℕ := fun i ↦
    (positiveSets (φ ⟨i⟩)).card + (freePairs (φ ⟨i⟩)).card
  have hpot_le : ∀ i : Fin m, pot i ≤ n + n.choose 2 := fun i ↦
    Nat.add_le_add (card_positiveSets_le ((MaxMonoid.isIdempotentElem ⟨i⟩).map φ))
      (card_freePairs_le (φ ⟨i⟩))
  have hpot_strict : StrictAnti pot := by
    intro i j hij
    have hAi : IsIdempotentElem (φ ⟨i⟩) := (MaxMonoid.isIdempotentElem ⟨i⟩).map φ
    have hAj : IsIdempotentElem (φ ⟨j⟩) := (MaxMonoid.isIdempotentElem ⟨j⟩).map φ
    have hAB : φ ⟨i⟩ * φ ⟨j⟩ = φ ⟨j⟩ := by
      rw [← map_mul]
      congr 1
      apply MaxMonoid.ext
      rw [MaxMonoid.val_mul]
      exact max_eq_right hij.le
    have hBA : φ ⟨j⟩ * φ ⟨i⟩ = φ ⟨j⟩ := by
      rw [← map_mul]
      congr 1
      apply MaxMonoid.ext
      rw [MaxMonoid.val_mul]
      exact max_eq_left hij.le
    have h1 := card_positiveSets_le_of_absorb hAi hAj hAB hBA
    have h2 := card_freePairs_le_of_absorb hAj hAB hBA
    have hne : φ ⟨i⟩ ≠ φ ⟨j⟩ := fun h ↦
      (ne_of_lt hij) (congrArg MaxMonoid.val (hφ h))
    have hnot_both : ¬ ((positiveSets (φ ⟨i⟩)).card = (positiveSets (φ ⟨j⟩)).card ∧
        (freePairs (φ ⟨i⟩)).card = (freePairs (φ ⟨j⟩)).card) := fun ⟨hp, hf⟩ ↦
      hne (eq_of_absorb_of_counts_eq hAi hAj hAB hBA hp hf)
    dsimp only [pot]
    omega
  have hle_fin : m ≤ n + n.choose 2 + 1 := by
    let f : Fin m → Fin (n + n.choose 2 + 1) := fun i ↦ ⟨pot i, Nat.lt_succ_of_le (hpot_le i)⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      hpot_strict.injective (congrArg Fin.val hab)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simpa using hcard
  rw [← nat_add_choose_two_add_one n]
  exact hle_fin

end UpperBound

section LowerBound

/-- The `Finset` of strictly upper-triangular index pairs `(i, j)` with `i < j`, ordered
lexicographically (`main.tex:2676–2682`). -/
private def upperPairFinset (n : ℕ) : Finset (Fin n ×ₗ Fin n) :=
  Finset.univ.filter fun p : Fin n ×ₗ Fin n ↦ (ofLex p).1 < (ofLex p).2

/-- The number of strictly upper-triangular pairs `(i, j)` in `Fin n × Fin n` is `n.choose 2`. -/
private lemma card_upperPairFinset (n : ℕ) : (upperPairFinset n).card = n.choose 2 := by
  let f : upperPairFinset n → Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) :=
    fun p ↦ ⟨{(ofLex p.val).1, (ofLex p.val).2}, by
      have hlt : (ofLex p.val).1 < (ofLex p.val).2 :=
        (Finset.mem_filter.mp p.property).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro p q hpq
      have hset : ({(ofLex p.val).1, (ofLex p.val).2} : Finset (Fin n)) =
          {(ofLex q.val).1, (ofLex q.val).2} := congrArg Subtype.val hpq
      have hp : (ofLex p.val).1 < (ofLex p.val).2 := (Finset.mem_filter.mp p.property).2
      have hq : (ofLex q.val).1 < (ofLex q.val).2 := (Finset.mem_filter.mp q.property).2
      have h1 : (ofLex p.val).1 ∈ ({(ofLex q.val).1, (ofLex q.val).2} : Finset (Fin n)) :=
        hset ▸ (by simp)
      have h2 : (ofLex p.val).2 ∈ ({(ofLex q.val).1, (ofLex q.val).2} : Finset (Fin n)) :=
        hset ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      apply Subtype.ext
      apply ofLex.injective
      apply Prod.ext
      · rcases h1 with h1a | h1b
        · exact h1a
        · rcases h2 with h2a | h2b
          · omega
          · omega
      · rcases h2 with h2a | h2b
        · rcases h1 with h1a | h1b
          · omega
          · omega
        · exact h2b
    · intro s
      obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp s.property).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨⟨toLex (a, b), by simp [upperPairFinset, hlt]⟩, ?_⟩
        apply Subtype.ext
        exact hs_eq.symm
      · refine ⟨⟨toLex (b, a), by simp [upperPairFinset, hgt]⟩, ?_⟩
        apply Subtype.ext
        rw [hs_eq, Finset.pair_comm]
        rfl
  have hcard := Fintype.card_of_bijective hf_bij
  simpa using hcard

/-- Lexicographic order embedding of strictly upper-triangular pairs `p_0 < ⋯ < p_{g(n)-1}`. -/
private noncomputable def upperPairEmb (n : ℕ) : Fin (n.choose 2) ↪o Fin n ×ₗ Fin n :=
  (upperPairFinset n).orderEmbOfFin (card_upperPairFinset n)

private lemma upperPairEmb_lt {n : ℕ} (r : Fin (n.choose 2)) :
    (ofLex (upperPairEmb n r)).1 < (ofLex (upperPairEmb n r)).2 := by
  have hmem : upperPairEmb n r ∈ upperPairFinset n :=
    Finset.orderEmbOfFin_mem (upperPairFinset n) (card_upperPairFinset n) r
  exact (Finset.mem_filter.mp hmem).2

private lemma exists_upperPairEmb_eq {n : ℕ} {i j : Fin n} (hij : i < j) :
    ∃ r : Fin (n.choose 2), upperPairEmb n r = toLex (i, j) := by
  have hmem : toLex (i, j) ∈ upperPairFinset n := by
    simp [upperPairFinset, hij]
  have hrange : toLex (i, j) ∈ Set.range (upperPairEmb n) := by
    rw [upperPairEmb, Finset.range_orderEmbOfFin]
    exact hmem
  exact hrange

/-- The `m`-th matrix in the lower-bound chain of Section 4.2 (`main.tex:2658–2724`), indexed by
`m : Fin ((n^2 + n + 2) / 2)`:
- for `m ≤ g(n) = n.choose 2`: diagonal `1`'s plus strictly upper-triangular pairs `< p_m` in
  lexicographic order;
- for `m = g(n) + r` (`1 ≤ r ≤ n`): upper-triangular `1`'s in rows `< n - r`. -/
private noncomputable def lowerBoundMatrix (n : ℕ) (m : ℕ) : BoolMatrix n := by
  classical
  exact ⟨Matrix.of fun i j ↦
    if m ≤ n.choose 2 then
      decide (i = j ∨ (i < j ∧ ∃ r : Fin (n.choose 2), r.val < m ∧ upperPairEmb n r = toLex (i, j)))
    else
      decide (i ≤ j ∧ i.val < n - (m - n.choose 2))⟩

private lemma lowerBoundMatrix_entry_le {n m : ℕ} (hm : m ≤ n.choose 2) (i j : Fin n) :
    (lowerBoundMatrix n m).entry i j = true ↔
      i = j ∨ (i < j ∧ ∃ r : Fin (n.choose 2), r.val < m ∧ upperPairEmb n r = toLex (i, j)) := by
  classical
  change (if m ≤ n.choose 2 then _ else _) = true ↔ _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), decide_eq_true_iff]

private lemma lowerBoundMatrix_entry_gt {n m : ℕ} (hm : n.choose 2 < m) (i j : Fin n) :
    (lowerBoundMatrix n m).entry i j = true ↔ i ≤ j ∧ i.val < n - (m - n.choose 2) := by
  classical
  change (if m ≤ n.choose 2 then _ else _) = true ↔ _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hm)), decide_eq_true_iff]

/-- Every matrix `lowerBoundMatrix n m` is upper triangular (`A_{ij} = 1 → i ≤ j`). -/
private lemma lowerBoundMatrix_le_of_entry {n m : ℕ} {i j : Fin n}
    (h : (lowerBoundMatrix n m).entry i j = true) : i ≤ j := by
  by_cases hm : m ≤ n.choose 2
  · rw [lowerBoundMatrix_entry_le hm] at h
    rcases h with rfl | ⟨hlt, _⟩
    · exact le_rfl
    · exact hlt.le
  · rw [lowerBoundMatrix_entry_gt (not_le.mp hm)] at h
    exact h.1

/-- Monotonicity in `m` on the first phase `m ≤ m' ≤ g(n)`. -/
private lemma lowerBoundMatrix_mono_first {n m m' : ℕ} (hmm' : m ≤ m') (hm' : m' ≤ n.choose 2)
    {i j : Fin n} (h : (lowerBoundMatrix n m).entry i j = true) :
    (lowerBoundMatrix n m').entry i j = true := by
  rw [lowerBoundMatrix_entry_le (le_trans hmm' hm')] at h
  rw [lowerBoundMatrix_entry_le hm']
  rcases h with rfl | ⟨hlt, r, hr, heq⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hlt, r, lt_of_lt_of_le hr hmm', heq⟩

/-- Proof that `lowerBoundMatrix n` satisfies the max-monoid multiplication law
(`main.tex:2730–2770`). -/
private lemma lowerBoundMatrix_mul {n m m' : ℕ} (hmm' : m ≤ m') :
    lowerBoundMatrix n m * lowerBoundMatrix n m' = lowerBoundMatrix n m' ∧
    lowerBoundMatrix n m' * lowerBoundMatrix n m = lowerBoundMatrix n m' := by
  -- Helper: `(A * B)_{ik} = 1 → B_{ik} = 1` and `(B * A)_{ik} = 1 → B_{ik} = 1`.
  have hupper : ∀ i k : Fin n,
      ((lowerBoundMatrix n m * lowerBoundMatrix n m').entry i k = true ∨
       (lowerBoundMatrix n m' * lowerBoundMatrix n m).entry i k = true) →
      (lowerBoundMatrix n m').entry i k = true := by
    intro i k hor
    by_cases hm' : m' ≤ n.choose 2
    · -- First phase: `m ≤ m' ≤ g(n)`.
      have hboth : ∃ j : Fin n,
          (lowerBoundMatrix n m').entry i j = true ∧ (lowerBoundMatrix n m').entry j k = true := by
        rcases hor with h1 | h2
        · obtain ⟨j, hij, hjk⟩ := (BoolMatrix.mul_entry_eq_true _ _ i k).mp h1
          exact ⟨j, lowerBoundMatrix_mono_first hmm' hm' hij, hjk⟩
        · obtain ⟨j, hij, hjk⟩ := (BoolMatrix.mul_entry_eq_true _ _ i k).mp h2
          exact ⟨j, hij, lowerBoundMatrix_mono_first hmm' hm' hjk⟩
      obtain ⟨j, hij, hjk⟩ := hboth
      have hle1 : i ≤ j := lowerBoundMatrix_le_of_entry hij
      have hle2 : j ≤ k := lowerBoundMatrix_le_of_entry hjk
      rcases eq_or_lt_of_le hle1 with rfl | hij_lt
      · exact hjk
      · rcases eq_or_lt_of_le hle2 with rfl | hjk_lt
        · exact hij
        · -- `i < j < k`: `(i, k) <_{lex} (j, k)`, so `r(i, k) < r(j, k) < m'`.
          have hik_lt : i < k := lt_trans hij_lt hjk_lt
          rw [lowerBoundMatrix_entry_le hm'] at hjk
          rcases hjk with hjk_eq | ⟨_, r_jk, hr_jk_lt, hr_jk_eq⟩
          · exact absurd hjk_eq (ne_of_lt hjk_lt)
          · obtain ⟨r_ik, hr_ik_eq⟩ := exists_upperPairEmb_eq hik_lt
            have hlex : upperPairEmb n r_ik < upperPairEmb n r_jk := by
              rw [hr_ik_eq, hr_jk_eq]
              exact Prod.Lex.left k k hij_lt
            have hr_lt : r_ik < r_jk := (upperPairEmb n).lt_iff_lt.mp hlex
            rw [lowerBoundMatrix_entry_le hm']
            exact Or.inr ⟨hik_lt, r_ik, lt_trans hr_lt hr_jk_lt, hr_ik_eq⟩
    · -- Second phase: `m' > g(n)`.
      have hm'_gt : n.choose 2 < m' := not_le.mp hm'
      rw [lowerBoundMatrix_entry_gt hm'_gt]
      rcases hor with h1 | h2
      · obtain ⟨j, hij, hjk⟩ := (BoolMatrix.mul_entry_eq_true _ _ i k).mp h1
        have hle1 : i ≤ j := lowerBoundMatrix_le_of_entry hij
        rw [lowerBoundMatrix_entry_gt hm'_gt] at hjk
        exact ⟨le_trans hle1 hjk.1, lt_of_le_of_lt (Fin.le_def.mp hle1) hjk.2⟩
      · obtain ⟨j, hij, hjk⟩ := (BoolMatrix.mul_entry_eq_true _ _ i k).mp h2
        have hle2 : j ≤ k := lowerBoundMatrix_le_of_entry hjk
        rw [lowerBoundMatrix_entry_gt hm'_gt] at hij
        exact ⟨le_trans hij.1 hle2, hij.2⟩
  -- Helper: `B_{ik} = 1 → (A * B)_{ik} = 1 ∧ (B * A)_{ik} = 1`.
  have hlower : ∀ i k : Fin n,
      (lowerBoundMatrix n m').entry i k = true →
      (lowerBoundMatrix n m * lowerBoundMatrix n m').entry i k = true ∧
      (lowerBoundMatrix n m' * lowerBoundMatrix n m).entry i k = true := by
    intro i k hBik
    by_cases hm : m ≤ n.choose 2
    · -- `lowerBoundMatrix n m` has all `1`'s on the diagonal.
      have hdiag : ∀ a : Fin n, (lowerBoundMatrix n m).entry a a = true := fun a ↦
        (lowerBoundMatrix_entry_le hm a a).mpr (Or.inl rfl)
      exact ⟨(BoolMatrix.mul_entry_eq_true _ _ i k).mpr ⟨i, hdiag i, hBik⟩,
             (BoolMatrix.mul_entry_eq_true _ _ i k).mpr ⟨k, hBik, hdiag k⟩⟩
    · -- Both `m` and `m'` are in the second phase (`g(n) < m ≤ m'`).
      have hm_gt : n.choose 2 < m := not_le.mp hm
      have hm'_gt : n.choose 2 < m' := lt_of_lt_of_le hm_gt hmm'
      have hBik' := (lowerBoundMatrix_entry_gt hm'_gt i k).mp hBik
      have hi_lt_m : i.val < n - (m - n.choose 2) := by omega
      have hAii : (lowerBoundMatrix n m).entry i i = true :=
        (lowerBoundMatrix_entry_gt hm_gt i i).mpr ⟨le_rfl, hi_lt_m⟩
      have hAik : (lowerBoundMatrix n m).entry i k = true :=
        (lowerBoundMatrix_entry_gt hm_gt i k).mpr ⟨hBik'.1, hi_lt_m⟩
      have hBii : (lowerBoundMatrix n m').entry i i = true :=
        (lowerBoundMatrix_entry_gt hm'_gt i i).mpr ⟨le_rfl, hBik'.2⟩
      exact ⟨(BoolMatrix.mul_entry_eq_true _ _ i k).mpr ⟨i, hAii, hBik⟩,
             (BoolMatrix.mul_entry_eq_true _ _ i k).mpr ⟨i, hBii, hAik⟩⟩
  constructor
  · apply BoolMatrix.ext_entry_eq_true
    intro i k
    exact ⟨fun h ↦ hupper i k (Or.inl h), fun h ↦ (hlower i k h).1⟩
  · apply BoolMatrix.ext_entry_eq_true
    intro i k
    exact ⟨fun h ↦ hupper i k (Or.inr h), fun h ↦ (hlower i k h).2⟩

/-- Lower bound of Theorem 2 (`main.tex:2615–2780`): `(n^2 + n + 2) / 2 ≤ L(B_n)`. -/
theorem regularDLength_boolMatrix_ge (n : ℕ) :
    (n ^ 2 + n + 2) / 2 ≤ regularDLength (BoolMatrix n) := by
  set L := (n ^ 2 + n + 2) / 2
  have hL_eq : L = n + n.choose 2 + 1 := (nat_add_choose_two_add_one n).symm
  have hL_pos : 0 < L := by omega
  have hL_nz : NeZero L := ⟨by omega⟩
  let e : Fin L → BoolMatrix n := fun m ↦ lowerBoundMatrix n m.val
  have he0 : e ⟨0, hL_pos⟩ = 1 := by
    apply BoolMatrix.ext_entry_eq_true
    intro i j
    rw [BoolMatrix.one_entry_eq_true]
    have h0 : (0 : ℕ) ≤ n.choose 2 := Nat.zero_le _
    dsimp only [e]
    rw [lowerBoundMatrix_entry_le h0]
    simp
  have hmul : ∀ i j : Fin L, i ≤ j → e j * e i = e j ∧ e i * e j = e j := by
    intro i j hij
    have h := lowerBoundMatrix_mul (n := n) (Fin.le_def.mp hij)
    exact ⟨h.2, h.1⟩
  have hinj : Function.Injective e := by
    intro a b hab
    by_contra hne
    wlog hlt : a.val < b.val generalizing a b
    · exact this hab.symm (Ne.symm hne) (by omega)
    by_cases hb : b.val ≤ n.choose 2
    · -- Both in first phase: entry `p_a` is `0` in `e a` and `1` in `e b`.
      have ha_lt : a.val < n.choose 2 := lt_of_lt_of_le hlt hb
      set r : Fin (n.choose 2) := ⟨a.val, ha_lt⟩
      set i := (ofLex (upperPairEmb n r)).1
      set j := (ofLex (upperPairEmb n r)).2
      have hij : i < j := upperPairEmb_lt r
      have hmem_b : (e b).entry i j = true := by
        dsimp only [e]
        rw [lowerBoundMatrix_entry_le hb]
        exact Or.inr ⟨hij, r, hlt, by simp [i, j]⟩
      have hnot_a : (e a).entry i j ≠ true := by
        intro ha_true
        dsimp only [e] at ha_true
        rw [lowerBoundMatrix_entry_le ha_lt.le] at ha_true
        rcases ha_true with heq | ⟨_, r', hr'_lt, hr'_eq⟩
        · exact (ne_of_lt hij) heq
        · have hr_eq : r' = r := (upperPairEmb n).injective (by simpa [i, j] using hr'_eq)
          subst hr_eq
          exact Nat.lt_irrefl a.val hr'_lt
      have heq_ij : (e a).entry i j = (e b).entry i j :=
        congrArg (fun M : BoolMatrix n ↦ M.entry i j) hab
      exact hnot_a (heq_ij.trans hmem_b)
    · -- `b` is in the second phase (`g(n) < b ≤ g(n) + n`): diagonal entry `n - (b - g(n))`
      -- is `1` in `e a` and `0` in `e b`.
      have hb_gt : n.choose 2 < b.val := not_le.mp hb
      have hb_le : b.val ≤ n + n.choose 2 := by have := b.isLt; omega
      have hidx_lt : n - (b.val - n.choose 2) < n := by omega
      set d : Fin n := ⟨n - (b.val - n.choose 2), hidx_lt⟩
      have hnot_b : (e b).entry d d ≠ true := by
        intro hb_true
        dsimp only [e] at hb_true
        rw [lowerBoundMatrix_entry_gt hb_gt] at hb_true
        exact Nat.lt_irrefl d.val hb_true.2
      have hmem_a : (e a).entry d d = true := by
        dsimp only [e]
        by_cases ha : a.val ≤ n.choose 2
        · rw [lowerBoundMatrix_entry_le ha]
          exact Or.inl rfl
        · rw [lowerBoundMatrix_entry_gt (not_le.mp ha)]
          exact ⟨le_rfl, by dsimp only [d]; omega⟩
      have heq_dd : (e a).entry d d = (e b).entry d d :=
        congrArg (fun M : BoolMatrix n ↦ M.entry d d) hab
      exact hnot_b (heq_dd.symm.trans hmem_a)
  exact le_regularDLength_of_embedding
    (HasMaxMonoidEmbedding.of_hom (MaxMonoid.monoidHomOfChain e he0 hmul)
      (MaxMonoid.monoidHomOfChain_injective he0 hmul hinj))

/-- **Theorem 2 (`thm:JLength`, `main.tex:625–630`)**: the regular `𝒟`-length of the monoid `B_n`
of `n × n` Boolean matrices is `(n ^ 2 + n + 2) / 2`. -/
theorem regularDLength_boolMatrix (n : ℕ) :
    regularDLength (BoolMatrix n) = (n ^ 2 + n + 2) / 2 :=
  le_antisymm (regularDLength_boolMatrix_le n) (regularDLength_boolMatrix_ge n)

end LowerBound

end Papers.arxiv_2101_05895

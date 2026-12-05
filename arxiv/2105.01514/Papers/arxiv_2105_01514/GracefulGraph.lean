module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keneth Adrian Dagal, Kristoffer Karan Hugo,
   "Propagating Graceful Graphs and Trees", arXiv:2105.01514 (v1),
   https://arxiv.org/abs/2105.01514. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graceful Graphs and Gracefully Labeled Adjacency Matrices

This module formalizes the foundational definitions and Section 1 results from
*Propagating Graceful Graphs and Trees* (`arXiv:2105.01514v1`), following Bloom (1979):
graceful vertex labelings with labels in `{1, ..., m + 1}`, gracefully labeled simple graphs
on `Fin n`, gracefully labeled adjacency matrices, the exact count `(n - 1)!` of gracefully
labeled simple graphs on `n` vertices with `n - 1` edges, and the diagonal characterization
of gracefully labeled adjacency matrices.

## Main declarations

- `Papers.arxiv_2105_01514.edgeWeight`: absolute difference `|f u - f v|` on `Sym2 V`.
- `Papers.arxiv_2105_01514.IsGracefulLabeling`: injective labeling into `Set.Icc 1 (m + 1)`
  inducing a bijection from `G.edgeSet` onto `Set.Icc 1 m`.
- `Papers.arxiv_2105_01514.IsGraceful`: existence of a graceful vertex labeling.
- `Papers.arxiv_2105_01514.IsGracefullyLabeled`: `fun i : Fin n ↦ i.val + 1` is graceful.
- `Papers.arxiv_2105_01514.IsGracefulAdjMatrix`: symmetric `{0, 1}` matrix with zero main
  diagonal and a unique `1` on each nonzero diagonal `c = i - j ≠ 0`.
- `Papers.arxiv_2105_01514.IsGracefullyLabeled.ncard_edgeSet`: every gracefully labeled
  simple graph on `Fin n` has exactly `n - 1` edges.
- `Papers.arxiv_2105_01514.card_gracefullyLabeledGraph`: cardinality `(n - 1)!` of gracefully
  labeled simple graphs on `Fin n` with `n - 1` edges.
- `Papers.arxiv_2105_01514.isGracefulAdjMatrix_adjMatrix_iff`: equivalence between gracefully
  labeled adjacency matrices and gracefully labeled graphs on `Fin n`.
- `Papers.arxiv_2105_01514.exists_nondegenerate_gracefulGraph_three` and
  `Papers.arxiv_2105_01514.exists_nondegenerate_gracefulAdjMatrix_three`: unconditional
  non-vacuity witnesses on `Fin 3`.

## Source correspondence

- Section 1 (`main.tex:65–74`): definitions of graceful graph and adjacency matrix.
- Theorem 1.1 (`main.tex:79–81`): `card_gracefullyLabeledGraph`.
- Theorem 1.2 (`main.tex:83–85`): `isGracefulAdjMatrix_adjMatrix_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_01514

open Finset SimpleGraph

section Definitions

variable {V : Type*}

/-- The edge weight `|f u - f v|` induced by a vertex labeling `f : V → ℕ` on an unordered pair
`Sym2 V`. -/
@[expose]
def edgeWeight (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v ↦ Int.natAbs ((f u : ℤ) - (f v : ℤ)),
    fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩

lemma edgeWeight_def (f : V → ℕ) :
    edgeWeight f =
      Sym2.lift ⟨fun u v ↦ Int.natAbs ((f u : ℤ) - (f v : ℤ)),
        fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩ :=
  rfl

@[simp]
lemma edgeWeight_mk (f : V → ℕ) (u v : V) :
    edgeWeight f s(u, v) = Int.natAbs ((f u : ℤ) - (f v : ℤ)) :=
  rfl

lemma edgeWeight_comm (f : V → ℕ) (u v : V) :
    edgeWeight f s(u, v) = edgeWeight f s(v, u) := by
  simp only [edgeWeight_mk]
  rw [← Int.natAbs_neg, neg_sub]

/-- A vertex labeling `f : V → ℕ` of a simple graph `G` with `m` edges is *graceful* if `f` is
injective into `{1, ..., m + 1}` and `edgeWeight f` maps `G.edgeSet` bijectively onto
`{1, ..., m}`. -/
@[expose]
def IsGracefulLabeling (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  let m := G.edgeSet.ncard
  (∀ v : V, f v ∈ Set.Icc 1 (m + 1)) ∧
    Function.Injective f ∧
    Set.BijOn (edgeWeight f) G.edgeSet (Set.Icc 1 m)

lemma isGracefulLabeling_def (G : SimpleGraph V) (f : V → ℕ) :
    IsGracefulLabeling G f =
      (let m := G.edgeSet.ncard
      (∀ v : V, f v ∈ Set.Icc 1 (m + 1)) ∧
        Function.Injective f ∧
        Set.BijOn (edgeWeight f) G.edgeSet (Set.Icc 1 m)) :=
  rfl

/-- A simple graph `G` is *graceful* if it admits a graceful vertex labeling. -/
@[expose]
def IsGraceful (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℕ, IsGracefulLabeling G f

lemma isGraceful_iff (G : SimpleGraph V) :
    IsGraceful G ↔ ∃ f : V → ℕ, IsGracefulLabeling G f :=
  Iff.rfl

/-- Transport of graceful labelings along a graph isomorphism. -/
theorem IsGracefulLabeling.comp_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {f : W → ℕ} (hf : IsGracefulLabeling H f) :
    IsGracefulLabeling G (f ∘ φ) := by
  have hmap : Sym2.map φ '' G.edgeSet = H.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_image, mem_edgeSet]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rw [mem_edgeSet] at he'
          change s(φ a, φ b) = s(u, v) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact φ.map_rel_iff.mpr he'
          · exact (φ.map_rel_iff.mpr he').symm
      · intro huv
        exact ⟨s(φ.symm u, φ.symm v), φ.symm.map_rel_iff.mpr huv, by simp⟩
  have hncard : G.edgeSet.ncard = H.edgeSet.ncard := by
    rw [← hmap, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]
  rcases hf with ⟨hrange, hinj, hbij⟩
  refine ⟨?_, hinj.comp φ.injective, ?_⟩
  · intro v
    rw [hncard]
    exact hrange (φ v)
  · rw [hncard]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        exact hbij.mapsTo (show s(φ u, φ v) ∈ H.edgeSet from φ.map_rel_iff.mpr he)
    · intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : s(φ u₁, φ v₁) ∈ H.edgeSet := φ.map_rel_iff.mpr he₁
          have h2 : s(φ u₂, φ v₂) ∈ H.edgeSet := φ.map_rel_iff.mpr he₂
          have hpair : s(φ u₁, φ v₁) = s(φ u₂, φ v₂) := hbij.injOn h1 h2 heq
          rw [Sym2.eq_iff] at hpair ⊢
          rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨φ.injective hu, φ.injective hv⟩
          · exact Or.inr ⟨φ.injective hu, φ.injective hv⟩
    · intro w hw
      rcases hbij.surjOn hw with ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        exact ⟨s(φ.symm u, φ.symm v), φ.symm.map_rel_iff.mpr he, by simp [edgeWeight]⟩

theorem iso_isGraceful_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) :
    IsGraceful G ↔ IsGraceful H := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f ∘ φ.symm, hf.comp_iso φ.symm⟩
  · rintro ⟨f, hf⟩
    exact ⟨f ∘ φ, hf.comp_iso φ⟩

/-- A simple graph `G` on `Fin n` is *gracefully labeled* if the canonical 1-based vertex labeling
`fun i : Fin n ↦ i.val + 1` is a graceful labeling of `G`. -/
@[expose]
def IsGracefullyLabeled {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  IsGracefulLabeling G (fun i : Fin n ↦ i.val + 1)

lemma isGracefullyLabeled_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsGracefullyLabeled G = IsGracefulLabeling G (fun i : Fin n ↦ i.val + 1) :=
  rfl

lemma IsGracefullyLabeled.isGraceful {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsGracefullyLabeled G) : IsGraceful G :=
  ⟨fun i : Fin n ↦ i.val + 1, hG⟩

/-- A square matrix `A : Matrix (Fin n) (Fin n) ℕ` is a *gracefully labeled adjacency matrix*
if it is symmetric with entries in `{0, 1}`, all zeroes on the main diagonal `c = i - j = 0`, and
a unique `1` on each nonzero diagonal `c = i - j ≠ 0` (`1 ≤ |c| ≤ n - 1`). -/
@[expose]
def IsGracefulAdjMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  A.IsSymm ∧
    (∀ i j : Fin n, A i j = 0 ∨ A i j = 1) ∧
    (∀ i : Fin n, A i i = 0) ∧
    (∀ c : ℤ, c ≠ 0 → c.natAbs < n →
      ∃! p : Fin n × Fin n, (p.1 : ℤ) - (p.2 : ℤ) = c ∧ A p.1 p.2 = 1)

lemma isGracefulAdjMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsGracefulAdjMatrix A =
      (A.IsSymm ∧
        (∀ i j : Fin n, A i j = 0 ∨ A i j = 1) ∧
        (∀ i : Fin n, A i i = 0) ∧
        (∀ c : ℤ, c ≠ 0 → c.natAbs < n →
          ∃! p : Fin n × Fin n, (p.1 : ℤ) - (p.2 : ℤ) = c ∧ A p.1 p.2 = 1)) :=
  rfl

/-- The subtype of gracefully labeled simple graphs on `Fin n` with `n - 1` edges. -/
abbrev GracefullyLabeledGraph (n : ℕ) : Type :=
  { G : SimpleGraph (Fin n) // IsGracefullyLabeled G ∧ G.edgeSet.ncard = n - 1 }

/-- The subtype of `n × n` gracefully labeled adjacency matrices. -/
abbrev GracefulAdjMatrix (n : ℕ) : Type :=
  { A : Matrix (Fin n) (Fin n) ℕ // IsGracefulAdjMatrix A }

end Definitions

section DiagonalCharacterization

private lemma edgeWeight_canonical {n : ℕ} (i j : Fin n) :
    edgeWeight (fun k : Fin n ↦ k.val + 1) s(i, j) = Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  simp only [edgeWeight_mk, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- Every gracefully labeled simple graph on `Fin n` has exactly `n - 1` edges. -/
theorem IsGracefullyLabeled.ncard_edgeSet {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsGracefullyLabeled G) : G.edgeSet.ncard = n - 1 := by
  cases n with
  | zero =>
    have hempty : G.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ i _ => exact i.elim0
    rw [hempty, Set.ncard_empty]
  | succ k =>
    rcases hG with ⟨hrange, _, hbij⟩
    have hlow : k ≤ G.edgeSet.ncard := by
      have hmax := hrange ⟨k, Nat.lt_succ_self k⟩
      simp only [Set.mem_Icc] at hmax
      omega
    have hhigh : G.edgeSet.ncard ≤ k := by
      by_cases hm : G.edgeSet.ncard = 0
      · omega
      · have hmem : G.edgeSet.ncard ∈ Set.Icc 1 G.edgeSet.ncard := ⟨by omega, le_rfl⟩
        rcases hbij.surjOn hmem with ⟨e, _, hwe⟩
        induction e using Sym2.ind with
        | _ i j =>
          rw [edgeWeight_canonical] at hwe
          have hi : i.val < k + 1 := i.isLt
          have hj : j.val < k + 1 := j.isLt
          omega
    omega

private lemma ncard_Icc_one (m : ℕ) : (Set.Icc 1 m).ncard = m := by
  induction m with
  | zero =>
    have hempty : Set.Icc (1 : ℕ) 0 = ∅ := Set.Icc_eq_empty_of_lt (by omega)
    rw [hempty, Set.ncard_empty]
  | succ k ih =>
    have hsplit : Set.Icc 1 (k + 1) = insert (k + 1) (Set.Icc 1 k) := by
      ext x
      simp only [Set.mem_Icc, Set.mem_insert_iff]
      omega
    have hnotmem : k + 1 ∉ Set.Icc 1 k := by
      simp only [Set.mem_Icc]
      omega
    rw [hsplit, Set.ncard_insert_of_notMem hnotmem (Set.finite_Icc 1 k), ih, Nat.add_comm]

/-- Characterization of gracefully labeled graphs on `Fin n` with `n - 1` edges in terms of
unique edges on each difference `1 ≤ d ≤ n - 1`. -/
theorem isGracefullyLabeled_and_ncard_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    (IsGracefullyLabeled G ∧ G.edgeSet.ncard = n - 1) ↔
      (G.edgeSet.ncard = n - 1 ∧
        ∀ d : ℕ, 1 ≤ d → d ≤ n - 1 →
          ∃! e : Sym2 (Fin n), e ∈ G.edgeSet ∧
            edgeWeight (fun k : Fin n ↦ k.val + 1) e = d) := by
  constructor
  · rintro ⟨⟨_, _, hbij⟩, hm⟩
    refine ⟨hm, fun d hd1 hdn ↦ ?_⟩
    have hdmem : d ∈ Set.Icc 1 G.edgeSet.ncard := by
      rw [hm]
      exact ⟨hd1, hdn⟩
    rcases hbij.surjOn hdmem with ⟨e, he, hwe⟩
    refine ⟨e, ⟨he, hwe⟩, ?_⟩
    rintro e' ⟨he', hwe'⟩
    exact hbij.injOn he' he (hwe'.trans hwe.symm)
  · rintro ⟨hm, huniq⟩
    refine ⟨?_, hm⟩
    dsimp [IsGracefullyLabeled, IsGracefulLabeling]
    rw [hm]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine ⟨by omega, ?_⟩
      have hi : i.val < n := i.isLt
      omega
    · intro i j hij
      dsimp at hij
      exact Fin.ext (by omega)
    · refine ⟨?_, ?_, ?_⟩
      · intro e he
        induction e using Sym2.ind with
        | _ i j =>
          have hne : i ≠ j := G.ne_of_adj he
          rw [edgeWeight_canonical, Set.mem_Icc]
          have hi : i.val < n := i.isLt
          have hj : j.val < n := j.isLt
          have hval : i.val ≠ j.val := Fin.val_ne_of_ne hne
          omega
      · intro e₁ he₁ e₂ he₂ heq
        have hw1 : 1 ≤ edgeWeight (fun k : Fin n ↦ k.val + 1) e₁ ∧
            edgeWeight (fun k : Fin n ↦ k.val + 1) e₁ ≤ n - 1 := by
          induction e₁ using Sym2.ind with
          | _ i j =>
            have hne : i ≠ j := G.ne_of_adj he₁
            rw [edgeWeight_canonical]
            have hi : i.val < n := i.isLt
            have hj : j.val < n := j.isLt
            have hval : i.val ≠ j.val := Fin.val_ne_of_ne hne
            omega
        rcases huniq _ hw1.1 hw1.2 with ⟨e₀, _, he₀⟩
        exact (he₀ e₁ ⟨he₁, rfl⟩).trans (he₀ e₂ ⟨he₂, heq.symm⟩).symm
      · intro d hd
        rcases huniq d hd.1 hd.2 with ⟨e, ⟨he, hwe⟩, _⟩
        exact ⟨e, he, hwe⟩

/-- **Theorem 1.2** (`main.tex:83–85`): A simple graph `G` on `Fin n` has a
gracefully labeled adjacency matrix `G.adjMatrix ℕ` if and only if `G` is gracefully labeled
with `n - 1` edges. -/
theorem isGracefulAdjMatrix_adjMatrix_iff {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsGracefulAdjMatrix (G.adjMatrix ℕ) ↔ IsGracefullyLabeled G ∧ G.edgeSet.ncard = n - 1 := by
  rw [isGracefullyLabeled_and_ncard_iff]
  constructor
  · rintro ⟨_, _, _, hdiag⟩
    have huniq_d : ∀ d : ℕ, 1 ≤ d → d ≤ n - 1 →
        ∃! e : Sym2 (Fin n), e ∈ G.edgeSet ∧
          edgeWeight (fun k : Fin n ↦ k.val + 1) e = d := by
      intro d hd1 hdn
      have hc0 : (d : ℤ) ≠ 0 := by omega
      have hcn : (d : ℤ).natAbs < n := by
        rw [Int.natAbs_natCast]
        omega
      rcases hdiag (d : ℤ) hc0 hcn with ⟨⟨i, j⟩, ⟨hij_diff, hij_adj⟩, hij_uniq⟩
      rw [adjMatrix_apply] at hij_adj
      split_ifs at hij_adj with hadj
      refine ⟨s(i, j), ⟨hadj, ?_⟩, ?_⟩
      · rw [edgeWeight_canonical, hij_diff, Int.natAbs_natCast]
      · rintro e ⟨he, hwe⟩
        induction e using Sym2.ind with
        | _ a b =>
          rw [edgeWeight_canonical] at hwe
          have hab_or : (a : ℤ) - (b : ℤ) = (d : ℤ) ∨ (b : ℤ) - (a : ℤ) = (d : ℤ) := by
            omega
          rcases hab_or with hab | hba
          · have h1 : (a, b) = (i, j) := by
              refine hij_uniq (a, b) ⟨hab, ?_⟩
              simp [adjMatrix_apply, show G.Adj a b from he]
            cases h1
            rfl
          · have h1 : (b, a) = (i, j) := by
              refine hij_uniq (b, a) ⟨hba, ?_⟩
              simp [adjMatrix_apply, show G.Adj b a from he.symm]
            cases h1
            exact Sym2.eq_swap
    refine ⟨?_, huniq_d⟩
    have hbij_set :
        Set.BijOn (edgeWeight (fun k : Fin n ↦ k.val + 1)) G.edgeSet (Set.Icc 1 (n - 1)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        induction e using Sym2.ind with
        | _ i j =>
          have hne : i ≠ j := G.ne_of_adj he
          rw [edgeWeight_canonical, Set.mem_Icc]
          have hi : i.val < n := i.isLt
          have hj : j.val < n := j.isLt
          have hval : i.val ≠ j.val := Fin.val_ne_of_ne hne
          omega
      · intro e₁ he₁ e₂ he₂ heq
        have hw1 : 1 ≤ edgeWeight (fun k : Fin n ↦ k.val + 1) e₁ ∧
            edgeWeight (fun k : Fin n ↦ k.val + 1) e₁ ≤ n - 1 := by
          induction e₁ using Sym2.ind with
          | _ i j =>
            have hne : i ≠ j := G.ne_of_adj he₁
            rw [edgeWeight_canonical]
            have hi : i.val < n := i.isLt
            have hj : j.val < n := j.isLt
            have hval : i.val ≠ j.val := Fin.val_ne_of_ne hne
            omega
        rcases huniq_d _ hw1.1 hw1.2 with ⟨e₀, _, he₀⟩
        exact (he₀ e₁ ⟨he₁, rfl⟩).trans (he₀ e₂ ⟨he₂, heq.symm⟩).symm
      · intro d hd
        rcases huniq_d d hd.1 hd.2 with ⟨e, ⟨he, hwe⟩, _⟩
        exact ⟨e, he, hwe⟩
    rw [hbij_set.ncard_eq, ncard_Icc_one]
  · rintro ⟨_, huniq_d⟩
    refine ⟨G.isSymm_adjMatrix, ?_, ?_, ?_⟩
    · intro i j
      rw [adjMatrix_apply]
      split_ifs <;> simp
    · intro i
      simp [adjMatrix_apply]
    · intro c hc0 hcn
      have hd1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
      have hdn : c.natAbs ≤ n - 1 := by omega
      rcases huniq_d c.natAbs hd1 hdn with ⟨e, ⟨he, hwe⟩, he_uniq⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [edgeWeight_canonical] at hwe
        have huv_cases : ((u : ℤ) - (v : ℤ) = c ∧ G.Adj u v) ∨
            ((v : ℤ) - (u : ℤ) = c ∧ G.Adj v u) := by
          by_cases hpos : 0 < c
          · by_cases huv : (v : ℤ) ≤ (u : ℤ)
            · left; exact ⟨by omega, he⟩
            · right; exact ⟨by omega, he.symm⟩
          · by_cases huv : (u : ℤ) ≤ (v : ℤ)
            · left; exact ⟨by omega, he⟩
            · right; exact ⟨by omega, he.symm⟩
        rcases huv_cases with ⟨hdiff, hadj⟩ | ⟨hdiff, hadj⟩
        · refine ⟨(u, v), ⟨hdiff, by simp [adjMatrix_apply, hadj]⟩, ?_⟩
          rintro ⟨a, b⟩ ⟨hab_diff, hab_adj⟩
          dsimp only at hab_diff
          rw [adjMatrix_apply] at hab_adj
          split_ifs at hab_adj with hab
          have hpair : s(a, b) = s(u, v) := he_uniq s(a, b) ⟨hab, by
            rw [edgeWeight_canonical, hab_diff]⟩
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · omega
        · refine ⟨(v, u), ⟨hdiff, by simp [adjMatrix_apply, hadj]⟩, ?_⟩
          rintro ⟨a, b⟩ ⟨hab_diff, hab_adj⟩
          dsimp only at hab_diff
          rw [adjMatrix_apply] at hab_adj
          split_ifs at hab_adj with hab
          have hpair : s(a, b) = s(v, u) := (he_uniq s(a, b) ⟨hab, by
            rw [edgeWeight_canonical, hab_diff]⟩).trans Sym2.eq_swap
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · omega

/-- Every gracefully labeled adjacency matrix defines a canonical `Matrix.IsAdjMatrix` whose
associated `SimpleGraph (Fin n)` is gracefully labeled with `n - 1` edges. -/
theorem IsGracefulAdjMatrix.isAdjMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsGracefulAdjMatrix A) : A.IsAdjMatrix where
  zero_or_one := hA.2.1
  symm := hA.1
  apply_diag := hA.2.2.1

theorem IsGracefulAdjMatrix.toGraph_isGracefullyLabeled {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsGracefulAdjMatrix A) :
    IsGracefullyLabeled hA.isAdjMatrix.toGraph ∧
      hA.isAdjMatrix.toGraph.edgeSet.ncard = n - 1 := by
  classical
  rw [← isGracefulAdjMatrix_adjMatrix_iff]
  convert hA using 1
  exact hA.isAdjMatrix.adjMatrix_toGraph_eq

/-- Equivalence between `GracefullyLabeledGraph n` and `GracefulAdjMatrix n` via
`SimpleGraph.adjMatrix ℕ`. -/
noncomputable def gracefullyLabeledGraphEquivAdjMatrix (n : ℕ) :
    GracefullyLabeledGraph n ≃ GracefulAdjMatrix n where
  toFun G := by
    classical
    exact ⟨G.1.adjMatrix ℕ, (isGracefulAdjMatrix_adjMatrix_iff G.1).mpr G.2⟩
  invFun A := ⟨A.2.isAdjMatrix.toGraph,
    ⟨(IsGracefulAdjMatrix.toGraph_isGracefullyLabeled A.2).1,
      (IsGracefulAdjMatrix.toGraph_isGracefullyLabeled A.2).2⟩⟩
  left_inv G := by
    classical
    apply Subtype.ext
    dsimp only
    exact G.1.toGraph_adjMatrix_eq ℕ
  right_inv A := by
    classical
    apply Subtype.ext
    ext i j
    have h := congrFun₂ A.2.isAdjMatrix.adjMatrix_toGraph_eq i j
    simpa [adjMatrix_apply] using h

end DiagonalCharacterization

section Enumeration

/-- Build a simple graph on `Fin n` from a choice of smaller endpoint `choice c : Fin (n - 1 - c)`
for each edge weight `d = c + 1 ∈ {1, ..., n - 1}`. -/
@[expose]
def graphOfDiagonalChoice {n : ℕ} (choice : ∀ c : Fin (n - 1), Fin (n - 1 - c.val)) :
    SimpleGraph (Fin n) where
  Adj i j := ∃ c : Fin (n - 1),
    (i.val = (choice c).val ∧ j.val = (choice c).val + (c.val + 1)) ∨
    (j.val = (choice c).val ∧ i.val = (choice c).val + (c.val + 1))
  symm := ⟨fun _ _ ⟨c, h⟩ ↦ ⟨c, h.symm⟩⟩
  loopless := ⟨fun _ ⟨c, h⟩ ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

lemma graphOfDiagonalChoice_adj_iff {n : ℕ}
    (choice : ∀ c : Fin (n - 1), Fin (n - 1 - c.val)) (i j : Fin n) :
    (graphOfDiagonalChoice choice).Adj i j ↔
      ∃ c : Fin (n - 1),
        (i.val = (choice c).val ∧ j.val = (choice c).val + (c.val + 1)) ∨
        (j.val = (choice c).val ∧ i.val = (choice c).val + (c.val + 1)) :=
  Iff.rfl

theorem graphOfDiagonalChoice_valid {n : ℕ}
    (choice : ∀ c : Fin (n - 1), Fin (n - 1 - c.val)) :
    IsGracefullyLabeled (graphOfDiagonalChoice choice) ∧
      (graphOfDiagonalChoice choice).edgeSet.ncard = n - 1 := by
  rw [isGracefullyLabeled_and_ncard_iff]
  have huniq : ∀ d : ℕ, 1 ≤ d → d ≤ n - 1 →
      ∃! e : Sym2 (Fin n), e ∈ (graphOfDiagonalChoice choice).edgeSet ∧
        edgeWeight (fun k : Fin n ↦ k.val + 1) e = d := by
    intro d hd1 hdn
    let c : Fin (n - 1) := ⟨d - 1, by omega⟩
    have hc_val : c.val = d - 1 := rfl
    let k : ℕ := (choice c).val
    have hk : k < n - 1 - c.val := (choice c).isLt
    let u : Fin n := ⟨k, by omega⟩
    let v : Fin n := ⟨k + d, by omega⟩
    refine ⟨s(u, v), ⟨⟨c, Or.inl ⟨rfl, by dsimp [u, v]; omega⟩⟩, ?_⟩, ?_⟩
    · rw [edgeWeight_canonical]
      dsimp [u, v]
      omega
    · rintro e ⟨he, hwe⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases he with ⟨c', ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
        · rw [edgeWeight_canonical] at hwe
          dsimp only at hwe ha hb
          have hc_eq : c' = c := Fin.ext (by omega)
          subst hc_eq
          rw [Sym2.eq_iff]
          left
          exact ⟨Fin.ext ha, Fin.ext (by dsimp [v]; omega)⟩
        · rw [edgeWeight_canonical] at hwe
          dsimp only at hwe ha hb
          have hc_eq : c' = c := Fin.ext (by omega)
          subst hc_eq
          rw [Sym2.eq_iff]
          right
          exact ⟨Fin.ext (by dsimp [v]; omega), Fin.ext hb⟩
  refine ⟨?_, huniq⟩
  have hbij : Set.BijOn (edgeWeight (fun k : Fin n ↦ k.val + 1))
      (graphOfDiagonalChoice choice).edgeSet (Set.Icc 1 (n - 1)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases he with ⟨c, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ <;>
          (rw [edgeWeight_canonical, Set.mem_Icc]; dsimp only at ha hb;
           have hc : c.val < n - 1 := c.isLt; omega)
    · intro e₁ he₁ e₂ he₂ heq
      have hw1 : 1 ≤ edgeWeight (fun k : Fin n ↦ k.val + 1) e₁ ∧
          edgeWeight (fun k : Fin n ↦ k.val + 1) e₁ ≤ n - 1 := by
        induction e₁ using Sym2.ind with
        | _ a b =>
          rcases he₁ with ⟨c, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ <;>
            (rw [edgeWeight_canonical]; dsimp only at ha hb;
             have hc : c.val < n - 1 := c.isLt; omega)
      rcases huniq _ hw1.1 hw1.2 with ⟨e₀, _, he₀⟩
      exact (he₀ e₁ ⟨he₁, rfl⟩).trans (he₀ e₂ ⟨he₂, heq.symm⟩).symm
    · intro d hd
      rcases huniq d hd.1 hd.2 with ⟨e, ⟨he, hwe⟩, _⟩
      exact ⟨e, he, hwe⟩
  rw [hbij.ncard_eq, ncard_Icc_one]

private noncomputable def edgeOfDiff {n : ℕ} (G : GracefullyLabeledGraph n) (c : Fin (n - 1)) :
    Sym2 (Fin n) :=
  Classical.choose (((isGracefullyLabeled_and_ncard_iff G.1).mp G.2).2 (c.val + 1)
    (by omega) (by have := c.isLt; omega))

private lemma edgeOfDiff_spec {n : ℕ} (G : GracefullyLabeledGraph n) (c : Fin (n - 1)) :
    edgeOfDiff G c ∈ G.1.edgeSet ∧
      edgeWeight (fun k : Fin n ↦ k.val + 1) (edgeOfDiff G c) = c.val + 1 :=
  (Classical.choose_spec (((isGracefullyLabeled_and_ncard_iff G.1).mp G.2).2 (c.val + 1)
    (by omega) (by have := c.isLt; omega))).1

private lemma edgeOfDiff_unique {n : ℕ} (G : GracefullyLabeledGraph n) (c : Fin (n - 1))
    {e : Sym2 (Fin n)} (he : e ∈ G.1.edgeSet)
    (hw : edgeWeight (fun k : Fin n ↦ k.val + 1) e = c.val + 1) :
    e = edgeOfDiff G c :=
  (Classical.choose_spec (((isGracefullyLabeled_and_ncard_iff G.1).mp G.2).2 (c.val + 1)
    (by omega) (by have := c.isLt; omega))).2 e ⟨he, hw⟩

private lemma sym2_out_mk {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

/-- Explicit equivalence between `GracefullyLabeledGraph n` and independent choices of one
edge on each nonzero diagonal `c ∈ {0, ..., n - 2}`. -/
noncomputable def gracefullyLabeledGraphEquivChoice (n : ℕ) :
    GracefullyLabeledGraph n ≃ (∀ c : Fin (n - 1), Fin (n - 1 - c.val)) where
  toFun G c := by
    set e := edgeOfDiff G c
    have hwe : edgeWeight (fun k : Fin n ↦ k.val + 1) s(e.out.1, e.out.2) = c.val + 1 := by
      rw [sym2_out_mk]; exact (edgeOfDiff_spec G c).2
    rw [edgeWeight_canonical] at hwe
    have ha : e.out.1.val < n := e.out.1.isLt
    have hb : e.out.2.val < n := e.out.2.isLt
    exact ⟨min e.out.1.val e.out.2.val, by omega⟩
  invFun choice := ⟨graphOfDiagonalChoice choice, graphOfDiagonalChoice_valid choice⟩
  left_inv G := by
    ext i j
    dsimp only [graphOfDiagonalChoice]
    constructor
    · rintro ⟨c, hcase⟩
      set e := edgeOfDiff G c
      have he_mem : s(e.out.1, e.out.2) ∈ G.1.edgeSet := by
        rw [sym2_out_mk]; exact (edgeOfDiff_spec G c).1
      have hwe : edgeWeight (fun k : Fin n ↦ k.val + 1) s(e.out.1, e.out.2) = c.val + 1 := by
        rw [sym2_out_mk]; exact (edgeOfDiff_spec G c).2
      rw [edgeWeight_canonical] at hwe
      rcases hcase with ⟨hi, hj⟩ | ⟨hj, hi⟩
      · have hpair : s(i, j) = s(e.out.1, e.out.2) := by
          rw [Sym2.eq_iff]
          by_cases hab : e.out.1.val ≤ e.out.2.val
          · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        rw [← mem_edgeSet, hpair]
        exact he_mem
      · have hpair : s(i, j) = s(e.out.1, e.out.2) := by
          rw [Sym2.eq_iff]
          by_cases hab : e.out.1.val ≤ e.out.2.val
          · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        rw [← mem_edgeSet, hpair]
        exact he_mem
    · intro hadj
      have hne : i ≠ j := G.1.ne_of_adj hadj
      have hi : i.val < n := i.isLt
      have hj : j.val < n := j.isLt
      have hval : i.val ≠ j.val := Fin.val_ne_of_ne hne
      let d := Int.natAbs ((i : ℤ) - (j : ℤ))
      let c : Fin (n - 1) := ⟨d - 1, by omega⟩
      have hc_val : c.val = d - 1 := rfl
      have he_eq : s(i, j) = edgeOfDiff G c :=
        edgeOfDiff_unique G c hadj (by rw [edgeWeight_canonical]; omega)
      refine ⟨c, ?_⟩
      set e := edgeOfDiff G c
      have hpair : s(i, j) = s(e.out.1, e.out.2) := he_eq.trans (sym2_out_mk e).symm
      have hwe : edgeWeight (fun k : Fin n ↦ k.val + 1) s(e.out.1, e.out.2) = c.val + 1 := by
        rw [sym2_out_mk]; exact (edgeOfDiff_spec G c).2
      rw [edgeWeight_canonical] at hwe
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨hi_eq, hj_eq⟩ | ⟨hi_eq, hj_eq⟩
      · have hi_v : i.val = e.out.1.val := congrArg Fin.val hi_eq
        have hj_v : j.val = e.out.2.val := congrArg Fin.val hj_eq
        by_cases hab : e.out.1.val ≤ e.out.2.val
        · left; exact ⟨by omega, by omega⟩
        · right; exact ⟨by omega, by omega⟩
      · have hi_v : i.val = e.out.2.val := congrArg Fin.val hi_eq
        have hj_v : j.val = e.out.1.val := congrArg Fin.val hj_eq
        by_cases hab : e.out.1.val ≤ e.out.2.val
        · right; exact ⟨by omega, by omega⟩
        · left; exact ⟨by omega, by omega⟩
  right_inv choice := by
    funext c
    ext
    dsimp only
    let G : GracefullyLabeledGraph n :=
      ⟨graphOfDiagonalChoice choice, graphOfDiagonalChoice_valid choice⟩
    let u : Fin n := ⟨(choice c).val, by have := (choice c).isLt; omega⟩
    let v : Fin n := ⟨(choice c).val + (c.val + 1), by have := (choice c).isLt; omega⟩
    have huv_mem : s(u, v) ∈ G.1.edgeSet := ⟨c, Or.inl ⟨rfl, rfl⟩⟩
    have huv_wt : edgeWeight (fun k : Fin n ↦ k.val + 1) s(u, v) = c.val + 1 := by
      rw [edgeWeight_canonical]; dsimp [u, v]; omega
    have he_eq : edgeOfDiff G c = s(u, v) := (edgeOfDiff_unique G c huv_mem huv_wt).symm
    set e := edgeOfDiff G c
    have hpair : s(e.out.1, e.out.2) = s(u, v) := (sym2_out_mk e).trans he_eq
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : e.out.1.val = (choice c).val := congrArg Fin.val h1
      have h2' : e.out.2.val = (choice c).val + (c.val + 1) := congrArg Fin.val h2
      omega
    · have h1' : e.out.1.val = (choice c).val + (c.val + 1) := congrArg Fin.val h1
      have h2' : e.out.2.val = (choice c).val := congrArg Fin.val h2
      omega

private lemma prod_fin_sub_eq_factorial : ∀ k : ℕ,
    (∏ c : Fin k, (k - c.val)) = k.factorial
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [prod_fin_sub_eq_factorial k, Nat.factorial_succ]

/-- **Theorem 1.1** (`main.tex:79–81`): The number of gracefully labeled
simple graphs on `n` vertices with `m = n - 1` edges is `m! = (n - 1)!`. -/
theorem card_gracefullyLabeledGraph (n : ℕ) :
    Nat.card (GracefullyLabeledGraph n) = (n - 1).factorial := by
  rw [Nat.card_congr (gracefullyLabeledGraphEquivChoice n), Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact prod_fin_sub_eq_factorial (n - 1)

/-- Corollary of Theorem 1.1 expressed in terms of `m = n - 1` edges: the number of gracefully
labeled simple graphs on `n` vertices with `m` edges (`m = n - 1`) is `m!`. -/
theorem card_gracefullyLabeledGraph_of_edges {n m : ℕ} (hm : m = n - 1) :
    Nat.card (GracefullyLabeledGraph n) = m.factorial := by
  rw [card_gracefullyLabeledGraph, hm]

/-- The number of `n × n` gracefully labeled adjacency matrices is `(n - 1)!`. -/
theorem card_gracefulAdjMatrix (n : ℕ) :
    Nat.card (GracefulAdjMatrix n) = (n - 1).factorial := by
  rw [← Nat.card_congr (gracefullyLabeledGraphEquivAdjMatrix n), card_gracefullyLabeledGraph]

/-- Non-vacuity witness: there exists a gracefully labeled simple graph on `Fin 3` with `2`
edges (realized by edges `{0, 1}` and `{0, 2}`). -/
theorem exists_nondegenerate_gracefulGraph_three :
    ∃ G : SimpleGraph (Fin 3), IsGracefullyLabeled G ∧ G.edgeSet.ncard = 2 ∧ IsGraceful G := by
  let choice : ∀ c : Fin (3 - 1), Fin (3 - 1 - c.val) := fun c ↦ ⟨0, by omega⟩
  have hvalid := graphOfDiagonalChoice_valid choice
  exact ⟨graphOfDiagonalChoice choice, hvalid.1, hvalid.2, hvalid.1.isGraceful⟩

/-- Non-vacuity witness: there exists a `3 × 3` gracefully labeled adjacency matrix. -/
theorem exists_nondegenerate_gracefulAdjMatrix_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsGracefulAdjMatrix A := by
  let choice : ∀ c : Fin (3 - 1), Fin (3 - 1 - c.val) := fun c ↦ ⟨0, by omega⟩
  let G : GracefullyLabeledGraph 3 :=
    ⟨graphOfDiagonalChoice choice, graphOfDiagonalChoice_valid choice⟩
  exact ⟨(gracefullyLabeledGraphEquivAdjMatrix 3 G).1,
    (gracefullyLabeledGraphEquivAdjMatrix 3 G).2⟩

end Enumeration

end Papers.arxiv_2105_01514

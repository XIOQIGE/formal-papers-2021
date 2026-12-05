module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, He Wang, Jie Lu, "Distributed
   Optimization with Coupling Constraints", arXiv:2102.12989, https://arxiv.org/abs/2102.12989.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12989.Problem

import Mathlib.Tactic.FinCases

/-!
# Example 1: Constraint Separations and Interaction Graphs

Formalizes `example:densesparse` (`nonseparable_JL08_arxiv.tex:160-175,199`), exhibiting two
distinct constraint separations (`Way 1` and `Way 2`) of the 4-agent problem and verifying
feasibility equivalence and connectivity of the induced interaction graphs.

## Main declarations

- `Papers.«arxiv-2102.12989».example1Original`: 4-agent benchmark problem `(1)` of Example 1.
- `Papers.«arxiv-2102.12989».example1Way1`: Way 1 constraint separation of Example 1.
- `Papers.«arxiv-2102.12989».example1Way2`: Way 2 constraint separation of Example 1.
- `Papers.«arxiv-2102.12989».example1_way1_equiv`,
  `Papers.«arxiv-2102.12989».example1_way2_equiv`: feasibility equivalences with
  `example1Original`.
- `Papers.«arxiv-2102.12989».example1_way1_graph_connected`,
  `Papers.«arxiv-2102.12989».example1_way2_graph_connected`: interaction graph connectivity
  results (`Case 3`, line 199).

## Source correspondence

- `example:densesparse` (`nonseparable_JL08_arxiv.tex:160-175`): `example1Original`,
  `example1Way1`, `example1Way2`, `example1_way1_equiv`, `example1_way2_equiv`.
- Interaction graph illustration (`nonseparable_JL08_arxiv.tex:199-212`, `fig:network`):
  `example1_way1_graph_connected`, `example1_way2_graph_connected`.

## Formalization notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2102_12989

/-- Original 4-agent problem `(1)` in `example:densesparse` (`nonseparable_JL08_arxiv.tex:160-175`).
-/
noncomputable def example1Original (gBar1 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (gBar2 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (f : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → ℝ)
    (h : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → EReal) :
    OriginalProblem (Fin 4) (fun _ ↦ 1) 2 3 where
  f := f
  h := h
  gBar i x := WithLp.toLp 2 ![gBar1 i x, gBar2 i x]
  ABar := fun
    | 0 => Matrix.of ![![1], ![0], ![0]]
    | 1 => Matrix.of ![![2], ![1], ![3]]
    | 2 => Matrix.of ![![0], ![0], ![4]]
    | 3 => Matrix.of ![![0], ![0], ![0]]
  bBar := WithLp.toLp 2 ![3, 1, 0]

/-- Way 1 constraint separation in `example:densesparse` (`nonseparable_JL08_arxiv.tex:172`). -/
noncomputable def example1Way1 (gBar1 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (gBar2 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (f : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → ℝ)
    (h : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → EReal) :
    SeparatedProblem (Fin 4) (fun _ ↦ 1) 1 0 (fun _ ↦ 1) (fun i ↦ if i = 0 then 2 else 1) where
  f := f
  h := h
  g i x := WithLp.toLp 2 ![gBar1 i x]
  A _ := 0
  b _ := 0
  V_in := {0}
  S_in i := if i = 0 then {0, 2, 3} else ∅
  sIn_clear i hi := by simp at hi; simp [hi]
  gS _ j x := WithLp.toLp 2 ![gBar2 j x]
  V_eq := {0, 1}
  S_eq := fun
    | 0 => {0, 1}
    | 1 => {1, 2}
    | _ => ∅
  sEq_clear i hi := by fin_cases i <;> simp at hi ⊢
  AS := fun
    | 0, 0 => Matrix.of ![![1], ![0]]
    | 0, 1 => Matrix.of ![![2], ![1]]
    | 1, 1 => Matrix.of ![![3]]
    | 1, 2 => Matrix.of ![![4]]
    | _, _ => 0
  bS := fun
    | 0 => WithLp.toLp 2 ![3, 1]
    | 1 => WithLp.toLp 2 ![0]
    | _ => 0

/-- Way 2 constraint separation in `example:densesparse` (`nonseparable_JL08_arxiv.tex:174`). -/
noncomputable def example1Way2 (gBar1 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (gBar2 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (f : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → ℝ)
    (h : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → EReal) :
    SeparatedProblem (Fin 4) (fun _ ↦ 1) 2 0 (fun _ ↦ 0) (fun i ↦ if i = 0 then 1 else 2) where
  f := f
  h := h
  g := fun
    | 1 => fun x ↦ WithLp.toLp 2 ![gBar1 1 x, 0]
    | i => fun x ↦ WithLp.toLp 2 ![gBar1 i x, gBar2 i x]
  A _ := 0
  b _ := 0
  V_in := ∅
  S_in _ := ∅
  sIn_clear _ _ := rfl
  gS _ _ _ := 0
  V_eq := {0, 2}
  S_eq := fun
    | 0 => {0, 1}
    | 2 => {1, 2}
    | _ => ∅
  sEq_clear i hi := by fin_cases i <;> simp at hi ⊢
  AS := fun
    | 0, 0 => Matrix.of ![![1]]
    | 0, 1 => Matrix.of ![![2]]
    | 2, 1 => Matrix.of ![![1], ![3]]
    | 2, 2 => Matrix.of ![![0], ![4]]
    | _, _ => 0
  bS := fun
    | 0 => WithLp.toLp 2 ![3]
    | 2 => WithLp.toLp 2 ![1, 0]
    | _ => 0

theorem example1_way1_equiv (gBar1 gBar2 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (f : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → ℝ)
    (h : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → EReal)
    (hg2_1 : gBar2 1 = 0) (x : XSpace (Fin 4) (fun _ ↦ 1)) :
    (example1Way1 gBar1 gBar2 f h).IsFeasible x ↔
      (example1Original gBar1 gBar2 f h).IsFeasible x := by
  simp only [SeparatedProblem.isFeasible_iff, OriginalProblem.isFeasible_iff,
    SeparatedProblem.inDom_iff, OriginalProblem.inDom_iff]
  have hdom_eq : (∀ i : Fin 4, (example1Way1 gBar1 gBar2 f h).h i (x i) ≠ ⊤) ↔
      (∀ i : Fin 4, (example1Original gBar1 gBar2 f h).h i (x i) ≠ ⊤) := by
    simp [example1Way1, example1Original]
  have hsum_in : (coordLE (∑ i : Fin 4, (example1Original gBar1 gBar2 f h).gBar i (x i)) 0) ↔
      coordLE (∑ i : Fin 4, (example1Way1 gBar1 gBar2 f h).g i (x i)) 0 ∧
      coordLE (∑ j ∈ ({0, 2, 3} : Finset (Fin 4)),
        (example1Way1 gBar1 gBar2 f h).gS 0 j (x j)) 0 := by
    simp only [coordLE_iff, Fin.forall_fin_two, Fin.forall_fin_one, PiLp.zero_apply,
      example1Original, example1Way1]
    have h0' : (∑ i : Fin 4, (WithLp.toLp 2 ![gBar1 i (x i), gBar2 i (x i)] :
        EuclideanSpace ℝ (Fin 2))).ofLp 0 =
        (∑ i : Fin 4, (WithLp.toLp 2 ![gBar1 i (x i)] : EuclideanSpace ℝ (Fin 1))).ofLp 0 := by
      simp [Fin.sum_univ_four]
    have h1' : (∑ i : Fin 4, (WithLp.toLp 2 ![gBar1 i (x i), gBar2 i (x i)] :
        EuclideanSpace ℝ (Fin 2))).ofLp 1 =
        (∑ j ∈ ({0, 2, 3} : Finset (Fin 4)),
          (WithLp.toLp 2 ![gBar2 j (x j)] : EuclideanSpace ℝ (Fin 1))).ofLp 0 := by
      simp [Fin.sum_univ_four, hg2_1]
      ring
    rw [h0', h1']
  have hsum_eq :
      (∑ i : Fin 4, Matrix.toEuclideanLin ((example1Original gBar1 gBar2 f h).ABar i) (x i) =
        (example1Original gBar1 gBar2 f h).bBar) ↔
      ((∑ j ∈ ({0, 1} : Finset (Fin 4)),
          Matrix.toEuclideanLin ((example1Way1 gBar1 gBar2 f h).AS 0 j) (x j) =
            (example1Way1 gBar1 gBar2 f h).bS 0) ∧
        (∑ j ∈ ({1, 2} : Finset (Fin 4)),
          Matrix.toEuclideanLin ((example1Way1 gBar1 gBar2 f h).AS 1 j) (x j) =
            (example1Way1 gBar1 gBar2 f h).bS 1)) := by
    simp only [example1Original, example1Way1, PiLp.ext_iff]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Matrix.cons_val_fin_one, one_mul, Finset.sum_singleton, zero_mul, Finset.sum_const_zero,
      Matrix.empty_mulVec, PiLp.add_apply, ↓dreduceIte, one_ne_zero, Finset.mem_singleton,
      zero_ne_one, not_false_eq_true, Finset.sum_insert, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, Fin.reduceEq, forall_const]
    constructor
    · intro h
      refine ⟨⟨by simpa using h 0, by simpa using h 1⟩, by simpa using h 2⟩
    · rintro ⟨⟨h00, h01⟩, h1⟩ k
      fin_cases k
      · simpa using h00
      · simpa using h01
      · simpa using h1
  constructor
  · rintro ⟨hdom, hg, _, hgs, heq⟩
    have hdom' := hdom_eq.1 hdom
    have hg1 : coordLE (∑ i : Fin 4, (example1Way1 gBar1 gBar2 f h).g i (x i)) 0 := hg
    have hg2 : coordLE (∑ j ∈ ({0, 2, 3} : Finset (Fin 4)),
        (example1Way1 gBar1 gBar2 f h).gS 0 j (x j)) 0 := by
      simpa [example1Way1] using hgs 0 (by simp [example1Way1])
    have heq0 : ∑ j ∈ ({0, 1} : Finset (Fin 4)),
        Matrix.toEuclideanLin ((example1Way1 gBar1 gBar2 f h).AS 0 j) (x j) =
        (example1Way1 gBar1 gBar2 f h).bS 0 := by
      simpa [example1Way1] using heq 0 (by simp [example1Way1])
    have heq1 : ∑ j ∈ ({1, 2} : Finset (Fin 4)),
        Matrix.toEuclideanLin ((example1Way1 gBar1 gBar2 f h).AS 1 j) (x j) =
        (example1Way1 gBar1 gBar2 f h).bS 1 := by
      simpa [example1Way1] using heq 1 (by simp [example1Way1])
    exact ⟨hdom', hsum_in.2 ⟨hg1, hg2⟩, hsum_eq.2 ⟨heq0, heq1⟩⟩
  · rintro ⟨hdom, hg, heq⟩
    rcases hsum_in.1 hg with ⟨hg1, hg2⟩
    rcases hsum_eq.1 heq with ⟨heq0, heq1⟩
    refine ⟨hdom_eq.2 hdom, hg1, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · ext ℓ; fin_cases ℓ
    · have hi0 : i = 0 := by simpa [example1Way1] using hi
      subst hi0; simpa [example1Way1] using hg2
    · have hi01 : i = 0 ∨ i = 1 := by simpa [example1Way1] using hi
      rcases hi01 with rfl | rfl
      · simpa [example1Way1] using heq0
      · simpa [example1Way1] using heq1

theorem example1_way2_equiv (gBar1 gBar2 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (f : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → ℝ)
    (h : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → EReal)
    (hg2_1 : gBar2 1 = 0) (x : XSpace (Fin 4) (fun _ ↦ 1)) :
    (example1Way2 gBar1 gBar2 f h).IsFeasible x ↔
      (example1Original gBar1 gBar2 f h).IsFeasible x := by
  simp only [SeparatedProblem.isFeasible_iff, OriginalProblem.isFeasible_iff,
    SeparatedProblem.inDom_iff, OriginalProblem.inDom_iff]
  have hdom_eq : (∀ i : Fin 4, (example1Way2 gBar1 gBar2 f h).h i (x i) ≠ ⊤) ↔
      (∀ i : Fin 4, (example1Original gBar1 gBar2 f h).h i (x i) ≠ ⊤) := by
    simp [example1Way2, example1Original]
  have hsum_in : (∑ i : Fin 4, (example1Way2 gBar1 gBar2 f h).g i (x i)) =
      ∑ i : Fin 4, (example1Original gBar1 gBar2 f h).gBar i (x i) := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_four, example1Way2, example1Original, hg2_1]
  have hsum_eq :
      (∑ i : Fin 4, Matrix.toEuclideanLin ((example1Original gBar1 gBar2 f h).ABar i) (x i) =
        (example1Original gBar1 gBar2 f h).bBar) ↔
      ((∑ j ∈ ({0, 1} : Finset (Fin 4)),
          Matrix.toEuclideanLin ((example1Way2 gBar1 gBar2 f h).AS 0 j) (x j) =
            (example1Way2 gBar1 gBar2 f h).bS 0) ∧
        (∑ j ∈ ({1, 2} : Finset (Fin 4)),
          Matrix.toEuclideanLin ((example1Way2 gBar1 gBar2 f h).AS 2 j) (x j) =
            (example1Way2 gBar1 gBar2 f h).bS 2)) := by
    simp only [example1Original, example1Way2, PiLp.ext_iff]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Matrix.cons_val_fin_one, one_mul, Finset.sum_singleton, zero_mul, Finset.sum_const_zero,
      Matrix.empty_mulVec, PiLp.add_apply, ↓dreduceIte, Fin.reduceEq, Finset.mem_singleton,
      zero_ne_one, not_false_eq_true, Finset.sum_insert, forall_const, Fin.forall_fin_two,
      Matrix.cons_val_zero, add_zero, Matrix.cons_val_one]
    constructor
    · intro h
      refine ⟨by simpa using h 0, ⟨by simpa using h 1, by simpa using h 2⟩⟩
    · rintro ⟨h0, ⟨h20, h21⟩⟩ k
      fin_cases k
      · simpa using h0
      · simpa using h20
      · simpa using h21
  constructor
  · rintro ⟨hdom, hg, _, _, heq⟩
    have heq0 : ∑ j ∈ ({0, 1} : Finset (Fin 4)),
        Matrix.toEuclideanLin ((example1Way2 gBar1 gBar2 f h).AS 0 j) (x j) =
        (example1Way2 gBar1 gBar2 f h).bS 0 := by
      simpa [example1Way2] using heq 0 (by simp [example1Way2])
    have heq2 : ∑ j ∈ ({1, 2} : Finset (Fin 4)),
        Matrix.toEuclideanLin ((example1Way2 gBar1 gBar2 f h).AS 2 j) (x j) =
        (example1Way2 gBar1 gBar2 f h).bS 2 := by
      simpa [example1Way2] using heq 2 (by simp [example1Way2])
    exact ⟨hdom_eq.1 hdom, hsum_in ▸ hg, hsum_eq.2 ⟨heq0, heq2⟩⟩
  · rintro ⟨hdom, hg, heq⟩
    rcases hsum_eq.1 heq with ⟨heq0, heq2⟩
    refine ⟨hdom_eq.2 hdom, hsum_in.symm ▸ hg, ?_, fun _ hi ↦ by simp [example1Way2] at hi,
      fun i hi ↦ ?_⟩
    · ext ℓ; fin_cases ℓ
    · have hi02 : i = 0 ∨ i = 2 := by simpa [example1Way2] using hi
      rcases hi02 with rfl | rfl
      · simpa [example1Way2] using heq0
      · simpa [example1Way2] using heq2

theorem example1_way1_objReal (gBar1 gBar2 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (f : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → ℝ)
    (h : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → EReal)
    (x : XSpace (Fin 4) (fun _ ↦ 1)) :
    (example1Way1 gBar1 gBar2 f h).objReal x = (example1Original gBar1 gBar2 f h).objReal x := by
  simp [SeparatedProblem.objReal_def, OriginalProblem.objReal_def, example1Way1, example1Original]

theorem example1_way2_objReal (gBar1 gBar2 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (f : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → ℝ)
    (h : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → EReal)
    (x : XSpace (Fin 4) (fun _ ↦ 1)) :
    (example1Way2 gBar1 gBar2 f h).objReal x = (example1Original gBar1 gBar2 f h).objReal x := by
  simp [SeparatedProblem.objReal_def, OriginalProblem.objReal_def, example1Way2, example1Original]

/-- In `example:densesparse` Way 1, `sparseGraph` is already connected (`Case 3`, line 199). -/
theorem example1_way1_graph_connected (gBar1 gBar2 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (f : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → ℝ)
    (h : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → EReal) :
    let P := example1Way1 gBar1 gBar2 f h
    P.IsValidInteractionGraph P.sparseGraph ∧ P.sparseGraph.Connected := by
  intro P
  have hadj01 : P.sparseGraph.Adj 0 1 := by simp [P, example1Way1]
  have hadj02 : P.sparseGraph.Adj 0 2 := by simp [P, example1Way1]
  have hadj03 : P.sparseGraph.Adj 0 3 := by simp [P, example1Way1]
  have hconn : P.sparseGraph.Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h0 : ∀ w : Fin 4, P.sparseGraph.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact hadj01.reachable
      · exact hadj02.reachable
      · exact hadj03.reachable
    exact (h0 u).symm.trans (h0 v)
  refine ⟨?_, hconn⟩
  rw [SeparatedProblem.isValidInteractionGraph_def]
  have h1 : ¬ (P.V_in = ∅ ∧ P.V_eq = ∅) := by simp [P, example1Way1]
  have h2 : ¬ ((1 : ℕ) = 0 ∧ (0 : ℕ) = 0) := by simp
  rw [ite_eq_right h1, ite_eq_right h2]
  exact ⟨le_rfl, hconn⟩

/-- In `example:densesparse` Way 2, adding `{0, 3}` (i.e. `{1, 4}` 1-based) to `sparseGraph`
yields a valid connected interaction graph (`Case 3`, line 199). -/
theorem example1_way2_graph_connected (gBar1 gBar2 : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (f : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → ℝ)
    (h : ∀ _ : Fin 4, EuclideanSpace ℝ (Fin 1) → EReal) :
    let P := example1Way2 gBar1 gBar2 f h
    let G := P.sparseGraph ⊔ SimpleGraph.fromRel fun a b : Fin 4 ↦ (a = 0 ∧ b = 3)
    ¬ P.sparseGraph.Connected ∧ P.IsValidInteractionGraph G := by
  intro P G
  have hnot : ¬ P.sparseGraph.Connected := by
    intro hconn
    have hreach : P.sparseGraph.Reachable 0 3 := hconn 0 3
    obtain ⟨w⟩ := hreach
    have hw : ∀ {u v : Fin 4}, P.sparseGraph.Walk u v → (u = 3 ↔ v = 3) := by
      intro u v p
      induction p with
      | nil => rfl
      | @cons a b c hadj _ ih =>
        have hab : a ≠ 3 ∧ b ≠ 3 := by
          simp only [SeparatedProblem.sparseGraph_adj, SeparatedProblem.mem_sparseNeighbors_iff,
            P, example1Way2] at hadj
          fin_cases a <;> fin_cases b <;> simp at hadj ⊢
        simpa [hab.1, hab.2] using ih
    have h03 := (hw w).2 rfl
    simp at h03
  have hadj01 : G.Adj 0 1 := Or.inl (by simp [P, example1Way2])
  have hadj12 : G.Adj 1 2 := Or.inl (by simp [P, example1Way2])
  have hadj03 : G.Adj 0 3 := Or.inr (by simp)
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h0 : ∀ w : Fin 4, G.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact hadj01.reachable
      · exact hadj01.reachable.trans hadj12.reachable
      · exact hadj03.reachable
    exact (h0 u).symm.trans (h0 v)
  refine ⟨hnot, ?_⟩
  rw [SeparatedProblem.isValidInteractionGraph_def]
  have h1 : ¬ (P.V_in = ∅ ∧ P.V_eq = ∅) := by simp [P, example1Way2]
  have h2 : ¬ ((2 : ℕ) = 0 ∧ (0 : ℕ) = 0) := by simp
  rw [ite_eq_right h1, ite_eq_right h2]
  exact ⟨le_sup_left, hconn⟩

end Papers.arxiv_2102_12989

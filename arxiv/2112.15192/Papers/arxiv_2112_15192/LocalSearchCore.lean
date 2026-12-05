module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cook, Stephan Held, Keld Helsgaun,
   "Constrained Local Search for Last-Mile Routing", arXiv:2112.15192,
   https://arxiv.org/abs/2112.15192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SubtourElimination.Basic
public import PaperLib.Optimization.Combinatorial.SpanningTree

/-!
# Penalties, Doubled-Node Tours, and 1-Tree Relaxations (LKH-AMZ Core)

Formalization under standard Lean axioms of Sections 3.1–3.2 and the 1-tree relaxation base of
Section 3.3 of William Cook, Stephan Held, and Keld Helsgaun, *Constrained Local Search for
Last-Mile Routing*, `arXiv:2112.15192`:

1. **Penalties, Disjunctive Normal Form, and Asymmetric Improvement**:
   exact penalty functions (`IsExactPenaltyFor`), constraint violation counts
   (`unitViolationPenalty`, `violationCountPenalty`), weighted violation sums
   (`weightedSumPenalty`), nonempty disjunctive clauses (`clausePenalty`, `clause3Penalty`),
   conjunctions of disjunctions and disjunctive normal form penalties (`dnfPenalty`,
   `dnfFormulaPenalty`), and the asymmetric `(len, pen)` local-search improvement relation
   (`Improves`) with strict-order properties, feasibility preservation, and finite termination.
2. **Jonker–Volgenant ATSP-to-TSP Transformation and Tour Data Structures**:
   doubled `2n`-node vertex set (`DoubledNode`), fixed zero-length incoming-to-outgoing edges
   (`isFixedDoubledEdge`), symmetric edge-cost lifting (`doubledEdgeCost`) with penalty `M` for
   forbidden same-side edges, open-path and cyclic tour lengths (`pathEdgeLength`,
   `cyclicTourLength`), canonical ATSP-to-TSP tour lifting (`liftATSPTour`) and projection
   (`projectDoubledTour`), exact tour-length preservation and bijection with dummy-before-original
   tours (`IsValidDoubledTour`), rooted `Option N` tour bridge to `Optimization.tourArcFlow`, and
   doubly-linked tour successor/predecessor permutations (`tourSucc`, `tourPred`, `tourPerm`) with
   `O(1)` rank-array betweenness (`tourRank`, `rankBetween`).
3. **1-Tree Relaxations**:
   1-trees anchored at a special vertex (`IsOneTree`, `IsOneTree.card_eq`, `oneTreeCost`), serving
   as the Held–Karp relaxation base for candidate edge selection in `CandidateEdges`.

## Main declarations

- `Papers.arxiv_2112_15192.IsExactPenaltyFor`, `Papers.arxiv_2112_15192.violationCountPenalty`,
  `Papers.arxiv_2112_15192.weightedSumPenalty`, `Papers.arxiv_2112_15192.clausePenalty`,
  `Papers.arxiv_2112_15192.clause3Penalty`, `Papers.arxiv_2112_15192.dnfPenalty`,
  `Papers.arxiv_2112_15192.dnfFormulaPenalty`, `Papers.arxiv_2112_15192.Improves`,
  `Papers.arxiv_2112_15192.wellFounded_improves`
- `Papers.arxiv_2112_15192.DoubledNode`, `Papers.arxiv_2112_15192.isFixedDoubledEdge`,
  `Papers.arxiv_2112_15192.doubledEdgeCost`, `Papers.arxiv_2112_15192.pathEdgeLength`,
  `Papers.arxiv_2112_15192.cyclicTourLength`, `Papers.arxiv_2112_15192.atspTourLength`,
  `Papers.arxiv_2112_15192.rootedATSPTourLength_eq_sum_tourArcFlow`,
  `Papers.arxiv_2112_15192.liftATSPTour`, `Papers.arxiv_2112_15192.projectDoubledTour`,
  `Papers.arxiv_2112_15192.IsValidDoubledTour`,
  `Papers.arxiv_2112_15192.doubledTourLength_liftATSPTour`,
  `Papers.arxiv_2112_15192.isValidDoubledTour_iff_existsUnique_liftATSPTour`,
  `Papers.arxiv_2112_15192.tourRank`, `Papers.arxiv_2112_15192.rankBetween`,
  `Papers.arxiv_2112_15192.tourSucc`, `Papers.arxiv_2112_15192.tourPred`
- `Papers.arxiv_2112_15192.IsOneTree`, `Papers.arxiv_2112_15192.IsOneTree.card_eq`,
  `Papers.arxiv_2112_15192.oneTreeCost`

## Source correspondence

- `jpt.tex`:
  - Section 3: lines 161–258
  - Section 3.1: lines 187–209
  - Section 3.2 (Tour representation, Figure ): lines 213–245
  - Section 3.3 (1-tree relaxation base): lines 248–256

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2112_15192

/-! ### §3.1 Penalties, Disjunctive Normal Form, and Tour Improvement -/

section Penalties

variable {X : Type*}

/-- Exact penalty representation for a feasibility predicate `Feas : X → Prop`: `pen` is
nonnegative everywhere and vanishes if and only if `Feas` holds. -/
def IsExactPenaltyFor (Feas : X → Prop) (pen : X → ℝ) : Prop :=
  (∀ x, 0 ≤ pen x) ∧ ∀ x, pen x = 0 ↔ Feas x

theorem isExactPenaltyFor_def (Feas : X → Prop) (pen : X → ℝ) :
    IsExactPenaltyFor Feas pen = ((∀ x, 0 ≤ pen x) ∧ ∀ x, pen x = 0 ↔ Feas x) := rfl

@[simp, grind =]
theorem isExactPenaltyFor_iff {Feas : X → Prop} {pen : X → ℝ} :
    IsExactPenaltyFor Feas pen ↔ (∀ x, 0 ≤ pen x) ∧ ∀ x, pen x = 0 ↔ Feas x := Iff.rfl

theorem IsExactPenaltyFor.nonneg {Feas : X → Prop} {pen : X → ℝ}
    (h : IsExactPenaltyFor Feas pen) (x : X) : 0 ≤ pen x := h.1 x

theorem IsExactPenaltyFor.eq_zero_iff {Feas : X → Prop} {pen : X → ℝ}
    (h : IsExactPenaltyFor Feas pen) (x : X) : pen x = 0 ↔ Feas x := h.2 x

theorem IsExactPenaltyFor.pos_iff_not {Feas : X → Prop} {pen : X → ℝ}
    (h : IsExactPenaltyFor Feas pen) (x : X) : 0 < pen x ↔ ¬ Feas x := by
  rw [← h.eq_zero_iff x]
  exact ⟨fun hp heq ↦ by linarith, fun hne ↦ lt_of_le_of_ne (h.nonneg x) (Ne.symm hne)⟩

/-- Unit violation indicator penalty: `0` when `C x` holds and `1` when `C x` is violated. -/
noncomputable def unitViolationPenalty (C : X → Prop) (x : X) : ℝ := by
  classical exact if C x then 0 else 1

theorem unitViolationPenalty_def (C : X → Prop) (x : X) :
    unitViolationPenalty C x = (by classical exact if C x then 0 else 1) := rfl

@[simp, grind =]
theorem unitViolationPenalty_of_true {C : X → Prop} {x : X} (hx : C x) :
    unitViolationPenalty C x = 0 := by
  classical simp [unitViolationPenalty_def, hx]

@[simp, grind =]
theorem unitViolationPenalty_of_false {C : X → Prop} {x : X} (hx : ¬ C x) :
    unitViolationPenalty C x = 1 := by
  classical simp [unitViolationPenalty_def, hx]

theorem unitViolationPenalty_nonneg (C : X → Prop) (x : X) :
    0 ≤ unitViolationPenalty C x := by
  classical rw [unitViolationPenalty_def]; split_ifs <;> norm_num

/-- `unitViolationPenalty C` is an exact penalty for `C`. -/
theorem isExactPenaltyFor_unitViolationPenalty (C : X → Prop) :
    IsExactPenaltyFor C (unitViolationPenalty C) := by
  refine ⟨unitViolationPenalty_nonneg C, fun x ↦ ?_⟩
  classical rw [unitViolationPenalty_def]; split_ifs with hx <;> simp [hx]

/-- Number of violated constraints in a finite family `s : Finset ι` of predicates `C i`. -/
noncomputable def violationCountPenalty {ι : Type*} (s : Finset ι) (C : ι → X → Prop) (x : X) :
    ℝ :=
  ∑ i ∈ s, unitViolationPenalty (C i) x

theorem violationCountPenalty_def {ι : Type*} (s : Finset ι) (C : ι → X → Prop) (x : X) :
    violationCountPenalty s C x = ∑ i ∈ s, unitViolationPenalty (C i) x := rfl

@[simp, grind =]
theorem violationCountPenalty_empty {ι : Type*} (C : ι → X → Prop) (x : X) :
    violationCountPenalty (∅ : Finset ι) C x = 0 := by
  simp [violationCountPenalty_def]

/-- Weighted sum of component violation penalties `∑ i ∈ s, w i * pen i x`. -/
def weightedSumPenalty {ι : Type*} (s : Finset ι) (w : ι → ℝ) (pen : ι → X → ℝ) (x : X) : ℝ :=
  ∑ i ∈ s, w i * pen i x

theorem weightedSumPenalty_def {ι : Type*} (s : Finset ι) (w : ι → ℝ) (pen : ι → X → ℝ) (x : X) :
    weightedSumPenalty s w pen x = ∑ i ∈ s, w i * pen i x := rfl

@[simp, grind =]
theorem weightedSumPenalty_empty {ι : Type*} (w : ι → ℝ) (pen : ι → X → ℝ) (x : X) :
    weightedSumPenalty (∅ : Finset ι) w pen x = 0 := by
  simp [weightedSumPenalty_def]

/-- A positively weighted sum of exact component penalties is an exact penalty for
`∀ i ∈ s, Feas i x`. -/
theorem isExactPenaltyFor_weightedSumPenalty {ι : Type*} (s : Finset ι) {Feas : ι → X → Prop}
    {w : ι → ℝ} {pen : ι → X → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hpen : ∀ i ∈ s, IsExactPenaltyFor (Feas i) (pen i)) :
    IsExactPenaltyFor (fun x ↦ ∀ i ∈ s, Feas i x) (weightedSumPenalty s w pen) := by
  refine ⟨fun x ↦ Finset.sum_nonneg fun i hi ↦
    mul_nonneg (le_of_lt (hw i hi)) ((hpen i hi).nonneg x), fun x ↦ ?_⟩
  rw [weightedSumPenalty_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi ↦ mul_nonneg (le_of_lt (hw i hi)) ((hpen i hi).nonneg x))]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · rcases mul_eq_zero.mp (h i hi) with hwi | hpi
    · linarith [hw i hi]
    · exact ((hpen i hi).eq_zero_iff x).mp hpi
  · rw [((hpen i hi).eq_zero_iff x).mpr (h i hi), mul_zero]

/-- An unweighted sum `∑ i ∈ s, pen i x` of exact component penalties is an exact penalty for
`∀ i ∈ s, Feas i x`. -/
theorem isExactPenaltyFor_sum {ι : Type*} (s : Finset ι) {Feas : ι → X → Prop}
    {pen : ι → X → ℝ} (hpen : ∀ i ∈ s, IsExactPenaltyFor (Feas i) (pen i)) :
    IsExactPenaltyFor (fun x ↦ ∀ i ∈ s, Feas i x) (fun x ↦ ∑ i ∈ s, pen i x) := by
  simpa [weightedSumPenalty_def] using
    isExactPenaltyFor_weightedSumPenalty s (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos) hpen

/-- `violationCountPenalty s C` is an exact penalty for satisfying all constraints in `s`. -/
theorem isExactPenaltyFor_violationCountPenalty {ι : Type*} (s : Finset ι) (C : ι → X → Prop) :
    IsExactPenaltyFor (fun x ↦ ∀ i ∈ s, C i x) (violationCountPenalty s C) :=
  isExactPenaltyFor_sum s fun i _ ↦ isExactPenaltyFor_unitViolationPenalty (C i)

/-- Disjunctive clause penalty: for a nonempty clause `C : Finset ι`, the minimum penalty
`C.inf' hC (fun i ↦ pen i x)` among its component constraints. -/
def clausePenalty {ι : Type*} (C : Finset ι) (hC : C.Nonempty) (pen : ι → X → ℝ) (x : X) : ℝ :=
  C.inf' hC (fun i ↦ pen i x)

theorem clausePenalty_def {ι : Type*} (C : Finset ι) (hC : C.Nonempty) (pen : ι → X → ℝ)
    (x : X) : clausePenalty C hC pen x = C.inf' hC (fun i ↦ pen i x) := rfl

@[simp, grind =]
theorem clausePenalty_singleton {ι : Type*} (i : ι) (pen : ι → X → ℝ) (x : X) :
    clausePenalty {i} (Finset.singleton_nonempty i) pen x = pen i x := by
  simp [clausePenalty_def]

theorem clausePenalty_le {ι : Type*} {C : Finset ι} (hC : C.Nonempty) (pen : ι → X → ℝ)
    (x : X) {i : ι} (hi : i ∈ C) : clausePenalty C hC pen x ≤ pen i x :=
  Finset.inf'_le (fun j ↦ pen j x) hi

theorem exists_mem_eq_clausePenalty {ι : Type*} (C : Finset ι) (hC : C.Nonempty)
    (pen : ι → X → ℝ) (x : X) : ∃ i ∈ C, pen i x = clausePenalty C hC pen x := by
  obtain ⟨i, hi, hle⟩ := Finset.exists_mem_eq_inf' hC (fun j ↦ pen j x)
  exact ⟨i, hi, hle.symm⟩

theorem clausePenalty_nonneg {ι : Type*} {C : Finset ι} (hC : C.Nonempty) {pen : ι → X → ℝ}
    {x : X} (hnn : ∀ i ∈ C, 0 ≤ pen i x) : 0 ≤ clausePenalty C hC pen x :=
  Finset.le_inf' hC _ hnn

/-- For nonnegative component penalties, `clausePenalty C hC pen x = 0` iff at least one disjunct
in `C` has zero penalty. -/
theorem clausePenalty_eq_zero_iff {ι : Type*} {C : Finset ι} (hC : C.Nonempty)
    {pen : ι → X → ℝ} {x : X} (hnn : ∀ i ∈ C, 0 ≤ pen i x) :
    clausePenalty C hC pen x = 0 ↔ ∃ i ∈ C, pen i x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨i, hi, hi0⟩ ↦
    le_antisymm (hi0 ▸ clausePenalty_le hC pen x hi) (clausePenalty_nonneg hC hnn)⟩
  obtain ⟨i, hi, hieq⟩ := exists_mem_eq_clausePenalty C hC pen x
  exact ⟨i, hi, hieq.trans h0⟩

/-- `clausePenalty C hC pen` is an exact penalty for the disjunction `∃ i ∈ C, Feas i x`. -/
theorem isExactPenaltyFor_clausePenalty {ι : Type*} (C : Finset ι) (hC : C.Nonempty)
    {Feas : ι → X → Prop} {pen : ι → X → ℝ}
    (hpen : ∀ i ∈ C, IsExactPenaltyFor (Feas i) (pen i)) :
    IsExactPenaltyFor (fun x ↦ ∃ i ∈ C, Feas i x) (clausePenalty C hC pen) := by
  refine ⟨fun x ↦ clausePenalty_nonneg hC fun i hi ↦ (hpen i hi).nonneg x, fun x ↦ ?_⟩
  rw [clausePenalty_eq_zero_iff hC (fun i hi ↦ (hpen i hi).nonneg x)]
  exact ⟨fun ⟨i, hi, h0⟩ ↦ ⟨i, hi, ((hpen i hi).eq_zero_iff x).mp h0⟩,
    fun ⟨i, hi, hF⟩ ↦ ⟨i, hi, ((hpen i hi).eq_zero_iff x).mpr hF⟩⟩

/-- Three-way disjunction penalty `min (pen₁ x) (min (pen₂ x) (pen₃ x))`. -/
def clause3Penalty (pen₁ pen₂ pen₃ : X → ℝ) (x : X) : ℝ :=
  min (pen₁ x) (min (pen₂ x) (pen₃ x))

theorem clause3Penalty_def (pen₁ pen₂ pen₃ : X → ℝ) (x : X) :
    clause3Penalty pen₁ pen₂ pen₃ x = min (pen₁ x) (min (pen₂ x) (pen₃ x)) := rfl

/-- `clause3Penalty` is an exact penalty for `C₁ x ∨ C₂ x ∨ C₃ x`. -/
theorem isExactPenaltyFor_clause3Penalty {C₁ C₂ C₃ : X → Prop} {pen₁ pen₂ pen₃ : X → ℝ}
    (h₁ : IsExactPenaltyFor C₁ pen₁) (h₂ : IsExactPenaltyFor C₂ pen₂)
    (h₃ : IsExactPenaltyFor C₃ pen₃) :
    IsExactPenaltyFor (fun x ↦ C₁ x ∨ C₂ x ∨ C₃ x) (clause3Penalty pen₁ pen₂ pen₃) := by
  refine ⟨fun x ↦ le_min (h₁.nonneg x) (le_min (h₂.nonneg x) (h₃.nonneg x)), fun x ↦ ?_⟩
  have hnn : 0 ≤ clause3Penalty pen₁ pen₂ pen₃ x :=
    le_min (h₁.nonneg x) (le_min (h₂.nonneg x) (h₃.nonneg x))
  dsimp only
  rw [← h₁.eq_zero_iff x, ← h₂.eq_zero_iff x, ← h₃.eq_zero_iff x]
  refine ⟨fun h0 ↦ ?_, fun hdisj ↦ le_antisymm ?_ hnn⟩
  · rcases min_cases (pen₁ x) (min (pen₂ x) (pen₃ x)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact Or.inl (heq.symm.trans h0)
    · rcases min_cases (pen₂ x) (pen₃ x) with ⟨heq₂, _⟩ | ⟨heq₃, _⟩
      · exact Or.inr (Or.inl (heq₂.symm.trans (heq.symm.trans h0)))
      · exact Or.inr (Or.inr (heq₃.symm.trans (heq.symm.trans h0)))
  · rcases hdisj with h0 | h0 | h0
    · exact le_trans (min_le_left _ _) (le_of_eq h0)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_of_eq h0))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_of_eq h0))

/-- Conjunction-of-disjunctions penalty over a list of nonempty clauses. -/
def dnfPenalty {ι : Type*} (clauses : List {C : Finset ι // C.Nonempty}) (pen : ι → X → ℝ)
    (x : X) : ℝ :=
  (clauses.map fun C ↦ clausePenalty C.1 C.2 pen x).sum

theorem dnfPenalty_def {ι : Type*} (clauses : List {C : Finset ι // C.Nonempty})
    (pen : ι → X → ℝ) (x : X) :
    dnfPenalty clauses pen x = (clauses.map fun C ↦ clausePenalty C.1 C.2 pen x).sum := rfl

@[simp, grind =]
theorem dnfPenalty_nil {ι : Type*} (pen : ι → X → ℝ) (x : X) :
    dnfPenalty ([] : List {C : Finset ι // C.Nonempty}) pen x = 0 := rfl

@[simp, grind =]
theorem dnfPenalty_cons {ι : Type*} (C : {C : Finset ι // C.Nonempty})
    (clauses : List {C : Finset ι // C.Nonempty}) (pen : ι → X → ℝ) (x : X) :
    dnfPenalty (C :: clauses) pen x =
      clausePenalty C.1 C.2 pen x + dnfPenalty clauses pen x := rfl

theorem dnfPenalty_nonneg {ι : Type*} (clauses : List {C : Finset ι // C.Nonempty})
    {pen : ι → X → ℝ} {x : X} (hnn : ∀ C ∈ clauses, ∀ i ∈ C.1, 0 ≤ pen i x) :
    0 ≤ dnfPenalty clauses pen x := by
  induction clauses with
  | nil => simp
  | cons C rest ih =>
    rw [dnfPenalty_cons]
    exact add_nonneg (clausePenalty_nonneg C.2 (hnn C (List.mem_cons_self ..)))
      (ih fun D hD ↦ hnn D (List.mem_cons_of_mem _ hD))

/-- Exactness of `dnfPenalty`: for exact component penalties, `dnfPenalty clauses pen` is an exact
penalty for satisfying at least one constraint in every clause. -/
theorem isExactPenaltyFor_dnfPenalty {ι : Type*} (clauses : List {C : Finset ι // C.Nonempty})
    {Feas : ι → X → Prop} {pen : ι → X → ℝ}
    (hpen : ∀ C ∈ clauses, ∀ i ∈ C.1, IsExactPenaltyFor (Feas i) (pen i)) :
    IsExactPenaltyFor (fun x ↦ ∀ C ∈ clauses, ∃ i ∈ C.1, Feas i x)
      (dnfPenalty clauses pen) := by
  induction clauses with
  | nil => refine ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  | cons C rest ih =>
    have hC := isExactPenaltyFor_clausePenalty C.1 C.2 (hpen C (List.mem_cons_self ..))
    have hrest := ih fun D hD ↦ hpen D (List.mem_cons_of_mem _ hD)
    refine ⟨fun x ↦ add_nonneg (hC.nonneg x) (hrest.nonneg x), fun x ↦ ?_⟩
    rw [dnfPenalty_cons, add_eq_zero_iff_of_nonneg (hC.nonneg x) (hrest.nonneg x),
      hC.eq_zero_iff x, hrest.eq_zero_iff x]
    exact ⟨fun ⟨h1, h2⟩ D hD ↦ (List.mem_cons.mp hD).elim (fun hEq ↦ hEq ▸ h1) (h2 D),
      fun hall ↦ ⟨hall C (List.mem_cons_self ..),
        fun D hD ↦ hall D (List.mem_cons_of_mem _ hD)⟩⟩

/-- Disjunctive normal form formula penalty: for a nonempty disjunction of conjunctive terms
`terms : Finset (Finset ι)`, the minimum over `A ∈ terms` of `∑ i ∈ A, pen i x`. -/
def dnfFormulaPenalty {ι : Type*} (terms : Finset (Finset ι)) (hterms : terms.Nonempty)
    (pen : ι → X → ℝ) (x : X) : ℝ :=
  terms.inf' hterms (fun A ↦ ∑ i ∈ A, pen i x)

theorem dnfFormulaPenalty_def {ι : Type*} (terms : Finset (Finset ι)) (hterms : terms.Nonempty)
    (pen : ι → X → ℝ) (x : X) :
    dnfFormulaPenalty terms hterms pen x = terms.inf' hterms (fun A ↦ ∑ i ∈ A, pen i x) := rfl

/-- Exactness of `dnfFormulaPenalty`: vanishes iff at least one conjunctive term `A ∈ terms` has
all constraints satisfied. -/
theorem isExactPenaltyFor_dnfFormulaPenalty {ι : Type*} (terms : Finset (Finset ι))
    (hterms : terms.Nonempty) {Feas : ι → X → Prop} {pen : ι → X → ℝ}
    (hpen : ∀ A ∈ terms, ∀ i ∈ A, IsExactPenaltyFor (Feas i) (pen i)) :
    IsExactPenaltyFor (fun x ↦ ∃ A ∈ terms, ∀ i ∈ A, Feas i x)
      (dnfFormulaPenalty terms hterms pen) :=
  isExactPenaltyFor_clausePenalty terms hterms fun A hA ↦ isExactPenaltyFor_sum A (hpen A hA)

/-- Asymmetric local-search improvement relation: `len T' < len T ∧ pen T' ≤ pen T`. -/
def Improves (len pen : X → ℝ) (T' T : X) : Prop :=
  len T' < len T ∧ pen T' ≤ pen T

theorem improves_def (len pen : X → ℝ) (T' T : X) :
    Improves len pen T' T = (len T' < len T ∧ pen T' ≤ pen T) := rfl

@[simp, grind =]
theorem improves_iff {len pen : X → ℝ} {T' T : X} :
    Improves len pen T' T ↔ len T' < len T ∧ pen T' ≤ pen T := Iff.rfl

theorem Improves.len_lt {len pen : X → ℝ} {T' T : X} (h : Improves len pen T' T) :
    len T' < len T := h.1

theorem Improves.pen_le {len pen : X → ℝ} {T' T : X} (h : Improves len pen T' T) :
    pen T' ≤ pen T := h.2

theorem not_improves_self (len pen : X → ℝ) (T : X) : ¬ Improves len pen T T :=
  fun h ↦ lt_irrefl (len T) h.1

theorem Improves.trans {len pen : X → ℝ} {T₁ T₂ T₃ : X}
    (h₁₂ : Improves len pen T₁ T₂) (h₂₃ : Improves len pen T₂ T₃) :
    Improves len pen T₁ T₃ :=
  ⟨lt_trans h₁₂.1 h₂₃.1, le_trans h₁₂.2 h₂₃.2⟩

theorem Improves.asymm {len pen : X → ℝ} {T₁ T₂ : X} (h : Improves len pen T₁ T₂) :
    ¬ Improves len pen T₂ T₁ :=
  fun h' ↦ lt_asymm h.1 h'.1

theorem Improves.ne {len pen : X → ℝ} {T₁ T₂ : X} (h : Improves len pen T₁ T₂) : T₁ ≠ T₂ :=
  fun hEq ↦ not_improves_self len pen T₂ (hEq ▸ h)

/-- `Improves len pen` is a strict partial order (`IsStrictOrder`) on the tour space `X`. -/
theorem isStrictOrder_improves (len pen : X → ℝ) : IsStrictOrder X (Improves len pen) where
  irrefl := not_improves_self len pen
  trans _ _ _ := Improves.trans

/-- Under any nonnegative penalty `pen`, an improving move preserves zero-penalty feasibility. -/
theorem Improves.pen_eq_zero {len pen : X → ℝ} {T' T : X} (h : Improves len pen T' T)
    (hnn : 0 ≤ pen T') (h0 : pen T = 0) : pen T' = 0 :=
  le_antisymm (h.pen_le.trans (le_of_eq h0)) hnn

/-- Under an exact penalty `pen` for `Feas`, improving a feasible tour keeps it feasible. -/
theorem Improves.preserves_feasibility {Feas : X → Prop} {len pen : X → ℝ}
    (hexact : IsExactPenaltyFor Feas pen) {T' T : X} (h : Improves len pen T' T)
    (hFeas : Feas T) : Feas T' :=
  (hexact.eq_zero_iff T').mp
    (h.pen_eq_zero (hexact.nonneg T') ((hexact.eq_zero_iff T).mpr hFeas))

/-- On a finite tour space `X`, `Improves len pen` is well-founded. -/
theorem wellFounded_improves [Finite X] (len pen : X → ℝ) :
    WellFounded (Improves len pen) :=
  @Finite.wellFounded_of_trans_of_irrefl X _ (Improves len pen)
    ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩ ⟨not_improves_self len pen⟩

end Penalties

/-! ### §3.2 Jonker–Volgenant ATSP-to-TSP Transformation and Tour Data Structures -/

section DoubledTour

/-- Doubled node type `V ⊕ V` for the `2n`-node symmetric TSP representation of an `n`-node ATSP:
`Sum.inl i` is the dummy ("incoming") node `i + n` and `Sum.inr i` is the original ("outgoing")
node `i`. -/
abbrev DoubledNode (V : Type*) : Type _ := V ⊕ V

theorem card_doubledNode (V : Type*) [Fintype V] :
    Fintype.card (DoubledNode V) = 2 * Fintype.card V := by
  rw [Fintype.card_sum, two_mul]

/-- Unordered fixed edge predicate on `DoubledNode V`: `{Sum.inl i, Sum.inr i}`. -/
def isFixedDoubledEdge {V : Type*} (u v : DoubledNode V) : Prop :=
  ∃ i : V, (u = Sum.inl i ∧ v = Sum.inr i) ∨ (u = Sum.inr i ∧ v = Sum.inl i)

theorem isFixedDoubledEdge_def {V : Type*} (u v : DoubledNode V) :
    isFixedDoubledEdge u v =
      ∃ i : V, (u = Sum.inl i ∧ v = Sum.inr i) ∨ (u = Sum.inr i ∧ v = Sum.inl i) := rfl

@[grind =]
theorem isFixedDoubledEdge_iff {V : Type*} {u v : DoubledNode V} :
    isFixedDoubledEdge u v ↔
      ∃ i : V, (u = Sum.inl i ∧ v = Sum.inr i) ∨ (u = Sum.inr i ∧ v = Sum.inl i) := Iff.rfl

theorem isFixedDoubledEdge_comm {V : Type*} (u v : DoubledNode V) :
    isFixedDoubledEdge u v ↔ isFixedDoubledEdge v u := by
  refine ⟨fun ⟨i, h⟩ ↦ ⟨i, h.symm.imp (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)⟩,
    fun ⟨i, h⟩ ↦ ⟨i, h.symm.imp (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)⟩⟩

@[simp]
theorem isFixedDoubledEdge_inl_inr {V : Type*} (i : V) :
    isFixedDoubledEdge (Sum.inl i) (Sum.inr i) := ⟨i, Or.inl ⟨rfl, rfl⟩⟩

@[simp]
theorem isFixedDoubledEdge_inr_inl {V : Type*} (i : V) :
    isFixedDoubledEdge (Sum.inr i) (Sum.inl i) := ⟨i, Or.inr ⟨rfl, rfl⟩⟩

@[simp]
theorem not_isFixedDoubledEdge_inl_inl {V : Type*} (i j : V) :
    ¬ isFixedDoubledEdge (Sum.inl i) (Sum.inl j) := by
  rintro ⟨k, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> cases h

@[simp]
theorem not_isFixedDoubledEdge_inr_inr {V : Type*} (i j : V) :
    ¬ isFixedDoubledEdge (Sum.inr i) (Sum.inr j) := by
  rintro ⟨k, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> cases h

/-- Symmetric TSP edge cost on `DoubledNode V` induced by `cost : V → V → ℝ` and penalty `M`. -/
noncomputable def doubledEdgeCost {V : Type*} (cost : V → V → ℝ) (M : ℝ)
    (u v : DoubledNode V) : ℝ := by
  classical
  exact match u, v with
  | Sum.inl i, Sum.inr j => if i = j then 0 else cost j i
  | Sum.inr j, Sum.inl i => if j = i then 0 else cost j i
  | Sum.inl _, Sum.inl _ => M
  | Sum.inr _, Sum.inr _ => M

theorem doubledEdgeCost_def {V : Type*} (cost : V → V → ℝ) (M : ℝ) (u v : DoubledNode V) :
    doubledEdgeCost cost M u v =
      (by classical exact match u, v with
        | Sum.inl i, Sum.inr j => if i = j then 0 else cost j i
        | Sum.inr j, Sum.inl i => if j = i then 0 else cost j i
        | Sum.inl _, Sum.inl _ => M
        | Sum.inr _, Sum.inr _ => M) := rfl

/-- `doubledEdgeCost` is symmetric on all pairs of doubled nodes. -/
theorem doubledEdgeCost_symm {V : Type*} (cost : V → V → ℝ) (M : ℝ) (u v : DoubledNode V) :
    doubledEdgeCost cost M u v = doubledEdgeCost cost M v u := by
  classical
  rcases u with i | j <;> rcases v with i' | j'
  · rfl
  · simp only [doubledEdgeCost_def]
    by_cases h : i = j'
    · subst h; simp
    · have h' : j' ≠ i := Ne.symm h; simp [h, h']
  · simp only [doubledEdgeCost_def]
    by_cases h : j = i'
    · subst h; simp
    · have h' : i' ≠ j := Ne.symm h; simp [h, h']
  · rfl

@[simp, grind =]
theorem doubledEdgeCost_fixed_inl_inr {V : Type*} (cost : V → V → ℝ) (M : ℝ) (i : V) :
    doubledEdgeCost cost M (Sum.inl i) (Sum.inr i) = 0 := by
  classical simp [doubledEdgeCost_def]

@[simp, grind =]
theorem doubledEdgeCost_fixed_inr_inl {V : Type*} (cost : V → V → ℝ) (M : ℝ) (i : V) :
    doubledEdgeCost cost M (Sum.inr i) (Sum.inl i) = 0 := by
  classical simp [doubledEdgeCost_def]

theorem doubledEdgeCost_of_isFixedDoubledEdge {V : Type*} (cost : V → V → ℝ) (M : ℝ)
    {u v : DoubledNode V} (h : isFixedDoubledEdge u v) : doubledEdgeCost cost M u v = 0 := by
  rcases h with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp

@[simp, grind =]
theorem doubledEdgeCost_inr_inl_of_ne {V : Type*} (cost : V → V → ℝ) (M : ℝ) {j i : V}
    (hji : j ≠ i) : doubledEdgeCost cost M (Sum.inr j) (Sum.inl i) = cost j i := by
  classical simp [doubledEdgeCost_def, hji]

@[simp, grind =]
theorem doubledEdgeCost_inl_inr_of_ne {V : Type*} (cost : V → V → ℝ) (M : ℝ) {i j : V}
    (hij : i ≠ j) : doubledEdgeCost cost M (Sum.inl i) (Sum.inr j) = cost j i := by
  classical simp [doubledEdgeCost_def, hij]

/-- Open path travel length of a vertex list `P : List α`. -/
def pathEdgeLength {α : Type*} (w : α → α → ℝ) (P : List α) : ℝ :=
  ∑ k ∈ Finset.range (P.length - 1),
    if hk : k + 1 < P.length then w (P[k]'(by omega)) (P[k + 1]'hk) else 0

theorem pathEdgeLength_def {α : Type*} (w : α → α → ℝ) (P : List α) :
    pathEdgeLength w P =
      ∑ k ∈ Finset.range (P.length - 1),
        if hk : k + 1 < P.length then w (P[k]'(by omega)) (P[k + 1]'hk) else 0 := rfl

@[simp, grind =]
theorem pathEdgeLength_nil {α : Type*} (w : α → α → ℝ) :
    pathEdgeLength w ([] : List α) = 0 := by simp [pathEdgeLength_def]

@[simp, grind =]
theorem pathEdgeLength_singleton {α : Type*} (w : α → α → ℝ) (a : α) :
    pathEdgeLength w [a] = 0 := by simp [pathEdgeLength_def]

/-- Exact concatenation decomposition for open path travel length. -/
theorem pathEdgeLength_append {α : Type*} (w : α → α → ℝ) {A B : List α}
    (hA : A ≠ []) (hB : B ≠ []) :
    pathEdgeLength w (A ++ B) =
      pathEdgeLength w A + w (A.getLast hA) (B.head hB) + pathEdgeLength w B := by
  have hApos : 0 < A.length := List.length_pos_of_ne_nil hA
  have hBpos : 0 < B.length := List.length_pos_of_ne_nil hB
  rw [pathEdgeLength_def, pathEdgeLength_def, pathEdgeLength_def]
  have hlen : (A ++ B).length - 1 = (A.length - 1) + 1 + (B.length - 1) := by simp; omega
  rw [hlen, Finset.sum_range_add, Finset.sum_range_add]
  have hfirst :
      (∑ k ∈ Finset.range (A.length - 1),
        if hk : k + 1 < (A ++ B).length then w ((A ++ B)[k]'(by omega)) ((A ++ B)[k + 1]'hk)
        else 0) =
      ∑ k ∈ Finset.range (A.length - 1),
        if hk : k + 1 < A.length then w (A[k]'(by omega)) (A[k + 1]'hk) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkA : k + 1 < A.length := by rw [Finset.mem_range] at hk; omega
    have hkAB : k + 1 < (A ++ B).length := by simp; omega
    simp only [hkA, hkAB, ↓reduceDIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_left hkA]
  have hmid :
      (∑ k ∈ Finset.range 1,
        if hk : A.length - 1 + k + 1 < (A ++ B).length then
          w ((A ++ B)[A.length - 1 + k]'(by omega)) ((A ++ B)[A.length - 1 + k + 1]'hk)
        else 0) = w (A.getLast hA) (B.head hB) := by
    rw [Finset.sum_range_one]
    have hAB : A.length - 1 + 0 + 1 < (A ++ B).length := by simp; omega
    simp only [hAB, ↓reduceDIte, add_zero]
    have h1 : (A ++ B)[A.length - 1]'(by omega) = A.getLast hA := by
      rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
    have h2 : (A ++ B)[A.length - 1 + 1]'(by simp; omega) = B.head hB := by
      have heq : A.length - 1 + 1 = A.length := by omega
      simp only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.head_eq_getElem_zero]
    rw [h1, h2]
  have hlast :
      (∑ k ∈ Finset.range (B.length - 1),
        if hk : A.length - 1 + 1 + k + 1 < (A ++ B).length then
          w ((A ++ B)[A.length - 1 + 1 + k]'(by omega))
            ((A ++ B)[A.length - 1 + 1 + k + 1]'hk)
        else 0) =
      ∑ k ∈ Finset.range (B.length - 1),
        if hk : k + 1 < B.length then w (B[k]'(by omega)) (B[k + 1]'hk) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkB : k + 1 < B.length := by rw [Finset.mem_range] at hk; omega
    have hkAB : A.length - 1 + 1 + k + 1 < (A ++ B).length := by simp; omega
    simp only [hkB, hkAB, ↓reduceDIte]
    have heq1 : A.length - 1 + 1 + k = A.length + k := by omega
    have heq2 : A.length - 1 + 1 + k + 1 = A.length + (k + 1) := by omega
    have hL : (A ++ B)[A.length - 1 + 1 + k]'(by omega) = B[k]'(by omega) := by
      simp only [heq1, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hR : (A ++ B)[A.length - 1 + 1 + k + 1]'hkAB = B[k + 1]'hkB := by
      simp only [heq2, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [hL, hR]
  rw [hfirst, hmid, hlast]

/-- Cyclic tour travel length of a vertex list `T : List α` under edge weight `w : α → α → ℝ`. -/
def cyclicTourLength {α : Type*} (w : α → α → ℝ) (T : List α) : ℝ :=
  ∑ k ∈ Finset.range T.length,
    if hk : k < T.length then
      w (T[k]'hk) (T[(k + 1) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))
    else 0

theorem cyclicTourLength_def {α : Type*} (w : α → α → ℝ) (T : List α) :
    cyclicTourLength w T =
      ∑ k ∈ Finset.range T.length,
        if hk : k < T.length then
          w (T[k]'hk) (T[(k + 1) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))
        else 0 := rfl

@[simp, grind =]
theorem cyclicTourLength_nil {α : Type*} (w : α → α → ℝ) :
    cyclicTourLength w ([] : List α) = 0 := by simp [cyclicTourLength_def]

/-- `Fin`-indexed formula for `cyclicTourLength`. -/
theorem cyclicTourLength_eq_sum_fin {α : Type*} (w : α → α → ℝ) (T : List α) :
    cyclicTourLength w T =
      ∑ k : Fin T.length,
        w (T[k.1]'k.2) (T[(k.1 + 1) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2))) := by
  rw [cyclicTourLength_def, Finset.sum_fin_eq_sum_range]

/-- Decomposition of `cyclicTourLength w T` into open path length plus closing arc. -/
theorem cyclicTourLength_eq_pathEdgeLength_add_closing {α : Type*} (w : α → α → ℝ)
    {T : List α} (hT : T ≠ []) :
    cyclicTourLength w T = pathEdgeLength w T + w (T.getLast hT) (T.head hT) := by
  have hpos : 0 < T.length := List.length_pos_of_ne_nil hT
  rw [cyclicTourLength_def, pathEdgeLength_def]
  have hrange : Finset.range T.length = Finset.range ((T.length - 1) + 1) :=
    congrArg Finset.range (Nat.sub_add_cancel hpos).symm
  rw [hrange, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : k + 1 < T.length := by rw [Finset.mem_range] at hk; omega
    have hk0 : k < T.length := by omega
    simp only [hk0, hk1, ↓reduceDIte, Nat.mod_eq_of_lt hk1]
  · have hlast : T.length - 1 < T.length := by omega
    have hmod : (T.length - 1 + 1) % T.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    simp only [hlast, ↓reduceDIte, hmod, List.getLast_eq_getElem, List.head_eq_getElem_zero]

private lemma cyclicTourLength_rotate_one {α : Type*} (w : α → α → ℝ) (T : List α) :
    cyclicTourLength w (T.rotate 1) = cyclicTourLength w T := by
  rcases T.eq_nil_or_concat with rfl | ⟨init, last, hT⟩
  · simp
  · have hlen : 0 < T.length := by rw [hT]; simp
    let n := T.length
    have hn : (T.rotate 1).length = n := by simp [n]
    rw [cyclicTourLength_eq_sum_fin, cyclicTourLength_eq_sum_fin]
    let e : Fin (T.rotate 1).length ≃ Fin T.length :=
      { toFun := fun i ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ hlen⟩
        invFun := fun j ↦ ⟨(j.1 + n - 1) % n, by rw [hn]; exact Nat.mod_lt _ hlen⟩
        left_inv := fun i ↦ by
          ext
          dsimp
          have hi : i.1 < n := by simpa [hn] using i.2
          by_cases hlast : i.1 + 1 = n
          · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
            omega
          · have hlt : i.1 + 1 < n := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have hsub : i.1 + 1 + n - 1 = i.1 + n := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        right_inv := fun j ↦ by
          ext
          dsimp
          have hj : j.1 < n := j.2
          rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
          · simp only [hj0, zero_add]
            have hpred : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
            rw [hpred, Nat.sub_add_cancel hlen, Nat.mod_self]
          · have hlt : j.1 + n - 1 = (j.1 - 1) + n := by omega
            rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 - 1 < n),
              show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj] }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hget1 : (T.rotate 1)[i.1]'i.2 = T[(i.1 + 1) % n]'(Nat.mod_lt _ hlen) := by
      rw [List.getElem_rotate]
    have hmod_idx : ((i.1 + 1) % (T.rotate 1).length + 1) % n = ((i.1 + 1) % n + 1) % n := by
      simp only [hn, Nat.add_mod, Nat.mod_mod]
    have hget2 : (T.rotate 1)[(i.1 + 1) % (T.rotate 1).length]'(Nat.mod_lt _ (by omega)) =
        T[((i.1 + 1) % n + 1) % n]'(Nat.mod_lt _ hlen) := by
      rw [List.getElem_rotate]
      congr 1
    simp only [e, Equiv.coe_fn_mk, Fin.val_mk, hget1, hget2]
    rfl

/-- Rotation invariance of `cyclicTourLength`. -/
theorem cyclicTourLength_rotate {α : Type*} (w : α → α → ℝ) (T : List α) (r : ℕ) :
    cyclicTourLength w (T.rotate r) = cyclicTourLength w T := by
  induction r with
  | zero => simp
  | succ m ih => rw [← List.rotate_rotate, cyclicTourLength_rotate_one, ih]

/-- Asymmetric TSP tour travel length on `V`. -/
def atspTourLength {V : Type*} (cost : V → V → ℝ) (T : List V) : ℝ :=
  cyclicTourLength cost T

theorem atspTourLength_def {V : Type*} (cost : V → V → ℝ) (T : List V) :
    atspTourLength cost T = cyclicTourLength cost T := rfl

/-- Symmetric TSP tour travel length on `DoubledNode V`. -/
noncomputable def doubledTourLength {V : Type*} (cost : V → V → ℝ) (M : ℝ)
    (D : List (DoubledNode V)) : ℝ :=
  cyclicTourLength (doubledEdgeCost cost M) D

theorem doubledTourLength_def {V : Type*} (cost : V → V → ℝ) (M : ℝ)
    (D : List (DoubledNode V)) :
    doubledTourLength cost M D = cyclicTourLength (doubledEdgeCost cost M) D := rfl

/-- Bridge to `Optimization.tourArcFlow`: for a duplicate-free customer sequence `L : List N`
anchored at depot `none : Option N`, the cyclic tour length of `none :: L.map some` equals
`∑ a, ∑ b, cost a b * Optimization.tourArcFlow L a b`. -/
theorem rootedATSPTourLength_eq_sum_tourArcFlow {N : Type*} [Fintype N] {L : List N}
    (hnd : L.Nodup) (cost : Option N → Option N → ℝ) :
    atspTourLength cost (none :: L.map some) =
      ∑ a : Option N, ∑ b : Option N, cost a b * Optimization.tourArcFlow L a b := by
  rw [Optimization.sum_tourArcFlow_weight hnd cost, atspTourLength_def,
    cyclicTourLength_eq_sum_fin]
  have hlenC : (none :: L.map some).length = L.length + 1 := by simp
  have hRHS :
      (∑ k ∈ Finset.range (L.length + 1),
        if hk : k + 1 < (Optimization.tourNodes L).length then
          cost ((Optimization.tourNodes L)[k]'(by omega)) ((Optimization.tourNodes L)[k + 1]'hk)
        else 0) =
      ∑ k : Fin (L.length + 1),
        cost ((Optimization.tourNodes L)[k.1]'(by simp; omega))
          ((Optimization.tourNodes L)[k.1 + 1]'(by simp; omega)) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < L.length + 1 := Finset.mem_range.mp hk
    simp [hk_lt]
  rw [hRHS]
  let e : Fin (none :: L.map some).length ≃ Fin (L.length + 1) := finCongr hlenC
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_lt : k.1 < L.length + 1 := hlenC ▸ k.2
  have hfst : (none :: L.map some)[k.1]'k.2 =
      (Optimization.tourNodes L)[k.1]'(by simp; omega) := by
    rcases k with ⟨_ | m, hm⟩
    · simp
    · simp only [List.getElem_cons_succ, List.getElem_map]
      have hmL : m < L.length := by simp only [hlenC] at hm; omega
      exact (Optimization.tourNodes_getElem_customer L hmL).symm
  have hsnd :
      (none :: L.map some)[(k.1 + 1) % (none :: L.map some).length]'(
        Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)) =
        (Optimization.tourNodes L)[k.1 + 1]'(by simp; omega) := by
    by_cases hlast : k.1 + 1 = L.length + 1
    · have hk_eq : k.1 = L.length := by omega
      have hmod : (k.1 + 1) % (none :: L.map some).length = 0 := by
        rw [show k.1 + 1 = (none :: L.map some).length by omega, Nat.mod_self]
      have hLHS : (none :: L.map some)[(k.1 + 1) % (none :: L.map some).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)) = none := by
        simp only [hmod, List.getElem_cons_zero]
      have hlast_tn : (Optimization.tourNodes L)[k.1 + 1]'(by simp; omega) = none := by
        simp only [hk_eq, Optimization.tourNodes_getElem_last]
      exact hLHS.trans hlast_tn.symm
    · have hlt : k.1 + 1 < (none :: L.map some).length := by omega
      have hmod : (k.1 + 1) % (none :: L.map some).length = k.1 + 1 := Nat.mod_eq_of_lt hlt
      have hkL : k.1 < L.length := by omega
      have hLHS : (none :: L.map some)[(k.1 + 1) % (none :: L.map some).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)) = some L[k.1] := by
        simp only [hmod, List.getElem_cons_succ, List.getElem_map]
      exact hLHS.trans (Optimization.tourNodes_getElem_customer L hkL).symm
  simp only [e, finCongr_apply, Fin.val_cast, hfst, hsnd]

/-- Canonical ATSP-to-TSP tour lifting: replaces each stop `v` in `T` by
`[Sum.inl v, Sum.inr v]`. -/
def liftATSPTour {V : Type*} (T : List V) : List (DoubledNode V) :=
  T.flatMap fun v ↦ [Sum.inl v, Sum.inr v]

theorem liftATSPTour_def {V : Type*} (T : List V) :
    liftATSPTour T = T.flatMap fun v ↦ [Sum.inl v, Sum.inr v] := rfl

@[simp, grind =]
theorem liftATSPTour_nil {V : Type*} : liftATSPTour ([] : List V) = [] := rfl

@[simp, grind =]
theorem liftATSPTour_cons {V : Type*} (v : V) (T : List V) :
    liftATSPTour (v :: T) = Sum.inl v :: Sum.inr v :: liftATSPTour T := rfl

@[simp]
theorem liftATSPTour_append {V : Type*} (T₁ T₂ : List V) :
    liftATSPTour (T₁ ++ T₂) = liftATSPTour T₁ ++ liftATSPTour T₂ := by
  simp [liftATSPTour_def, List.flatMap_append]

@[simp, grind =]
theorem length_liftATSPTour {V : Type*} (T : List V) :
    (liftATSPTour T).length = 2 * T.length := by
  induction T with
  | nil => simp
  | cons v rest ih => simp [ih]; omega

@[simp]
theorem getElem_liftATSPTour_mul_two {V : Type*} (T : List V) {k : ℕ} (hk : k < T.length) :
    (liftATSPTour T)[2 * k]'(by simp; omega) = Sum.inl (T[k]'hk) := by
  induction T generalizing k with
  | nil => cases hk
  | cons v rest ih =>
    rcases k with _ | m
    · simp
    · have hm : m < rest.length := by simpa using hk
      have hidx : 2 * (m + 1) = (2 * m) + 2 := by omega
      simp only [liftATSPTour_cons, hidx, List.getElem_cons_succ, ih hm]

@[simp]
theorem getElem_liftATSPTour_mul_two_add_one {V : Type*} (T : List V) {k : ℕ}
    (hk : k < T.length) :
    (liftATSPTour T)[2 * k + 1]'(by simp; omega) = Sum.inr (T[k]'hk) := by
  induction T generalizing k with
  | nil => cases hk
  | cons v rest ih =>
    rcases k with _ | m
    · simp
    · have hm : m < rest.length := by simpa using hk
      have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      simp only [liftATSPTour_cons, hidx, List.getElem_cons_succ, ih hm]

@[simp, grind =]
theorem mem_liftATSPTour_iff {V : Type*} {T : List V} {u : DoubledNode V} :
    u ∈ liftATSPTour T ↔ (∃ v ∈ T, u = Sum.inl v ∨ u = Sum.inr v) := by
  simp [liftATSPTour_def]

@[simp, grind =]
theorem nodup_liftATSPTour_iff {V : Type*} {T : List V} :
    (liftATSPTour T).Nodup ↔ T.Nodup := by
  induction T with
  | nil => simp
  | cons v rest ih =>
    simp only [liftATSPTour_cons, List.nodup_cons, List.mem_cons, reduceCtorEq, false_or,
      or_false, mem_liftATSPTour_iff, ih]
    refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨fun hv ↦ h1 ⟨v, hv, rfl⟩, h3⟩,
      fun ⟨hv, hnd⟩ ↦ ⟨?_, ?_, hnd⟩⟩
    · rintro ⟨w, hw, hwEq⟩
      cases hwEq; exact hv hw
    · rintro ⟨w, hw, hwEq⟩
      cases hwEq; exact hv hw

/-- Projection of a doubled tour back to `List V` by extracting `Sum.inr v` in tour order. -/
def projectDoubledTour {V : Type*} (D : List (DoubledNode V)) : List V :=
  D.filterMap fun u ↦ match u with
    | Sum.inl _ => none
    | Sum.inr v => some v

theorem projectDoubledTour_def {V : Type*} (D : List (DoubledNode V)) :
    projectDoubledTour D = D.filterMap (fun u ↦ match u with
      | Sum.inl _ => none
      | Sum.inr v => some v) := rfl

@[simp, grind =]
theorem projectDoubledTour_liftATSPTour {V : Type*} (T : List V) :
    projectDoubledTour (liftATSPTour T) = T := by
  induction T with
  | nil => rfl
  | cons v rest ih =>
    simpa [liftATSPTour_cons, projectDoubledTour_def] using ih

theorem liftATSPTour_injective {V : Type*} : Function.Injective (@liftATSPTour V) :=
  Function.LeftInverse.injective projectDoubledTour_liftATSPTour

/-- Validity predicate for an oriented `2n`-node TSP tour `D` on `DoubledNode V`. -/
def IsValidDoubledTour {V : Type*} [Fintype V] (D : List (DoubledNode V)) : Prop :=
  D ≠ [] ∧ D.Nodup ∧ D.length = 2 * Fintype.card V ∧
    ∀ (k : ℕ) (hk : k < D.length) (i : V),
      D[k]'hk = Sum.inl i →
        D[(k + 1) % D.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) = Sum.inr i

theorem isValidDoubledTour_def {V : Type*} [Fintype V] (D : List (DoubledNode V)) :
    IsValidDoubledTour D =
      (D ≠ [] ∧ D.Nodup ∧ D.length = 2 * Fintype.card V ∧
        ∀ (k : ℕ) (hk : k < D.length) (i : V),
          D[k]'hk = Sum.inl i →
            D[(k + 1) % D.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) = Sum.inr i) := rfl

/-- Every spanning duplicate-free ATSP tour `T` of length `|V| ≥ 1` lifts to a valid
doubled tour. -/
theorem isValidDoubledTour_liftATSPTour {V : Type*} [Fintype V] {T : List V}
    (hne : T ≠ []) (hnd : T.Nodup) (hlen : T.length = Fintype.card V) :
    IsValidDoubledTour (liftATSPTour T) := by
  have hneL : liftATSPTour T ≠ [] := by
    rcases T with _ | ⟨v, rest⟩
    · exact (hne rfl).elim
    · simp
  refine ⟨hneL, nodup_liftATSPTour_iff.mpr hnd, by simp [hlen], fun k hk i hki ↦ ?_⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : m < T.length := by rw [length_liftATSPTour] at hk; omega
    have h1 := getElem_liftATSPTour_mul_two T hm
    rw [hki] at h1
    injection h1 with hi
    subst hi
    have hmod : (2 * m + 1) % (liftATSPTour T).length = 2 * m + 1 :=
      Nat.mod_eq_of_lt (by rw [length_liftATSPTour]; omega)
    simp only [hmod]
    exact getElem_liftATSPTour_mul_two_add_one T hm
  · exfalso
    have hm : m < T.length := by rw [length_liftATSPTour] at hk; omega
    have h1 := getElem_liftATSPTour_mul_two_add_one T hm
    rw [hki] at h1
    cases h1

/-- Exact tour-length preservation under `liftATSPTour` when `2 ≤ T.length`. -/
theorem doubledTourLength_liftATSPTour {V : Type*} (cost : V → V → ℝ) (M : ℝ) {T : List V}
    (hnd : T.Nodup) (h2 : 2 ≤ T.length) :
    doubledTourLength cost M (liftATSPTour T) = atspTourLength cost T := by
  rw [doubledTourLength_def, atspTourLength_def, cyclicTourLength_def, cyclicTourLength_def]
  let f : ℕ → ℝ := fun k ↦
    if hk : k < (liftATSPTour T).length then
      doubledEdgeCost cost M ((liftATSPTour T)[k]'hk)
        ((liftATSPTour T)[(k + 1) % (liftATSPTour T).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))
    else 0
  have hLHS :
      (∑ k ∈ Finset.range (liftATSPTour T).length,
        if hk : k < (liftATSPTour T).length then
          doubledEdgeCost cost M ((liftATSPTour T)[k]'hk)
            ((liftATSPTour T)[(k + 1) % (liftATSPTour T).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))
        else 0) = ∑ k ∈ Finset.range (T.length + T.length), f k := by
    have hlen : (liftATSPTour T).length = T.length + T.length := by
      rw [length_liftATSPTour, two_mul]
    rw [congrArg Finset.range hlen]
  rw [hLHS]
  have hpair : ∀ n : ℕ, ∑ k ∈ Finset.range (n + n), f k =
      ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hsplit : m + 1 + (m + 1) = (m + m) + 1 + 1 := by omega
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h1 : m + m = 2 * m := by omega
      rw [h1, add_assoc]
  rw [hpair T.length]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjT : j < T.length := Finset.mem_range.mp hj
  have heven_lt : 2 * j < (liftATSPTour T).length := by rw [length_liftATSPTour]; omega
  have hodd_lt : 2 * j + 1 < (liftATSPTour T).length := by rw [length_liftATSPTour]; omega
  have heven_mod : (2 * j + 1) % (liftATSPTour T).length = 2 * j + 1 :=
    Nat.mod_eq_of_lt hodd_lt
  have hf_even : f (2 * j) = 0 := by
    simp only [f, heven_lt, ↓reduceDIte, heven_mod,
      getElem_liftATSPTour_mul_two T hjT, getElem_liftATSPTour_mul_two_add_one T hjT,
      doubledEdgeCost_fixed_inl_inr]
  have hnext_mod : (2 * j + 1 + 1) % (liftATSPTour T).length = 2 * ((j + 1) % T.length) := by
    rw [length_liftATSPTour]
    by_cases hlast : j + 1 = T.length
    · have hmul : 2 * j + 1 + 1 = 2 * T.length := by omega
      rw [hmul, hlast, Nat.mod_self, Nat.mod_self, mul_zero]
    · have hlt : j + 1 < T.length := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 2 * j + 1 + 1 < 2 * T.length)]
      omega
  have hnext_T : (j + 1) % T.length < T.length := Nat.mod_lt _ (by omega)
  have hne_idx : (j + 1) % T.length ≠ j := by
    by_cases hlast : j + 1 = T.length
    · rw [hlast, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : j + 1 < T.length)]; omega
  have hne_val : T[j]'hjT ≠ T[(j + 1) % T.length]'hnext_T := fun hEq ↦
    hne_idx ((List.Nodup.getElem_inj_iff hnd).mp hEq).symm
  have hf_odd : f (2 * j + 1) = cost (T[j]'hjT) (T[(j + 1) % T.length]'hnext_T) := by
    simp only [f, hodd_lt, ↓reduceDIte]
    have hget_next :
        (liftATSPTour T)[(2 * j + 1 + 1) % (liftATSPTour T).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt hodd_lt)) =
          Sum.inl (T[(j + 1) % T.length]'hnext_T) := by
      conv_lhs => simp only [hnext_mod]
      exact getElem_liftATSPTour_mul_two T hnext_T
    rw [getElem_liftATSPTour_mul_two_add_one T hjT, hget_next,
      doubledEdgeCost_inr_inl_of_ne cost M hne_val]
  simp only [hf_even, hf_odd, zero_add, hjT, ↓reduceDIte]

private lemma even_head_or_rotate_one_of_isValidDoubledTour {V : Type*} [Fintype V]
    {D : List (DoubledNode V)} (hD : IsValidDoubledTour D) :
    (∃ T : List V, T ≠ [] ∧ T.Nodup ∧ T.length = Fintype.card V ∧ D = liftATSPTour T) ∨
      (∃ T : List V, T ≠ [] ∧ T.Nodup ∧ T.length = Fintype.card V ∧
        D.rotate 1 = liftATSPTour T) := by
  classical
  obtain ⟨hne, hnd, hlen, hsucc⟩ := hD
  have hpos : 0 < D.length := List.length_pos_of_ne_nil hne
  have hcard_pos : 0 < Fintype.card V := by omega
  have hmem_all : ∀ u : DoubledNode V, u ∈ D := by
    have hfin : D.toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [List.card_toFinset, List.dedup_eq_self.mpr hnd, hlen, ← card_doubledNode V]
      exact le_rfl
    intro u
    exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ u)
  have extract_from_inl : ∀ (D' : List (DoubledNode V)),
      (hne' : D' ≠ []) → D'.Nodup → D'.length = 2 * Fintype.card V →
      (∀ u : DoubledNode V, u ∈ D') →
      (∀ (k : ℕ) (hk : k < D'.length) (i : V),
        D'[k]'hk = Sum.inl i →
          D'[(k + 1) % D'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) = Sum.inr i) →
      (∃ v₀ : V, D'[0]'(List.length_pos_of_ne_nil hne') = Sum.inl v₀) →
      ∃ T : List V, T ≠ [] ∧ T.Nodup ∧ T.length = Fintype.card V ∧ D' = liftATSPTour T := by
    intro D' hne' hnd' hlen' hall' hsucc' ⟨v₀, hv₀⟩
    have hpred_inr : ∀ (m : ℕ) (hm : m < D'.length) (j : V),
        D'[m]'hm = Sum.inr j →
          D'[(m + D'.length - 1) % D'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) =
            Sum.inl j := by
      intro m hm j hmj
      obtain ⟨p, hp, hp_eq⟩ := List.getElem_of_mem (hall' (Sum.inl j))
      have hsucc_p := hsucc' p hp j hp_eq
      have hp_next_eq_m : (p + 1) % D'.length = m :=
        (List.Nodup.getElem_inj_iff hnd').mp (hsucc_p.trans hmj.symm)
      have hp_recover : (m + D'.length - 1) % D'.length = p := by
        rw [← hp_next_eq_m]
        by_cases hlast : p + 1 = D'.length
        · simp [hlast]; omega
        · rw [Nat.mod_eq_of_lt (by omega : p + 1 < D'.length)]
          have hsub : p + 1 + D'.length - 1 = p + D'.length := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
      simpa only [hp_recover] using hp_eq
    have hpair_at : ∀ m : ℕ, (hm : m < Fintype.card V) →
        ∃ v : V, D'[2 * m]'(by omega) = Sum.inl v ∧ D'[2 * m + 1]'(by omega) = Sum.inr v := by
      intro m
      induction m with
      | zero =>
        intro hm
        refine ⟨v₀, hv₀, ?_⟩
        have hs := hsucc' 0 (by omega) v₀ hv₀
        have hmod : (0 + 1) % D'.length = 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hmod] using hs
      | succ r ih =>
        intro hm
        obtain ⟨vr, _, hodd⟩ := ih (by omega)
        rcases hcase : D'[2 * (r + 1)]'(by omega) with vnext | wbad
        · refine ⟨vnext, rfl, ?_⟩
          have hs := hsucc' (2 * (r + 1)) (by omega) vnext hcase
          have hmod : (2 * (r + 1) + 1) % D'.length = 2 * (r + 1) + 1 :=
            Nat.mod_eq_of_lt (by omega)
          simpa [hmod] using hs
        · exfalso
          have hpr := hpred_inr (2 * (r + 1)) (by omega) wbad hcase
          have hmod : (2 * (r + 1) + D'.length - 1) % D'.length = 2 * r + 1 := by
            have hcalc : 2 * (r + 1) + D'.length - 1 = (2 * r + 1) + D'.length := by omega
            rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod] at hpr
          rw [hodd] at hpr
          cases hpr
    let T : List V := List.ofFn fun m : Fin (Fintype.card V) ↦
      match D'[2 * m.1]'(by omega) with
      | Sum.inl v => v
      | Sum.inr v => v
    have hTlen : T.length = Fintype.card V := List.length_ofFn
    have hTne : T ≠ [] := by intro hnil; rw [hnil] at hTlen; simp at hTlen; omega
    have hD_eq : D' = liftATSPTour T := by
      apply List.ext_getElem (by simp [hlen', hTlen])
      intro k hk1 hk2
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hm : m < Fintype.card V := by omega
        obtain ⟨v, heven, _⟩ := hpair_at m hm
        have hTm : T[m]'(by omega) = v := by simp only [T, List.getElem_ofFn, heven]
        rw [heven, getElem_liftATSPTour_mul_two T (by omega), hTm]
      · have hm : m < Fintype.card V := by omega
        obtain ⟨v, heven, hodd⟩ := hpair_at m hm
        have hTm : T[m]'(by omega) = v := by simp only [T, List.getElem_ofFn, heven]
        rw [hodd, getElem_liftATSPTour_mul_two_add_one T (by omega), hTm]
    have hTnd : T.Nodup := nodup_liftATSPTour_iff.mp (hD_eq ▸ hnd')
    exact ⟨T, hTne, hTnd, hTlen, hD_eq⟩
  rcases h0 : D[0]'hpos with v₀ | w₀
  · exact Or.inl (extract_from_inl D hne hnd hlen hmem_all hsucc ⟨v₀, h0⟩)
  · right
    have hrot_ne : D.rotate 1 ≠ [] := by simpa using hne
    have hrot_nd : (D.rotate 1).Nodup := List.nodup_rotate.mpr hnd
    have hrot_len : (D.rotate 1).length = 2 * Fintype.card V := by simp [hlen]
    have hrot_all : ∀ u : DoubledNode V, u ∈ D.rotate 1 := fun u ↦ List.mem_rotate.mpr (hmem_all u)
    have hrot_succ : ∀ (k : ℕ) (hk : k < (D.rotate 1).length) (i : V),
        (D.rotate 1)[k]'hk = Sum.inl i →
          (D.rotate 1)[(k + 1) % (D.rotate 1).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) =
            Sum.inr i := by
      intro k hk i hki
      rw [List.getElem_rotate] at hki ⊢
      have hs := hsucc ((k + 1) % D.length) (Nat.mod_lt _ hpos) i hki
      have hidx : ((k + 1) % (D.rotate 1).length + 1) % D.length =
          ((k + 1) % D.length + 1) % D.length := by simp only [List.length_rotate]
      simpa only [hidx] using hs
    have hrot_v0 : ∃ v₁ : V, (D.rotate 1)[0]'(by simpa using hpos) = Sum.inl v₁ := by
      have hlen2 : 2 ≤ D.length := by omega
      rw [List.getElem_rotate]
      have hmod1 : (0 + 1) % D.length = 1 := Nat.mod_eq_of_lt hlen2
      simp only [hmod1]
      rcases h1 : D[1]'hlen2 with v₁ | w₁
      · exact ⟨v₁, rfl⟩
      · exfalso
        obtain ⟨p, hp, hp_eq⟩ := List.getElem_of_mem (hmem_all (Sum.inl w₁))
        have hs := hsucc p hp w₁ hp_eq
        have hp_mod : (p + 1) % D.length = 1 :=
          (List.Nodup.getElem_inj_iff hnd).mp (hs.trans h1.symm)
        have hp0 : p = 0 := by
          by_cases hlast : p + 1 = D.length
          · rw [hlast, Nat.mod_self] at hp_mod; cases hp_mod
          · rw [Nat.mod_eq_of_lt (by omega : p + 1 < D.length)] at hp_mod; omega
        subst hp0
        rw [h0] at hp_eq
        cases hp_eq
    exact extract_from_inl (D.rotate 1) hrot_ne hrot_nd hrot_len hrot_all hrot_succ hrot_v0

/-- Bijection/correspondence theorem for the Jonker–Volgenant ATSP-to-TSP representation. -/
theorem isValidDoubledTour_iff_existsUnique_liftATSPTour {V : Type*} [Fintype V]
    {D : List (DoubledNode V)} :
    (IsValidDoubledTour D ∧ ∃ (h : D ≠ []), ∃ v₀ : V, D.head h = Sum.inl v₀) ↔
      ∃! T : List V, T ≠ [] ∧ T.Nodup ∧ T.length = Fintype.card V ∧ D = liftATSPTour T := by
  refine ⟨fun ⟨hD, hne, v₀, hhead⟩ ↦ ?_, fun ⟨T, ⟨hne, hnd, hlen, hEq⟩, _⟩ ↦ ?_⟩
  · rcases even_head_or_rotate_one_of_isValidDoubledTour hD with
      ⟨T, hTne, hTnd, hTlen, hEq⟩ | ⟨T, hTne, _, _, hEq⟩
    · refine ⟨T, ⟨hTne, hTnd, hTlen, hEq⟩, fun T' ⟨_, _, _, hEq'⟩ ↦
        liftATSPTour_injective (hEq'.symm.trans hEq)⟩
    · exfalso
      have hpos : 0 < D.length := List.length_pos_of_ne_nil hne
      have hd0 : D[0]'hpos = Sum.inl v₀ := by rw [← List.head_eq_getElem_zero hne]; exact hhead
      have hsucc0 := hD.2.2.2 0 hpos v₀ hd0
      have hrot0 : (D.rotate 1)[0]'(by simpa using hpos) =
          D[(0 + 1) % D.length]'(Nat.mod_lt _ hpos) := List.getElem_rotate ..
      rw [hsucc0] at hrot0
      have hTpos : 0 < T.length := List.length_pos_of_ne_nil hTne
      have hlift0 : (D.rotate 1)[0]'(by simpa using hpos) = Sum.inl (T[0]'hTpos) := by
        conv_lhs => simp only [hEq]
        exact getElem_liftATSPTour_mul_two T hTpos
      rw [hrot0] at hlift0
      cases hlift0
  · subst hEq
    refine ⟨isValidDoubledTour_liftATSPTour hne hnd hlen, ?_⟩
    rcases T with _ | ⟨v₀, rest⟩
    · exact (hne rfl).elim
    · exact ⟨by simp, v₀, rfl⟩

/-- Every valid doubled tour projects (up to at most a cyclic shift by `1`) to an ATSP tour of
identical travel length when `2 ≤ Fintype.card V`. -/
theorem exists_atspTour_eq_doubledTourLength_of_isValidDoubledTour {V : Type*} [Fintype V]
    (cost : V → V → ℝ) (M : ℝ) {D : List (DoubledNode V)} (hD : IsValidDoubledTour D)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ T : List V, T ≠ [] ∧ T.Nodup ∧ T.length = Fintype.card V ∧
      (D = liftATSPTour T ∨ D.rotate 1 = liftATSPTour T) ∧
      doubledTourLength cost M D = atspTourLength cost T := by
  rcases even_head_or_rotate_one_of_isValidDoubledTour hD with
    ⟨T, hne, hnd, hlen, hEq⟩ | ⟨T, hne, hnd, hlen, hEq⟩
  · refine ⟨T, hne, hnd, hlen, Or.inl hEq, ?_⟩
    rw [hEq, doubledTourLength_liftATSPTour cost M hnd (by omega)]
  · refine ⟨T, hne, hnd, hlen, Or.inr hEq, ?_⟩
    rw [doubledTourLength_def, ← cyclicTourLength_rotate _ D 1, hEq,
      ← doubledTourLength_def, doubledTourLength_liftATSPTour cost M hnd (by omega)]

/-! #### Rank array and doubly-linked tour pointers -/

/-- Position (`rank`) array of a tour `T : List α`: maps `v` to `T.idxOf v`. -/
def tourRank {α : Type*} [DecidableEq α] (T : List α) (v : α) : ℕ := T.idxOf v

theorem tourRank_def {α : Type*} [DecidableEq α] (T : List α) (v : α) :
    tourRank T v = T.idxOf v := rfl

@[simp, grind =]
theorem tourRank_getElem {α : Type*} [DecidableEq α] {T : List α} (hnd : T.Nodup) {k : ℕ}
    (hk : k < T.length) : tourRank T (T[k]'hk) = k :=
  List.Nodup.idxOf_getElem hnd k hk

/-- Constant-time rank-array betweenness query `rank(a) < rank(b) < rank(c)`. -/
def rankBetween {α : Type*} [DecidableEq α] (T : List α) (a b c : α) : Prop :=
  tourRank T a < tourRank T b ∧ tourRank T b < tourRank T c

theorem rankBetween_def {α : Type*} [DecidableEq α] (T : List α) (a b c : α) :
    rankBetween T a b c = (tourRank T a < tourRank T b ∧ tourRank T b < tourRank T c) := rfl

@[simp, grind =]
theorem rankBetween_iff {α : Type*} [DecidableEq α] {T : List α} {a b c : α} :
    rankBetween T a b c ↔ tourRank T a < tourRank T b ∧ tourRank T b < tourRank T c := Iff.rfl

private lemma getElem_sublist_split {α : Type*} (T : List α) {ia ib ic : ℕ}
    (hab : ia < ib) (hbc : ib < ic) (hic : ic < T.length) :
    T = T.take ia ++ [T[ia]'(by omega)] ++
      (T.drop (ia + 1)).take (ib - ia - 1) ++ [T[ib]'(by omega)] ++
      (T.drop (ib + 1)).take (ic - ib - 1) ++ [T[ic]'hic] ++ T.drop (ic + 1) := by
  have h1 : T.take ia ++ [T[ia]'(by omega)] = T.take (ia + 1) :=
    (List.take_succ_eq_append_getElem (by omega)).symm
  have h2 : T.take (ia + 1) ++ (T.drop (ia + 1)).take (ib - ia - 1) = T.take ib := by
    rw [← List.take_add (i := ia + 1) (j := ib - ia - 1) (l := T),
      show ia + 1 + (ib - ia - 1) = ib by omega]
  have h3 : T.take ib ++ [T[ib]'(by omega)] = T.take (ib + 1) :=
    (List.take_succ_eq_append_getElem (by omega)).symm
  have h4 : T.take (ib + 1) ++ (T.drop (ib + 1)).take (ic - ib - 1) = T.take ic := by
    rw [← List.take_add (i := ib + 1) (j := ic - ib - 1) (l := T),
      show ib + 1 + (ic - ib - 1) = ic by omega]
  have h5 : T.take ic ++ [T[ic]'hic] = T.take (ic + 1) :=
    (List.take_succ_eq_append_getElem hic).symm
  rw [h1, h2, h3, h4, h5, List.take_append_drop]

private lemma list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

/-- Exact sublist characterization of `rankBetween`. -/
theorem rankBetween_iff_sublist_order {α : Type*} [DecidableEq α] {T : List α} (hnd : T.Nodup)
    {a b c : α} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    rankBetween T a b c ↔
      ∃ p q r s : List α, T = p ++ [a] ++ q ++ [b] ++ r ++ [c] ++ s := by
  refine ⟨fun ⟨hab, hbc⟩ ↦ ?_, fun ⟨p, q, r, s, hT⟩ ↦ ?_⟩
  · obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨ic, hic, rfl⟩ := List.getElem_of_mem hc
    rw [tourRank_getElem hnd hia, tourRank_getElem hnd hib] at hab
    rw [tourRank_getElem hnd hib, tourRank_getElem hnd hic] at hbc
    exact ⟨T.take ia, (T.drop (ia + 1)).take (ib - ia - 1),
      (T.drop (ib + 1)).take (ic - ib - 1), T.drop (ic + 1),
      getElem_sublist_split T hab hbc hic⟩
  · have hia : p.length < T.length := by rw [hT]; simp
    have hib : p.length + 1 + q.length < T.length := by rw [hT]; simp; omega
    have hic : p.length + 1 + q.length + 1 + r.length < T.length := by rw [hT]; simp; omega
    have hga : T[p.length]'hia = a := by
      have hT' : T = p ++ (a :: q ++ b :: r ++ c :: s) := by simp [hT, List.append_assoc]
      have hR := list_getElem_eq_of_eq hT' hia (by simp)
      have hL : (p ++ (a :: q ++ b :: r ++ c :: s))[p.length]'(by simp) =
          (a :: q ++ b :: r ++ c :: s)[p.length - p.length]'(by simp) :=
        List.getElem_append_right le_rfl
      have hS : (a :: q ++ b :: r ++ c :: s)[p.length - p.length]'(by simp) = a := by simp
      exact hR.trans (hL.trans hS)
    have hgb : T[p.length + 1 + q.length]'hib = b := by
      let pre := p ++ [a] ++ q
      have hlen1 : pre.length = p.length + 1 + q.length := by simp [pre]; omega
      have hT' : T = pre ++ (b :: r ++ c :: s) := by simp [pre, hT, List.append_assoc]
      have hR := list_getElem_eq_of_eq hT' hib (by simp [hlen1])
      have hL : (pre ++ (b :: r ++ c :: s))[p.length + 1 + q.length]'(by simp [hlen1]) =
          (b :: r ++ c :: s)[p.length + 1 + q.length - pre.length]'(by simp [hlen1]) :=
        List.getElem_append_right (by rw [hlen1])
      have hS :
          (b :: r ++ c :: s)[p.length + 1 + q.length - pre.length]'(by simp [hlen1]) = b := by
        simp [hlen1]
      exact hR.trans (hL.trans hS)
    have hgc : T[p.length + 1 + q.length + 1 + r.length]'hic = c := by
      let pre := p ++ [a] ++ q ++ [b] ++ r
      have hlen1 : pre.length = p.length + 1 + q.length + 1 + r.length := by simp [pre]; omega
      have hT' : T = pre ++ (c :: s) := by simp [pre, hT, List.append_assoc]
      have hR := list_getElem_eq_of_eq hT' hic (by simp [hlen1])
      have hL : (pre ++ (c :: s))[p.length + 1 + q.length + 1 + r.length]'(by simp [hlen1]) =
          (c :: s)[p.length + 1 + q.length + 1 + r.length - pre.length]'(by simp [hlen1]) :=
        List.getElem_append_right (by rw [hlen1])
      have hS :
          (c :: s)[p.length + 1 + q.length + 1 + r.length - pre.length]'(by simp [hlen1]) = c := by
        simp [hlen1]
      exact hR.trans (hL.trans hS)
    rw [rankBetween_iff, ← hga, ← hgb, ← hgc, tourRank_getElem hnd hia,
      tourRank_getElem hnd hib, tourRank_getElem hnd hic]
    omega

/-- Doubly-linked successor map of a tour `T : List α`. -/
def tourSucc {α : Type*} [DecidableEq α] (T : List α) (v : α) : α :=
  if hv : v ∈ T then
    have hpos : 0 < T.length := List.length_pos_of_mem hv
    T[(T.idxOf v + 1) % T.length]'(Nat.mod_lt _ hpos)
  else v

theorem tourSucc_def {α : Type*} [DecidableEq α] (T : List α) (v : α) :
    tourSucc T v =
      if hv : v ∈ T then
        T[(T.idxOf v + 1) % T.length]'(Nat.mod_lt _ (List.length_pos_of_mem hv))
      else v := rfl

/-- Doubly-linked predecessor map of a tour `T : List α`. -/
def tourPred {α : Type*} [DecidableEq α] (T : List α) (v : α) : α :=
  if hv : v ∈ T then
    have hpos : 0 < T.length := List.length_pos_of_mem hv
    T[(T.idxOf v + T.length - 1) % T.length]'(Nat.mod_lt _ hpos)
  else v

theorem tourPred_def {α : Type*} [DecidableEq α] (T : List α) (v : α) :
    tourPred T v =
      if hv : v ∈ T then
        T[(T.idxOf v + T.length - 1) % T.length]'(Nat.mod_lt _ (List.length_pos_of_mem hv))
      else v := rfl

@[simp, grind =]
theorem tourSucc_getElem {α : Type*} [DecidableEq α] {T : List α} (hnd : T.Nodup) {k : ℕ}
    (hk : k < T.length) :
    tourSucc T (T[k]'hk) =
      T[(k + 1) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) := by
  have hmem : T[k]'hk ∈ T := List.getElem_mem hk
  simp only [tourSucc_def, hmem, ↓reduceDIte, List.Nodup.idxOf_getElem hnd k hk]

theorem tourPred_tourSucc {α : Type*} [DecidableEq α] {T : List α} (hnd : T.Nodup) (v : α) :
    tourPred T (tourSucc T v) = v := by
  by_cases hv : v ∈ T
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hpos : 0 < T.length := Nat.zero_lt_of_lt hk
    rw [tourSucc_getElem hnd hk]
    have hmem' : T[(k + 1) % T.length]'(Nat.mod_lt _ hpos) ∈ T := List.getElem_mem _
    simp only [tourPred_def, hmem', ↓reduceDIte,
      List.Nodup.idxOf_getElem hnd ((k + 1) % T.length) (Nat.mod_lt _ hpos)]
    have hrec : ((k + 1) % T.length + T.length - 1) % T.length = k := by
      by_cases hlast : k + 1 = T.length
      · simp [hlast]; omega
      · rw [Nat.mod_eq_of_lt (by omega : k + 1 < T.length)]
        have hsub : k + 1 + T.length - 1 = k + T.length := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    simp only [hrec]
  · have hsv : tourSucc T v = v := by simp [tourSucc_def, hv]
    simp [hsv, tourPred_def, hv]

theorem tourSucc_tourPred {α : Type*} [DecidableEq α] {T : List α} (hnd : T.Nodup) (v : α) :
    tourSucc T (tourPred T v) = v := by
  by_cases hv : v ∈ T
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hpos : 0 < T.length := Nat.zero_lt_of_lt hk
    simp only [tourPred_def, List.getElem_mem hk, ↓reduceDIte, List.Nodup.idxOf_getElem hnd k hk]
    rw [tourSucc_getElem hnd (Nat.mod_lt _ hpos)]
    have hrec : ((k + T.length - 1) % T.length + 1) % T.length = k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [zero_add]
        rw [Nat.mod_eq_of_lt (by omega : T.length - 1 < T.length),
          Nat.sub_add_cancel hpos, Nat.mod_self]
      · have hsub : k + T.length - 1 = (k - 1) + T.length := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 < T.length),
          Nat.sub_add_cancel hkpos, Nat.mod_eq_of_lt hk]
    simp only [hrec]
  · have hpv : tourPred T v = v := by simp [tourPred_def, hv]
    simp [hpv, tourSucc_def, hv]

/-- Doubly-linked permutation equivalence `Equiv.Perm α` induced by a duplicate-free tour `T`. -/
def tourPerm {α : Type*} [DecidableEq α] (T : List α) (hnd : T.Nodup) : Equiv.Perm α where
  toFun := tourSucc T
  invFun := tourPred T
  left_inv := tourPred_tourSucc hnd
  right_inv := tourSucc_tourPred hnd

/-- In any valid doubled tour `D`, `tourSucc D (Sum.inl i) = Sum.inr i` for every stop `i : V`. -/
theorem tourSucc_inl_of_isValidDoubledTour {V : Type*} [Fintype V] [DecidableEq V]
    {D : List (DoubledNode V)} (hD : IsValidDoubledTour D) (i : V) :
    tourSucc D (Sum.inl i) = Sum.inr i := by
  have hmem : (Sum.inl i : DoubledNode V) ∈ D := by
    have hfin : D.toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [List.card_toFinset, List.dedup_eq_self.mpr hD.2.1, hD.2.2.1, ← card_doubledNode V]
      exact le_rfl
    exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ _)
  obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hmem
  rw [← hki, tourSucc_getElem hD.2.1 hk]
  exact hD.2.2.2 k hk i hki

end DoubledTour

/-! ### §3.3 1-Tree Relaxation Base -/

section OneTrees

/-- A finite edge set `S : Finset (Sym2 V)` is a *1-tree* anchored at `v₀ : V` if `S` is loopless,
`v₀` has degree `2` in `S`, and the remaining edges form a spanning tree on `V \ {v₀}`. -/
def IsOneTree {V : Type*} [DecidableEq V] (v₀ : V) (S : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ S, ¬ e.IsDiag) ∧
    (S.filter (fun e ↦ v₀ ∈ e)).card = 2 ∧
    (⊤ : SimpleGraph {v : V // v ≠ v₀}).IsSpanningTree
      {e' : Sym2 {v : V // v ≠ v₀} | e'.map Subtype.val ∈ S}

theorem isOneTree_def {V : Type*} [DecidableEq V] (v₀ : V) (S : Finset (Sym2 V)) :
    IsOneTree v₀ S =
      ((∀ e ∈ S, ¬ e.IsDiag) ∧
        (S.filter (fun e ↦ v₀ ∈ e)).card = 2 ∧
        (⊤ : SimpleGraph {v : V // v ≠ v₀}).IsSpanningTree
          {e' : Sym2 {v : V // v ≠ v₀} | e'.map Subtype.val ∈ S}) := rfl

/-- Every 1-tree `S` on a finite vertex type `V` has cardinality `Fintype.card V`. -/
theorem IsOneTree.card_eq {V : Type*} [Fintype V] [DecidableEq V] {v₀ : V}
    {S : Finset (Sym2 V)} (hS : IsOneTree v₀ S) :
    S.card = Fintype.card V := by
  let W := {v : V // v ≠ v₀}
  let T_W : Finset (Sym2 W) := Finset.univ.filter fun e' ↦ e'.map Subtype.val ∈ S
  have hTW_coe : (T_W : Set (Sym2 W)) = {e' : Sym2 W | e'.map Subtype.val ∈ S} := by
    ext e'
    simp [T_W]
  have hST : (⊤ : SimpleGraph W).IsSpanningTree (T_W : Set (Sym2 W)) := by
    rw [hTW_coe]
    exact hS.2.2
  have hTW_card : T_W.card + 1 = Fintype.card W := hST.card_add_one
  have himg : T_W.image (Sym2.map Subtype.val) = S.filter (fun e ↦ v₀ ∉ e) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T_W]
    constructor
    · rintro ⟨e', he'S, rfl⟩
      refine ⟨he'S, ?_⟩
      rw [Sym2.mem_map]
      rintro ⟨u, -, hu⟩
      exact u.property hu
    · refine Sym2.ind (fun a b ⟨habS, hnot⟩ ↦ ?_) e
      have ha : a ≠ v₀ := fun h ↦ hnot (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ v₀ := fun h ↦ hnot (h ▸ Sym2.mem_mk_right a b)
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by simpa using habS, by simp⟩
  have hinj : Function.Injective (Sym2.map (Subtype.val : W → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hnon_card : (S.filter (fun e ↦ v₀ ∉ e)).card = T_W.card := by
    rw [← himg, Finset.card_image_of_injective _ hinj]
  have hinc : (S.filter (fun e ↦ v₀ ∈ e)).card = 2 := hS.2.1
  have hsplit := S.card_filter_add_card_filter_not (fun e ↦ v₀ ∈ e)
  have hW_card : Fintype.card W = Fintype.card V - 1 := by simp [W]
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

/-- Total edge length `∑ e ∈ S, w e` of a 1-tree `S`. -/
def oneTreeCost {V : Type*} (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ S, w e

theorem oneTreeCost_def {V : Type*} (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) :
    oneTreeCost w S = ∑ e ∈ S, w e := rfl

end OneTrees

end Papers.arxiv_2112_15192

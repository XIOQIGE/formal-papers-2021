module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Themistoklis
   Charalambous, Karl H. Johansson, Christoforos N. Hadjicostis, "Distributed Event-Triggered
   Algorithms for Finite-Time Privacy-Preserving Quantized Average Consensus", arXiv:2102.06778
   (v1), https://arxiv.org/abs/2102.06778. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06778.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Leading-Mass Invariants and Finite-Time Convergence Engine (`arXiv:2102.06778v1`)

This module formalizes the lexicographic mass order, total weight and mass conservation laws,
leading-mass token invariants (Lemma 1 and Lemma 2), and the finite-time convergence theorem for
deterministic event-triggered quantized mass summation over strongly connected digraphs, using
canonical `Digraph` carriers and standard Lean axioms.

## Source correspondence

- Section II-C/D & Lemma 1 (`\label{first_lemma}`): lexicographic mass ordering `massLe` and
  `massLt`, active-token and leading-mass predicates `HasTokenAt` and `IsLeadingMass`, buffer
  strict domination `runIter_buf_lt_state`, non-buffering `leadingMass_not_in_buf`, and
  guaranteed event triggering `leadingMass_triggers`.
- Section IV & Lemma 2 (`\label{second_lemma}`): total weight and mass conservation
  (`totalWeight_runIter`, `totalMass_runIter`) and eventual offset cancellation
  (`alg1_node_offset_sum_eq_zero_of_lt_offsetIdx`, `alg1_offset_sum_eq_zero_of_lt_offsetIdx`).
- Theorem 1 / Theorem 2 core (`coverStepBound`, `runIter_achievesQuantizedConsensusWithin`):
  finite-time convergence of `runIter` under non-negative finitely supported `stepOffset` on a
  strongly connected digraph with at least two nodes.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_06778

/-! ### Lexicographic Mass Ordering -/

section MassOrder

/-- Lexicographic non-strict order `(z₁, y₁) ≤_{lex} (z₂, y₂)` on `(weight, mass)` pairs. -/
def massLe (a b : ℕ × ℤ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- Lexicographic strict order `(z₁, y₁) <_{lex} (z₂, y₂)` on `(weight, mass)` pairs. -/
def massLt (a b : ℕ × ℤ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem massLe_def (a b : ℕ × ℤ) : massLe a b = (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) := by rfl
theorem massLe_iff (a b : ℕ × ℤ) : massLe a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := .rfl
theorem massLt_def (a b : ℕ × ℤ) : massLt a b = (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := by rfl
theorem massLt_iff (a b : ℕ × ℤ) : massLt a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := .rfl

instance instDecidableMassLe (a b : ℕ × ℤ) : Decidable (massLe a b) :=
  decidable_of_iff (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) (massLe_iff a b).symm

instance instDecidableMassLt (a b : ℕ × ℤ) : Decidable (massLt a b) :=
  decidable_of_iff (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) (massLt_iff a b).symm

theorem massLe_refl (a : ℕ × ℤ) : massLe a a := .inr ⟨rfl, le_rfl⟩
theorem massLt_irrefl (a : ℕ × ℤ) : ¬ massLt a a := by rintro (h | ⟨_, h⟩) <;> omega

theorem massLe_of_massLt {a b : ℕ × ℤ} (h : massLt a b) : massLe a b := by
  rcases h with h | ⟨h1, h2⟩ <;> [exact .inl h; exact .inr ⟨h1, h2.le⟩]

theorem massLe_antisymm {a b : ℕ × ℤ} (h₁ : massLe a b) (h₂ : massLe b a) : a = b := by
  rcases h₁ with h1 | ⟨h1, h2⟩ <;> rcases h₂ with h3 | ⟨h3, h4⟩ <;>
    first | omega | exact Prod.ext h1 (le_antisymm h2 h4)

theorem massLe_trans {a b c : ℕ × ℤ} (h₁ : massLe a b) (h₂ : massLe b c) : massLe a c := by
  rcases h₁ with h1 | ⟨h1, h2⟩ <;> rcases h₂ with h3 | ⟨h3, h4⟩ <;>
    first | exact .inl (by omega) | exact .inr ⟨h1.trans h3, by omega⟩

theorem massLt_trans {a b c : ℕ × ℤ} (h₁ : massLt a b) (h₂ : massLt b c) : massLt a c := by
  rcases h₁ with h1 | ⟨h1, h2⟩ <;> rcases h₂ with h3 | ⟨h3, h4⟩ <;>
    first | exact .inl (by omega) | exact .inr ⟨h1.trans h3, by omega⟩

theorem massLt_of_massLt_of_massLe {a b c : ℕ × ℤ} (h₁ : massLt a b) (h₂ : massLe b c) :
    massLt a c := by
  rcases h₁ with h1 | ⟨h1, h2⟩ <;> rcases h₂ with h3 | ⟨h3, h4⟩ <;>
    first | exact .inl (by omega) | exact .inr ⟨h1.trans h3, by omega⟩

theorem massLt_of_massLe_of_massLt {a b c : ℕ × ℤ} (h₁ : massLe a b) (h₂ : massLt b c) :
    massLt a c := by
  rcases h₁ with h1 | ⟨h1, h2⟩ <;> rcases h₂ with h3 | ⟨h3, h4⟩ <;>
    first | exact .inl (by omega) | exact .inr ⟨h1.trans h3, by omega⟩

theorem massLe_total (a b : ℕ × ℤ) : massLe a b ∨ massLe b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact .inl (.inl h)
  · rcases le_total a.2 b.2 with h2 | h2
    · exact .inl (.inr ⟨h, h2⟩)
    · exact .inr (.inr ⟨h.symm, h2⟩)
  · exact .inr (.inl h)

theorem massLt_or_eq_of_massLe {a b : ℕ × ℤ} (h : massLe a b) : massLt a b ∨ a = b := by
  rcases h with h1 | ⟨h1, h2⟩
  · exact .inl (.inl h1)
  · rcases lt_or_eq_of_le h2 with h2 | h2
    · exact .inl (.inr ⟨h1, h2⟩)
    · exact .inr (Prod.ext h1 h2)

theorem massLe_iff_massLt_or_eq (a b : ℕ × ℤ) : massLe a b ↔ massLt a b ∨ a = b :=
  ⟨massLt_or_eq_of_massLe, fun h ↦ by
    rcases h with h | rfl <;> [exact massLe_of_massLt h; exact massLe_refl a]⟩

theorem not_massLe_iff_massLt {a b : ℕ × ℤ} : ¬ massLe a b ↔ massLt b a := by
  constructor
  · intro h
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact absurd (.inl h1) h
    · exact .inr ⟨h1.symm, lt_of_not_ge fun h2 ↦ h (.inr ⟨h1, h2⟩)⟩
    · exact .inl h1
  · exact fun h hle ↦ massLt_irrefl a (massLt_of_massLe_of_massLt hle h)

theorem not_massLt_iff_massLe {a b : ℕ × ℤ} : ¬ massLt a b ↔ massLe b a := by
  rw [← not_massLe_iff_massLt, not_not]

theorem massLt_fst_le {a b : ℕ × ℤ} (h : massLt a b) : a.1 ≤ b.1 := by
  rcases h with h | ⟨h, _⟩ <;> omega

theorem massLe_fst_le {a b : ℕ × ℤ} (h : massLe a b) : a.1 ≤ b.1 := by
  rcases h with h | ⟨h, _⟩ <;> omega

theorem massLt_of_fst_lt {a b : ℕ × ℤ} (h : a.1 < b.1) : massLt a b := .inl h
theorem massLe_of_fst_lt {a b : ℕ × ℤ} (h : a.1 < b.1) : massLe a b := .inl h
theorem massLe_of_eq_fst {a b : ℕ × ℤ} (h1 : a.1 = b.1) (h2 : a.2 ≤ b.2) : massLe a b :=
  .inr ⟨h1, h2⟩
theorem massLt_of_eq_fst {a b : ℕ × ℤ} (h1 : a.1 = b.1) (h2 : a.2 < b.2) : massLt a b :=
  .inr ⟨h1, h2⟩

theorem triggersCond_iff_massLe {V : Type*} (s : ConsensusIter V) (j : V)
    (newY : ℤ) (newZ : ℕ) :
    triggersCond s j newY newZ ↔ massLe (s.stateZ j, s.stateY j) (newZ, newY) := by
  rw [triggersCond_iff, massLe_iff]; dsimp only
  constructor <;> rintro (h | ⟨h1, h2⟩) <;> first | exact .inl h | exact .inr ⟨h1.symm, h2⟩

private theorem finset_exists_max_massLe {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℕ × ℤ) : ∃ x ∈ S, ∀ y ∈ S, massLe (f y) (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hS)
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun y hy ↦ by
        rw [Finset.mem_singleton.mp hy]; exact massLe_refl _⟩
    · obtain ⟨x, hx, hmax⟩ := ih hs
      rcases massLe_total (f a) (f x) with h | h
      · exact ⟨x, Finset.mem_insert_of_mem hx, fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy <;> [exact h; exact hmax y hy]⟩
      · exact ⟨a, Finset.mem_insert_self a s, fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy <;>
            [exact massLe_refl _; exact massLe_trans (hmax y hy) h]⟩

end MassOrder

/-! ### Total Weight, Total Mass, and Offset Cancellation -/

section WeightAndMassConservation

/-- Total weight denominator summed over all node buffers and in-flight packets. -/
def totalWeight {V : Type*} [Fintype V] (s : ConsensusIter V) : ℕ :=
  (∑ v : V, s.bufZ v) + ∑ v : V, match s.flight v with | some (_, _, z) => z | none => 0

theorem totalWeight_def {V : Type*} [Fintype V] (s : ConsensusIter V) :
    totalWeight s = (∑ v : V, s.bufZ v) +
      ∑ v : V, match s.flight v with | some (_, _, z) => z | none => 0 := by rfl

/-- Total integer mass numerator summed over all node buffers and in-flight packets. -/
def totalMass {V : Type*} [Fintype V] (s : ConsensusIter V) : ℤ :=
  (∑ v : V, s.bufY v) + ∑ v : V, match s.flight v with | some (_, y, _) => y | none => 0

theorem totalMass_def {V : Type*} [Fintype V] (s : ConsensusIter V) :
    totalMass s = (∑ v : V, s.bufY v) +
      ∑ v : V, match s.flight v with | some (_, y, _) => y | none => 0 := by rfl

theorem totalWeight_stepIter {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (s : ConsensusIter V) :
    totalWeight (stepIter D P hpos stepOffset s) = totalWeight s := by
  rw [totalWeight_def, totalWeight_def]
  refine Eq.trans ?_ (congrArg ((∑ v : V, s.bufZ v) + ·) (sum_rxZ s))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hrx : hasRx s j
  · by_cases htrig : triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)
    · rw [stepIter_bufZ_of_rx_trigger D P hpos stepOffset hrx htrig,
        stepIter_flight_of_rx_trigger D P hpos stepOffset hrx htrig, zero_add]
    · rw [stepIter_bufZ_of_rx_not_trigger D P hpos stepOffset hrx htrig,
        stepIter_flight_of_rx_not_trigger D P hpos stepOffset htrig]; simp only [add_zero]
  · rw [stepIter_bufZ_of_not_rx D P hpos stepOffset hrx,
      stepIter_flight_of_not_rx D P hpos stepOffset hrx, rxZ_eq_zero_of_not_hasRx hrx]

theorem totalWeight_runIter {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) :
    totalWeight (runIter D P hpos stepOffset yInit k) = Fintype.card V := by
  induction k with
  | zero => rw [runIter_zero, totalWeight_def]; simp [initIter_bufZ, initIter_flight]
  | succ k ih => rw [runIter_succ, totalWeight_stepIter, ih]

theorem totalMass_stepIter {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (s : ConsensusIter V) :
    totalMass (stepIter D P hpos stepOffset s) =
      totalMass s + ∑ j : V,
        if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
          stepOffset j (s.offsetIdx j)
        else 0 := by
  rw [totalMass_def, totalMass_def]
  refine Eq.trans ?_ (congrArg (fun x ↦ (∑ v : V, s.bufY v) + x + ∑ j : V,
      if hasRx s j ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j) then
        stepOffset j (s.offsetIdx j)
      else 0) (sum_rxY s))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hrx : hasRx s j
  · by_cases htrig : triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)
    · rw [stepIter_bufY_of_rx_trigger D P hpos stepOffset hrx htrig,
        stepIter_flight_of_rx_trigger D P hpos stepOffset hrx htrig, zero_add]
      simp only [hrx, htrig, and_self, ↓reduceIte, add_assoc]
    · rw [stepIter_bufY_of_rx_not_trigger D P hpos stepOffset hrx htrig,
        stepIter_flight_of_rx_not_trigger D P hpos stepOffset htrig]
      simp only [hrx, htrig, and_false, ↓reduceIte, add_zero]
  · rw [stepIter_bufY_of_not_rx D P hpos stepOffset hrx,
      stepIter_flight_of_not_rx D P hpos stepOffset hrx, rxY_eq_zero_of_not_hasRx hrx]
    simp only [hrx, false_and, ↓reduceIte, add_zero]

theorem totalMass_runIter {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) :
    totalMass (runIter D P hpos stepOffset yInit k) =
      ∑ j : V, (yInit j +
        ∑ l ∈ Finset.range ((runIter D P hpos stepOffset yInit k).offsetIdx j),
          stepOffset j l) := by
  induction k with
  | zero => rw [runIter_zero, totalMass_def]; simp [initIter_bufY, initIter_flight]
  | succ k ih =>
    rw [runIter_succ, totalMass_stepIter, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stepIter_offsetIdx]
    split_ifs with h
    · rw [Finset.sum_range_succ]; ring
    · rw [add_zero]

private theorem sum_range_eq_of_lt {stepOffset : ℕ → ℤ} {L idx : ℕ}
    (hzero : ∀ l, L < l → stepOffset l = 0) (hlt : L < idx) :
    ∑ l ∈ Finset.range idx, stepOffset l = ∑ l ∈ Finset.range (L + 1), stepOffset l := by
  refine (Finset.sum_subset (Finset.range_mono hlt) fun l hl hnl ↦ ?_).symm
  rw [Finset.mem_range] at hl hnl; exact hzero l (by omega)

/-- Lemma 2 (`\label{second_lemma}`): if a privacy-preserving node `j ∈ Vp` has triggered at
least `L j + 1` times (`L j < s.offsetIdx j`), the accumulated offset injected by `j` into the
network equals zero. -/
theorem alg1_node_offset_sum_eq_zero_of_lt_offsetIdx {V : Type*} [Fintype V] {D : Digraph V}
    {Vp : Set V} {L : V → ℕ} {uSeq : V → ℕ → ℤ}
    (hvalid : IsValidAlg1Offsets D Vp L uSeq) {s : ConsensusIter V} {j : V} (hj : j ∈ Vp)
    (hgt : L j < s.offsetIdx j) :
    alg1UInit L uSeq j + ∑ l ∈ Finset.range (s.offsetIdx j), alg1StepOffset Vp uSeq j l = 0 := by
  rw [alg1UInit_def]
  have h1 : ∑ l ∈ Finset.range (s.offsetIdx j), alg1StepOffset Vp uSeq j l =
      ∑ l ∈ Finset.range (s.offsetIdx j), uSeq j l :=
    Finset.sum_congr rfl fun l _ ↦ alg1StepOffset_mem Vp uSeq hj l
  rw [h1, sum_range_eq_of_lt ((isValidAlg1Offsets_iff D Vp L uSeq).mp hvalid j hj).2.2.1 hgt]
  ring

/-- Global offset cancellation summed across all nodes once every `j ∈ Vp` has triggered at least
`L j + 1` times, deduced from `alg1_node_offset_sum_eq_zero_of_lt_offsetIdx`. -/
theorem alg1_offset_sum_eq_zero_of_lt_offsetIdx {V : Type*} [Fintype V] {D : Digraph V}
    {Vp : Set V} {L : V → ℕ} {uSeq : V → ℕ → ℤ}
    (hvalid : IsValidAlg1Offsets D Vp L uSeq) (y₀ : V → ℤ)
    {s : ConsensusIter V} (hgt : ∀ j ∈ Vp, L j < s.offsetIdx j) :
    ∑ j : V, (alg1YInit Vp L uSeq y₀ j +
      ∑ l ∈ Finset.range (s.offsetIdx j), alg1StepOffset Vp uSeq j l) = ∑ j : V, y₀ j := by
  classical
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ Vp
  · rw [alg1YInit_mem _ _ _ _ hj, add_assoc,
      alg1_node_offset_sum_eq_zero_of_lt_offsetIdx hvalid hj (hgt j hj), add_zero]
  · rw [alg1YInit_notMem _ _ _ _ hj,
      Finset.sum_eq_zero fun l _ ↦ alg1StepOffset_notMem Vp uSeq hj l, add_zero]

end WeightAndMassConservation

/-! ### Leading-Mass Token Invariants (Lemma 1) -/

section LeadingMassInvariants

/-- Predicate stating that mass `(z, y)` is currently held in some positive-weight node buffer or
in an in-flight packet at snapshot `s`. -/
def HasTokenAt {V : Type*} (s : ConsensusIter V) (m : ℕ × ℤ) : Prop :=
  (∃ v : V, 0 < s.bufZ v ∧ (s.bufZ v, s.bufY v) = m) ∨
    (∃ i d : V, s.flight i = some (d, m.2, m.1))

theorem hasTokenAt_def {V : Type*} (s : ConsensusIter V) (m : ℕ × ℤ) :
    HasTokenAt s m = ((∃ v : V, 0 < s.bufZ v ∧ (s.bufZ v, s.bufY v) = m) ∨
      (∃ i d : V, s.flight i = some (d, m.2, m.1))) := by rfl

theorem hasTokenAt_iff {V : Type*} (s : ConsensusIter V) (m : ℕ × ℤ) :
    HasTokenAt s m ↔ (∃ v : V, 0 < s.bufZ v ∧ (s.bufZ v, s.bufY v) = m) ∨
      (∃ i d : V, s.flight i = some (d, m.2, m.1)) := .rfl

/-- Predicate stating that `m` is the lexicographically maximum active token at snapshot `s`. -/
def IsLeadingMass {V : Type*} (s : ConsensusIter V) (m : ℕ × ℤ) : Prop :=
  HasTokenAt s m ∧ ∀ m', HasTokenAt s m' → massLe m' m

theorem isLeadingMass_def {V : Type*} (s : ConsensusIter V) (m : ℕ × ℤ) :
    IsLeadingMass s m = (HasTokenAt s m ∧ ∀ m', HasTokenAt s m' → massLe m' m) := by rfl

theorem isLeadingMass_iff {V : Type*} (s : ConsensusIter V) (m : ℕ × ℤ) :
    IsLeadingMass s m ↔ HasTokenAt s m ∧ ∀ m', HasTokenAt s m' → massLe m' m := .rfl

theorem IsLeadingMass.eq {V : Type*} {s : ConsensusIter V} {m₁ m₂ : ℕ × ℤ}
    (h₁ : IsLeadingMass s m₁) (h₂ : IsLeadingMass s m₂) : m₁ = m₂ :=
  massLe_antisymm (h₂.2 m₁ h₁.1) (h₁.2 m₂ h₂.1)

private theorem runIter_pos_invariants {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) :
    (∀ v, 0 < (runIter D P hpos stepOffset yInit k).stateZ v) ∧
      (∀ v, 0 < (runIter D P hpos stepOffset yInit k).txCount v) ∧
      (∀ i d y z, (runIter D P hpos stepOffset yInit k).flight i = some (d, y, z) →
        0 < z ∧ D.Adj i d) := by
  induction k with
  | zero =>
    rw [runIter_zero]
    refine ⟨fun v ↦ by simp, fun v ↦ by simp, fun i d y z hfi ↦ ?_⟩
    rw [initIter_flight] at hfi; cases hfi
    exact ⟨Nat.one_pos, (P i ⟨0, hpos i⟩).2⟩
  | succ k ih =>
    rcases ih with ⟨hsz, htx, hfl⟩
    have hfl_pos : ∀ i d y z,
        (runIter D P hpos stepOffset yInit k).flight i = some (d, y, z) → 0 < z :=
      fun i d y z h ↦ (hfl i d y z h).1
    rw [runIter_succ]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun i d y z hfi ↦ ?_⟩
    · rw [stepIter_stateZ]; split_ifs with h
      · exact Nat.add_pos_right _ (rxZ_pos_of_hasRx hfl_pos h.1)
      · exact hsz v
    · rw [stepIter_txCount]; split_ifs with h
      · exact Nat.succ_pos _
      · exact htx v
    · rw [stepIter_flight] at hfi; split_ifs at hfi with h; cases hfi
      exact ⟨Nat.add_pos_right _ (rxZ_pos_of_hasRx hfl_pos h.1), (P i _).2⟩

theorem runIter_stateZ_pos {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) (v : V) :
    0 < (runIter D P hpos stepOffset yInit k).stateZ v :=
  (runIter_pos_invariants D P hpos stepOffset yInit k).1 v

theorem runIter_txCount_pos {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) (v : V) :
    0 < (runIter D P hpos stepOffset yInit k).txCount v :=
  (runIter_pos_invariants D P hpos stepOffset yInit k).2.1 v

theorem runIter_flight_pos_adj {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) {i d : V} {y : ℤ} {z : ℕ}
    (h : (runIter D P hpos stepOffset yInit k).flight i = some (d, y, z)) :
    0 < z ∧ D.Adj i d :=
  (runIter_pos_invariants D P hpos stepOffset yInit k).2.2 i d y z h

theorem runIter_flight_eq_state {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) {i d : V} {y : ℤ} {z : ℕ}
    (h : (runIter D P hpos stepOffset yInit k).flight i = some (d, y, z)) :
    y = (runIter D P hpos stepOffset yInit k).stateY i ∧
      z = (runIter D P hpos stepOffset yInit k).stateZ i := by
  cases k with
  | zero => rw [runIter_zero, initIter_flight] at h; cases h; simp
  | succ k =>
    rw [runIter_succ, stepIter_flight] at h; split_ifs at h with htrig; cases h
    rw [runIter_succ, stepIter_stateY_of_rx_trigger D P hpos stepOffset htrig.1 htrig.2,
      stepIter_stateZ_of_rx_trigger D P hpos stepOffset htrig.1 htrig.2]
    exact ⟨rfl, rfl⟩

theorem runIter_flight_dest_eq {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) {v d : V} {y : ℤ} {z : ℕ}
    (h : (runIter D P hpos stepOffset yInit k).flight v = some (d, y, z)) :
    d = (P v ⟨((runIter D P hpos stepOffset yInit k).txCount v - 1) % D.outDegree v,
      Nat.mod_lt _ (hpos v)⟩).1 := by
  cases k with
  | zero =>
    rw [runIter_zero, initIter_flight] at h; cases h
    simp only [runIter_zero, initIter_txCount, Nat.sub_self, Nat.zero_mod]
  | succ k =>
    rw [runIter_succ, stepIter_flight] at h; split_ifs at h with htrig; cases h
    rw [runIter_succ, stepIter_txCount_of_rx_trigger D P hpos stepOffset htrig.1 htrig.2,
      Nat.add_sub_cancel]

theorem runIter_bufY_eq_zero_of_bufZ_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
    (stepOffset : V → ℕ → ℤ) (yInit : V → ℤ) (k : ℕ) {v : V}
    (hz : (runIter D P hpos stepOffset yInit k).bufZ v = 0) :
    (runIter D P hpos stepOffset yInit k).bufY v = 0 := by
  induction k with
  | zero => rw [runIter_zero, initIter_bufY]
  | succ k ih =>
    rw [runIter_succ] at hz ⊢; rw [stepIter_bufZ] at hz; rw [stepIter_bufY]
    split_ifs at hz ⊢ with hrx htrig
    · rfl
    · have hpos_rx := rxZ_pos_of_hasRx
        (fun i d y z h ↦ (runIter_flight_pos_adj D P hpos stepOffset yInit k h).1) hrx
      omega
    · exact ih hz

theorem runIter_buf_lt_state {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (k : ℕ) {v : V}
    (hz : 0 < (runIter D P hpos stepOffset yInit k).bufZ v) :
    massLt ((runIter D P hpos stepOffset yInit k).bufZ v,
      (runIter D P hpos stepOffset yInit k).bufY v)
      ((runIter D P hpos stepOffset yInit k).stateZ v,
      (runIter D P hpos stepOffset yInit k).stateY v) := by
  induction k with
  | zero => rw [runIter_zero, initIter_bufZ] at hz; exact absurd hz (Nat.lt_irrefl 0)
  | succ k ih =>
    set s := runIter D P hpos stepOffset yInit k
    rw [runIter_succ] at hz ⊢
    by_cases hrx : hasRx s v
    · by_cases htrig : triggersCond s v (s.bufY v + rxY s v) (s.bufZ v + rxZ s v)
      · rw [stepIter_bufZ_of_rx_trigger D P hpos stepOffset hrx htrig] at hz; omega
      · rw [stepIter_bufZ_of_rx_not_trigger D P hpos stepOffset hrx htrig,
          stepIter_bufY_of_rx_not_trigger D P hpos stepOffset hrx htrig,
          stepIter_stateZ_of_rx_not_trigger D P hpos stepOffset htrig,
          stepIter_stateY_of_rx_not_trigger D P hpos stepOffset htrig]
        rwa [triggersCond_iff_massLe, not_massLe_iff_massLt] at htrig
    · rw [stepIter_bufZ_of_not_rx D P hpos stepOffset hrx] at hz
      rw [stepIter_bufZ_of_not_rx D P hpos stepOffset hrx,
        stepIter_bufY_of_not_rx D P hpos stepOffset hrx,
        stepIter_stateZ_of_not_rx D P hpos stepOffset hrx,
        stepIter_stateY_of_not_rx D P hpos stepOffset hrx]
      exact ih hz

theorem runIter_state_mono {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) {stepOffset : V → ℕ → ℤ}
    (hnonneg : ∀ v l, 0 ≤ stepOffset v l) (yInit : V → ℤ) (k : ℕ) (v : V) :
    massLe
      ((runIter D P hpos stepOffset yInit k).stateZ v,
        (runIter D P hpos stepOffset yInit k).stateY v)
      ((runIter D P hpos stepOffset yInit (k + 1)).stateZ v,
        (runIter D P hpos stepOffset yInit (k + 1)).stateY v) := by
  rw [runIter_succ, stepIter_stateZ, stepIter_stateY]
  split_ifs with h
  · refine massLe_trans ((triggersCond_iff_massLe _ _ _ _).mp h.2) (massLe_of_eq_fst rfl ?_)
    linarith [hnonneg v ((runIter D P hpos stepOffset yInit k).offsetIdx v)]
  · exact massLe_refl _

theorem runIter_state_mono_le {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) {stepOffset : V → ℕ → ℤ}
    (hnonneg : ∀ v l, 0 ≤ stepOffset v l) (yInit : V → ℤ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (v : V) :
    massLe
      ((runIter D P hpos stepOffset yInit k₁).stateZ v,
        (runIter D P hpos stepOffset yInit k₁).stateY v)
      ((runIter D P hpos stepOffset yInit k₂).stateZ v,
        (runIter D P hpos stepOffset yInit k₂).stateY v) := by
  induction k₂, hle using Nat.le_induction with
  | base => exact massLe_refl _
  | succ k _ ih => exact massLe_trans ih (runIter_state_mono D P hpos hnonneg yInit k v)

private theorem sum_erase_flight_zero {V α : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid α] {s : ConsensusIter V} {i j : V} (g : V → ℤ → ℕ → α)
    (hno : ∀ u ∈ Finset.univ.erase i, ∀ d y z, s.flight u = some (d, y, z) → d ≠ j) :
    ∑ u ∈ Finset.univ.erase i,
      (match s.flight u with | some (d, y, z) => if d = j then g d y z else 0 | none => 0) =
      0 := by
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  cases hfu : s.flight u with
  | none => rfl
  | some p =>
    rcases p with ⟨d, y, z⟩; dsimp only; split_ifs with hdj
    · exact absurd hdj (hno u hu d y z hfu)
    · rfl

private theorem rx_eq_of_no_other {V : Type*} [Fintype V] [DecidableEq V] {s : ConsensusIter V}
    {i j : V} {y : ℤ} {z : ℕ} (hfi : s.flight i = some (j, y, z))
    (hno : ∀ u ∈ Finset.univ.erase i, ∀ d y' z', s.flight u = some (d, y', z') → d ≠ j) :
    rxY s j = y ∧ rxZ s j = z := by
  refine ⟨?_, ?_⟩
  · rw [rxY_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [hfi, ↓reduceIte]
    exact (congrArg (y + ·) (sum_erase_flight_zero (fun _ y' _ ↦ y') hno)).trans (add_zero y)
  · rw [rxZ_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [hfi, ↓reduceIte]
    exact (congrArg (z + ·) (sum_erase_flight_zero (fun _ _ z' ↦ z') hno)).trans (add_zero z)

private theorem rxZ_ge_of_flight {V : Type*} [Fintype V] [DecidableEq V]
    {s : ConsensusIter V} {i w : V} {y : ℤ} {z : ℕ} (hfi : s.flight i = some (w, y, z)) :
    z ≤ rxZ s w := by
  rw [rxZ_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp [hfi]

private theorem rxY_eq_of_rxZ_le {V : Type*} [Fintype V] [DecidableEq V]
    {s : ConsensusIter V} (hfl_pos : ∀ i d y z, s.flight i = some (d, y, z) → 0 < z)
    {i w : V} {y : ℤ} {z : ℕ} (hfi : s.flight i = some (w, y, z)) (hle : rxZ s w ≤ z) :
    rxY s w = y ∧ rxZ s w = z := by
  have hzeq' : rxZ s w = z := le_antisymm hle (rxZ_ge_of_flight hfi)
  rw [rxZ_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hzeq'
  simp only [hfi, ↓reduceIte] at hzeq'
  have hsum_zero : (∑ u ∈ Finset.univ.erase i,
      match s.flight u with | some (d, _, z') => if d = w then z' else 0 | none => 0) = 0 :=
    Nat.add_left_cancel (hzeq'.trans (Nat.add_zero z).symm)
  refine rx_eq_of_no_other hfi fun u hu d y' z' hfu hdw ↦ ?_
  rw [hdw] at hfu
  have h0 := Finset.sum_eq_zero_iff.mp hsum_zero u hu
  have hz' := hfl_pos u w y' z' hfu; simp [hfu] at h0; omega

private theorem rx_merge_le_of_flight {V : Type*} [Fintype V] [DecidableEq V]
    (s : ConsensusIter V) (hbuf0 : ∀ w, s.bufZ w = 0 → s.bufY w = 0)
    (hfl_pos : ∀ i d y z, s.flight i = some (d, y, z) → 0 < z)
    {i w : V} {y : ℤ} {z : ℕ} (hfi : s.flight i = some (w, y, z)) :
    massLe (z, y) (s.bufZ w + rxZ s w, s.bufY w + rxY s w) := by
  have hge := rxZ_ge_of_flight hfi
  rcases eq_or_lt_of_le (Nat.zero_le (s.bufZ w)) with hb0 | hbp
  · rcases eq_or_lt_of_le hge with hzeq | hzlt
    · obtain ⟨hy, hz⟩ := rxY_eq_of_rxZ_le hfl_pos hfi hzeq.symm.le
      rw [← hb0, hbuf0 w hb0.symm, zero_add, zero_add, hz, hy]; exact massLe_refl _
    · exact massLe_of_fst_lt (by omega)
  · exact massLe_of_fst_lt (by omega)

private theorem stepIter_token_advances {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
    (stepOffset : V → ℕ → ℤ) (s : ConsensusIter V)
    (hbuf0 : ∀ w, s.bufZ w = 0 → s.bufY w = 0)
    (hfl_pos : ∀ i d y z, s.flight i = some (d, y, z) → 0 < z)
    (hoff : ∀ v, 0 ≤ stepOffset v (s.offsetIdx v))
    {m₀ : ℕ × ℤ} (hm₀ : HasTokenAt s m₀) :
    ∃ m₁, HasTokenAt (stepIter D P hpos stepOffset s) m₁ ∧ massLe m₀ m₁ := by
  rcases hm₀ with ⟨w, hbw, hmw⟩ | ⟨i, w, hfi⟩
  · by_cases hrx : hasRx s w
    · have hrxZ : 0 < rxZ s w := rxZ_pos_of_hasRx hfl_pos hrx
      by_cases htrig : triggersCond s w (s.bufY w + rxY s w) (s.bufZ w + rxZ s w)
      · refine ⟨(s.bufZ w + rxZ s w, s.bufY w + rxY s w + stepOffset w (s.offsetIdx w)),
          .inr ⟨w, _, stepIter_flight_of_rx_trigger D P hpos stepOffset hrx htrig⟩, ?_⟩
        rw [← hmw]; exact massLe_of_fst_lt (Nat.lt_add_of_pos_right hrxZ)
      · refine ⟨(s.bufZ w + rxZ s w, s.bufY w + rxY s w), .inl ⟨w,
          by rw [stepIter_bufZ_of_rx_not_trigger D P hpos stepOffset hrx htrig]; omega,
          by rw [stepIter_bufZ_of_rx_not_trigger D P hpos stepOffset hrx htrig,
            stepIter_bufY_of_rx_not_trigger D P hpos stepOffset hrx htrig]⟩, ?_⟩
        rw [← hmw]; exact massLe_of_fst_lt (Nat.lt_add_of_pos_right hrxZ)
    · exact ⟨m₀, .inl ⟨w, by rwa [stepIter_bufZ_of_not_rx D P hpos stepOffset hrx],
        by rw [stepIter_bufZ_of_not_rx D P hpos stepOffset hrx,
          stepIter_bufY_of_not_rx D P hpos stepOffset hrx]; exact hmw⟩, massLe_refl m₀⟩
  · have hrx : hasRx s w := (hasRx_iff s w).mpr ⟨i, m₀.2, m₀.1, hfi⟩
    have hmerge := rx_merge_le_of_flight s hbuf0 hfl_pos hfi
    by_cases htrig : triggersCond s w (s.bufY w + rxY s w) (s.bufZ w + rxZ s w)
    · exact ⟨(s.bufZ w + rxZ s w, s.bufY w + rxY s w + stepOffset w (s.offsetIdx w)),
        .inr ⟨w, _, stepIter_flight_of_rx_trigger D P hpos stepOffset hrx htrig⟩,
        massLe_trans hmerge (massLe_of_eq_fst rfl (by linarith [hoff w]))⟩
    · exact ⟨(s.bufZ w + rxZ s w, s.bufY w + rxY s w), .inl ⟨w,
        by rw [stepIter_bufZ_of_rx_not_trigger D P hpos stepOffset hrx htrig]
           exact Nat.add_pos_right _ (rxZ_pos_of_hasRx hfl_pos hrx),
        by rw [stepIter_bufZ_of_rx_not_trigger D P hpos stepOffset hrx htrig,
          stepIter_bufY_of_rx_not_trigger D P hpos stepOffset hrx htrig]⟩, hmerge⟩

theorem runIter_state_dominated {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) {stepOffset : V → ℕ → ℤ}
    (hnonneg : ∀ v l, 0 ≤ stepOffset v l) (yInit : V → ℤ) (k : ℕ) (v : V) :
    ∃ m, HasTokenAt (runIter D P hpos stepOffset yInit k) m ∧
      massLe
        ((runIter D P hpos stepOffset yInit k).stateZ v,
          (runIter D P hpos stepOffset yInit k).stateY v)
        m := by
  induction k with
  | zero =>
    rw [runIter_zero]
    exact ⟨(1, yInit v), .inr ⟨v, (P v ⟨0, hpos v⟩).1, initIter_flight D P hpos yInit v⟩,
      by rw [initIter_stateZ, initIter_stateY]; exact massLe_refl _⟩
  | succ k ih =>
    rw [runIter_succ]
    set s := runIter D P hpos stepOffset yInit k
    by_cases h : hasRx s v ∧ triggersCond s v (s.bufY v + rxY s v) (s.bufZ v + rxZ s v)
    · refine ⟨((stepIter D P hpos stepOffset s).stateZ v,
        (stepIter D P hpos stepOffset s).stateY v),
        .inr ⟨v, (P v ⟨s.txCount v % D.outDegree v, Nat.mod_lt _ (hpos v)⟩).1, ?_⟩,
        massLe_refl _⟩
      rw [stepIter_stateZ_of_rx_trigger D P hpos stepOffset h.1 h.2,
        stepIter_stateY_of_rx_trigger D P hpos stepOffset h.1 h.2]
      exact stepIter_flight_of_rx_trigger D P hpos stepOffset h.1 h.2
    · obtain ⟨m₀, hm₀, hle₀⟩ := ih
      obtain ⟨m₁, hm₁, hle₁⟩ := stepIter_token_advances D P hpos stepOffset s
        (fun w hw ↦ runIter_bufY_eq_zero_of_bufZ_eq_zero D P hpos stepOffset yInit k hw)
        (fun i d y z hfi ↦ (runIter_flight_pos_adj D P hpos stepOffset yInit k hfi).1)
        (fun w ↦ hnonneg w _) hm₀
      refine ⟨m₁, hm₁, ?_⟩
      simp only [stepIter_stateZ, stepIter_stateY, h, ↓reduceIte]
      exact massLe_trans hle₀ hle₁

theorem runIter_exists_leadingMass {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
    {stepOffset : V → ℕ → ℤ} (hnonneg : ∀ v l, 0 ≤ stepOffset v l) (yInit : V → ℤ)
    (k : ℕ) :
    ∃ m, IsLeadingMass (runIter D P hpos stepOffset yInit k) m := by
  classical
  let s := runIter D P hpos stepOffset yInit k
  let T : Finset (ℕ × ℤ) :=
    ((Finset.univ.filter fun v : V ↦ 0 < s.bufZ v).image fun v ↦ (s.bufZ v, s.bufY v)) ∪
      Finset.univ.biUnion fun i : V ↦ match s.flight i with
        | some p => {(p.2.2, p.2.1)}
        | none => ∅
  have hmem_T : ∀ m, m ∈ T ↔ HasTokenAt s m := by
    intro m
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion, hasTokenAt_iff]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨i, hfi⟩)
      · exact .inl ⟨v, hv, rfl⟩
      · cases hsi : s.flight i with
        | none => simp [hsi] at hfi
        | some p => rcases p with ⟨d, y, z⟩; simp only [hsi, Finset.mem_singleton] at hfi
                    rw [hfi]; exact .inr ⟨i, d, hsi⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨i, d, hfi⟩)
      · exact .inl ⟨v, hv, rfl⟩
      · exact .inr ⟨i, by simp [hfi]⟩
  obtain ⟨m₀, hm₀, _⟩ :=
    runIter_state_dominated D P hpos hnonneg yInit k (Classical.arbitrary V)
  obtain ⟨m, hmT, hm_max⟩ := finset_exists_max_massLe T ⟨m₀, (hmem_T m₀).mpr hm₀⟩ id
  exact ⟨m, (hmem_T m).mp hmT, fun m' hm' ↦ hm_max m' ((hmem_T m').mpr hm')⟩

/-- Lemma 1 (`\label{first_lemma}`), part (i): a leading mass cannot sit in any node's buffer. -/
theorem leadingMass_not_in_buf {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {P : D.OutNeighborOrdering} {hpos : ∀ v, 0 < D.outDegree v} {stepOffset : V → ℕ → ℤ}
    (hnonneg : ∀ v l, 0 ≤ stepOffset v l) (yInit : V → ℤ) {k : ℕ} {m : ℕ × ℤ}
    (hlead : IsLeadingMass (runIter D P hpos stepOffset yInit k) m) (v : V) :
    ((runIter D P hpos stepOffset yInit k).bufZ v,
      (runIter D P hpos stepOffset yInit k).bufY v) ≠ m := by
  rcases eq_or_lt_of_le (Nat.zero_le ((runIter D P hpos stepOffset yInit k).bufZ v)) with
      hb0 | hbp
  · intro heq
    have hm_pos : 0 < m.1 := by
      rcases hlead.1 with ⟨w, hw, hmw⟩ | ⟨i, d, hfi⟩
      · exact hmw ▸ hw
      · exact (runIter_flight_pos_adj D P hpos stepOffset yInit k hfi).1
    have hfst := congrArg Prod.fst heq; omega
  · have hlt_state := runIter_buf_lt_state D P hpos stepOffset yInit k hbp
    obtain ⟨m', hm', hstate_le⟩ := runIter_state_dominated D P hpos hnonneg yInit k v
    have hlt_m := massLt_of_massLt_of_massLe hlt_state (massLe_trans hstate_le (hlead.2 m' hm'))
    intro heq; rw [heq] at hlt_m; exact massLt_irrefl m hlt_m

theorem leadingMass_buf_lt {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {P : D.OutNeighborOrdering} {hpos : ∀ v, 0 < D.outDegree v} {stepOffset : V → ℕ → ℤ}
    (hnonneg : ∀ v l, 0 ≤ stepOffset v l) (yInit : V → ℤ) {k : ℕ} {m : ℕ × ℤ}
    (hlead : IsLeadingMass (runIter D P hpos stepOffset yInit k) m) {v : V}
    (hz : 0 < (runIter D P hpos stepOffset yInit k).bufZ v) :
    massLt ((runIter D P hpos stepOffset yInit k).bufZ v,
      (runIter D P hpos stepOffset yInit k).bufY v) m := by
  obtain ⟨m', hm', hstate_le⟩ := runIter_state_dominated D P hpos hnonneg yInit k v
  exact massLt_of_massLt_of_massLe (runIter_buf_lt_state D P hpos stepOffset yInit k hz)
    (massLe_trans hstate_le (hlead.2 m' hm'))

theorem leadingMass_mem_flight {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {P : D.OutNeighborOrdering} {hpos : ∀ v, 0 < D.outDegree v} {stepOffset : V → ℕ → ℤ}
    (hnonneg : ∀ v l, 0 ≤ stepOffset v l) (yInit : V → ℤ) {k : ℕ} {m : ℕ × ℤ}
    (hlead : IsLeadingMass (runIter D P hpos stepOffset yInit k) m) :
    ∃ i d, (runIter D P hpos stepOffset yInit k).flight i = some (d, m.2, m.1) := by
  rcases hlead.1 with ⟨v, _, hv⟩ | ⟨i, d, hfi⟩
  · exact absurd hv (leadingMass_not_in_buf hnonneg yInit hlead v)
  · exact ⟨i, d, hfi⟩

/-- Lemma 1 (`\label{first_lemma}`), part (ii): any node receiving an in-flight leading mass `m`
satisfies the event-triggering conditions `(C1)`/`(C2)` and transmits on step `k`. -/
theorem leadingMass_triggers {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {P : D.OutNeighborOrdering} {hpos : ∀ v, 0 < D.outDegree v} {stepOffset : V → ℕ → ℤ}
    (hnonneg : ∀ v l, 0 ≤ stepOffset v l) (yInit : V → ℤ) {k : ℕ} {m : ℕ × ℤ}
    (hlead : IsLeadingMass (runIter D P hpos stepOffset yInit k) m) {i j : V}
    (hfi : (runIter D P hpos stepOffset yInit k).flight i = some (j, m.2, m.1)) :
    hasRx (runIter D P hpos stepOffset yInit k) j ∧
      triggersCond (runIter D P hpos stepOffset yInit k) j
        ((runIter D P hpos stepOffset yInit k).bufY j +
          rxY (runIter D P hpos stepOffset yInit k) j)
        ((runIter D P hpos stepOffset yInit k).bufZ j +
          rxZ (runIter D P hpos stepOffset yInit k) j) := by
  let s := runIter D P hpos stepOffset yInit k
  have hmerge := rx_merge_le_of_flight s
    (fun w hw ↦ runIter_bufY_eq_zero_of_bufZ_eq_zero D P hpos stepOffset yInit k hw)
    (fun u d y z hfu ↦ (runIter_flight_pos_adj D P hpos stepOffset yInit k hfu).1) hfi
  obtain ⟨m', hm', hstate_le⟩ := runIter_state_dominated D P hpos hnonneg yInit k j
  exact ⟨(hasRx_iff s j).mpr ⟨i, m.2, m.1, hfi⟩, (triggersCond_iff_massLe s j _ _).mpr
    (massLe_trans (massLe_trans hstate_le (hlead.2 m' hm')) hmerge)⟩

end LeadingMassInvariants

/-! ### Finite-Time Convergence Engine -/

section ConvergenceEngine

/-- Explicit step-count upper bound for finite-time quantized average consensus under `runIter`.
-/
noncomputable def coverStepBound {V : Type*} [Fintype V] (D : Digraph V) (L : V → ℕ) : ℕ :=
  (2 * Fintype.card V + ∑ v : V, (L v + 1) + 1) *
    ((Fintype.card V + 1) * (2 ^ Fintype.card V * ∏ v : V, D.outDegree v + 1))

theorem coverStepBound_def {V : Type*} [Fintype V] (D : Digraph V) (L : V → ℕ) :
    coverStepBound D L = (2 * Fintype.card V + ∑ v : V, (L v + 1) + 1) *
      ((Fintype.card V + 1) * (2 ^ Fintype.card V * ∏ v : V, D.outDegree v + 1)) := by rfl

private def flightCount {V : Type*} [Fintype V] (s : ConsensusIter V) : ℕ :=
  ∑ i : V, if (s.flight i).isSome then 1 else 0

private def bufCount {V : Type*} [Fintype V] (s : ConsensusIter V) : ℕ :=
  ∑ v : V, if 0 < s.bufZ v then 1 else 0

private def rxCount {V : Type*} [Fintype V] [DecidableEq V] (s : ConsensusIter V) (j : V) : ℕ :=
  ∑ i : V, match s.flight i with | some (d, _, _) => if d = j then 1 else 0 | none => 0

private def phi1 {V : Type*} [Fintype V] (s : ConsensusIter V) : ℕ :=
  2 * flightCount s + bufCount s

private def phi2 {V : Type*} [Fintype V] (L : V → ℕ) (s : ConsensusIter V) : ℕ :=
  ∑ v : V, (L v + 1 - min (s.offsetIdx v) (L v + 1))

private def phi1In {V : Type*} [Fintype V] [DecidableEq V] (s : ConsensusIter V) (j : V) : ℕ :=
  2 * rxCount s j + if 0 < s.bufZ j then 1 else 0

private noncomputable def phi1Out {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (s : ConsensusIter V) (j : V) : ℕ :=
  2 * (if ((stepIter D P hpos stepOffset s).flight j).isSome then 1 else 0) +
    if 0 < (stepIter D P hpos stepOffset s).bufZ j then 1 else 0

private theorem nat_sum_eq_implies_eq {α : Type*} (S : Finset α) {f g : α → ℕ}
    (hle : ∀ x ∈ S, f x ≤ g x) (heq : ∑ x ∈ S, f x = ∑ x ∈ S, g x) :
    ∀ x ∈ S, f x = g x := by
  classical
  intro x hx
  have h1 := Finset.add_sum_erase S f hx; have h2 := Finset.add_sum_erase S g hx
  have hrest : ∑ y ∈ S.erase x, f y ≤ ∑ y ∈ S.erase x, g y :=
    Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_of_mem_erase hy)
  have hlex := hle x hx; omega

private theorem sum_rxCount {V : Type*} [Fintype V] [DecidableEq V] (s : ConsensusIter V) :
    ∑ j : V, rxCount s j = flightCount s := by
  simp only [rxCount, flightCount]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by cases s.flight i <;> simp

private theorem hasRx_iff_rxCount_pos {V : Type*} [Fintype V] [DecidableEq V]
    {s : ConsensusIter V} {j : V} : hasRx s j ↔ 0 < rxCount s j := by
  constructor
  · intro hrx; obtain ⟨i, y, z, hfi⟩ := (hasRx_iff s j).mp hrx
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, by simp [hfi]⟩
  · intro hpos; by_contra hnot
    have h0 : rxCount s j = 0 := Finset.sum_eq_zero fun i _ ↦ by
      cases hfi : s.flight i with
      | none => rfl
      | some p => rcases p with ⟨d, y, z⟩; dsimp only; split_ifs with hdj
                  · exact absurd ((hasRx_iff s j).mpr ⟨i, y, z, hdj ▸ hfi⟩) hnot
                  · rfl
    omega

private theorem rx_eq_of_rxCount_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {s : ConsensusIter V} {i j : V} {y : ℤ} {z : ℕ}
    (hle : rxCount s j ≤ 1) (hfi : s.flight i = some (j, y, z)) :
    rxY s j = y ∧ rxZ s j = z := by
  have hsum0 : (∑ u ∈ Finset.univ.erase i,
      match s.flight u with | some (d, _, _) => if d = j then 1 else 0 | none => 0) = 0 := by
    rw [rxCount, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hle
    simp only [hfi, ↓reduceIte] at hle; omega
  refine rx_eq_of_no_other hfi fun u hu d y' z' hfu hdj ↦ ?_
  have h0 := Finset.sum_eq_zero_iff.mp hsum0 u hu; simp [hfu, hdj] at h0

private theorem phi1Out_le_phi1In {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} (hfl_pos : ∀ i d y z, s.flight i = some (d, y, z) → 0 < z)
    (j : V) :
    phi1Out D P hpos stepOffset s j ≤ phi1In s j ∧
      (phi1Out D P hpos stepOffset s j = phi1In s j →
        rxCount s j ≤ 1 ∧ (stepIter D P hpos stepOffset s).bufZ j = s.bufZ j ∧
          (hasRx s j →
            s.bufZ j = 0 ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j))) := by
  by_cases hrx : hasRx s j
  · have hrc := hasRx_iff_rxCount_pos.mp hrx
    have hrz := rxZ_pos_of_hasRx hfl_pos hrx
    by_cases htrig : triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j)
    · have hout : phi1Out D P hpos stepOffset s j = 2 := by
        simp [phi1Out, stepIter_flight_of_rx_trigger D P hpos stepOffset hrx htrig,
          stepIter_bufZ_of_rx_trigger D P hpos stepOffset hrx htrig]
      refine ⟨by simp only [hout, phi1In]; split_ifs <;> omega, fun heq ↦ ?_⟩
      simp only [hout, phi1In] at heq
      have hbz0 : s.bufZ j = 0 := by
        by_contra hbne; have hbp : 0 < s.bufZ j := Nat.pos_of_ne_zero hbne; simp [hbp] at heq
      exact ⟨by split_ifs at heq <;> omega,
        by rw [stepIter_bufZ_of_rx_trigger D P hpos stepOffset hrx htrig, hbz0],
        fun _ ↦ ⟨hbz0, htrig⟩⟩
    · have hout : phi1Out D P hpos stepOffset s j = 1 := by
        simp [phi1Out, stepIter_flight_of_rx_not_trigger D P hpos stepOffset htrig,
          stepIter_bufZ_of_rx_not_trigger D P hpos stepOffset hrx htrig, Nat.add_pos_right _ hrz]
      exact ⟨by simp only [hout, phi1In]; split_ifs <;> omega,
        fun heq ↦ by simp only [hout, phi1In] at heq; split_ifs at heq <;> omega⟩
  · have hrc0 : rxCount s j = 0 := by
      by_contra hne; exact hrx (hasRx_iff_rxCount_pos.mpr (Nat.pos_of_ne_zero hne))
    have hfl0 := stepIter_flight_of_not_rx D P hpos stepOffset hrx
    have hbz := stepIter_bufZ_of_not_rx D P hpos stepOffset hrx
    exact ⟨by simp [phi1Out, phi1In, hfl0, hbz, hrc0],
      fun _ ↦ ⟨by omega, hbz, fun h ↦ absurd h hrx⟩⟩

private theorem phi1_step_le_and_eq {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    {s : ConsensusIter V} (hfl_pos : ∀ i d y z, s.flight i = some (d, y, z) → 0 < z) :
    phi1 (stepIter D P hpos stepOffset s) ≤ phi1 s ∧
      (phi1 (stepIter D P hpos stepOffset s) = phi1 s → ∀ j : V,
        rxCount s j ≤ 1 ∧ (stepIter D P hpos stepOffset s).bufZ j = s.bufZ j ∧
          (hasRx s j →
            s.bufZ j = 0 ∧ triggersCond s j (s.bufY j + rxY s j) (s.bufZ j + rxZ s j))) := by
  have hsumIn : ∑ j : V, phi1In s j = phi1 s := by
    simp only [phi1In, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rxCount, phi1, flightCount,
      bufCount]
  have hsumOut : ∑ j : V, phi1Out D P hpos stepOffset s j =
      phi1 (stepIter D P hpos stepOffset s) := by
    simp only [phi1Out, Finset.sum_add_distrib, ← Finset.mul_sum, phi1, flightCount, bufCount]
  refine ⟨?_, fun heq j ↦ ?_⟩
  · rw [← hsumOut, ← hsumIn]
    exact Finset.sum_le_sum fun j _ ↦ (phi1Out_le_phi1In D P hpos stepOffset hfl_pos j).1
  · rw [← hsumOut, ← hsumIn] at heq
    exact (phi1Out_le_phi1In D P hpos stepOffset hfl_pos j).2 (nat_sum_eq_implies_eq Finset.univ
      (fun j _ ↦ (phi1Out_le_phi1In D P hpos stepOffset hfl_pos j).1) heq j (Finset.mem_univ j))

private theorem phi2_step_le_and_eq {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (L : V → ℕ) (s : ConsensusIter V) :
    phi2 L (stepIter D P hpos stepOffset s) ≤ phi2 L s ∧
      (phi2 L (stepIter D P hpos stepOffset s) = phi2 L s → ∀ v : V,
        hasRx s v ∧ triggersCond s v (s.bufY v + rxY s v) (s.bufZ v + rxZ s v) →
          L v < s.offsetIdx v) := by
  have hle : ∀ v : V, L v + 1 - min ((stepIter D P hpos stepOffset s).offsetIdx v) (L v + 1) ≤
      L v + 1 - min (s.offsetIdx v) (L v + 1) := fun v ↦ by
    rw [stepIter_offsetIdx]; split_ifs <;> omega
  refine ⟨Finset.sum_le_sum fun v _ ↦ hle v, fun heq v hv ↦ ?_⟩
  have hv_eq := nat_sum_eq_implies_eq Finset.univ (fun v _ ↦ hle v) heq v (Finset.mem_univ v)
  rw [stepIter_offsetIdx_of_rx_trigger D P hpos stepOffset hv.1 hv.2] at hv_eq; omega

private theorem phi_const_flight_step {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) {stepOffset : V → ℕ → ℤ}
    {L : V → ℕ} (hzero : ∀ v l, L v < l → stepOffset v l = 0) (yInit : V → ℤ) {k : ℕ}
    (hphi1 : phi1 (runIter D P hpos stepOffset yInit (k + 1)) =
      phi1 (runIter D P hpos stepOffset yInit k))
    (hphi2 : phi2 L (runIter D P hpos stepOffset yInit (k + 1)) =
      phi2 L (runIter D P hpos stepOffset yInit k))
    {i v : V} {y : ℤ} {z : ℕ}
    (hfi : (runIter D P hpos stepOffset yInit k).flight i = some (v, y, z)) :
    (runIter D P hpos stepOffset yInit (k + 1)).flight v =
      some ((P v ⟨(runIter D P hpos stepOffset yInit k).txCount v % D.outDegree v,
        Nat.mod_lt _ (hpos v)⟩).1, y, z) := by
  let s := runIter D P hpos stepOffset yInit k
  have h1 := (phi1_step_le_and_eq D P hpos stepOffset
    (fun u d y' z' h ↦ (runIter_flight_pos_adj D P hpos stepOffset yInit k h).1)).2
    (by simpa [s, runIter_succ] using hphi1) v
  have h2 := (phi2_step_le_and_eq D P hpos stepOffset L s).2
    (by simpa [s, runIter_succ] using hphi2) v
  have hrx : hasRx s v := (hasRx_iff s v).mpr ⟨i, y, z, hfi⟩
  obtain ⟨hbz0, htrig⟩ := h1.2.2 hrx
  have hby0 := runIter_bufY_eq_zero_of_bufZ_eq_zero D P hpos stepOffset yInit k hbz0
  obtain ⟨hry, hrz⟩ := rx_eq_of_rxCount_le_one h1.1 hfi
  rw [runIter_succ, stepIter_flight_of_rx_trigger D P hpos stepOffset hrx htrig,
    hbz0, hby0, hry, hrz, hzero v _ (h2 ⟨hrx, htrig⟩), zero_add, add_zero, zero_add]

private theorem phi1_const_bufZ_eq {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) {k₁ k₂ : ℕ}
    (hphi1 : ∀ k, k₁ ≤ k → k < k₂ →
      phi1 (runIter D P hpos stepOffset yInit (k + 1)) =
        phi1 (runIter D P hpos stepOffset yInit k))
    {k : ℕ} (hk1 : k₁ ≤ k) (hk2 : k ≤ k₂) (v : V) :
    (runIter D P hpos stepOffset yInit k).bufZ v =
      (runIter D P hpos stepOffset yInit k₁).bufZ v := by
  induction k, hk1 using Nat.le_induction with
  | base => rfl
  | succ k hk1 ih =>
    have h1 := (phi1_step_le_and_eq D P hpos stepOffset
      (fun u d' y z h ↦ (runIter_flight_pos_adj D P hpos stepOffset yInit k h).1)).2
      (by simpa [runIter_succ] using hphi1 k hk1 (by omega)) v
    rw [runIter_succ]; exact h1.2.1.trans (ih (by omega))

private theorem runIter_nat_mono {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : V → ℕ → ℤ)
    (yInit : V → ℤ) (f : ConsensusIter V → ℕ)
    (hstep : ∀ s, f s ≤ f (stepIter D P hpos stepOffset s)) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    f (runIter D P hpos stepOffset yInit k₁) ≤ f (runIter D P hpos stepOffset yInit k₂) := by
  induction k₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact le_trans ih (by rw [runIter_succ]; exact hstep _)

private theorem const_phi_leadingMass_step {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
    {stepOffset : V → ℕ → ℤ} (hnonneg : ∀ v l, 0 ≤ stepOffset v l) {L : V → ℕ}
    (hzero : ∀ v l, L v < l → stepOffset v l = 0) (yInit : V → ℤ) {k : ℕ} {M : ℕ × ℤ}
    (hM : IsLeadingMass (runIter D P hpos stepOffset yInit k) M)
    (hphi1 : phi1 (runIter D P hpos stepOffset yInit (k + 1)) =
      phi1 (runIter D P hpos stepOffset yInit k))
    (hphi2 : phi2 L (runIter D P hpos stepOffset yInit (k + 1)) =
      phi2 L (runIter D P hpos stepOffset yInit k)) :
    IsLeadingMass (runIter D P hpos stepOffset yInit (k + 1)) M := by
  have h1 := (phi1_step_le_and_eq D P hpos stepOffset
    (fun i d y z h ↦ (runIter_flight_pos_adj D P hpos stepOffset yInit k h).1)).2
    (by simpa [runIter_succ] using hphi1)
  have hhas : HasTokenAt (runIter D P hpos stepOffset yInit (k + 1)) M := by
    rcases hM.1 with ⟨v, _, hv⟩ | ⟨i, d, hfi⟩
    · exact absurd hv (leadingMass_not_in_buf hnonneg yInit hM v)
    · exact .inr ⟨d, _, phi_const_flight_step D P hpos hzero yInit hphi1 hphi2 hfi⟩
  refine ⟨hhas, fun m' hm' ↦ ?_⟩
  rcases hm' with ⟨w, hbw, hmw⟩ | ⟨v, d, hfv⟩
  · have hbw' : (runIter D P hpos stepOffset yInit (k + 1)).bufZ w =
        (runIter D P hpos stepOffset yInit k).bufZ w := by simpa [runIter_succ] using (h1 w).2.1
    have hno_rx : ¬ hasRx (runIter D P hpos stepOffset yInit k) w := fun hrx ↦ by
      have h0 := ((h1 w).2.2 hrx).1; omega
    have hby' : (runIter D P hpos stepOffset yInit (k + 1)).bufY w =
        (runIter D P hpos stepOffset yInit k).bufY w := by
      rw [runIter_succ]; exact stepIter_bufY_of_not_rx D P hpos stepOffset hno_rx
    rw [← hmw, hbw', hby']; exact hM.2 _ (.inl ⟨w, hbw' ▸ hbw, rfl⟩)
  · have hrx : hasRx (runIter D P hpos stepOffset yInit k) v := by
      by_contra hnot
      rw [runIter_succ, stepIter_flight_of_not_rx D P hpos stepOffset hnot] at hfv; cases hfv
    obtain ⟨i, y, z, hfi⟩ := (hasRx_iff _ v).mp hrx
    rw [phi_const_flight_step D P hpos hzero yInit hphi1 hphi2 hfi] at hfv
    cases hfv; exact hM.2 m' (.inr ⟨i, v, hfi⟩)

private theorem antitone_block_eq {g : ℕ → ℕ} {A K S : ℕ}
    (hanti : ∀ k, A ≤ k → k < A + (K + 1) * S → g (k + 1) ≤ g k) (hleK : g A ≤ K) :
    ∃ j ≤ K, ∀ k, A + j * S ≤ k → k ≤ A + (j + 1) * S → g k = g (A + j * S) := by
  have hle_int : ∀ {k₁ k₂}, A ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ A + (K + 1) * S → g k₂ ≤ g k₁ := by
    intro k₁ k₂ hk₁ hle hk₂; induction k₂, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans (hanti k (by omega) (by omega)) (ih (by omega))
  obtain ⟨j, hj, hj_le⟩ : ∃ j ≤ K, g (A + j * S) ≤ g (A + (j + 1) * S) := by
    by_contra hnot; push Not at hnot
    have hdrop : ∀ m ≤ K + 1, g (A + m * S) + m ≤ g A := fun m hm ↦ by
      induction m with
      | zero => simp
      | succ m ih => have := hnot m (by omega); have := ih (by omega); omega
    have := hdrop (K + 1) le_rfl; omega
  have hbound : A + (j + 1) * S ≤ A + (K + 1) * S := by
    have := Nat.mul_le_mul_right S (by omega : j + 1 ≤ K + 1); omega
  exact ⟨j, hj, fun k hk1 hk2 ↦ by
    have := hle_int (by omega) hk1 (by omega); have := hle_int (by omega) hk2 hbound; omega⟩

private theorem mod_pred_eq {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hmod : a % m = b % m) : (a - 1) % m = (b - 1) % m := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm1
  · rw [Nat.mod_one, Nat.mod_one]
  · rw [Nat.add_mod a' 1 m, Nat.add_mod b' 1 m, Nat.mod_eq_of_lt hm1] at hmod
    have ha := Nat.mod_lt a' hm; have hb := Nat.mod_lt b' hm
    have hstep : ∀ x, x % m < m →
        (x % m + 1) % m = if x % m + 1 < m then x % m + 1 else 0 := fun x hx ↦ by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show x % m + 1 = m by omega, Nat.mod_self]
    rw [hstep a' ha, hstep b' hb] at hmod; split_ifs at hmod <;> omega

private theorem exists_mod_in_interval {c₁ c₂ m : ℕ} (hm : 0 < m) (hlt : c₁ < c₂)
    (hmod : c₁ % m = c₂ % m) (q : ℕ) (hq : q < m) :
    ∃ c, c₁ ≤ c ∧ c < c₂ ∧ c % m = q := by
  have hc_bound : c₁ + m ≤ c₂ := by
    have h1 := Nat.div_add_mod c₁ m; have h2 := Nat.div_add_mod c₂ m
    have hdiv : c₁ / m + 1 ≤ c₂ / m := by
      by_contra h; have := Nat.mul_le_mul_left m (show c₂ / m ≤ c₁ / m by omega); omega
    have hmul := Nat.mul_le_mul_left m hdiv; rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  let delta := (q + m - c₁ % m) % m
  refine ⟨c₁ + delta, Nat.le_add_right _ _,
    lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ hm) c₁) hc_bound, ?_⟩
  have hlt1 : c₁ % m < m := Nat.mod_lt c₁ hm; dsimp only [delta]
  rw [Nat.add_mod_mod, Nat.add_mod, Nat.add_mod_mod,
    show c₁ % m + (q + m - c₁ % m) = q + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

private theorem discrete_ivt {f : ℕ → ℕ}
    (hstep : ∀ k, f (k + 1) = f k ∨ f (k + 1) = f k + 1) {t₁ t₂ c : ℕ}
    (hle : t₁ ≤ t₂) (h1 : f t₁ ≤ c) (h2 : c < f t₂) :
    ∃ k, t₁ ≤ k ∧ k < t₂ ∧ f k = c ∧ f (k + 1) = c + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp only [add_zero] at h2; omega
  | succ d ih =>
    rcases lt_or_ge c (f (t₁ + d)) with hlt | hle_d
    · obtain ⟨k, hk1, hk2, hfk, hfks⟩ := ih (Nat.le_add_right _ _) hlt
      exact ⟨k, hk1, Nat.lt_succ_of_lt hk2, hfk, hfks⟩
    · have := hstep (t₁ + d); rw [show t₁ + (d + 1) = t₁ + d + 1 by omega] at h2
      exact ⟨t₁ + d, Nat.le_add_right _ _, by omega, by omega, by omega⟩

private def StepEquiv {V : Type*} [Fintype V] (D : Digraph V) (L : V → ℕ)
    (u w : ConsensusIter V) : Prop :=
  u.bufY = w.bufY ∧ u.bufZ = w.bufZ ∧ u.stateY = w.stateY ∧ u.stateZ = w.stateZ ∧
    u.flight = w.flight ∧ (∀ v, L v < u.offsetIdx v) ∧ (∀ v, L v < w.offsetIdx v) ∧
    (∀ v, u.txCount v % D.outDegree v = w.txCount v % D.outDegree v)

private theorem stepEquiv_step {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) {stepOffset : V → ℕ → ℤ}
    {L : V → ℕ} (hzero : ∀ v l, L v < l → stepOffset v l = 0)
    {u w : ConsensusIter V} (h : StepEquiv D L u w) :
    StepEquiv D L (stepIter D P hpos stepOffset u) (stepIter D P hpos stepOffset w) := by
  rcases h with ⟨hby, hbz, hsy, hsz, hfl, hou, how, htx⟩
  have hrx : ∀ j, hasRx u j ↔ hasRx w j := fun j ↦ by simp only [hasRx_iff, hfl]
  have hry : ∀ j, rxY u j = rxY w j := fun j ↦ by simp only [rxY_def, hfl]
  have hrz : ∀ j, rxZ u j = rxZ w j := fun j ↦ by simp only [rxZ_def, hfl]
  have htr : ∀ j, triggersCond u j (u.bufY j + rxY u j) (u.bufZ j + rxZ u j) ↔
      triggersCond w j (w.bufY j + rxY w j) (w.bufZ j + rxZ w j) := fun j ↦ by
    simp only [triggersCond_iff, hby, hbz, hsy, hsz, hry, hrz]
  have hou0 : ∀ j, stepOffset j (u.offsetIdx j) = 0 := fun j ↦ hzero j _ (hou j)
  have how0 : ∀ j, stepOffset j (w.offsetIdx j) = 0 := fun j ↦ hzero j _ (how j)
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_, funext fun j ↦ ?_, funext fun j ↦ ?_,
    funext fun j ↦ ?_,
    fun j ↦ by rw [stepIter_offsetIdx]; split_ifs <;> have := hou j <;> omega,
    fun j ↦ by rw [stepIter_offsetIdx]; split_ifs <;> have := how j <;> omega, fun j ↦ ?_⟩
  · rw [stepIter_bufY, stepIter_bufY]; simp only [htr j, hrx j]; rw [hby, hry]
  · rw [stepIter_bufZ, stepIter_bufZ]; simp only [htr j, hrx j]; rw [hbz, hrz]
  · rw [stepIter_stateY, stepIter_stateY]; simp only [htr j, hrx j]
    rw [hby, hry, hsy, hou0 j, how0 j]
  · rw [stepIter_stateZ, stepIter_stateZ]; simp only [htr j, hrx j]; rw [hbz, hrz, hsz]
  · have hfin : (⟨u.txCount j % D.outDegree j, Nat.mod_lt _ (hpos j)⟩ : Fin (D.outDegree j)) =
        ⟨w.txCount j % D.outDegree j, Nat.mod_lt _ (hpos j)⟩ := Fin.ext (htx j)
    rw [stepIter_flight, stepIter_flight]; simp only [htr j, hrx j]
    rw [hby, hry, hbz, hrz, hou0 j, how0 j, hfin]
  · rw [stepIter_txCount, stepIter_txCount]; simp only [htr j, hrx j]
    split_ifs <;> [rw [Nat.add_mod, htx j, ← Nat.add_mod]; exact htx j]

private theorem stepEquiv_iterate {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v) {stepOffset : V → ℕ → ℤ}
    {L : V → ℕ} (hzero : ∀ v l, L v < l → stepOffset v l = 0)
    {u w : ConsensusIter V} (h : StepEquiv D L u w) (m : ℕ) :
    StepEquiv D L ((stepIter D P hpos stepOffset)^[m] u)
      ((stepIter D P hpos stepOffset)^[m] w) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact stepEquiv_step P hpos hzero ih

private theorem totalWeight_eq_card_of_bufZ_zero {V : Type*} [Fintype V]
    {s : ConsensusIter V} {m₁ : ℕ} {m₂ : ℤ} (hb : ∀ v, s.bufZ v = 0)
    (hf : ∀ v, s.flight v = none ∨ ∃ d, s.flight v = some (d, m₂, m₁))
    (htw : totalWeight s = Fintype.card V) : m₁ * flightCount s = Fintype.card V := by
  rw [totalWeight_def, Finset.sum_eq_zero fun v _ ↦ hb v, zero_add] at htw
  refine Eq.trans ?_ htw; rw [flightCount, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rcases hf v with hv | ⟨d, hv⟩ <;> simp [hv]

private theorem totalMass_eq_of_bufY_zero {V : Type*} [Fintype V]
    {s : ConsensusIter V} {m₁ : ℕ} {m₂ : ℤ} {sumY : ℤ} (hb : ∀ v, s.bufY v = 0)
    (hf : ∀ v, s.flight v = none ∨ ∃ d, s.flight v = some (d, m₂, m₁))
    (htm : totalMass s = sumY) : m₂ * (flightCount s : ℤ) = sumY := by
  rw [totalMass_def, Finset.sum_eq_zero fun v _ ↦ hb v, zero_add] at htm
  refine Eq.trans ?_ htm; simp only [flightCount, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rcases hf v with hv | ⟨d, hv⟩ <;> simp [hv]

/-- Main convergence engine (Theorem 1 / Theorem 2 core): on any strongly connected digraph with
at least two vertices, `runIter` with nonnegative finitely supported step offsets reaches
quantized average consensus within `coverStepBound D L` steps. -/
theorem runIter_achievesQuantizedConsensusWithin {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {D : Digraph V} (hD : D.IsStronglyConnected) (P : D.OutNeighborOrdering)
    {stepOffset : V → ℕ → ℤ} (hnonneg : ∀ v l, 0 ≤ stepOffset v l) (L : V → ℕ)
    (hzero : ∀ v l, L v < l → stepOffset v l = 0) (yInit y₀ : V → ℤ)
    (hsum : ∑ v : V, (yInit v + ∑ l ∈ Finset.range (L v + 1), stepOffset v l) = ∑ v : V, y₀ v) :
    AchievesQuantizedConsensusWithin y₀ (runIter D P hD.outDegree_pos stepOffset yInit)
      (coverStepBound D L) := by
  classical
  let hpos : ∀ v, 0 < D.outDegree v := hD.outDegree_pos
  let s := runIter D P hpos stepOffset yInit
  have hs_succ : ∀ k, s (k + 1) = stepIter D P hpos stepOffset (s k) :=
    fun k ↦ runIter_succ D P hpos stepOffset yInit k
  let n := Fintype.card V
  let N := 2 * n + ∑ v : V, (L v + 1)
  let T₀ := 2 ^ n * ∏ v : V, D.outDegree v
  let B := (n + 1) * (T₀ + 1)
  have hphi_anti : ∀ k, phi1 (s (k + 1)) ≤ phi1 (s k) ∧ phi2 L (s (k + 1)) ≤ phi2 L (s k) :=
    fun k ↦ ⟨by rw [hs_succ]; exact (phi1_step_le_and_eq D P hpos stepOffset
      (fun i d y z h ↦ (runIter_flight_pos_adj D P hpos stepOffset yInit k h).1)).1,
      by rw [hs_succ]; exact (phi2_step_le_and_eq D P hpos stepOffset L (s k)).1⟩
  have hphi0 : phi1 (s 0) + phi2 L (s 0) ≤ N := by
    simp [s, runIter_zero, phi1, phi2, flightCount, bufCount, initIter_flight, initIter_bufZ,
      initIter_offsetIdx, N, n]
  obtain ⟨j₁, hj₁, hphi_const⟩ := antitone_block_eq
    (g := fun k ↦ phi1 (s k) + phi2 L (s k)) (A := 0) (K := N) (S := B)
    (fun k _ _ ↦ Nat.add_le_add (hphi_anti k).1 (hphi_anti k).2) (by simpa using hphi0)
  simp only [zero_add] at hphi_const
  let A₁ := j₁ * B
  have hA₁_bound : A₁ + B ≤ coverStepBound D L := by
    have : (j₁ + 1) * B ≤ (N + 1) * B := Nat.mul_le_mul_right B (by omega)
    simpa [coverStepBound_def, A₁, N, B, T₀, n, Nat.add_mul] using this
  have hphi_step_eq : ∀ k, A₁ ≤ k → k < A₁ + B →
      phi1 (s (k + 1)) = phi1 (s k) ∧ phi2 L (s (k + 1)) = phi2 L (s k) := fun k hk1 hk2 ↦ by
    have h0 := hphi_const k hk1 (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have h1 := hphi_const (k + 1) (Nat.le_succ_of_le hk1)
      (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have ha := hphi_anti k; omega
  obtain ⟨M, hM_A₁⟩ := runIter_exists_leadingMass D P hpos hnonneg yInit A₁
  have hM_block : ∀ k, A₁ ≤ k → k ≤ A₁ + B → IsLeadingMass (s k) M := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => exact hM_A₁
    | succ k hk1 ih =>
      have heq := hphi_step_eq k hk1 (by omega)
      exact const_phi_leadingMass_step D P hpos hnonneg hzero yInit (ih (by omega)) heq.1 heq.2
  let LeadSet (k : ℕ) : Finset V :=
    Finset.univ.filter fun v : V ↦ ((s k).stateZ v, (s k).stateY v) = M
  have hLead_mono : ∀ k, A₁ ≤ k → k < A₁ + B → LeadSet k ⊆ LeadSet (k + 1) := by
    intro k hk1 hk2 v hv
    simp only [LeadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hmono := runIter_state_mono D P hpos hnonneg yInit k v; rw [hv] at hmono
    obtain ⟨m', hm', hdom⟩ := runIter_state_dominated D P hpos hnonneg yInit (k + 1) v
    exact massLe_antisymm (massLe_trans hdom ((hM_block (k + 1) (by omega) hk2).2 m' hm')) hmono
  obtain ⟨j₂, hj₂, hLead_card_eq⟩ := antitone_block_eq
    (g := fun k ↦ n - (LeadSet k).card) (A := A₁) (K := n) (S := T₀ + 1)
    (fun k hk1 hk2 ↦ Nat.sub_le_sub_left
      (Finset.card_le_card (hLead_mono k hk1 (by simpa [B] using hk2))) n)
    (Nat.sub_le _ _)
  let a := A₁ + j₂ * (T₀ + 1)
  have ha_sub : A₁ ≤ a ∧ a + T₀ < A₁ + B := by
    have : j₂ * (T₀ + 1) + (T₀ + 1) ≤ (n + 1) * (T₀ + 1) := by
      simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right (T₀ + 1) (Nat.succ_le_succ hj₂)
    exact ⟨Nat.le_add_right _ _, by omega⟩
  let L₀ : Finset V := LeadSet a
  have hLead_eq : ∀ k, a ≤ k → k ≤ a + T₀ → LeadSet k = L₀ := fun k hk1 hk2 ↦ by
    have hsub : L₀ ⊆ LeadSet k := by
      induction k, hk1 using Nat.le_induction with
      | base => exact Finset.Subset.rfl
      | succ k hk1 ih => exact (ih (by omega)).trans (hLead_mono k (by omega) (by omega))
    have hcard_eq := hLead_card_eq k hk1 (by rw [Nat.add_mul, Nat.one_mul, ← add_assoc]; omega)
    change n - (LeadSet k).card = n - L₀.card at hcard_eq
    have : (LeadSet k).card ≤ n := Finset.card_le_univ _
    have : L₀.card ≤ n := Finset.card_le_univ _
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  let isLF (k : ℕ) (v : V) : Bool :=
    match (s k).flight v with | some (_, y, z) => decide ((z, y) = M) | none => false
  have hisLF_iff : ∀ k v,
      isLF k v = true ↔ ∃ d, (s k).flight v = some (d, M.2, M.1) := fun k v ↦ by
    cases hfv : (s k).flight v <;> simp only [isLF, hfv, decide_eq_true_eq]
    · simp
    · exact ⟨fun h ↦ ⟨_, by rw [← h]⟩, fun ⟨_, hd⟩ ↦ by cases hd; rfl⟩
  let key (x : Fin (T₀ + 1)) : (V → Bool) × (∀ v : V, Fin (D.outDegree v)) :=
    (fun v ↦ isLF (a + x.1) v,
     fun v ↦ if v ∈ L₀ then ⟨(s (a + x.1)).txCount v % D.outDegree v, Nat.mod_lt _ (hpos v)⟩
       else ⟨0, hpos v⟩)
  have hcard_lt : Fintype.card ((V → Bool) × (∀ v : V, Fin (D.outDegree v))) <
      Fintype.card (Fin (T₀ + 1)) := by
    simp [T₀, n, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_fin]
  obtain ⟨x₁, x₂, hne, hkey⟩ := Fintype.exists_ne_map_eq_of_card_lt key hcard_lt
  obtain ⟨y₁, y₂, hylt, hykey⟩ : ∃ y₁ y₂ : Fin (T₀ + 1), y₁.1 < y₂.1 ∧ key y₁ = key y₂ :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
      (fun h ↦ ⟨x₁, x₂, h, hkey⟩) (fun h ↦ ⟨x₂, x₁, h, hkey.symm⟩)
  let t₁ := a + y₁.1
  let t₂ := a + y₂.1
  have ht_bounds : a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ a + T₀ := ⟨Nat.le_add_right _ _, by omega, by omega⟩
  have hkey_lf : ∀ v, isLF t₁ v = isLF t₂ v := fun v ↦ congrFun (congrArg Prod.fst hykey) v
  have hkey_tx : ∀ v ∈ L₀,
      (s t₁).txCount v % D.outDegree v = (s t₂).txCount v % D.outDegree v := fun v hv ↦ by
    have h := congrArg (fun p ↦ (p.2 v).1) hykey; dsimp only [key] at h; simpa [hv] using h
  let T_vis : Set V := {v : V | ∃ t, t₁ ≤ t ∧ t < t₂ ∧ isLF t v = true}
  have hT_sub : T_vis ⊆ (L₀ : Set V) := by
    rintro v ⟨t, ht1, ht2, hlf⟩
    obtain ⟨d, hft⟩ := (hisLF_iff t v).mp hlf
    obtain ⟨hy, hz⟩ := runIter_flight_eq_state D P hpos stepOffset yInit t hft
    have hv_lead : v ∈ LeadSet t := by
      simp only [LeadSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Prod.ext hz.symm hy.symm
    rwa [hLead_eq t (by omega) (by omega)] at hv_lead
  have hT_ne : T_vis.Nonempty := by
    obtain ⟨i, d, hfi⟩ := leadingMass_mem_flight hnonneg yInit (hM_block t₁ (by omega) (by omega))
    exact ⟨i, t₁, le_rfl, ht_bounds.2.1, (hisLF_iff t₁ i).mpr ⟨d, hfi⟩⟩
  have htrig_of_vis : ∀ {u}, u ∈ T_vis → ∃ k, t₁ ≤ k ∧ k < t₂ ∧
      hasRx (s k) u ∧ triggersCond (s k) u ((s k).bufY u + rxY (s k) u)
        ((s k).bufZ u + rxZ (s k) u) := by
    rintro u ⟨t, ht1, ht2, hlf⟩
    have hfrom : ∀ {t'} {d}, (s (t' + 1)).flight u = some (d, M.2, M.1) →
        hasRx (s t') u ∧ triggersCond (s t') u ((s t').bufY u + rxY (s t') u)
          ((s t').bufZ u + rxZ (s t') u) := fun hft' ↦ by
      rw [hs_succ, stepIter_flight] at hft'; split_ifs at hft' with htr; exact htr
    rcases lt_or_eq_of_le ht1 with hlt | rfl
    · obtain ⟨d, hft⟩ := (hisLF_iff t u).mp hlf; rw [show t = t - 1 + 1 by omega] at hft
      exact ⟨t - 1, by omega, by omega, hfrom hft⟩
    · obtain ⟨d, hft2⟩ := (hisLF_iff t₂ u).mp ((hkey_lf u).symm.trans hlf)
      rw [show t₂ = t₂ - 1 + 1 by omega] at hft2
      exact ⟨t₂ - 1, by omega, by omega, hfrom hft2⟩
  have hstep_vis : ∀ t, t₁ ≤ t → t < t₂ → ∀ u v,
      (s t).flight u = some (v, M.2, M.1) → v ∈ T_vis := fun t ht1 ht2 u v hft ↦ by
    have hphi := hphi_step_eq t (by omega) (by omega)
    have hfl_next : isLF (t + 1) v = true := (hisLF_iff (t + 1) v).mpr
      ⟨_, phi_const_flight_step D P hpos hzero yInit hphi.1 hphi.2 hft⟩
    rcases eq_or_lt_of_le (show t + 1 ≤ t₂ by omega) with heq | hlt
    · rw [heq, ← hkey_lf v] at hfl_next; exact ⟨t₁, le_rfl, ht_bounds.2.1, hfl_next⟩
    · exact ⟨t + 1, by omega, hlt, hfl_next⟩
  have hT_closed : ∀ u v, u ∈ T_vis → D.Adj u v → v ∈ T_vis := by
    rintro u v hu hadj
    obtain ⟨k₀, hk0_1, hk0_2, hrx₀, htrig₀⟩ := htrig_of_vis hu
    have htx_mono : ∀ {k₁ k₂}, k₁ ≤ k₂ → (s k₁).txCount u ≤ (s k₂).txCount u := fun hle ↦
      runIter_nat_mono D P hpos stepOffset yInit (fun st ↦ st.txCount u)
        (fun st ↦ by rw [stepIter_txCount]; split_ifs <;> omega) hle
    have htx_lt : (s t₁).txCount u < (s t₂).txCount u := by
      have hinc : (s (k₀ + 1)).txCount u = (s k₀).txCount u + 1 := by
        rw [hs_succ]; exact stepIter_txCount_of_rx_trigger D P hpos stepOffset hrx₀ htrig₀
      have h1 := htx_mono hk0_1; have h2 := htx_mono (show k₀ + 1 ≤ t₂ by omega); omega
    let q : Fin (D.outDegree u) := (P u).symm ⟨v, hadj⟩
    have hpq : (P u q).1 = v := Subtype.ext_iff.mp ((P u).apply_symm_apply ⟨v, hadj⟩)
    obtain ⟨c, hc1, hc2, hcmod⟩ :=
      exists_mod_in_interval (hpos u) htx_lt (hkey_tx u (hT_sub hu)) q.1 q.2
    obtain ⟨k, hk1, hk2, hkc, hkcs⟩ := discrete_ivt (f := fun k ↦ (s k).txCount u)
      (fun k ↦ by rw [hs_succ, stepIter_txCount]; split_ifs <;> omega)
      (Nat.le_of_lt ht_bounds.2.1) hc1 hc2
    have hfl_k1 : (s (k + 1)).flight u = some (v, M.2, M.1) := by
      rw [hs_succ, stepIter_txCount] at hkcs; split_ifs at hkcs with htr
      · have hu_st : u ∈ LeadSet (k + 1) := hLead_eq (k + 1) (by omega) (by omega) ▸ hT_sub hu
        simp only [LeadSet, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hu_st
        have hport : (P u ⟨(s k).txCount u % D.outDegree u, Nat.mod_lt _ (hpos u)⟩).1 = v := by
          rw [show (⟨(s k).txCount u % D.outDegree u, Nat.mod_lt _ (hpos u)⟩ :
            Fin (D.outDegree u)) = q from Fin.ext (hkc.symm ▸ hcmod), hpq]
        rw [hs_succ, stepIter_flight_of_rx_trigger D P hpos stepOffset htr.1 htr.2,
          ← stepIter_stateY_of_rx_trigger D P hpos stepOffset htr.1 htr.2,
          ← stepIter_stateZ_of_rx_trigger D P hpos stepOffset htr.1 htr.2,
          ← hs_succ, hport, hu_st.2, hu_st.1]
      · omega
    rcases eq_or_lt_of_le (show k + 1 ≤ t₂ by omega) with heq | hlt
    · rw [heq] at hfl_k1
      obtain ⟨d₁, hfl_t1⟩ :=
        (hisLF_iff t₁ u).mp ((hkey_lf u).trans ((hisLF_iff t₂ u).mpr ⟨v, hfl_k1⟩))
      have hmod_pred := mod_pred_eq (runIter_txCount_pos D P hpos stepOffset yInit t₁ u)
        (runIter_txCount_pos D P hpos stepOffset yInit t₂ u) (hpos u) (hkey_tx u (hT_sub hu))
      have hdest : d₁ = v := by
        rw [runIter_flight_dest_eq D P hpos stepOffset yInit t₁ hfl_t1,
          runIter_flight_dest_eq D P hpos stepOffset yInit t₂ hfl_k1]
        exact congrArg (fun x ↦ (P u x).1) (Fin.ext hmod_pred)
      rw [hdest] at hfl_t1; exact hstep_vis t₁ le_rfl ht_bounds.2.1 u v hfl_t1
    · exact hstep_vis (k + 1) (by omega) hlt u v hfl_k1
  have hT_univ : T_vis = Set.univ := by
    by_contra hnu; obtain ⟨u, hu, v, hv, hadj⟩ := hD.exists_adj_mem_notMem hT_ne hnu
    exact hv (hT_closed u v hu hadj)
  have hall_L₀ : ∀ v : V, v ∈ L₀ := fun v ↦ hT_sub (hT_univ.symm ▸ Set.mem_univ v)
  have htrig_ex : ∀ v : V, ∃ k, t₁ ≤ k ∧ k < t₂ ∧ hasRx (s k) v ∧
      triggersCond (s k) v ((s k).bufY v + rxY (s k) v) ((s k).bufZ v + rxZ (s k) v) :=
    fun v ↦ htrig_of_vis (hT_univ.symm ▸ Set.mem_univ v)
  have hbufZ_t1 : ∀ v : V, (s t₁).bufZ v = 0 := fun v ↦ by
    obtain ⟨k₀, hk1, hk2, hrx, _⟩ := htrig_ex v
    have h1 := (phi1_step_le_and_eq D P hpos stepOffset
      (fun i d y z h ↦ (runIter_flight_pos_adj D P hpos stepOffset yInit k₀ h).1)).2
      (by simpa [s, hs_succ] using (hphi_step_eq k₀ (by omega) (by omega)).1) v
    have hconst := phi1_const_bufZ_eq D P hpos stepOffset yInit
      (fun k hk1' hk2' ↦ (hphi_step_eq k (by omega) (by omega)).1) hk1 le_rfl v
    exact hconst.symm.trans ((h1.2.2 hrx).1)
  have hbufY_t1 : ∀ v : V, (s t₁).bufY v = 0 :=
    fun v ↦ runIter_bufY_eq_zero_of_bufZ_eq_zero D P hpos stepOffset yInit t₁ (hbufZ_t1 v)
  have hoff_t1 : ∀ v : V, L v < (s t₁).offsetIdx v := fun v ↦ by
    let k₀ := Nat.find (htrig_ex v); have hk₀ := Nat.find_spec (htrig_ex v)
    have hoff_eq : ∀ k, t₁ ≤ k → k ≤ k₀ → (s k).offsetIdx v = (s t₁).offsetIdx v := by
      intro k hka hkb; induction k, hka using Nat.le_induction with
      | base => rfl
      | succ k hka ih =>
        have hnot : ¬ (hasRx (s k) v ∧ triggersCond (s k) v ((s k).bufY v + rxY (s k) v)
            ((s k).bufZ v + rxZ (s k) v)) :=
          fun htr ↦ Nat.find_min (htrig_ex v) (by omega) ⟨hka, by omega, htr⟩
        rw [hs_succ, stepIter_offsetIdx]; simp only [hnot, ↓reduceIte]; exact ih (by omega)
    have hlt := (phi2_step_le_and_eq D P hpos stepOffset L (s k₀)).2
      (by simpa [s, hs_succ] using (hphi_step_eq k₀ (by omega) (by omega)).2) v hk₀.2.2
    rwa [hoff_eq k₀ hk₀.1 le_rfl] at hlt
  have hstate_int : ∀ t, t₁ ≤ t → t ≤ t₂ →
      (s t).stateY = (fun _ ↦ M.2) ∧ (s t).stateZ = (fun _ ↦ M.1) := fun t ht1 ht2 ↦ by
    have hv_lead : ∀ v : V, v ∈ LeadSet t := fun v ↦ hLead_eq t (by omega) (by omega) ▸ hall_L₀ v
    exact ⟨funext fun v ↦ congrArg Prod.snd (Finset.mem_filter.mp (hv_lead v)).2,
      funext fun v ↦ congrArg Prod.fst (Finset.mem_filter.mp (hv_lead v)).2⟩
  have hflight_t1_t2 : ∀ v : V,
      ((s t₁).flight v = none ∨ ∃ d, (s t₁).flight v = some (d, M.2, M.1)) ∧
      (s t₁).flight v = (s t₂).flight v := fun v ↦ by
    have hfl_M : ∀ {t}, t₁ ≤ t → t ≤ t₂ → ∀ {d y z}, (s t).flight v = some (d, y, z) →
        (s t).flight v = some (d, M.2, M.1) := by
      intro t ht1 ht2 d y z hfv
      obtain ⟨hy, hz⟩ := runIter_flight_eq_state D P hpos stepOffset yInit t hfv
      have hst := hstate_int t ht1 ht2; rw [hst.1] at hy; rw [hst.2] at hz; rw [hfv, hy, hz]
    cases hfv1 : (s t₁).flight v with
    | none =>
      refine ⟨.inl rfl, ?_⟩
      cases hfv2 : (s t₂).flight v with
      | none => rfl
      | some p =>
        rcases p with ⟨d₂, y₂, z₂⟩
        have h1 : isLF t₁ v = true := (hkey_lf v).trans ((hisLF_iff t₂ v).mpr
          ⟨d₂, hfl_M ht_bounds.2.1.le le_rfl hfv2⟩)
        simp [isLF, hfv1] at h1
    | some p =>
      rcases p with ⟨d₁, y₁, z₁⟩
      have hfd₁ := hfl_M le_rfl ht_bounds.2.1.le hfv1
      obtain ⟨d₂, hfd₂⟩ := (hisLF_iff t₂ v).mp
        ((hkey_lf v).symm.trans ((hisLF_iff t₁ v).mpr ⟨d₁, hfd₁⟩))
      have hmod := mod_pred_eq (runIter_txCount_pos D P hpos stepOffset yInit t₁ v)
        (runIter_txCount_pos D P hpos stepOffset yInit t₂ v) (hpos v) (hkey_tx v (hall_L₀ v))
      have heq : d₁ = d₂ := by
        rw [runIter_flight_dest_eq D P hpos stepOffset yInit t₁ hfd₁,
          runIter_flight_dest_eq D P hpos stepOffset yInit t₂ hfd₂]
        exact congrArg (fun x ↦ (P v x).1) (Fin.ext hmod)
      exact ⟨.inr ⟨d₁, hfv1.symm.trans hfd₁⟩, hfv1.symm.trans (hfd₁.trans (heq ▸ hfd₂.symm))⟩
  have hbufZ_t2 : ∀ v : V, (s t₂).bufZ v = 0 := fun v ↦
    (phi1_const_bufZ_eq D P hpos stepOffset yInit
      (fun k hk1 hk2 ↦ (hphi_step_eq k (by omega) (by omega)).1)
      ht_bounds.2.1.le le_rfl v).trans (hbufZ_t1 v)
  have hbufY_t2 : ∀ v : V, (s t₂).bufY v = 0 :=
    fun v ↦ runIter_bufY_eq_zero_of_bufZ_eq_zero D P hpos stepOffset yInit t₂ (hbufZ_t2 v)
  have hst1 := hstate_int t₁ le_rfl ht_bounds.2.1.le
  have hst2 := hstate_int t₂ ht_bounds.2.1.le le_rfl
  have hequiv0 : StepEquiv D L (s t₁) (s t₂) :=
    ⟨funext fun v ↦ (hbufY_t1 v).trans (hbufY_t2 v).symm,
     funext fun v ↦ (hbufZ_t1 v).trans (hbufZ_t2 v).symm,
     hst1.1.trans hst2.1.symm, hst1.2.trans hst2.2.symm, funext fun v ↦ (hflight_t1_t2 v).2,
     hoff_t1, fun v ↦ lt_of_lt_of_le (hoff_t1 v) (runIter_nat_mono D P hpos stepOffset yInit
       (fun st ↦ st.offsetIdx v) (fun st ↦ by rw [stepIter_offsetIdx]; split_ifs <;> omega)
       ht_bounds.2.1.le), fun v ↦ hkey_tx v (hall_L₀ v)⟩
  have hequiv_m : ∀ m, StepEquiv D L (s (t₁ + m)) (s (t₂ + m)) := fun m ↦ by
    simpa only [s, Nat.add_comm t₁ m, Nat.add_comm t₂ m, runIter_add] using
      stepEquiv_iterate P hpos hzero hequiv0 m
  have hm_all : ∀ m, (s (t₁ + m)).stateY = (fun _ ↦ M.2) ∧
      (s (t₁ + m)).stateZ = (fun _ ↦ M.1) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases lt_or_ge m (t₂ - t₁) with hlt | hge
      · exact hstate_int (t₁ + m) (Nat.le_add_right _ _) (by omega)
      · have hstep := hequiv_m (m - (t₂ - t₁))
        rw [show t₂ + (m - (t₂ - t₁)) = t₁ + m by omega] at hstep
        have ih' := ih (m - (t₂ - t₁)) (by omega)
        exact ⟨hstep.2.2.1.symm.trans ih'.1, hstep.2.2.2.1.symm.trans ih'.2⟩
  let α := flightCount (s t₁)
  have hα_pos : 0 < α := by
    obtain ⟨i, d, hfi⟩ := leadingMass_mem_flight hnonneg yInit (hM_block t₁ (by omega) (by omega))
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨i, Finset.mem_univ i, by dsimp only [s]; rw [hfi]; simp⟩
  have hα_Z : M.1 * α = n := totalWeight_eq_card_of_bufZ_zero hbufZ_t1
    (fun v ↦ (hflight_t1_t2 v).1) (totalWeight_runIter D P hpos stepOffset yInit t₁)
  have hα_Y : M.2 * (α : ℤ) = ∑ l : V, y₀ l := by
    have hoff_sum : ∑ j : V, (yInit j +
        ∑ l ∈ Finset.range ((s t₁).offsetIdx j), stepOffset j l) = ∑ j : V, y₀ j := by
      rw [← hsum]; exact Finset.sum_congr rfl fun j _ ↦ congrArg (yInit j + ·)
        (sum_range_eq_of_lt (hzero j) (hoff_t1 j))
    exact totalMass_eq_of_bufY_zero hbufY_t1 (fun v ↦ (hflight_t1_t2 v).1)
      ((totalMass_runIter D P hpos stepOffset yInit t₁).trans hoff_sum)
  rw [achievesQuantizedConsensusWithin_iff]
  refine ⟨t₁, by omega, fun k hk ↦ ?_⟩
  rw [consensusAtStep_iff]
  exact fun j ↦ ⟨α, hα_pos,
    by rw [show k = t₁ + (k - t₁) by omega, (hm_all (k - t₁)).1]; exact hα_Y,
    by rw [show k = t₁ + (k - t₁) by omega, (hm_all (k - t₁)).2]; exact hα_Z⟩

end ConvergenceEngine

end Papers.arxiv_2102_06778

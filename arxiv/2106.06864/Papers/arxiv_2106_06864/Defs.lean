module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
   Bin-Shun Sun, Yuan-Ting Huang, "On the Refinement of Certain Statistics on Alternating
   Words", arXiv:2106.06864v1, https://arxiv.org/abs/2106.06864. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Core Definitions for Alternating Words and Glass-Plate Paths

Fundamental definitions, decidability instances, and basic `@[simp]` / definitional API from
Sections 1–3 of Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan, Bin-Shun Sun, and Yuan-Ting Huang,
*"On the Refinement of Certain Statistics on Alternating Words"* (`arXiv:2106.06864v1`), under
standard Lean axioms. Parallel plates `1, …, n` are represented by `Fin n`.
-/

public section

namespace Papers.arxiv_2106_06864

/-! ### Alternating Words -/

/-- A word `w = [w₀, w₁, ...]` over a preordered alphabet is (down-up) alternating if
`w₀ > w₁ < w₂ > ...`, i.e., `w[k + 1] < w[k]` for even `k` and `w[k] < w[k + 1]` for odd `k`. -/
def IsAlternatingWord {α : Type*} [Preorder α] (w : List α) : Prop :=
  ∀ k (hk : k + 1 < w.length), if Even k then w[k + 1] < w[k] else w[k] < w[k + 1]

lemma isAlternatingWord_def {α : Type*} [Preorder α] (w : List α) :
    IsAlternatingWord w ↔
      ∀ k (hk : k + 1 < w.length), if Even k then w[k + 1] < w[k] else w[k] < w[k + 1] := by rfl
lemma isAlternatingWord_iff_getElem {α : Type*} [Preorder α] (w : List α) :
    IsAlternatingWord w ↔
      ∀ k (hk : k + 1 < w.length), if Even k then w[k + 1] < w[k] else w[k] < w[k + 1] := by rfl
instance instDecidablePredIsAlternatingWord {α : Type*} [Preorder α] [DecidableLT α] :
    DecidablePred (IsAlternatingWord (α := α)) := fun w ↦
  decidable_of_iff
    (∀ k : Fin (w.length - 1),
      if Even k.val then w[k.val + 1]'(by omega) < w[k.val]'(by omega)
      else w[k.val]'(by omega) < w[k.val + 1]'(by omega))
    (by
      rw [isAlternatingWord_def]
      exact ⟨fun h k hk ↦ h ⟨k, by omega⟩, fun h k ↦ h k.val (by omega)⟩)
@[simp] lemma isAlternatingWord_nil {α : Type*} [Preorder α] :
    IsAlternatingWord ([] : List α) := by intro k hk; simp at hk
@[simp] lemma isAlternatingWord_singleton {α : Type*} [Preorder α] (a : α) :
    IsAlternatingWord [a] := by intro k hk; simp at hk
@[simp, grind =] lemma isAlternatingWord_pair_iff {α : Type*} [Preorder α] (a b : α) :
    IsAlternatingWord [a, b] ↔ b < a := by
  refine ⟨fun h ↦ by simpa using h 0 (by simp), fun h k hk ↦ ?_⟩
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0; simpa using h

/-! ### Glass-Plate Reflection Paths -/

/-- A polygonal reflection path within `n` parallel glass plates `0 < 1 < ... < n - 1`,
represented canonically by the down-up alternating sequence of reflection plates. -/
@[ext] structure GlassPath (n : ℕ) where
  /-- The ordered sequence of glass plates at which reflections occur. -/
  plates : List (Fin n)
  /-- Consecutive reflections alternate down-up: `plates[0] > plates[1] < plates[2] > ...`. -/
  isAlternating : IsAlternatingWord plates
  deriving DecidableEq

/-- The number of reflections in a glass-plate path `P`. -/
def GlassPath.length {n : ℕ} (P : GlassPath n) : ℕ := P.plates.length

@[simp, grind =] lemma GlassPath.length_mk {n : ℕ} (w : List (Fin n)) (hw : IsAlternatingWord w) :
    (GlassPath.mk w hw).length = w.length := by rfl
lemma GlassPath.length_def {n : ℕ} (P : GlassPath n) : P.length = P.plates.length := by rfl

/-- The reflection-free path within `n` glass plates (`0` reflections). -/
def GlassPath.empty (n : ℕ) : GlassPath n := ⟨[], isAlternatingWord_nil⟩

@[simp, grind =] lemma GlassPath.empty_plates (n : ℕ) : (GlassPath.empty n).plates = [] := by rfl
@[simp, grind =] lemma GlassPath.length_empty (n : ℕ) : (GlassPath.empty n).length = 0 := by rfl

/-- The path within `n` glass plates having a single reflection at plate `j`. -/
def GlassPath.singleton {n : ℕ} (j : Fin n) : GlassPath n := ⟨[j], isAlternatingWord_singleton j⟩

@[simp, grind =] lemma GlassPath.singleton_plates {n : ℕ} (j : Fin n) :
    (GlassPath.singleton j).plates = [j] := by rfl
@[simp, grind =] lemma GlassPath.length_singleton {n : ℕ} (j : Fin n) :
    (GlassPath.singleton j).length = 1 := by rfl

/-- A path `P` within `n` glass plates starts at plate `i` if either `P` has no reflections or
its first reflection occurs at a plate `j` strictly above `i` (`i < j`). -/
def GlassPath.StartsAtPlate {n : ℕ} (i : Fin n) (P : GlassPath n) : Prop :=
  ∀ x ∈ P.plates.head?, i < x

lemma GlassPath.startsAtPlate_def {n : ℕ} (i : Fin n) (P : GlassPath n) :
    P.StartsAtPlate i ↔ ∀ x ∈ P.plates.head?, i < x := by rfl
instance GlassPath.instDecidableStartsAtPlate {n : ℕ} (i : Fin n) (P : GlassPath n) :
    Decidable (P.StartsAtPlate i) :=
  decidable_of_iff (∀ x ∈ P.plates.head?, i < x) (GlassPath.startsAtPlate_def i P).symm
@[simp, grind =] lemma GlassPath.startsAtPlate_mk {n : ℕ} (i : Fin n) (w : List (Fin n))
    (hw : IsAlternatingWord w) :
    (GlassPath.mk w hw).StartsAtPlate i ↔ ∀ x ∈ w.head?, i < x := by rfl
@[simp] lemma GlassPath.startsAtPlate_empty {n : ℕ} (i : Fin n) :
    (GlassPath.empty n).StartsAtPlate i := by simp [GlassPath.StartsAtPlate]
@[simp, grind =] lemma GlassPath.startsAtPlate_singleton {n : ℕ} (i j : Fin n) :
    (GlassPath.singleton j).StartsAtPlate i ↔ i < j := by simp [GlassPath.StartsAtPlate]
lemma GlassPath.startsAtPlate_singleton_iff {n : ℕ} (i j : Fin n) :
    (GlassPath.singleton j).StartsAtPlate i ↔ i < j := GlassPath.startsAtPlate_singleton i j
lemma GlassPath.startsAtPlate_mk_cons_iff {n : ℕ} (i a : Fin n) (rest : List (Fin n))
    (h : IsAlternatingWord (a :: rest)) :
    (GlassPath.mk (a :: rest) h).StartsAtPlate i ↔ i < a := by simp

/-- A path `P` within `n` glass plates starts at the first plate if either `P` has no
reflections or its first reflection occurs at a plate strictly above plate `0` (`0 < x.val`). -/
def GlassPath.StartsAtFirstPlate {n : ℕ} (P : GlassPath n) : Prop :=
  ∀ x ∈ P.plates.head?, 0 < x.val

lemma GlassPath.startsAtFirstPlate_def {n : ℕ} (P : GlassPath n) :
    P.StartsAtFirstPlate ↔ ∀ x ∈ P.plates.head?, 0 < x.val := by rfl
instance GlassPath.instDecidableStartsAtFirstPlate {n : ℕ} (P : GlassPath n) :
    Decidable P.StartsAtFirstPlate :=
  decidable_of_iff (∀ x ∈ P.plates.head?, 0 < x.val) (GlassPath.startsAtFirstPlate_def P).symm
@[simp, grind =] lemma GlassPath.startsAtFirstPlate_mk {n : ℕ} (w : List (Fin n))
    (hw : IsAlternatingWord w) :
    (GlassPath.mk w hw).StartsAtFirstPlate ↔ ∀ x ∈ w.head?, 0 < x.val := by rfl
@[simp] lemma GlassPath.startsAtFirstPlate_empty (n : ℕ) :
    (GlassPath.empty n).StartsAtFirstPlate := by simp [GlassPath.StartsAtFirstPlate]
@[simp, grind =] lemma GlassPath.startsAtFirstPlate_singleton {n : ℕ} (j : Fin n) :
    (GlassPath.singleton j).StartsAtFirstPlate ↔ 0 < j.val := by
  simp [GlassPath.StartsAtFirstPlate]
lemma GlassPath.startsAtFirstPlate_singleton_iff {n : ℕ} (j : Fin n) :
    (GlassPath.singleton j).StartsAtFirstPlate ↔ 0 < j.val :=
  GlassPath.startsAtFirstPlate_singleton j
@[simp, grind =] lemma GlassPath.startsAtPlate_zero_iff {n : ℕ} (hn : 0 < n) (P : GlassPath n) :
    P.StartsAtPlate ⟨0, hn⟩ ↔ P.StartsAtFirstPlate := by
  simp [GlassPath.StartsAtPlate, GlassPath.StartsAtFirstPlate, Fin.lt_def]

/-! ### Reflection-Multiplicity Vectors and Reversal -/

/-- The reflection-multiplicity vector `v(P) ∈ ℤ^n` of a path `P`, recording how many
reflections of `P` occur at each plate `k`. -/
def GlassPath.reflectionVec {n : ℕ} (P : GlassPath n) : Fin n → ℤ :=
  fun k ↦ (P.plates.count k : ℤ)

lemma GlassPath.reflectionVec_def {n : ℕ} (P : GlassPath n) :
    P.reflectionVec = fun k ↦ (P.plates.count k : ℤ) := by rfl
@[simp, grind =] lemma GlassPath.reflectionVec_apply {n : ℕ} (P : GlassPath n) (k : Fin n) :
    P.reflectionVec k = (P.plates.count k : ℤ) := by rfl
@[simp, grind =] lemma GlassPath.reflectionVec_empty (n : ℕ) :
    (GlassPath.empty n).reflectionVec = 0 := by ext k; simp [GlassPath.reflectionVec]
@[simp, grind =] lemma GlassPath.reflectionVec_singleton {n : ℕ} (j : Fin n) :
    (GlassPath.singleton j).reflectionVec = Pi.single j 1 := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp [GlassPath.reflectionVec]
  · simp [GlassPath.reflectionVec, hkj, Ne.symm hkj]

/-- A path `P` corresponds to `v ∈ ℤ^n` if `P` starts at the first plate and has reflection
vector `v(P) = v`. -/
def GlassPath.CorrespondsToVec {n : ℕ} (P : GlassPath n) (v : Fin n → ℤ) : Prop :=
  P.StartsAtFirstPlate ∧ P.reflectionVec = v

@[simp, grind =] lemma GlassPath.correspondsToVec_iff {n : ℕ} (P : GlassPath n) (v : Fin n → ℤ) :
    P.CorrespondsToVec v ↔ P.StartsAtFirstPlate ∧ P.reflectionVec = v := by rfl
instance GlassPath.instDecidableCorrespondsToVec {n : ℕ} (P : GlassPath n) (v : Fin n → ℤ) :
    Decidable (P.CorrespondsToVec v) :=
  decidable_of_iff (P.StartsAtFirstPlate ∧ P.reflectionVec = v)
    (GlassPath.correspondsToVec_iff P v).symm

/-- Reversal of a vector `v ∈ ℤ^n` across the `n` plates: `(revVec v)_k = v_{n - 1 - k}`. -/
def revVec {n : ℕ} (v : Fin n → ℤ) : Fin n → ℤ := fun k ↦ v (Fin.rev k)

lemma revVec_def {n : ℕ} (v : Fin n → ℤ) : revVec v = fun k ↦ v (Fin.rev k) := by rfl
@[simp, grind =] lemma revVec_apply {n : ℕ} (v : Fin n → ℤ) (k : Fin n) :
    revVec v k = v (Fin.rev k) := by rfl
@[simp, grind =] lemma revVec_revVec {n : ℕ} (v : Fin n → ℤ) : revVec (revVec v) = v := by
  ext k; simp

/-! ### Path and Word Counting Statistics (`N(v)`, `a^n_m`, `b^n_m`, `N_{n,m}`, `a^n_{m,j}`) -/

/-- The number `N(v)` of glass-plate paths starting at the first plate whose reflection
multiplicity vector equals `v`. -/
noncomputable def pathCount {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  Nat.card {P : GlassPath n // P.CorrespondsToVec v}

lemma pathCount_def {n : ℕ} (v : Fin n → ℤ) :
    pathCount v = Nat.card {P : GlassPath n // P.CorrespondsToVec v} := by rfl

/-- The number of glass-plate paths starting at plate `i` whose reflection multiplicity vector
equals `v` (the coefficient of `t^v` in the generating function `D^n_i`). -/
noncomputable def pathCountFrom {n : ℕ} (i : Fin n) (v : Fin n → ℤ) : ℕ :=
  Nat.card {P : GlassPath n // P.StartsAtPlate i ∧ P.reflectionVec = v}

lemma pathCountFrom_def {n : ℕ} (i : Fin n) (v : Fin n → ℤ) :
    pathCountFrom i v = Nat.card {P : GlassPath n // P.StartsAtPlate i ∧ P.reflectionVec = v} := by
  rfl

/-- The number `a^n_m` of glass-plate paths within `n` plates starting at the first plate with
exactly `m` reflections. -/
noncomputable def totalPathCount (n m : ℕ) : ℕ :=
  Nat.card {P : GlassPath n // P.StartsAtFirstPlate ∧ ∑ k, P.reflectionVec k = (m : ℤ)}

lemma totalPathCount_def (n m : ℕ) :
    totalPathCount n m =
      Nat.card {P : GlassPath n // P.StartsAtFirstPlate ∧ ∑ k, P.reflectionVec k = (m : ℤ)} := by
  rfl

/-- The number `b^n_m` of distinct reflection vectors `v ∈ ℤ^n` of total weight `m` realized by
some glass-plate path starting at the first plate. -/
noncomputable def distinctVecCount (n m : ℕ) : ℕ :=
  Nat.card {v : Fin n → ℤ // (∃ P : GlassPath n, P.CorrespondsToVec v) ∧ ∑ k, v k = (m : ℤ)}

lemma distinctVecCount_def (n m : ℕ) :
    distinctVecCount n m =
      Nat.card {v : Fin n → ℤ //
        (∃ P : GlassPath n, P.CorrespondsToVec v) ∧ ∑ k, v k = (m : ℤ)} := by rfl

/-- The number `N_{n,m}` of down-up alternating words of length `m` over `Fin n`. -/
noncomputable def alternatingWordCount (n m : ℕ) : ℕ :=
  Nat.card {w : List (Fin n) // IsAlternatingWord w ∧ w.length = m}

lemma alternatingWordCount_def (n m : ℕ) :
    alternatingWordCount n m =
      Nat.card {w : List (Fin n) // IsAlternatingWord w ∧ w.length = m} := by rfl

/-- The number `a^n_{m,j}` of glass-plate paths within `n` plates starting at the first plate
with `m` reflections whose last reflection occurs at plate `j`. -/
noncomputable def lastPlatePathCount (n m : ℕ) (j : Fin n) : ℕ :=
  Nat.card {P : GlassPath n //
    P.StartsAtFirstPlate ∧ ∑ k, P.reflectionVec k = (m : ℤ) ∧ P.plates.getLast? = some j}

lemma lastPlatePathCount_def (n m : ℕ) (j : Fin n) :
    lastPlatePathCount n m j =
      Nat.card {P : GlassPath n //
        P.StartsAtFirstPlate ∧ ∑ k, P.reflectionVec k = (m : ℤ) ∧
          P.plates.getLast? = some j} := by rfl

end Papers.arxiv_2106_06864

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08122.Examples
public import Papers.arxiv_2111_08122.Shards

/-!
# Examples (Figures 9–11) and Computable Finite-Lattice Validators

This module provides the Hasse-diagram carrier constructions for Figures 9–11 of Colin Defant and
Nathan Williams, *Semidistrim Lattices* (`arXiv:2111.08122v1`), and reusable computable Boolean
validators for verifying irreducibility counts, unique lattice pairings, and linear-size
compatible-dismantling certificate trees on validated finite lattice tables.

## Main declarations

- **Concrete lattice carriers (Figures 9–11)**:
  - `Fig9` (7 elements, 9 covers): meet-semidistributive, non-semidistrim lattice with
    non-bijective rowmotion.
  - `Fig10` (6 elements, 7 covers): non-semidistrim lattice with
    $|\mathsf{Pop}^\downarrow(L)| = 2$ and $|\mathsf{Pop}^\uparrow(L)| = 1$.
  - `Fig11` (11 elements, 16 covers) and `Fig11.redSublattice` / `Fig11Red` (7 elements): trim
    lattice containing a 7-element sublattice that is neither trim nor semidistributive.
- **Computable finite-lattice validators**:
  - `finCount`, `natCard_subtype_eq_finCount`: pure-`Nat` subset cardinality evaluator.
  - `checkUniqueBip`, `existsUnique_equiv_of_checkUniqueBip`: iterated unit-propagation validator
    for unique bipartite matchings.
  - `isJoinIrredIcc`, `isMeetIrredIcc`, `checkUniquePairIcc`, `isUniquelyPaired_icc_of_check`,
    `isUniquelyPaired_of_check`: interval and global unique-pairing validators.
  - `DismantleCert`, `checkDismantleCert`, `isCompatiblyDismantlable_icc_of_cert`,
    `isCompatiblyDismantlable_of_cert`: linear-size compatible-dismantling tree validator.

## Source correspondence

- `\label{fig:meet_semi}`: `Fig9`.
- `\label{fig:oct7}`: `Fig10`.
- `\label{fig:not_sublattice}`: `Fig11`, `Fig11.redSublattice`, `Fig11Red`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_08122

section Figures9To12

/-! ### Figure 9: Meet-semidistributive, non-semidistrim lattice (7 elements) -/

/-- Seven-element meet-semidistributive lattice that is not semidistrim and has non-bijective
rowmotion. -/
@[ext]
structure Fig9 where
  /-- Underlying `Fin 7` index. -/
  val : Fin 7
  deriving DecidableEq

namespace Fig9

/-- Hasse cover edges of `Fig9`. -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5), (3, 6), (4, 6), (5, 6)]
/-- Precomputed row-bitmask table of the partial order on `Fig9`. -/
def rows : Array ℕ := #[127, 90, 116, 72, 80, 96, 64]
/-- Boolean partial-order lookup on `Fin 7` for `Fig9`. -/
def leBool (i j : Fin 7) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig9` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 7 leBool 0 6 = true := rfl
/-- Certificate that `Fig9.edges` matches the cover relation of `Fig9`. -/
theorem hasse : matchesHasseEdges 7 leBool edges = true := rfl
/-- Equivalence between `Fig9` and `Fin 7`. -/
def equivFin : Fig9 ≃ Fin 7 := ⟨Fig9.val, Fig9.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig9 k := ⟨⟨Fin.ofNat 7 k⟩⟩
instance : Fintype Fig9 := Fintype.ofEquiv (Fin 7) equivFin.symm
instance : Lattice Fig9 := latticeOfEquiv equivFin leBool 0 6 valid
instance : BoundedOrder Fig9 := boundedOrderOfEquiv equivFin leBool 0 6 valid
instance : DecidableRel (· ≤ · : Fig9 → Fig9 → Prop) := decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig9 → Fig9 → Prop) := decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig9 → Fig9 → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Atom $d$ of `Fig9`. -/
def d : Fig9 := 1
/-- Atom $e$ of `Fig9`. -/
def e : Fig9 := 2
/-- Coatom $a$ of `Fig9`. -/
def a : Fig9 := 3
/-- Coatom $b$ of `Fig9`. -/
def b : Fig9 := 4
/-- Coatom $c$ of `Fig9`. -/
def c : Fig9 := 5

/-- Characterization of `≤` on `Fig9` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig9) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig9`. -/
theorem covBy_iff (x y : Fig9) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 6 edges valid hasse x y
/-- `Fig9` has 9 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig9 × Fig9 => p.1 ⋖ p.2).card = 9 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig9` has 7 elements. -/
theorem card : Fintype.card Fig9 = 7 := by decide

end Fig9

/-! ### Figure 10: Non-semidistrim lattice with unequal pop-stack image sizes (6 elements) -/

/-- Six-element non-semidistrim lattice with $|\mathsf{Pop}^\downarrow(L)| = 2$ and
$|\mathsf{Pop}^\uparrow(L)| = 1$. -/
@[ext]
structure Fig10 where
  /-- Underlying `Fin 6` index. -/
  val : Fin 6
  deriving DecidableEq

namespace Fig10

/-- Hasse cover edges of `Fig10`. -/
def edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (3, 5), (4, 5)]
/-- Precomputed row-bitmask table of the partial order on `Fig10`. -/
def rows : Array ℕ := #[63, 58, 36, 40, 48, 32]
/-- Boolean partial-order lookup on `Fin 6` for `Fig10`. -/
def leBool (i j : Fin 6) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig10` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 6 leBool 0 5 = true := rfl
/-- Certificate that `Fig10.edges` matches the cover relation of `Fig10`. -/
theorem hasse : matchesHasseEdges 6 leBool edges = true := rfl
/-- Equivalence between `Fig10` and `Fin 6`. -/
def equivFin : Fig10 ≃ Fin 6 := ⟨Fig10.val, Fig10.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig10 k := ⟨⟨Fin.ofNat 6 k⟩⟩
instance : Fintype Fig10 := Fintype.ofEquiv (Fin 6) equivFin.symm
instance : Lattice Fig10 := latticeOfEquiv equivFin leBool 0 5 valid
instance : BoundedOrder Fig10 := boundedOrderOfEquiv equivFin leBool 0 5 valid
instance : DecidableRel (· ≤ · : Fig10 → Fig10 → Prop) := decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig10 → Fig10 → Prop) := decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig10 → Fig10 → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Atom $d$ of `Fig10`. -/
def d : Fig10 := 1
/-- Coatom $a$ of `Fig10`. -/
def a : Fig10 := 2
/-- Coatom $b$ of `Fig10`. -/
def b : Fig10 := 3
/-- Coatom $c$ of `Fig10`. -/
def c : Fig10 := 4

/-- Characterization of `≤` on `Fig10` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig10) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig10`. -/
theorem covBy_iff (x y : Fig10) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 5 edges valid hasse x y
/-- `Fig10` has 7 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig10 × Fig10 => p.1 ⋖ p.2).card = 7 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig10` has 6 elements. -/
theorem card : Fintype.card Fig10 = 6 := by decide

end Fig10

/-! ### Figure 11: Trim lattice with a non-trim, non-semidistrim sublattice (11 elements) -/

/-- Eleven-element trim lattice containing a seven-element sublattice that is neither trim nor
semidistributive. -/
@[ext]
structure Fig11 where
  /-- Underlying `Fin 11` index (representing vertices $1, \dots, 11$ shifted by $-1$). -/
  val : Fin 11
  deriving DecidableEq

namespace Fig11

/-- Hasse cover edges of `Fig11` (with 1-based vertex labels $1, \dots, 11$ shifted to `0..10`). -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 8), (2, 4), (2, 7), (3, 5), (3, 6),
   (4, 10), (5, 7), (5, 8), (6, 9), (7, 10), (8, 9), (9, 10)]
/-- Precomputed row-bitmask table of the partial order on `Fig11`. -/
def rows : Array ℕ := #[2047, 1810, 1172, 2024, 1040, 1952, 1600, 1152, 1792, 1536, 1024]
/-- Boolean partial-order lookup on `Fin 11` for `Fig11`. -/
def leBool (i j : Fin 11) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig11` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 11 leBool 0 10 = true := rfl
/-- Certificate that `Fig11.edges` matches the cover relation of `Fig11`. -/
theorem hasse : matchesHasseEdges 11 leBool edges = true := rfl
/-- Equivalence between `Fig11` and `Fin 11`. -/
def equivFin : Fig11 ≃ Fin 11 := ⟨Fig11.val, Fig11.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig11 k := ⟨⟨Fin.ofNat 11 k⟩⟩
instance : Fintype Fig11 := Fintype.ofEquiv (Fin 11) equivFin.symm
instance : Lattice Fig11 := latticeOfEquiv equivFin leBool 0 10 valid
instance : BoundedOrder Fig11 := boundedOrderOfEquiv equivFin leBool 0 10 valid
instance : DecidableRel (· ≤ · : Fig11 → Fig11 → Prop) := decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig11 → Fig11 → Prop) := decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig11 → Fig11 → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Seven-element sublattice carrier $\{1, 3, 4, 5, 7, 8, 11\}$ (shifted to `0..10`) of `Fig11`. -/
def redFinset : Finset Fig11 := {0, 2, 3, 4, 6, 7, 10}

/-- Seven-element sublattice of `Fig11` that is neither trim nor semidistributive. -/
def redSublattice : Sublattice Fig11 where
  carrier := redFinset
  supClosed' := by
    intro a ha b hb
    change a ⊔ b ∈ redFinset
    have hAll : ∀ x ∈ redFinset, ∀ y ∈ redFinset, x ⊔ y ∈ redFinset := by decide
    exact hAll a ha b hb
  infClosed' := by
    intro a ha b hb
    change a ⊓ b ∈ redFinset
    have hAll : ∀ x ∈ redFinset, ∀ y ∈ redFinset, x ⊓ y ∈ redFinset := by decide
    exact hAll a ha b hb

instance : DecidablePred (· ∈ redSublattice) :=
  fun x => inferInstanceAs (Decidable (x ∈ redFinset))

instance : Fintype redSublattice :=
  Subtype.fintype (· ∈ redSublattice)

instance : BoundedOrder redSublattice where
  top := ⟨10, by decide⟩
  le_top x := le_top (a := x.1)
  bot := ⟨0, by decide⟩
  bot_le x := bot_le (a := x.1)

/-- Characterization of `≤` on `Fig11` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig11) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig11`. -/
theorem covBy_iff (x y : Fig11) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 10 edges valid hasse x y
/-- `Fig11` has 16 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig11 × Fig11 => p.1 ⋖ p.2).card = 16 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig11` has 11 elements. -/
theorem card : Fintype.card Fig11 = 11 := by decide

end Fig11

/-- Validated `Fin 7` table model of `Fig11.redSublattice`. -/
@[ext]
structure Fig11Red where
  /-- Underlying `Fin 7` index corresponding to `![0, 2, 3, 4, 6, 7, 10]` in `Fig11`. -/
  val : Fin 7
  deriving DecidableEq

namespace Fig11Red

/-- Increasing index map from `Fin 7` into `Fin 11` enumerating `Fig11.redFinset`. -/
def embedIdx : Fin 7 → Fin 11 := ![0, 2, 3, 4, 6, 7, 10]
/-- Boolean order lookup on `Fig11Red`. -/
def leBool (i j : Fin 7) : Bool := Fig11.leBool (embedIdx i) (embedIdx j)
/-- Certificate that `Fig11Red` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 7 leBool 0 6 = true := rfl
/-- Equivalence between `Fig11Red` and `Fin 7`. -/
def equivFin : Fig11Red ≃ Fin 7 := ⟨Fig11Red.val, Fig11Red.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig11Red k := ⟨⟨Fin.ofNat 7 k⟩⟩
instance : Fintype Fig11Red := Fintype.ofEquiv (Fin 7) equivFin.symm
instance : Lattice Fig11Red := latticeOfEquiv equivFin leBool 0 6 valid
instance : BoundedOrder Fig11Red := boundedOrderOfEquiv equivFin leBool 0 6 valid
instance : DecidableRel (· ≤ · : Fig11Red → Fig11Red → Prop) :=
  decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig11Red → Fig11Red → Prop) :=
  decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig11Red → Fig11Red → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Characterization of `≤` on `Fig11Red` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig11Red) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl

/-- Order isomorphism between `Fig11.redSublattice` and `Fig11Red`. -/
def orderIsoSublattice : Fig11.redSublattice ≃o Fig11Red where
  toFun x := ⟨finFind 7 (fun i => embedIdx i == x.1.val) 0⟩
  invFun i := ⟨⟨embedIdx i.val⟩, by
    have hAll : ∀ k : Fin 7, (⟨embedIdx k⟩ : Fig11) ∈ Fig11.redFinset := by decide
    exact hAll i.val⟩
  left_inv x := by
    apply Subtype.ext
    have hAll : ∀ y ∈ Fig11.redFinset,
        (⟨embedIdx (finFind 7 (fun i => embedIdx i == y.val) 0)⟩ : Fig11) = y := by decide
    exact hAll x.1 x.2
  right_inv i := by
    ext1
    have hAll : ∀ k : Fin 7, finFind 7 (fun j => embedIdx j == embedIdx k) 0 = k := by decide
    exact hAll i.val
  map_rel_iff' {x y} := by
    have hAll : ∀ a ∈ Fig11.redFinset, ∀ b ∈ Fig11.redFinset,
        (leBool (finFind 7 (fun i => embedIdx i == a.val) 0)
          (finFind 7 (fun i => embedIdx i == b.val) 0) = true ↔ a ≤ b) := by decide
    exact hAll x.1 x.2 y.1 y.2

end Fig11Red

end Figures9To12

/-! ### Computable Validators for Validated Finite Lattice Tables -/

section TableValidators

/-- Recursive helper counting indices `< k` satisfying `p`. -/
def finCountAux (n : ℕ) (p : Fin n → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => finCountAux n p k + if h : k < n then (if p ⟨k, h⟩ then 1 else 0) else 0

/-- Pure-`Nat` count of indices `i : Fin n` with `p i = true`. -/
def finCount (n : ℕ) (p : Fin n → Bool) : ℕ :=
  finCountAux n p n

private lemma card_filter_lt_eq_finCountAux (n : ℕ) (p : Fin n → Bool) :
    ∀ k ≤ n, (Finset.univ.filter fun i : Fin n => i.1 < k ∧ p i = true).card = finCountAux n p k
  | 0, _ => by simp [finCountAux]
  | k + 1, hk1 => by
    have hk : k < n := hk1
    have ih := card_filter_lt_eq_finCountAux n p k (Nat.le_of_lt hk)
    simp only [finCountAux, hk, ↓reduceDIte, ← ih]
    cases hp : p ⟨k, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff_lt_or_eq]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_right fun heq => ?_, h2⟩,
        fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩⟩
      have hi : i = ⟨k, hk⟩ := Fin.ext heq
      subst hi; rw [hp] at h2; exact absurd h2 (by decide)
    · simp only [↓reduceIte]
      have hIns : (Finset.univ.filter fun i : Fin n => i.1 < k + 1 ∧ p i = true) =
          insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => i.1 < k ∧ p i = true) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
        refine ⟨fun ⟨h1, h2⟩ => h1.elim (fun hlt => Or.inr ⟨hlt, h2⟩) Or.inl, fun h => ?_⟩
        rcases h with heq | ⟨hlt, h2⟩
        · have hi : i = ⟨k, hk⟩ := Fin.ext heq
          exact ⟨Or.inr heq, hi ▸ hp⟩
        · exact ⟨Or.inl hlt, h2⟩
      rw [hIns, Finset.card_insert_of_notMem (by simp)]

/-- Evaluates `Nat.card {x : α // P x}` via `finCount n p` along `e : α ≃ Fin n`. -/
theorem natCard_subtype_eq_finCount {α : Type*} {n : ℕ} (e : α ≃ Fin n)
    {P : α → Prop} {p : Fin n → Bool} (hp : ∀ x : α, P x ↔ p (e x) = true) :
    Nat.card {x : α // P x} = finCount n p := by
  classical
  let eqv : {x : α // P x} ≃ {i : Fin n // i ∈ Finset.univ.filter fun i => p i = true} :=
    { toFun := fun x => ⟨e x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp x.1).mp x.2⟩⟩
      invFun := fun i => ⟨e.symm i.1,
        (hp (e.symm i.1)).mpr (by simpa [e.apply_symm_apply] using (Finset.mem_filter.mp i.2).2)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun i => Subtype.ext (e.apply_symm_apply i.1) }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  have h := card_filter_lt_eq_finCountAux n p n le_rfl
  unfold finCount
  rw [← h]
  congr 1
  ext i
  simp

/-- Strictly evaluates `p` across `0..k-1` into a concrete `List Bool` accumulator. -/
def cacheBoolsAux {n : ℕ} (p : Fin n → Bool) : (k : ℕ) → k ≤ n → List Bool → List Bool
  | 0, _, acc => acc
  | m + 1, hk, acc =>
    match p ⟨m, Nat.lt_of_succ_le hk⟩ with
    | true => cacheBoolsAux p m (Nat.le_of_succ_le hk) (true :: acc)
    | false => cacheBoolsAux p m (Nat.le_of_succ_le hk) (false :: acc)

/-- Strictly evaluates `p : Fin n → Bool` into a ground `List Bool` of length `n`. -/
def cacheBools (n : ℕ) (p : Fin n → Bool) : List Bool :=
  cacheBoolsAux p n le_rfl []

private lemma cacheBoolsAux_getD {n : ℕ} (p : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : List Bool) (i : Fin n),
      (cacheBoolsAux p k hk acc).getD i.1 false =
        if h : i.1 < k then p ⟨i.1, Nat.lt_of_lt_of_le h hk⟩ else acc.getD (i.1 - k) false
  | 0, _, _, _ => by simp [cacheBoolsAux]
  | m + 1, hk, acc, i => by
    unfold cacheBoolsAux
    cases hp : p ⟨m, Nat.lt_of_succ_le hk⟩ <;>
      (simp only [cacheBoolsAux_getD]; by_cases hlt : i.1 < m)
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · by_cases heq : i.1 = m
      · subst heq; simp [hp]
      · have hgt : ¬ i.1 < m + 1 := fun h =>
          heq (Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.not_lt.mp hlt))
        have hsub : i.1 - m = (i.1 - (m + 1)) + 1 := by omega
        simp [hlt, hgt, hsub]
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · by_cases heq : i.1 = m
      · subst heq; simp [hp]
      · have hgt : ¬ i.1 < m + 1 := fun h =>
          heq (Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.not_lt.mp hlt))
        have hsub : i.1 - m = (i.1 - (m + 1)) + 1 := by omega
        simp [hlt, hgt, hsub]

private lemma cacheBools_getD {n : ℕ} (p : Fin n → Bool) (i : Fin n) :
    (cacheBools n p).getD i.1 false = p i := by
  rw [cacheBools, cacheBoolsAux_getD]; simp [i.2]

/-- Total `Fin n` index lookup from an `Array ℕ` with identity fallback. -/
def mapIdx {n : ℕ} (arr : Array ℕ) (i : Fin n) : Fin n :=
  if h : arr.getD i.1 0 < n then ⟨arr.getD i.1 0, h⟩ else i

/-- One round of memoized row/column unit propagation for `(fwd, rev)`. -/
def bipPropStep (n : ℕ) (domL codL : List Bool) (relB : Fin n → Fin n → Bool)
    (fwd rev : Array ℕ) (st : List Bool × List Bool) : List Bool × List Bool :=
  (cacheBools n fun i => st.1.getD i.1 false ||
      (domL.getD i.1 false && st.2.getD (mapIdx fwd i).1 false) ||
      (domL.getD i.1 false && finAll n fun j =>
        !(codL.getD j.1 false && !(st.2.getD j.1 false) && relB i j) || (j == mapIdx fwd i)),
   cacheBools n fun j => st.2.getD j.1 false ||
      (codL.getD j.1 false && st.1.getD (mapIdx rev j).1 false) ||
      (codL.getD j.1 false && finAll n fun i =>
        !(domL.getD i.1 false && !(st.1.getD i.1 false) && relB i j) || (i == mapIdx rev j)))

/-- Iterated memoized unit propagation for `steps` rounds starting from `([], [])`. -/
def bipPropIter (n : ℕ) (domL codL : List Bool) (relB : Fin n → Fin n → Bool)
    (fwd rev : Array ℕ) : ℕ → List Bool × List Bool
  | 0 => ([], [])
  | k + 1 => bipPropStep n domL codL relB fwd rev (bipPropIter n domL codL relB fwd rev k)

/-- Boolean validator certifying that `(fwd, rev)` defines the unique bijection between `domB` and
`codB` satisfying `relB`. -/
def checkUniqueBip (n : ℕ) (domB codB : Fin n → Bool) (relB : Fin n → Fin n → Bool)
    (fwd rev : Array ℕ) (steps : ℕ) : Bool :=
  let domL := cacheBools n domB
  let codL := cacheBools n codB
  finAll n (fun i => !(domL.getD i.1 false) ||
    (codL.getD (mapIdx fwd i).1 false && (mapIdx rev (mapIdx fwd i) == i) &&
      relB i (mapIdx fwd i))) &&
  finAll n (fun j => !(codL.getD j.1 false) ||
    (domL.getD (mapIdx rev j).1 false && (mapIdx fwd (mapIdx rev j) == j))) &&
  finAll n (fun i => !(domL.getD i.1 false) ||
    (bipPropIter n domL codL relB fwd rev steps).1.getD i.1 false)

/-- Soundness of `checkUniqueBip`: produces the unique equivalence `{x // P x} ≃ {y // Q y}`
satisfying `R`, together with explicit forward and inverse index formulas. -/
theorem existsUnique_equiv_of_checkUniqueBip {α : Type*} {n : ℕ} (e : α ≃ Fin n)
    {P Q : α → Prop} {R : {x : α // P x} → {y : α // Q y} → Prop}
    {domB codB : Fin n → Bool} {relB : Fin n → Fin n → Bool} {fwd rev : Array ℕ} {steps : ℕ}
    (hP : ∀ x, P x ↔ domB (e x) = true) (hQ : ∀ y, Q y ↔ codB (e y) = true)
    (hR : ∀ x y, R x y ↔ relB (e x.1) (e y.1) = true)
    (hCheck : checkUniqueBip n domB codB relB fwd rev steps = true) :
    ∃ κ : {x : α // P x} ≃ {y : α // Q y},
      (∀ x, R x (κ x)) ∧
      (∀ x, e (κ x).1 = mapIdx fwd (e x.1)) ∧
      (∀ y, e (κ.symm y).1 = mapIdx rev (e y.1)) ∧
      (∀ lam : {x : α // P x} ≃ {y : α // Q y}, (∀ x, R x (lam x)) → lam = κ) := by
  let domL := cacheBools n domB
  let codL := cacheBools n codB
  simp only [checkUniqueBip, Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, cacheBools_getD] at hCheck
  obtain ⟨⟨hFwd, hRev⟩, hDone⟩ := hCheck
  have hFwd' : ∀ i, domB i = true →
      codB (mapIdx fwd i) = true ∧ mapIdx rev (mapIdx fwd i) = i ∧
        relB i (mapIdx fwd i) = true := fun i hi => by
    have h := (hFwd i).resolve_left (by simp [hi])
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hRev' : ∀ j, codB j = true →
      domB (mapIdx rev j) = true ∧ mapIdx fwd (mapIdx rev j) = j :=
    fun j hj => (hRev j).resolve_left (by simp [hj])
  let κ : {x : α // P x} ≃ {y : α // Q y} :=
    { toFun := fun x => ⟨e.symm (mapIdx fwd (e x.1)),
        (hQ _).mpr (by rw [e.apply_symm_apply]; exact (hFwd' _ ((hP x.1).mp x.2)).1)⟩
      invFun := fun y => ⟨e.symm (mapIdx rev (e y.1)),
        (hP _).mpr (by rw [e.apply_symm_apply]; exact (hRev' _ ((hQ y.1).mp y.2)).1)⟩
      left_inv := fun x => Subtype.ext (by
        dsimp only
        rw [e.apply_symm_apply, (hFwd' _ ((hP x.1).mp x.2)).2.1, e.symm_apply_apply])
      right_inv := fun y => Subtype.ext (by
        dsimp only
        rw [e.apply_symm_apply, (hRev' _ ((hQ y.1).mp y.2)).2, e.symm_apply_apply]) }
  refine ⟨κ, fun x => ?_, fun x => e.apply_symm_apply _, fun y => e.apply_symm_apply _,
    fun lam hlam => ?_⟩
  · rw [hR]
    change relB (e x.1) (e (e.symm (mapIdx fwd (e x.1)))) = true
    rw [e.apply_symm_apply]
    exact (hFwd' _ ((hP x.1).mp x.2)).2.2
  · have hInv : ∀ k : ℕ,
        (∀ x : {x // P x},
          (bipPropIter n domL codL relB fwd rev k).1.getD (e x.1).1 false = true →
          lam x = κ x) ∧
        (∀ y : {y // Q y},
          (bipPropIter n domL codL relB fwd rev k).2.getD (e y.1).1 false = true →
          lam.symm y = κ.symm y) := by
      intro k
      induction k with
      | zero => simp [bipPropIter]
      | succ k ih =>
        obtain ⟨ihD, ihC⟩ := ih
        refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · simp only [bipPropIter, bipPropStep, cacheBools_getD, domL, codL, Bool.or_eq_true,
            Bool.and_eq_true, finAll_eq_true, Bool.not_eq_true', beq_iff_eq] at hx
          rcases hx with (hx0 | ⟨_, hstC⟩) | ⟨_, hall⟩
          · exact ihD x hx0
          · have hstC' :
              (bipPropIter n domL codL relB fwd rev k).2.getD (e (κ x).1).1 false = true := by
              change (bipPropIter n domL codL relB fwd rev k).2.getD
                (e (e.symm (mapIdx fwd (e x.1)))).1 false = true
              rwa [e.apply_symm_apply]
            have hsymm := (ihC (κ x) hstC').trans (κ.symm_apply_apply x)
            exact (lam.symm_apply_eq.mp hsymm).symm
          · set y := lam x
            have hRy : relB (e x.1) (e y.1) = true := (hR x y).mp (hlam x)
            have hCy : codB (e y.1) = true := (hQ y.1).mp y.2
            cases hst : (bipPropIter n domL codL relB fwd rev k).2.getD (e y.1).1 false
            · rcases hall (e y.1) with hbad | heq
              · rw [hCy, hst, hRy] at hbad; exact absurd hbad (by decide)
              · apply Subtype.ext
                apply e.injective
                change e y.1 = e (e.symm (mapIdx fwd (e x.1)))
                rw [e.apply_symm_apply, heq]
            · have hsymm := ihC y hst
              have hx_eq : x = κ.symm y := (lam.symm_apply_apply x).symm.trans hsymm
              rw [hx_eq, κ.apply_symm_apply]
        · simp only [bipPropIter, bipPropStep, cacheBools_getD, domL, codL, Bool.or_eq_true,
            Bool.and_eq_true, finAll_eq_true, Bool.not_eq_true', beq_iff_eq] at hy
          rcases hy with (hy0 | ⟨_, hstD⟩) | ⟨_, hall⟩
          · exact ihC y hy0
          · have hstD' :
              (bipPropIter n domL codL relB fwd rev k).1.getD (e (κ.symm y).1).1 false = true := by
              change (bipPropIter n domL codL relB fwd rev k).1.getD
                (e (e.symm (mapIdx rev (e y.1)))).1 false = true
              rwa [e.apply_symm_apply]
            have hfwd := (ihD (κ.symm y) hstD').trans (κ.apply_symm_apply y)
            exact lam.symm_apply_eq.mpr hfwd.symm
          · set x := lam.symm y
            have hlam_x : lam x = y := lam.apply_symm_apply y
            have hRx : relB (e x.1) (e y.1) = true := (hR x y).mp (hlam_x ▸ hlam x)
            have hDx : domB (e x.1) = true := (hP x.1).mp x.2
            cases hst : (bipPropIter n domL codL relB fwd rev k).1.getD (e x.1).1 false
            · rcases hall (e x.1) with hbad | heq
              · rw [hDx, hst, hRx] at hbad; exact absurd hbad (by decide)
              · apply Subtype.ext
                apply e.injective
                change e x.1 = e (e.symm (mapIdx rev (e y.1)))
                rw [e.apply_symm_apply, heq]
            · have hfwd_eq := ihD x hst
              have hy_eq : y = κ x := hlam_x.symm.trans hfwd_eq
              rw [hy_eq, κ.symm_apply_apply]
    apply Equiv.ext
    intro x
    exact (hInv steps).1 x ((hDone (e x.1)).resolve_left (by simp [(hP x.1).mp x.2]))

/-- Derive `e.symm bot = ⊥` from `hValid` and `hLE`. -/
theorem table_symm_bot {α : Type*} [Lattice α] [BoundedOrder α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) :
    e.symm bot = (⊥ : α) :=
  le_antisymm ((hLE _ _).mpr (by rw [e.apply_symm_apply]; exact table_bot_le hValid _)) bot_le

/-- Derive `e.symm top = ⊤` from `hValid` and `hLE`. -/
theorem table_symm_top {α : Type*} [Lattice α] [BoundedOrder α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) :
    e.symm top = (⊤ : α) :=
  le_antisymm le_top ((hLE _ _).mpr (by rw [e.apply_symm_apply]; exact table_le_top hValid _))

/-- Derive `e (x ⊔ y) = tableSup n le top (e x) (e y)` from `hValid` and `hLE`. -/
theorem table_e_sup {α : Type*} [Lattice α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) (x y : α) :
    e (x ⊔ y) = tableSup n le top (e x) (e y) := by
  have hs := table_sup_spec hValid (e x) (e y)
  rw [isJoinBound_def] at hs
  simp only [Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
  let u := e.symm (tableSup n le top (e x) (e y))
  have hxu : x ≤ u := (hLE x u).mpr (by simpa [u, e.apply_symm_apply] using hs.1.1)
  have hyu : y ≤ u := (hLE y u).mpr (by simpa [u, e.apply_symm_apply] using hs.1.2)
  have hle : u ≤ x ⊔ y := by
    rw [hLE u (x ⊔ y)]
    have h1 : le (e x) (e (x ⊔ y)) = true := (hLE x (x ⊔ y)).mp le_sup_left
    have h2 : le (e y) (e (x ⊔ y)) = true := (hLE y (x ⊔ y)).mp le_sup_right
    have hres := (hs.2 (e (x ⊔ y))).resolve_left (by simp [h1, h2])
    simpa [u, e.apply_symm_apply] using hres
  have heq : x ⊔ y = u := le_antisymm (sup_le hxu hyu) hle
  rw [heq]; exact e.apply_symm_apply _

/-- Derive `e (x ⊓ y) = tableInf n le bot (e x) (e y)` from `hValid` and `hLE`. -/
theorem table_e_inf {α : Type*} [Lattice α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) (x y : α) :
    e (x ⊓ y) = tableInf n le bot (e x) (e y) := by
  have hi := table_inf_spec hValid (e x) (e y)
  rw [isMeetBound_def] at hi
  simp only [Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi
  let l := e.symm (tableInf n le bot (e x) (e y))
  have hlx : l ≤ x := (hLE l x).mpr (by simpa [l, e.apply_symm_apply] using hi.1.1)
  have hly : l ≤ y := (hLE l y).mpr (by simpa [l, e.apply_symm_apply] using hi.1.2)
  have hge : x ⊓ y ≤ l := by
    rw [hLE (x ⊓ y) l]
    have h1 : le (e (x ⊓ y)) (e x) = true := (hLE (x ⊓ y) x).mp inf_le_left
    have h2 : le (e (x ⊓ y)) (e y) = true := (hLE (x ⊓ y) y).mp inf_le_right
    have hres := (hi.2 (e (x ⊓ y))).resolve_left (by simp [h1, h2])
    simpa [l, e.apply_symm_apply] using hres
  have heq : x ⊓ y = l := le_antisymm hge (le_inf hlx hly)
  rw [heq]; exact e.apply_symm_apply _

/-- Derive `x ⋖ y ↔ isCovBy n le (e x) (e y) = true` from `hLE`. -/
theorem table_covBy_iff {α : Type*} [Lattice α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    (x y : α) : x ⋖ y ↔ isCovBy n le (e x) (e y) = true := by
  have hLT : ∀ u v : α, u < v ↔ le (e u) (e v) = true ∧ le (e v) (e u) = false := fun u v => by
    rw [lt_iff_le_not_ge, hLE, hLE, Bool.eq_false_iff]
  rw [isCovBy_def]
  simp only [CovBy, hLT, Bool.and_eq_true, Bool.not_eq_true', finAll_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, hw⟩
    refine ⟨⟨h1, h2⟩, fun k => Bool.eq_false_iff.mpr fun hk => ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact hw (c := e.symm k) (by simpa [e.apply_symm_apply] using ⟨hk.1.1.1, hk.1.1.2⟩)
      (by simpa [e.apply_symm_apply] using ⟨hk.1.2, hk.2⟩)
  · rintro ⟨⟨h1, h2⟩, hk⟩
    refine ⟨⟨h1, h2⟩, fun z hxz hzy => ?_⟩
    have hbad := hk (e z)
    rw [hxz.1, hxz.2, hzy.1, hzy.2] at hbad
    exact absurd hbad (by decide)

/-- Boolean membership in the closed interval `[a, b]` of `(Fin n, le)`. -/
def inIccB {n : ℕ} (le : Fin n → Fin n → Bool) (a b x : Fin n) : Bool :=
  le a x && le x b

theorem mem_icc_iff_inIccB {α : Type*} [Preorder α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    (a b : Fin n) (x : α) :
    x ∈ Set.Icc (e.symm a) (e.symm b) ↔ inIccB le a b (e x) = true := by
  simp only [Set.mem_Icc, hLE, e.apply_symm_apply, inIccB, Bool.and_eq_true]

/-- Boolean join-irreducibility test on the interval `[a, b]`. -/
def isJoinIrredIcc (n : ℕ) (le : Fin n → Fin n → Bool) (a b x : Fin n) : Bool :=
  inIccB le a b x &&
  finAny n fun y => inIccB le a b y && isCovBy n le y x &&
    finAll n fun z => !(inIccB le a b z && isCovBy n le z x) || (z == y)

theorem inIccB_of_isJoinIrredIcc {n : ℕ} {le : Fin n → Fin n → Bool} {a b x : Fin n}
    (h : isJoinIrredIcc n le a b x = true) : inIccB le a b x = true :=
  (Bool.and_eq_true _ _).mp h |>.1

/-- Boolean meet-irreducibility test on the interval `[a, b]`. -/
def isMeetIrredIcc (n : ℕ) (le : Fin n → Fin n → Bool) (a b x : Fin n) : Bool :=
  inIccB le a b x &&
  finAny n fun y => inIccB le a b y && isCovBy n le x y &&
    finAll n fun z => !(inIccB le a b z && isCovBy n le x z) || (z == y)

theorem inIccB_of_isMeetIrredIcc {n : ℕ} {le : Fin n → Fin n → Bool} {a b x : Fin n}
    (h : isMeetIrredIcc n le a b x = true) : inIccB le a b x = true :=
  (Bool.and_eq_true _ _).mp h |>.1

/-- Unique lower cover `j_*` of a join-irreducible `j` in `[a, b]`. -/
def jPredIcc (n : ℕ) (le : Fin n → Fin n → Bool) (a b j : Fin n) : Fin n :=
  finFind n (fun y => inIccB le a b y && isCovBy n le y j) a

/-- Unique upper cover `m^*` of a meet-irreducible `m` in `[a, b]`. -/
def mSuccIcc (n : ℕ) (le : Fin n → Fin n → Bool) (a b m : Fin n) : Fin n :=
  finFind n (fun y => inIccB le a b y && isCovBy n le m y) b

/-- Boolean test for `(j, m)` being a mutual pairing candidate on `[a, b]`. -/
def isPairRelIcc (n : ℕ) (le : Fin n → Fin n → Bool) (_bot _top a b j m : Fin n) : Bool :=
  let jp := jPredIcc n le a b j
  let ms := mSuccIcc n le a b m
  le jp m && !(le j m) && le j ms &&
  finAll n (fun w => !(inIccB le a b w && le m w && !(w == m)) || le j w) &&
  finAll n (fun w => !(inIccB le a b w && le w j && !(w == j)) || le w m)

/-- Boolean unique-pairing validator on the closed interval `[a, b]`. -/
def checkUniquePairIcc (n : ℕ) (le : Fin n → Fin n → Bool) (bot top a b : Fin n)
    (fwd rev : Array ℕ) (steps : ℕ) : Bool :=
  le a b &&
  checkUniqueBip n (isJoinIrredIcc n le a b) (isMeetIrredIcc n le a b)
    (isPairRelIcc n le bot top a b) fwd rev steps

theorem supIrred_icc_iff_isJoinIrredIcc {α : Type*} [Lattice α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) (a b : Fin n)
    [Fact (e.symm a ≤ e.symm b)] (x : Set.Icc (e.symm a) (e.symm b)) :
    SupIrred x ↔ isJoinIrredIcc n le a b (e x.1) = true := by
  have hx_icc : inIccB le a b (e x.1) = true := (mem_icc_iff_inIccB e le hLE a b x.1).mp x.2
  rw [Order.supIrred_iff_existsUnique_lowerCovBy]
  simp only [isJoinIrredIcc, hx_icc, Bool.true_and, finAny_eq_true, Bool.and_eq_true,
    finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨y, hyx, huniq⟩
    refine ⟨e y.1, ⟨(mem_icc_iff_inIccB e le hLE a b y.1).mp y.2,
      (table_covBy_iff e le hLE y.1 x.1).mp (icc_covBy_iff.mp hyx)⟩, fun z => ?_⟩
    by_cases hz : inIccB le a b z = true ∧ isCovBy n le z (e x.1) = true
    · right
      let z' : Set.Icc (e.symm a) (e.symm b) := ⟨e.symm z,
        (mem_icc_iff_inIccB e le hLE a b (e.symm z)).mpr
          (by simpa [e.apply_symm_apply] using hz.1)⟩
      have hcov_z : z' ⋖ x := icc_covBy_iff.mpr
        ((table_covBy_iff e le hLE z'.1 x.1).mpr (by simpa [z', e.apply_symm_apply] using hz.2))
      simpa [z', e.apply_symm_apply] using congrArg (fun w => e w.1) (huniq z' hcov_z)
    · left
      exact Bool.eq_false_iff.mpr fun h => hz ⟨by simp_all, by simp_all⟩
  · rintro ⟨yi, ⟨hy_icc, hy_cov⟩, huniq⟩
    let y : Set.Icc (e.symm a) (e.symm b) := ⟨e.symm yi,
      (mem_icc_iff_inIccB e le hLE a b (e.symm yi)).mpr
        (by simpa [e.apply_symm_apply] using hy_icc)⟩
    have hyx : y ⋖ x := icc_covBy_iff.mpr
      ((table_covBy_iff e le hLE y.1 x.1).mpr (by simpa [y, e.apply_symm_apply] using hy_cov))
    refine ⟨y, hyx, fun z hzx => Subtype.ext (e.injective ?_)⟩
    have hz_icc := (mem_icc_iff_inIccB e le hLE a b z.1).mp z.2
    have hz_cov := (table_covBy_iff e le hLE z.1 x.1).mp (icc_covBy_iff.mp hzx)
    rcases huniq (e z.1) with hbad | heq
    · rw [hz_icc, hz_cov] at hbad; exact absurd hbad (by decide)
    · simpa [y, e.apply_symm_apply] using heq

theorem infIrred_icc_iff_isMeetIrredIcc {α : Type*} [Lattice α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) (a b : Fin n)
    [Fact (e.symm a ≤ e.symm b)] (x : Set.Icc (e.symm a) (e.symm b)) :
    InfIrred x ↔ isMeetIrredIcc n le a b (e x.1) = true := by
  have hx_icc : inIccB le a b (e x.1) = true := (mem_icc_iff_inIccB e le hLE a b x.1).mp x.2
  rw [Order.infIrred_iff_existsUnique_upperCovBy]
  simp only [isMeetIrredIcc, hx_icc, Bool.true_and, finAny_eq_true, Bool.and_eq_true,
    finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨y, hxy, huniq⟩
    refine ⟨e y.1, ⟨(mem_icc_iff_inIccB e le hLE a b y.1).mp y.2,
      (table_covBy_iff e le hLE x.1 y.1).mp (icc_covBy_iff.mp hxy)⟩, fun z => ?_⟩
    by_cases hz : inIccB le a b z = true ∧ isCovBy n le (e x.1) z = true
    · right
      let z' : Set.Icc (e.symm a) (e.symm b) := ⟨e.symm z,
        (mem_icc_iff_inIccB e le hLE a b (e.symm z)).mpr
          (by simpa [e.apply_symm_apply] using hz.1)⟩
      have hcov_z : x ⋖ z' := icc_covBy_iff.mpr
        ((table_covBy_iff e le hLE x.1 z'.1).mpr (by simpa [z', e.apply_symm_apply] using hz.2))
      simpa [z', e.apply_symm_apply] using congrArg (fun w => e w.1) (huniq z' hcov_z)
    · left
      exact Bool.eq_false_iff.mpr fun h => hz ⟨by simp_all, by simp_all⟩
  · rintro ⟨yi, ⟨hy_icc, hy_cov⟩, huniq⟩
    let y : Set.Icc (e.symm a) (e.symm b) := ⟨e.symm yi,
      (mem_icc_iff_inIccB e le hLE a b (e.symm yi)).mpr
        (by simpa [e.apply_symm_apply] using hy_icc)⟩
    have hxy : x ⋖ y := icc_covBy_iff.mpr
      ((table_covBy_iff e le hLE x.1 y.1).mpr (by simpa [y, e.apply_symm_apply] using hy_cov))
    refine ⟨y, hxy, fun z hxz => Subtype.ext (e.injective ?_)⟩
    have hz_icc := (mem_icc_iff_inIccB e le hLE a b z.1).mp z.2
    have hz_cov := (table_covBy_iff e le hLE x.1 z.1).mp (icc_covBy_iff.mp hxz)
    rcases huniq (e z.1) with hbad | heq
    · rw [hz_icc, hz_cov] at hbad; exact absurd hbad (by decide)
    · simpa [y, e.apply_symm_apply] using heq

private lemma icc_sup_coe_eq {L : Type*} [Lattice L] {u v : L} (x y : Set.Icc u v) :
    ((x ⊔ y : Set.Icc u v) : L) = (x : L) ⊔ (y : L) :=
  le_antisymm
    (Subtype.coe_le_coe.mpr (sup_le (a := x) (b := y) le_sup_left le_sup_right))
    (sup_le (Subtype.coe_le_coe.mpr (le_sup_left (a := x) (b := y)))
      (Subtype.coe_le_coe.mpr (le_sup_right (a := x) (b := y))))

private lemma icc_inf_coe_eq {L : Type*} [Lattice L] {u v : L} (x y : Set.Icc u v) :
    ((x ⊓ y : Set.Icc u v) : L) = (x : L) ⊓ (y : L) :=
  le_antisymm
    (le_inf (Subtype.coe_le_coe.mpr (inf_le_left (a := x) (b := y)))
      (Subtype.coe_le_coe.mpr (inf_le_right (a := x) (b := y))))
    (Subtype.coe_le_coe.mpr (le_inf (a := x) (b := y) inf_le_left inf_le_right))

private lemma jPredIcc_eq {α : Type*} [Lattice α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) (a b : Fin n)
    [Fact (e.symm a ≤ e.symm b)] (j : JoinIrred (Set.Icc (e.symm a) (e.symm b))) :
    e ((Order.supIrredPred (j : Set.Icc (e.symm a) (e.symm b)) :
      Set.Icc (e.symm a) (e.symm b)) : α) = jPredIcc n le a b (e (j : α)) := by
  let y := Order.supIrredPred (j : Set.Icc (e.symm a) (e.symm b))
  have hy_cov : y ⋖ (j : Set.Icc (e.symm a) (e.symm b)) := Order.supIrredPred_covBy j.2
  let p : Fin n → Bool := fun yi => inIccB le a b yi && isCovBy n le yi (e (j : α))
  have hy_p : p (e y.1) = true := by
    simp only [p, Bool.and_eq_true]
    exact ⟨(mem_icc_iff_inIccB e le hLE a b y.1).mp y.2,
      (table_covBy_iff e le hLE y.1 (j : α)).mp (icc_covBy_iff.mp hy_cov)⟩
  have hspec : p (jPredIcc n le a b (e (j : α))) = true := finFind_spec a ⟨e y.1, hy_p⟩
  simp only [p, Bool.and_eq_true] at hspec
  let z : Set.Icc (e.symm a) (e.symm b) := ⟨e.symm (jPredIcc n le a b (e (j : α))),
    (mem_icc_iff_inIccB e le hLE a b _).mpr (by simpa [e.apply_symm_apply] using hspec.1)⟩
  have hz_cov : z ⋖ (j : Set.Icc (e.symm a) (e.symm b)) := icc_covBy_iff.mpr
    ((table_covBy_iff e le hLE z.1 (j : α)).mpr (by simpa [z, e.apply_symm_apply] using hspec.2))
  have hzy : z = y := Order.eq_supIrredPred_of_covBy j.2 hz_cov
  exact (congrArg (fun w => e w.1) hzy).symm.trans (e.apply_symm_apply _)

private lemma mSuccIcc_eq {α : Type*} [Lattice α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) (a b : Fin n)
    [Fact (e.symm a ≤ e.symm b)] (m : MeetIrred (Set.Icc (e.symm a) (e.symm b))) :
    e ((Order.infIrredSucc (m : Set.Icc (e.symm a) (e.symm b)) :
      Set.Icc (e.symm a) (e.symm b)) : α) = mSuccIcc n le a b (e (m : α)) := by
  let y := Order.infIrredSucc (m : Set.Icc (e.symm a) (e.symm b))
  have hy_cov : (m : Set.Icc (e.symm a) (e.symm b)) ⋖ y := Order.covBy_infIrredSucc m.2
  let p : Fin n → Bool := fun yi => inIccB le a b yi && isCovBy n le (e (m : α)) yi
  have hy_p : p (e y.1) = true := by
    simp only [p, Bool.and_eq_true]
    exact ⟨(mem_icc_iff_inIccB e le hLE a b y.1).mp y.2,
      (table_covBy_iff e le hLE (m : α) y.1).mp (icc_covBy_iff.mp hy_cov)⟩
  have hspec : p (mSuccIcc n le a b (e (m : α))) = true := finFind_spec b ⟨e y.1, hy_p⟩
  simp only [p, Bool.and_eq_true] at hspec
  let z : Set.Icc (e.symm a) (e.symm b) := ⟨e.symm (mSuccIcc n le a b (e (m : α))),
    (mem_icc_iff_inIccB e le hLE a b _).mpr (by simpa [e.apply_symm_apply] using hspec.1)⟩
  have hz_cov : (m : Set.Icc (e.symm a) (e.symm b)) ⋖ z := icc_covBy_iff.mpr
    ((table_covBy_iff e le hLE (m : α) z.1).mpr (by simpa [z, e.apply_symm_apply] using hspec.2))
  have hzy : z = y := Order.eq_infIrredSucc_of_covBy m.2 hz_cov
  exact (congrArg (fun w => e w.1) hzy).symm.trans (e.apply_symm_apply _)

theorem pairRel_icc_iff {α : Type*} [Lattice α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top a b : Fin n)
    (_hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    [Fact (e.symm a ≤ e.symm b)]
    (j : JoinIrred (Set.Icc (e.symm a) (e.symm b)))
    (m : MeetIrred (Set.Icc (e.symm a) (e.symm b))) :
    ((m : Set.Icc (e.symm a) (e.symm b)) ∈ pairedMeetSet j ∧
      (j : Set.Icc (e.symm a) (e.symm b)) ∈ pairedJoinSet m) ↔
    isPairRelIcc n le bot top a b (e (j : α)) (e (m : α)) = true := by
  have hjp := jPredIcc_eq e le hLE a b j
  have hms := mSuccIcc_eq e le hLE a b m
  have hcov_j := Order.supIrredPred_covBy j.2
  have hcov_m := Order.covBy_infIrredSucc m.2
  have hinf_eq : ∀ w : Set.Icc (e.symm a) (e.symm b),
      (j : Set.Icc (e.symm a) (e.symm b)) ⊓ w = Order.supIrredPred j.1 ↔
        Order.supIrredPred j.1 ≤ w ∧ ¬ j.1 ≤ w := fun w =>
    ⟨fun h => ⟨h ▸ inf_le_right, fun hjw => hcov_j.ne (h.symm.trans (inf_eq_left.mpr hjw))⟩,
     fun ⟨h1, h2⟩ => by
       by_contra hne
       exact hcov_j.2 (lt_of_le_of_ne (le_inf hcov_j.le h1) (Ne.symm hne))
         (lt_of_le_of_ne inf_le_left fun h => h2 (inf_eq_left.mp h))⟩
  have hsup_eq : ∀ w : Set.Icc (e.symm a) (e.symm b),
      (m : Set.Icc (e.symm a) (e.symm b)) ⊔ w = Order.infIrredSucc m.1 ↔
        w ≤ Order.infIrredSucc m.1 ∧ ¬ w ≤ m.1 := fun w =>
    ⟨fun h => ⟨h ▸ le_sup_right, fun hwm => hcov_m.ne ((sup_eq_left.mpr hwm).symm.trans h)⟩,
     fun ⟨h1, h2⟩ => by
       by_contra hne
       exact hcov_m.2 (lt_of_le_of_ne le_sup_left fun h => h2 (sup_eq_left.mp h.symm))
         (lt_of_le_of_ne (sup_le hcov_m.le h1) hne)⟩
  simp only [mem_pairedMeetSet_iff, mem_pairedJoinSet_iff, Maximal, Minimal, hinf_eq, hsup_eq,
    isPairRelIcc, ← hjp, ← hms, Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨hjp_m, hnjm⟩, hm_max⟩, ⟨⟨hj_ms, _⟩, hj_min⟩⟩
    refine ⟨⟨⟨⟨(hLE _ _).mp hjp_m, Bool.eq_false_iff.mpr ((hLE _ _).not.mp hnjm)⟩,
      (hLE _ _).mp hj_ms⟩, fun wi => ?_⟩, fun wi => ?_⟩
    · by_cases hw : inIccB le a b wi = true ∧ le (e (m : α)) wi = true ∧ ¬ wi = e (m : α)
      · right
        let w : Set.Icc (e.symm a) (e.symm b) := ⟨e.symm wi,
          (mem_icc_iff_inIccB e le hLE a b _).mpr (by simpa [e.apply_symm_apply] using hw.1)⟩
        have hmw : m.1 ≤ w := (hLE (m : α) w.1).mpr (by simpa [w, e.apply_symm_apply] using hw.2.1)
        by_contra hnotjB
        have hnotj : ¬ j.1 ≤ w := fun hjw =>
          hnotjB (by simpa [w, e.apply_symm_apply] using (hLE (j : α) w.1).mp hjw)
        have heq_wm : w = m.1 := le_antisymm (hm_max ⟨hjp_m.trans hmw, hnotj⟩ hmw) hmw
        exact hw.2.2 (by simpa [w, e.apply_symm_apply] using congrArg (fun u => e u.1) heq_wm)
      · left
        refine Bool.eq_false_iff.mpr fun h => hw ?_
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        refine ⟨h.1.1, h.1.2, fun heq => ?_⟩
        have hself := heq ▸ h.2
        rw [beq_self_eq_true] at hself
        exact absurd hself (by decide)
    · by_cases hw : inIccB le a b wi = true ∧ le wi (e (j : α)) = true ∧ ¬ wi = e (j : α)
      · right
        let w : Set.Icc (e.symm a) (e.symm b) := ⟨e.symm wi,
          (mem_icc_iff_inIccB e le hLE a b _).mpr (by simpa [e.apply_symm_apply] using hw.1)⟩
        have hwj : w ≤ j.1 := (hLE w.1 (j : α)).mpr (by simpa [w, e.apply_symm_apply] using hw.2.1)
        by_contra hnotmB
        have hnotm : ¬ w ≤ m.1 := fun hwm =>
          hnotmB (by simpa [w, e.apply_symm_apply] using (hLE w.1 (m : α)).mp hwm)
        have heq_wj : w = j.1 := le_antisymm hwj (hj_min ⟨hwj.trans hj_ms, hnotm⟩ hwj)
        exact hw.2.2 (by simpa [w, e.apply_symm_apply] using congrArg (fun u => e u.1) heq_wj)
      · left
        refine Bool.eq_false_iff.mpr fun h => hw ?_
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        refine ⟨h.1.1, h.1.2, fun heq => ?_⟩
        have hself := heq ▸ h.2
        rw [beq_self_eq_true] at hself
        exact absurd hself (by decide)
  · rintro ⟨⟨⟨⟨hjp_mB, hnjmB⟩, hj_msB⟩, hm_max⟩, hj_min⟩
    have hnjm : ¬ j.1 ≤ m.1 := (hLE (j : α) (m : α)).not.mpr (Bool.eq_false_iff.mp hnjmB)
    refine ⟨⟨⟨(hLE _ _).mpr hjp_mB, hnjm⟩, fun w ⟨_, hnotj⟩ hmw => ?_⟩,
      ⟨⟨(hLE _ _).mpr hj_msB, hnjm⟩, fun w ⟨_, hnotm⟩ hwj => ?_⟩⟩
    · by_contra hnot
      have hneB : (e w.1 == e (m : α)) = false :=
        Bool.eq_false_iff.mpr fun h => hnot (Subtype.ext (e.injective (beq_iff_eq.mp h))).le
      have hw_icc := (mem_icc_iff_inIccB e le hLE a b w.1).mp w.2
      have hmwB := (hLE (m : α) w.1).mp hmw
      rcases hm_max (e w.1) with hbad | hjwB
      · rw [hw_icc, hmwB, hneB] at hbad; exact absurd hbad (by decide)
      · exact hnotj ((hLE (j : α) w.1).mpr hjwB)
    · by_contra hnot
      have hneB : (e w.1 == e (j : α)) = false :=
        Bool.eq_false_iff.mpr fun h => hnot (Subtype.ext (e.injective (beq_iff_eq.mp h))).symm.le
      have hw_icc := (mem_icc_iff_inIccB e le hLE a b w.1).mp w.2
      have hwjB := (hLE w.1 (j : α)).mp hwj
      rcases hj_min (e w.1) with hbad | hwmB
      · rw [hw_icc, hwjB, hneB] at hbad; exact absurd hbad (by decide)
      · exact hnotm ((hLE w.1 (m : α)).mpr hwmB)

/-- Soundness of `checkUniquePairIcc` on `[e.symm a, e.symm b]`. -/
theorem isUniquelyPaired_icc_of_check {α : Type*} [Lattice α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top a b : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    [Fact (e.symm a ≤ e.symm b)] {fwd rev : Array ℕ} {steps : ℕ}
    (hCheck : checkUniquePairIcc n le bot top a b fwd rev steps = true) :
    ∃ hUP : IsUniquelyPairedLattice (Set.Icc (e.symm a) (e.symm b)),
      (∀ j : JoinIrred (Set.Icc (e.symm a) (e.symm b)),
        e ((uniquePairing hUP j : Set.Icc (e.symm a) (e.symm b)) : α) =
          mapIdx fwd (e (j : α))) ∧
      (∀ m : MeetIrred (Set.Icc (e.symm a) (e.symm b)),
        e (((uniquePairing hUP).symm m : Set.Icc (e.symm a) (e.symm b)) : α) =
          mapIdx rev (e (m : α))) := by
  simp only [checkUniquePairIcc, Bool.and_eq_true] at hCheck
  let I := Set.Icc (e.symm a) (e.symm b)
  let PJ : α → Prop := fun x => ∃ hx : x ∈ I, SupIrred (⟨x, hx⟩ : I)
  let QM : α → Prop := fun y => ∃ hy : y ∈ I, InfIrred (⟨y, hy⟩ : I)
  let eJ : {x : α // PJ x} ≃ JoinIrred I :=
    { toFun := fun x => ⟨⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
      invFun := fun j => ⟨j.1.1, ⟨j.1.2, j.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eM : {y : α // QM y} ≃ MeetIrred I :=
    { toFun := fun y => ⟨⟨y.1, y.2.choose⟩, y.2.choose_spec⟩
      invFun := fun m => ⟨m.1.1, ⟨m.1.2, m.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hPJ : ∀ x : α, PJ x ↔ isJoinIrredIcc n le a b (e x) = true := fun x => by
    constructor
    · rintro ⟨hx, hir⟩
      exact (supIrred_icc_iff_isJoinIrredIcc e le hLE a b ⟨x, hx⟩).mp hir
    · intro hB
      have h_in : inIccB le a b (e x) = true := by
        simp only [isJoinIrredIcc, Bool.and_eq_true] at hB; exact hB.1
      have hx : x ∈ I := (mem_icc_iff_inIccB e le hLE a b x).mpr h_in
      exact ⟨hx, (supIrred_icc_iff_isJoinIrredIcc e le hLE a b ⟨x, hx⟩).mpr hB⟩
  have hQM : ∀ y : α, QM y ↔ isMeetIrredIcc n le a b (e y) = true := fun y => by
    constructor
    · rintro ⟨hy, hir⟩
      exact (infIrred_icc_iff_isMeetIrredIcc e le hLE a b ⟨y, hy⟩).mp hir
    · intro hB
      have h_in : inIccB le a b (e y) = true := by
        simp only [isMeetIrredIcc, Bool.and_eq_true] at hB; exact hB.1
      have hy : y ∈ I := (mem_icc_iff_inIccB e le hLE a b y).mpr h_in
      exact ⟨hy, (infIrred_icc_iff_isMeetIrredIcc e le hLE a b ⟨y, hy⟩).mpr hB⟩
  let R : {x : α // PJ x} → {y : α // QM y} → Prop := fun x y =>
    ((eM y : MeetIrred I) : I) ∈ pairedMeetSet (eJ x) ∧
      ((eJ x : JoinIrred I) : I) ∈ pairedJoinSet (eM y)
  have hR : ∀ x y, R x y ↔ isPairRelIcc n le bot top a b (e x.1) (e y.1) = true := fun x y =>
    pairRel_icc_iff e le bot top a b hValid hLE (eJ x) (eM y)
  obtain ⟨κ₀, hκ₀_rel, hκ₀_fwd, hκ₀_rev, hκ₀_uniq⟩ :=
    existsUnique_equiv_of_checkUniqueBip e hPJ hQM hR hCheck.2
  let κ : JoinIrred I ≃ MeetIrred I := eJ.symm.trans (κ₀.trans eM)
  have hκ_pair : IsLatticePairing κ := by
    rw [isLatticePairing_def]
    refine ⟨fun j => (hκ₀_rel (eJ.symm j)).1, fun m => ?_⟩
    set x := κ₀.symm (eM.symm m)
    have hx_eq : eM (κ₀ x) = m := by simp [x]
    have h2 := (hκ₀_rel x).2
    rwa [hx_eq] at h2
  have hUP : IsUniquelyPairedLattice I := by
    rw [isUniquelyPairedLattice_def]
    refine ⟨κ, hκ_pair, fun lam hlam => ?_⟩
    dsimp only at hlam
    rw [isLatticePairing_def] at hlam
    let lam₀ : {x : α // PJ x} ≃ {y : α // QM y} := eJ.trans (lam.trans eM.symm)
    have hlam₀_rel : ∀ x, R x (lam₀ x) := fun x => by
      refine ⟨by simpa [lam₀] using hlam.1 (eJ x), ?_⟩
      have h := hlam.2 (lam (eJ x))
      rw [lam.symm_apply_apply] at h
      simpa [lam₀] using h
    have heq₀ : lam₀ = κ₀ := hκ₀_uniq lam₀ hlam₀_rel
    apply Equiv.ext
    intro j
    have h := congrArg (fun f : {x // PJ x} ≃ {y // QM y} => eM (f (eJ.symm j))) heq₀
    simpa [lam₀, κ] using h
  have hκ_eq : κ = uniquePairing hUP := eq_uniquePairing_of_isLatticePairing hUP hκ_pair
  refine ⟨hUP, fun j => ?_, fun m => ?_⟩
  · rw [← hκ_eq]; exact hκ₀_fwd (eJ.symm j)
  · rw [← hκ_eq]; exact hκ₀_rev (eM.symm m)

/-- Canonical order isomorphism `Set.Icc u v ≃o α` when `u = ⊥` and `v = ⊤`. -/
def iccBoundsOrderIso {L : Type*} [Preorder L] [BoundedOrder L] {u v : L}
    (hu : u = ⊥) (hv : v = ⊤) : Set.Icc u v ≃o L where
  toFun x := x.1
  invFun x := ⟨x, hu ▸ bot_le, hv ▸ le_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Canonical order isomorphism `Set.Icc j₀ v ≃o Set.Ici (⟨j₀, hj₀⟩ : Set.Icc u v)`. -/
def iccSubOrderIsoIci {L : Type*} [Preorder L] {u v j₀ : L} (hj₀ : j₀ ∈ Set.Icc u v) :
    Set.Icc j₀ v ≃o Set.Ici (⟨j₀, hj₀⟩ : Set.Icc u v) where
  toFun x := ⟨⟨x.1, hj₀.1.trans x.2.1, x.2.2⟩, x.2.1⟩
  invFun x := ⟨x.1.1, x.2, x.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Canonical order isomorphism `Set.Icc u m₀ ≃o Set.Iic (⟨m₀, hm₀⟩ : Set.Icc u v)`. -/
def iccSubOrderIsoIic {L : Type*} [Preorder L] {u v m₀ : L} (hm₀ : m₀ ∈ Set.Icc u v) :
    Set.Icc u m₀ ≃o Set.Iic (⟨m₀, hm₀⟩ : Set.Icc u v) where
  toFun x := ⟨⟨x.1, x.2.1, x.2.2.trans hm₀.2⟩, x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Global unique-pairing validator on `α` from `checkUniquePairIcc` at `(bot, top)`. -/
theorem isUniquelyPaired_of_check {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    {fwd rev : Array ℕ} {steps : ℕ}
    (hCheck : checkUniquePairIcc n le bot top bot top fwd rev steps = true) :
    ∃ hUP : IsUniquelyPairedLattice α,
      (∀ j : JoinIrred α, e (uniquePairing hUP j : α) = mapIdx fwd (e (j : α))) ∧
      (∀ m : MeetIrred α, e ((uniquePairing hUP).symm m : α) = mapIdx rev (e (m : α))) := by
  have hbot := table_symm_bot e le bot top hValid hLE
  have htop := table_symm_top e le bot top hValid hLE
  let _ : Fact (e.symm bot ≤ e.symm top) := ⟨hbot ▸ htop ▸ bot_le⟩
  obtain ⟨hUP_I, hFwd_I, hRev_I⟩ :=
    isUniquelyPaired_icc_of_check e le bot top bot top hValid hLE hCheck
  let iso : Set.Icc (e.symm bot) (e.symm top) ≃o α := iccBoundsOrderIso hbot htop
  let hUP : IsUniquelyPairedLattice α := isUniquelyPairedLattice_of_orderIso iso hUP_I
  refine ⟨hUP, fun j => ?_, fun m => ?_⟩
  · let jI := (joinIrredOrderIsoEquiv iso).symm j
    have hjI_coe : ((jI : Set.Icc (e.symm bot) (e.symm top)) : α) = (j : α) :=
      congrArg Subtype.val (coe_joinIrredOrderIsoEquiv_symm iso j)
    have h1 := uniquePairing_orderIso_apply iso hUP_I jI
    rw [(joinIrredOrderIsoEquiv iso).apply_symm_apply j] at h1
    rw [h1]
    change e ((uniquePairing hUP_I jI : Set.Icc (e.symm bot) (e.symm top)) : α) = _
    rw [hFwd_I jI, hjI_coe]
  · set j := (uniquePairing hUP).symm m
    have hm_eq : uniquePairing hUP j = m := (uniquePairing hUP).apply_symm_apply m
    let mI := (meetIrredOrderIsoEquiv iso).symm m
    have hmI_coe : ((mI : Set.Icc (e.symm bot) (e.symm top)) : α) = (m : α) :=
      congrArg Subtype.val (coe_meetIrredOrderIsoEquiv_symm iso m)
    let jI := (uniquePairing hUP_I).symm mI
    have h1 := uniquePairing_orderIso_apply iso hUP_I jI
    rw [(uniquePairing hUP_I).apply_symm_apply mI] at h1
    have h_pair : uniquePairing hUP (joinIrredOrderIsoEquiv iso jI) = m :=
      Subtype.ext (h1.trans hmI_coe)
    have hj_eq : joinIrredOrderIsoEquiv iso jI = j :=
      (uniquePairing hUP).injective (h_pair.trans hm_eq.symm)
    rw [← hj_eq, coe_joinIrredOrderIsoEquiv]
    change e (((uniquePairing hUP_I).symm mI : Set.Icc (e.symm bot) (e.symm top)) : α) = _
    rw [hRev_I mI, hmI_coe]

/-- Certificate tree witnessing compatible dismantlability of a closed interval `[a, b]`. -/
inductive DismantleCert (n : ℕ) where
  /-- Singleton interval `[a, a]`. -/
  | leaf (a : Fin n)
  /-- Dismantling step on `[a, b]` along prime pair `(j₀, m₀)` with pairing tables `(fwd, rev)`. -/
  | step (a b j₀ m₀ : Fin n) (fwd rev : Array ℕ) (upper lower : DismantleCert n)

/-- Interval endpoints `(a, b)` recorded at the root of `cert`. -/
def certBounds {n : ℕ} : DismantleCert n → Fin n × Fin n
  | .leaf a => (a, a)
  | .step a b _ _ _ _ _ _ => (a, b)

/-- Forward pairing lookup table recorded at the root of `cert`. -/
def certFwd {n : ℕ} : DismantleCert n → Array ℕ
  | .leaf _ => #[]
  | .step _ _ _ _ fwd _ _ _ => fwd

/-- Inverse pairing lookup table recorded at the root of `cert`. -/
def certRev {n : ℕ} : DismantleCert n → Array ℕ
  | .leaf _ => #[]
  | .step _ _ _ _ _ rev _ _ => rev

/-- Computable Boolean verifier for a `DismantleCert` tree on `(Fin n, le, bot, top)`. -/
def checkDismantleCert (n : ℕ) (le : Fin n → Fin n → Bool) (bot top : Fin n) (steps : ℕ) :
    DismantleCert n → Bool
  | .leaf _ => true
  | .step a b j₀ m₀ fwd rev upper lower =>
    inIccB le a b j₀ && !(j₀ == a) &&
    inIccB le a b m₀ && !(m₀ == b) &&
    (certBounds upper == (j₀, b)) &&
    (certBounds lower == (a, m₀)) &&
    checkUniquePairIcc n le bot top a b fwd rev steps &&
    finAll n (fun x => !(inIccB le a b x) ||
      ((le x m₀ && !(le j₀ x)) || (!(le x m₀) && le j₀ x))) &&
    finAll n (fun j => !(isJoinIrredIcc n le a b j && le j₀ (mapIdx fwd j)) ||
      (isJoinIrredIcc n le j₀ b (tableSup n le top j₀ j) &&
        (mapIdx (certFwd upper) (tableSup n le top j₀ j) == mapIdx fwd j))) &&
    finAll n (fun m => !(isMeetIrredIcc n le a b m && le (mapIdx rev m) m₀) ||
      (isMeetIrredIcc n le a m₀ (tableInf n le bot m₀ m) &&
        (mapIdx (certRev lower) (tableInf n le bot m₀ m) == mapIdx rev m))) &&
    checkDismantleCert n le bot top steps upper &&
    checkDismantleCert n le bot top steps lower

theorem checkDismantleCert_step_checkUniquePairIcc {n : ℕ} {le : Fin n → Fin n → Bool}
    {bot top a b j₀ m₀ : Fin n} {fwd rev : Array ℕ} {upper lower : DismantleCert n} {steps : ℕ}
    (hc : checkDismantleCert n le bot top steps (.step a b j₀ m₀ fwd rev upper lower) = true) :
    checkUniquePairIcc n le bot top a b fwd rev steps = true := by
  simp only [checkDismantleCert, Bool.and_eq_true] at hc
  exact hc.1.1.1.1.1.2

/-- Soundness of `checkDismantleCert` on `[e.symm a, e.symm b]`: yields `IsCompatiblyDismantlable`,
and for a `.step` certificate also exposes `IsDismantlingPair` at `(j₀, m₀)`. -/
theorem isCompatiblyDismantlable_icc_of_cert {α : Type*} [Lattice α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) {steps : ℕ} :
    ∀ (c : DismantleCert n) (a b : Fin n) (_ : certBounds c = (a, b))
      [Fact (e.symm a ≤ e.symm b)],
      checkDismantleCert n le bot top steps c = true →
      IsCompatiblyDismantlable (Set.Icc (e.symm a) (e.symm b)) ∧
      (∀ j₀ m₀ fwd rev upper lower,
        c = .step a b j₀ m₀ fwd rev upper lower →
        ∀ (hUP : IsUniquelyPairedLattice (Set.Icc (e.symm a) (e.symm b)))
          (hj₀ : e.symm j₀ ∈ Set.Icc (e.symm a) (e.symm b))
          (hm₀ : e.symm m₀ ∈ Set.Icc (e.symm a) (e.symm b)),
          IsDismantlingPair hUP ⟨e.symm j₀, hj₀⟩ ⟨e.symm m₀, hm₀⟩) := by
  intro c
  induction c with
  | leaf a₀ =>
    intro a b hb _ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    have : Subsingleton (Set.Icc (e.symm a₀) (e.symm a₀)) :=
      ⟨fun x y => Subtype.ext (le_antisymm (x.2.2.trans y.2.1) (y.2.2.trans x.2.1))⟩
    exact ⟨.subsingleton _, fun _ _ _ _ _ _ h => nomatch h⟩
  | step a₀ b₀ j₀ m₀ fwd rev upper lower ihU ihD =>
    intro a b hb _ hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    simp only [checkDismantleCert, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hj₀_icc, _⟩, hm₀_icc⟩, _⟩, hbU⟩, hbD⟩, hUP_chk⟩, hPrimeB⟩,
      hAlphaB⟩, hBetaB⟩, hcU⟩, hcD⟩ := hc
    let I := Set.Icc (e.symm a₀) (e.symm b₀)
    obtain ⟨hUP, hFwd, hRev⟩ :=
      isUniquelyPaired_icc_of_check e le bot top a₀ b₀ hValid hLE hUP_chk
    have hj₀_mem : e.symm j₀ ∈ I :=
      (mem_icc_iff_inIccB e le hLE a₀ b₀ (e.symm j₀)).mpr
        (by simpa [e.apply_symm_apply] using hj₀_icc)
    have hm₀_mem : e.symm m₀ ∈ I :=
      (mem_icc_iff_inIccB e le hLE a₀ b₀ (e.symm m₀)).mpr
        (by simpa [e.apply_symm_apply] using hm₀_icc)
    let j₀I : I := ⟨e.symm j₀, hj₀_mem⟩
    let m₀I : I := ⟨e.symm m₀, hm₀_mem⟩
    have hp : Order.IsPrimePair j₀I m₀I := by
      simp only [finAll_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hPrimeB
      intro x
      have hxB := (mem_icc_iff_inIccB e le hLE a₀ b₀ x.1).mp x.2
      rcases (hPrimeB (e x.1)).resolve_left (by simp [hxB]) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨(hLE x.1 m₀I.1).mpr (by simpa [m₀I, e.apply_symm_apply] using h1),
          fun hj => Bool.eq_false_iff.mp h2
            (by simpa [j₀I, e.apply_symm_apply] using (hLE j₀I.1 x.1).mp hj)⟩
      · right
        exact ⟨fun hm => Bool.eq_false_iff.mp h1
            (by simpa [m₀I, e.apply_symm_apply] using (hLE x.1 m₀I.1).mp hm),
          (hLE j₀I.1 x.1).mpr (by simpa [j₀I, e.apply_symm_apply] using h2)⟩
    let _ : Fact (e.symm j₀ ≤ e.symm b₀) := ⟨hj₀_mem.2⟩
    let _ : Fact (e.symm a₀ ≤ e.symm m₀) := ⟨hm₀_mem.1⟩
    have hCD_U0 := (ihU j₀ b₀ hbU hcU).1
    have hCD_D0 := (ihD a₀ m₀ hbD hcD).1
    let isoU : Set.Icc (e.symm j₀) (e.symm b₀) ≃o Set.Ici j₀I := iccSubOrderIsoIci hj₀_mem
    let isoD : Set.Icc (e.symm a₀) (e.symm m₀) ≃o Set.Iic m₀I := iccSubOrderIsoIic hm₀_mem
    have hCD_U : IsCompatiblyDismantlable (Set.Ici j₀I) :=
      isCompatiblyDismantlable_of_orderIso isoU hCD_U0
    have hCD_D : IsCompatiblyDismantlable (Set.Iic m₀I) :=
      isCompatiblyDismantlable_of_orderIso isoD hCD_D0
    have hFwd_U : ∀ u : JoinIrred (Set.Ici j₀I),
        e (((uniquePairing hCD_U.isUniquelyPairedLattice u : MeetIrred (Set.Ici j₀I)) :
          Set.Ici j₀I) : I).1 = mapIdx (certFwd upper) (e ((u : Set.Ici j₀I) : I).1) := by
      cases upper with
      | leaf u0 =>
        intro u
        have hu_eq : j₀ = b₀ := (Prod.mk.inj hbU).1.symm.trans (Prod.mk.inj hbU).2
        subst hu_eq
        have : Subsingleton (Set.Ici j₀I) :=
          ⟨fun x y => Subtype.ext (Subtype.ext
            (le_antisymm (x.1.2.2.trans y.2) (y.1.2.2.trans x.2)))⟩
        exact False.elim (u.2.1 (isMin_iff_forall_not_lt.mpr fun z hlt =>
          hlt.ne (Subsingleton.elim z u.1)))
      | step aU bU jU mU fwdU revU upU loU =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbU.symm
        simp only [checkDismantleCert, Bool.and_eq_true] at hcU
        obtain ⟨hUP_U0, hFwd0, _⟩ :=
          isUniquelyPaired_icc_of_check e le bot top j₀ b₀ hValid hLE hcU.1.1.1.1.1.2
        intro u
        let u0 := (joinIrredOrderIsoEquiv isoU).symm u
        have hu0_coe : (u0 : Set.Icc (e.symm j₀) (e.symm b₀)).1 = ((u : Set.Ici j₀I) : I).1 :=
          congrArg Subtype.val (coe_joinIrredOrderIsoEquiv_symm isoU u)
        have h1 := uniquePairing_orderIso_apply isoU hUP_U0 u0
        rw [(joinIrredOrderIsoEquiv isoU).apply_symm_apply u] at h1
        have hUP_U_eq : hCD_U.isUniquelyPairedLattice =
            isUniquelyPairedLattice_of_orderIso isoU hUP_U0 := Subsingleton.elim _ _
        have h2 : (((uniquePairing hCD_U.isUniquelyPairedLattice u : MeetIrred (Set.Ici j₀I)) :
            Set.Ici j₀I) : I).1 = (uniquePairing hUP_U0 u0).1.1 := by
          rw [hUP_U_eq]
          exact congrArg (fun z : Set.Ici j₀I => z.1.1) h1
        rw [h2]
        exact (hFwd0 u0).trans (congrArg (fun x => mapIdx _ (e x)) hu0_coe)
    have hRev_D : ∀ d : MeetIrred (Set.Iic m₀I),
        e ((((uniquePairing hCD_D.isUniquelyPairedLattice).symm d : JoinIrred (Set.Iic m₀I)) :
          Set.Iic m₀I) : I).1 = mapIdx (certRev lower) (e ((d : Set.Iic m₀I) : I).1) := by
      cases lower with
      | leaf d0 =>
        intro d
        have hd_eq : a₀ = m₀ := (Prod.mk.inj hbD).1.symm.trans (Prod.mk.inj hbD).2
        subst hd_eq
        have : Subsingleton (Set.Iic m₀I) :=
          ⟨fun x y => Subtype.ext (Subtype.ext
            (le_antisymm (x.2.trans y.1.2.1) (y.2.trans x.1.2.1)))⟩
        exact False.elim (d.2.1 (isMax_iff_forall_not_lt.mpr fun z hlt =>
          hlt.ne (Subsingleton.elim d.1 z)))
      | step aD bD jD mD fwdD revD upD loD =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbD.symm
        simp only [checkDismantleCert, Bool.and_eq_true] at hcD
        obtain ⟨hUP_D0, _, hRev0⟩ :=
          isUniquelyPaired_icc_of_check e le bot top a₀ m₀ hValid hLE hcD.1.1.1.1.1.2
        intro d
        let d0 := (meetIrredOrderIsoEquiv isoD).symm d
        have hd0_coe : (d0 : Set.Icc (e.symm a₀) (e.symm m₀)).1 = ((d : Set.Iic m₀I) : I).1 :=
          congrArg Subtype.val (coe_meetIrredOrderIsoEquiv_symm isoD d)
        let j0 := (uniquePairing hUP_D0).symm d0
        have h1 := uniquePairing_orderIso_apply isoD hUP_D0 j0
        rw [(uniquePairing hUP_D0).apply_symm_apply d0] at h1
        have hUP_D_eq : hCD_D.isUniquelyPairedLattice =
            isUniquelyPairedLattice_of_orderIso isoD hUP_D0 := Subsingleton.elim _ _
        have h1' : ((uniquePairing (isUniquelyPairedLattice_of_orderIso isoD hUP_D0)
            (joinIrredOrderIsoEquiv isoD j0) : MeetIrred (Set.Iic m₀I)) : Set.Iic m₀I) = d.1 := by
          rw [h1]
          exact Subtype.ext (Subtype.ext hd0_coe)
        have hpair : uniquePairing hCD_D.isUniquelyPairedLattice
            (joinIrredOrderIsoEquiv isoD j0) = d := by
          rw [hUP_D_eq]; exact Subtype.ext h1'
        have hsymm : (uniquePairing hCD_D.isUniquelyPairedLattice).symm d =
            joinIrredOrderIsoEquiv isoD j0 :=
          (uniquePairing hCD_D.isUniquelyPairedLattice).symm_apply_eq.mpr hpair.symm
        have h2 : ((((uniquePairing hCD_D.isUniquelyPairedLattice).symm d :
            JoinIrred (Set.Iic m₀I)) : Set.Iic m₀I) : I).1 = j0.1.1 := by
          rw [hsymm, coe_joinIrredOrderIsoEquiv]
          rfl
        rw [h2]
        exact (hRev0 d0).trans (congrArg (fun x => mapIdx _ (e x)) hd0_coe)
    simp only [finAll_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hAlphaB hBetaB
    have hα_irred : ∀ j : JoinIrred I, j₀I ≤ (uniquePairing hUP j : I) →
        SupIrred (⟨j₀I ⊔ (j : I), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀I) := by
      intro j hj
      have hjB := (supIrred_icc_iff_isJoinIrredIcc e le hLE a₀ b₀ j.1).mp j.2
      have hleB : le j₀ (mapIdx fwd (e j.1.1)) = true := by
        have h1 := (hLE j₀I.1 (uniquePairing hUP j : I).1).mp hj
        simpa [j₀I, e.apply_symm_apply, hFwd j] using h1
      have hA := (hAlphaB (e j.1.1)).resolve_left (by simp [hjB, hleB])
      let u0 : Set.Icc (e.symm j₀) (e.symm b₀) := isoU.symm ⟨j₀I ⊔ (j : I), le_sup_left⟩
      have hu0_eq : e u0.1 = tableSup n le top j₀ (e j.1.1) := by
        change e ((j₀I ⊔ (j : I) : I) : α) = _
        rw [icc_sup_coe_eq, table_e_sup e le bot top hValid hLE j₀I.1 j.1.1, e.apply_symm_apply]
      have hu0_ir : SupIrred u0 :=
        (supIrred_icc_iff_isJoinIrredIcc e le hLE j₀ b₀ u0).mpr (hu0_eq ▸ hA.1)
      have h_ir := (joinIrredOrderIsoEquiv isoU ⟨u0, hu0_ir⟩).2
      rwa [coe_joinIrredOrderIsoEquiv, isoU.apply_symm_apply] at h_ir
    have hα_pair : ∀ (j : JoinIrred I) (hj : j₀I ≤ (uniquePairing hUP j : I)),
        (((uniquePairing hCD_U.isUniquelyPairedLattice
          ⟨⟨j₀I ⊔ (j : I), Set.mem_Ici.mpr le_sup_left⟩, hα_irred j hj⟩ :
          MeetIrred (Set.Ici j₀I)) : Set.Ici j₀I) : I) = (uniquePairing hUP j : I) := by
      intro j hj
      apply Subtype.ext; apply e.injective
      rw [hFwd_U, hFwd j]
      have hjB := (supIrred_icc_iff_isJoinIrredIcc e le hLE a₀ b₀ j.1).mp j.2
      have hleB : le j₀ (mapIdx fwd (e j.1.1)) = true := by
        have h1 := (hLE j₀I.1 (uniquePairing hUP j : I).1).mp hj
        simpa [j₀I, e.apply_symm_apply, hFwd j] using h1
      have hA := (hAlphaB (e j.1.1)).resolve_left (by simp [hjB, hleB])
      have hu_eq : e ((j₀I ⊔ (j : I) : I) : α) = tableSup n le top j₀ (e j.1.1) := by
        rw [icc_sup_coe_eq, table_e_sup e le bot top hValid hLE j₀I.1 j.1.1, e.apply_symm_apply]
      change mapIdx (certFwd upper) (e ((j₀I ⊔ (j : I) : I) : α)) = _
      rw [hu_eq, hA.2]
    have hα_bij : Function.Bijective
        (fun j : {j : JoinIrred I // j₀I ≤ (uniquePairing hUP j : I)} =>
          (⟨⟨j₀I ⊔ (j.1 : I), Set.mem_Ici.mpr le_sup_left⟩,
            hα_irred j.1 j.2⟩ : JoinIrred (Set.Ici j₀I))) := by
      classical
      let _ : Fintype {j : JoinIrred I // j₀I ≤ (uniquePairing hUP j : I)} := Fintype.ofFinite _
      let _ : Fintype (JoinIrred (Set.Ici j₀I)) := Fintype.ofFinite _
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ heq => ?_, ?_⟩
      · apply Subtype.ext; apply (uniquePairing hUP).injective; apply Subtype.ext
        exact (hα_pair j₁.1 j₁.2).symm.trans
          ((congrArg (fun u : JoinIrred (Set.Ici j₀I) =>
            (((uniquePairing hCD_U.isUniquelyPairedLattice u : MeetIrred _) : Set.Ici j₀I) : I))
            heq).trans (hα_pair j₂.1 j₂.2))
      · let eqvM : {j : JoinIrred I // j₀I ≤ (uniquePairing hUP j : I)} ≃
            {m : MeetIrred I // j₀I ≤ (m : I)} :=
          ⟨fun j => ⟨uniquePairing hUP j.1, j.2⟩,
           fun m => ⟨(uniquePairing hUP).symm m.1, by simpa using m.2⟩,
           fun j => Subtype.ext ((uniquePairing hUP).symm_apply_apply j.1),
           fun m => Subtype.ext ((uniquePairing hUP).apply_symm_apply m.1)⟩
        exact Fintype.card_congr (eqvM.trans ((iciMeetIrredEquiv j₀I).symm.trans
          (uniquePairing hCD_U.isUniquelyPairedLattice).symm))
    have hβ_irred : ∀ m : MeetIrred I, ((uniquePairing hUP).symm m : I) ≤ m₀I →
        InfIrred (⟨m₀I ⊓ (m : I), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀I) := by
      intro m hm
      have hmB := (infIrred_icc_iff_isMeetIrredIcc e le hLE a₀ b₀ m.1).mp m.2
      have hleB : le (mapIdx rev (e m.1.1)) m₀ = true := by
        have h1 := (hLE ((uniquePairing hUP).symm m : I).1 m₀I.1).mp hm
        simpa [m₀I, e.apply_symm_apply, hRev m] using h1
      have hB := (hBetaB (e m.1.1)).resolve_left (by simp [hmB, hleB])
      let d0 : Set.Icc (e.symm a₀) (e.symm m₀) := isoD.symm ⟨m₀I ⊓ (m : I), inf_le_left⟩
      have hd0_eq : e d0.1 = tableInf n le bot m₀ (e m.1.1) := by
        change e ((m₀I ⊓ (m : I) : I) : α) = _
        rw [icc_inf_coe_eq, table_e_inf e le bot top hValid hLE m₀I.1 m.1.1, e.apply_symm_apply]
      have hd0_ir : InfIrred d0 :=
        (infIrred_icc_iff_isMeetIrredIcc e le hLE a₀ m₀ d0).mpr (hd0_eq ▸ hB.1)
      have h_ir := (meetIrredOrderIsoEquiv isoD ⟨d0, hd0_ir⟩).2
      rwa [coe_meetIrredOrderIsoEquiv, isoD.apply_symm_apply] at h_ir
    have hβ_pair : ∀ (m : MeetIrred I) (hm : ((uniquePairing hUP).symm m : I) ≤ m₀I),
        ((((uniquePairing hCD_D.isUniquelyPairedLattice).symm
          ⟨⟨m₀I ⊓ (m : I), Set.mem_Iic.mpr inf_le_left⟩, hβ_irred m hm⟩ :
          JoinIrred (Set.Iic m₀I)) : Set.Iic m₀I) : I) = ((uniquePairing hUP).symm m : I) := by
      intro m hm
      apply Subtype.ext; apply e.injective
      rw [hRev_D, hRev m]
      have hmB := (infIrred_icc_iff_isMeetIrredIcc e le hLE a₀ b₀ m.1).mp m.2
      have hleB : le (mapIdx rev (e m.1.1)) m₀ = true := by
        have h1 := (hLE ((uniquePairing hUP).symm m : I).1 m₀I.1).mp hm
        simpa [m₀I, e.apply_symm_apply, hRev m] using h1
      have hB := (hBetaB (e m.1.1)).resolve_left (by simp [hmB, hleB])
      have hd_eq : e ((m₀I ⊓ (m : I) : I) : α) = tableInf n le bot m₀ (e m.1.1) := by
        rw [icc_inf_coe_eq, table_e_inf e le bot top hValid hLE m₀I.1 m.1.1, e.apply_symm_apply]
      change mapIdx (certRev lower) (e ((m₀I ⊓ (m : I) : I) : α)) = _
      rw [hd_eq, hB.2]
    have hβ_bij : Function.Bijective
        (fun m : {m : MeetIrred I // ((uniquePairing hUP).symm m : I) ≤ m₀I} =>
          (⟨⟨m₀I ⊓ (m.1 : I), Set.mem_Iic.mpr inf_le_left⟩,
            hβ_irred m.1 m.2⟩ : MeetIrred (Set.Iic m₀I))) := by
      classical
      let _ : Fintype {m : MeetIrred I // ((uniquePairing hUP).symm m : I) ≤ m₀I} :=
        Fintype.ofFinite _
      let _ : Fintype (MeetIrred (Set.Iic m₀I)) := Fintype.ofFinite _
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun m₁ m₂ heq => ?_, ?_⟩
      · apply Subtype.ext; apply (uniquePairing hUP).symm.injective; apply Subtype.ext
        exact (hβ_pair m₁.1 m₁.2).symm.trans
          ((congrArg (fun d : MeetIrred (Set.Iic m₀I) =>
            ((((uniquePairing hCD_D.isUniquelyPairedLattice).symm d : JoinIrred _) :
              Set.Iic m₀I) : I)) heq).trans (hβ_pair m₂.1 m₂.2))
      · let eqvJ : {m : MeetIrred I // ((uniquePairing hUP).symm m : I) ≤ m₀I} ≃
            {j : JoinIrred I // (j : I) ≤ m₀I} :=
          ⟨fun m => ⟨(uniquePairing hUP).symm m.1, m.2⟩,
           fun j => ⟨uniquePairing hUP j.1, by simpa using j.2⟩,
           fun m => Subtype.ext ((uniquePairing hUP).apply_symm_apply m.1),
           fun j => Subtype.ext ((uniquePairing hUP).symm_apply_apply j.1)⟩
        exact Fintype.card_congr (eqvJ.trans ((iicJoinIrredEquiv m₀I).symm.trans
          (uniquePairing hCD_D.isUniquelyPairedLattice)))
    have hdPair : IsDismantlingPair hUP j₀I m₀I :=
      { primePair := hp
        upperDismantlable := hCD_U
        lowerDismantlable := hCD_D
        alpha_supIrred := hα_irred
        alpha_bijective := hα_bij
        alpha_pairing := hα_pair
        beta_infIrred := hβ_irred
        beta_bijective := hβ_bij
        beta_pairing := hβ_pair }
    refine ⟨.dismantle hUP hp hCD_U.isUniquelyPairedLattice hCD_D.isUniquelyPairedLattice
      hCD_U hCD_D hα_irred hα_bij hα_pair hβ_irred hβ_bij hβ_pair, ?_⟩
    rintro j₀' m₀' fwd' rev' u' l' heq hUP' hj₀' hm₀'
    cases heq
    have h2 : hUP' = hUP := Subsingleton.elim _ _
    subst h2
    exact hdPair

/-- Global compatible-dismantlability validator from a `DismantleCert` rooted at `(bot, top)`. -/
theorem isCompatiblyDismantlable_of_cert {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    {c : DismantleCert n} {steps : ℕ}
    (hBounds : certBounds c = (bot, top))
    (hc : checkDismantleCert n le bot top steps c = true) :
    IsCompatiblyDismantlable α := by
  have hbot := table_symm_bot e le bot top hValid hLE
  have htop := table_symm_top e le bot top hValid hLE
  let _ : Fact (e.symm bot ≤ e.symm top) := ⟨hbot ▸ htop ▸ bot_le⟩
  have hCD := (isCompatiblyDismantlable_icc_of_cert e le bot top hValid hLE c bot top hBounds hc).1
  exact isCompatiblyDismantlable_of_orderIso (iccBoundsOrderIso hbot htop) hCD

end TableValidators

end Papers.arxiv_2111_08122

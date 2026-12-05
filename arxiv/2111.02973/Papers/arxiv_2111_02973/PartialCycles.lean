module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Martin Rubey, "An
   equidistribution involving invisible inversions", arXiv:2111.02973 (v1),
   https://arxiv.org/abs/2111.02973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.FirstReturn.Basic

/-!
# Partial Permutations, Iterated Preimages, and Cycle-Max Characterization

This module formalizes finite partial permutations on `Fin n`, forward iteration, iterated
preimages $f^*(c)$, single-step self-close and path-merge extensions, the path-bound invariant,
and the cycle-maximum characterization for sequential weak-deficiency extensions under standard
Lean axioms:

1. **Partial permutations (`PartialPerm`)**: partial injective maps
   `Fin n → Option (Fin n)` with computable `DecidableEq`, `dom`, `img`, cardinality equality,
   `inversions`, `inversionBottoms`, computable `preimage?`, `extend`, and `toPerm`.
2. **Forward iteration and iterated preimages**: `applyPow` and `iterPreimage` ($f^*$),
   termination in `< n` steps on `domᶜ`, endpoint uniqueness, and `bijOn_iterPreimage`.
3. **Path-bound invariant and single-step extensions**: backward reachability bounds, self-closing
   `t ↦ f.iterPreimage t` (`σ.permOrbit t` and unique maximum `t`), and path-merging
   `t ↦ f.iterPreimage t'` for `t < t'`.
4. **Sequential cycle-maximum characterization**: along a strictly increasing chain of extensions
   over `f₀.domᶜ` starting from an exceedance partial permutation `f₀`, `v` is the maximum of
   `σ.permOrbit v` if and only if `v ∈ f₀.domᶜ` and the self-close branch was chosen at `v`.

## Main declarations

- `Papers.arxiv_2111_02973.PartialPerm`, `PartialPerm.dom`, `PartialPerm.img`,
  `PartialPerm.card_dom_eq_card_img`, `PartialPerm.inversions`, `PartialPerm.inversionBottoms`,
  `PartialPerm.count_inversionBottoms`, `PartialPerm.extend`, `PartialPerm.preimage?`,
  `PartialPerm.toPerm`: partial permutations and their core API.
- `PartialPerm.applyPow`, `PartialPerm.iterPreimageAux`, `PartialPerm.iterPreimage`,
  `PartialPerm.iterPreimage_notMem_img`, `PartialPerm.exists_applyPow_iterPreimage`,
  `PartialPerm.eq_iterPreimage_of_applyPow`, `PartialPerm.bijOn_iterPreimage`: forward iteration
  and iterated preimage bijection.
- `PartialPerm.le_of_applyPow_eq_some`, `PartialPerm.iterPreimage_le_of_notMem_dom`,
  `PartialPerm.iterPreimage_lt_of_mem_img`, `PartialPerm.iterPreimage_extend_self_ne`,
  `PartialPerm.permOrbit_of_extend_self`, `PartialPerm.iterPreimage_extend_merge_eq`,
  `PartialPerm.iterPreimage_extend_merge_ne`, `PartialPerm.not_permOrbit_le_of_extend_merge`:
  path-bound invariant and single-step self-close / path-merge analysis.
- `PartialPerm.dom_chain_last_eq_univ`, `PartialPerm.permOrbit_le_iff_selfClose_of_chain`,
  `PartialPerm.permOrbit_le_iff_of_selfClosePred`, `PartialPerm.permOrbit_le_iff_of_sort_chain`:
  general cycle-maximum characterization theorem for sequential extensions.

## Source correspondence

- Section 4 preliminaries and unlabelled Lemma in Section 4 of
  `invisible-inversions.tex` (`arXiv:2111.02973v1`): iterated
  preimage $f^*(c)$, single-step self-close/path-merge invariance, and cycle-maximum
  characterization.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02973

open Equiv Equiv.Perm

/-- A partial permutation on `Fin n`: a partial map `Fin n → Option (Fin n)` that is injective
wherever it returns `some y`. -/
@[ext]
structure PartialPerm (n : ℕ) where
  /-- Underlying partial function on `Fin n`. -/
  toFun : Fin n → Option (Fin n)
  /-- Injectivity on defined inputs: equal `some` outputs arise from equal inputs. -/
  injOn_isSome : ∀ ⦃x y z : Fin n⦄, toFun x = some z → toFun y = some z → x = y

namespace PartialPerm

section Basic

variable {n : ℕ}

/-- Computable decidable equality for `PartialPerm n` via pointwise comparison on `Fin n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (PartialPerm n) := fun f g ↦
  decidable_of_iff (∀ x : Fin n, f.toFun x = g.toFun x)
    ⟨fun h ↦ PartialPerm.ext (funext h), fun h x ↦ congrArg (fun p ↦ p.toFun x) h⟩

/-- The domain finset of a partial permutation `f`, where `f.toFun` is `some`. -/
def dom (f : PartialPerm n) : Finset (Fin n) := Finset.univ.filter fun x ↦ (f.toFun x).isSome
/-- Definitional unfolding of `PartialPerm.dom`. -/
lemma dom_def (f : PartialPerm n) :
    f.dom = Finset.univ.filter fun x ↦ (f.toFun x).isSome := rfl
/-- Membership in `PartialPerm.dom` is equivalent to `(f.toFun x).isSome`. -/
@[simp, grind =]
lemma mem_dom_iff {f : PartialPerm n} {x : Fin n} : x ∈ f.dom ↔ (f.toFun x).isSome := by simp [dom]
/-- Membership in `PartialPerm.dom` in terms of an explicit image value `some y`. -/
lemma mem_dom_iff_exists {f : PartialPerm n} {x : Fin n} :
    x ∈ f.dom ↔ ∃ y : Fin n, f.toFun x = some y := by rw [mem_dom_iff, Option.isSome_iff_exists]
/-- Non-membership in `PartialPerm.dom` is equivalent to `f.toFun x = none`. -/
lemma notMem_dom_iff {f : PartialPerm n} {x : Fin n} : x ∉ f.dom ↔ f.toFun x = none := by
  rw [mem_dom_iff, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

/-- The image finset of a partial permutation `f`, consisting of outputs realized as `f.toFun x`. -/
def img (f : PartialPerm n) : Finset (Fin n) :=
  Finset.univ.filter fun y ↦ ∃ x : Fin n, f.toFun x = some y
/-- Definitional unfolding of `PartialPerm.img`. -/
lemma img_def (f : PartialPerm n) :
    f.img = Finset.univ.filter fun y ↦ ∃ x : Fin n, f.toFun x = some y := rfl
/-- Membership in `PartialPerm.img` is equivalent to having a preimage under `f.toFun`. -/
@[simp, grind =]
lemma mem_img_iff {f : PartialPerm n} {y : Fin n} :
    y ∈ f.img ↔ ∃ x : Fin n, f.toFun x = some y := by simp [img]

/-- The domain and image of a partial permutation have equal cardinalities. -/
@[simp, grind =]
theorem card_dom_eq_card_img (f : PartialPerm n) : f.dom.card = f.img.card := by
  refine Finset.card_bij (fun i hi ↦ (f.toFun i).get (mem_dom_iff.mp hi))
    (fun i _ ↦ mem_img_iff.mpr ⟨i, (Option.some_get _).symm⟩) ?_ ?_
  · exact fun i₁ hi₁ i₂ hi₂ hEq ↦ f.injOn_isSome (Option.some_get (mem_dom_iff.mp hi₁)).symm
      (hEq ▸ (Option.some_get (mem_dom_iff.mp hi₂)).symm)
  · intro y hy; obtain ⟨x, hx⟩ := mem_img_iff.mp hy
    exact ⟨x, mem_dom_iff_exists.mpr ⟨y, hx⟩, by simp [hx]⟩

/-- The complements of the domain and image of a partial permutation have equal cardinalities. -/
@[simp, grind =]
theorem card_compl_dom_eq_card_compl_img (f : PartialPerm n) :
    (f.domᶜ).card = (f.imgᶜ).card := by
  rw [Finset.card_compl, Finset.card_compl, f.card_dom_eq_card_img]

/-- The finset of inversions of `f`: pairs `(i, j)` with `i < j`, `f.toFun i = some a`,
`f.toFun j = some b`, and `b < a`. -/
def inversions (f : PartialPerm n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ ∃ a b : Fin n, f.toFun p.1 = some a ∧ f.toFun p.2 = some b ∧ b < a
/-- Definitional unfolding of `PartialPerm.inversions`. -/
lemma inversions_def (f : PartialPerm n) :
    f.inversions = Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ ∃ a b : Fin n, f.toFun p.1 = some a ∧ f.toFun p.2 = some b ∧ b < a := rfl
/-- Membership characterization for `PartialPerm.inversions`. -/
@[simp, grind =]
lemma mem_inversions_iff {f : PartialPerm n} {p : Fin n × Fin n} :
    p ∈ f.inversions ↔
      p.1 < p.2 ∧ ∃ a b : Fin n, f.toFun p.1 = some a ∧ f.toFun p.2 = some b ∧ b < a := by
  simp [inversions]

/-- The multiset of inversion bottoms `b` realized by pairs `(i, j) ∈ f.inversions`. -/
def inversionBottoms (f : PartialPerm n) : Multiset (Fin n) :=
  f.inversions.val.filterMap fun p ↦ f.toFun p.2
/-- Definitional unfolding of `PartialPerm.inversionBottoms`. -/
lemma inversionBottoms_def (f : PartialPerm n) :
    f.inversionBottoms = f.inversions.val.filterMap fun p ↦ f.toFun p.2 := rfl

private lemma count_filterMap_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → Option β) (b : β) :
    (s.val.filterMap g).count b = (s.filter fun x ↦ g x = some b).card := by
  simp only [Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter]
  induction s.val using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    cases ha : g a with
    | none => simp [Multiset.filterMap_cons_none _ _ ha, ha, ih]
    | some c =>
      rw [Multiset.filterMap_cons_some _ _ _ ha, Multiset.count_cons, Multiset.countP_cons, ih]
      by_cases hcb : c = b
      · subst hcb; simp [ha]
      · simp [ha, hcb, Ne.symm hcb]

/-- Multiplicity of `b` in `PartialPerm.inversionBottoms` counts inversions mapping to `b`. -/
theorem count_inversionBottoms (f : PartialPerm n) (b : Fin n) :
    f.inversionBottoms.count b = (f.inversions.filter fun p ↦ f.toFun p.2 = some b).card :=
  count_filterMap_eq_card_filter f.inversions (fun p ↦ f.toFun p.2) b

/-- When `f.toFun j = some b`, `f.inversionBottoms.count b` counts `i < j` with `b < f(i)`. -/
theorem count_inversionBottoms_of_toFun_eq_some {f : PartialPerm n} {j b : Fin n}
    (hj : f.toFun j = some b) :
    f.inversionBottoms.count b =
      (Finset.univ.filter fun i : Fin n ↦
        i < j ∧ ∃ a : Fin n, f.toFun i = some a ∧ b < a).card := by
  rw [count_inversionBottoms]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · rintro ⟨i, k⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_inversions_iff] at hp ⊢
    rcases hp with ⟨⟨hik, a, b', hia, hkb', hba⟩, hkb⟩
    have hkj : k = j := f.injOn_isSome hkb hj
    have hbb : b' = b := Option.some.inj (hkb'.symm.trans hkb)
    subst hkj; subst hbb; exact ⟨hik, a, hia, hba⟩
  · rintro ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ hi; simp only [Finset.mem_filter] at h₁ h₂
    exact Prod.ext hi ((f.injOn_isSome h₁.2 hj).trans (f.injOn_isSome h₂.2 hj).symm)
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨hij, a, hia, hba⟩
    exact ⟨(i, j), Finset.mem_filter.mpr
      ⟨mem_inversions_iff.mpr ⟨hij, a, b, hia, hj, hba⟩, hj⟩, rfl⟩

/-- Extending `f` at an unassigned input `t` (`f.toFun t = none`) by `d ∉ f.img`. -/
def extend (f : PartialPerm n) (t d : Fin n) (_ht : f.toFun t = none) (hd : d ∉ f.img) :
    PartialPerm n where
  toFun x := if x = t then some d else f.toFun x
  injOn_isSome := by
    intro x y z hx hy
    by_cases hxt : x = t <;> by_cases hyt : y = t
    · exact hxt.trans hyt.symm
    · simp only [hxt, ↓reduceIte, Option.some.injEq] at hx; simp only [hyt, ↓reduceIte] at hy
      exact (hd (mem_img_iff.mpr ⟨y, hx ▸ hy⟩)).elim
    · simp only [hxt, ↓reduceIte] at hx; simp only [hyt, ↓reduceIte, Option.some.injEq] at hy
      exact (hd (mem_img_iff.mpr ⟨x, hy ▸ hx⟩)).elim
    · simp only [hxt, hyt, ↓reduceIte] at hx hy; exact f.injOn_isSome hx hy

/-- Evaluation formula for `PartialPerm.extend`. -/
@[simp, grind =]
lemma extend_toFun (f : PartialPerm n) (t d : Fin n) (ht : f.toFun t = none) (hd : d ∉ f.img)
    (x : Fin n) : (f.extend t d ht hd).toFun x = if x = t then some d else f.toFun x := rfl
/-- Extending `f` at `t` inserts `t` into `PartialPerm.dom`. -/
@[simp, grind =]
lemma dom_extend (f : PartialPerm n) (t d : Fin n) (ht : f.toFun t = none) (hd : d ∉ f.img) :
    (f.extend t d ht hd).dom = insert t f.dom := by
  ext x; simp only [mem_dom_iff, extend_toFun, Finset.mem_insert]; split_ifs with h <;> simp [h]
/-- Extending `f` with value `d` inserts `d` into `PartialPerm.img`. -/
@[simp, grind =]
lemma img_extend (f : PartialPerm n) (t d : Fin n) (ht : f.toFun t = none) (hd : d ∉ f.img) :
    (f.extend t d ht hd).img = insert d f.img := by
  ext y; simp only [mem_img_iff, extend_toFun, Finset.mem_insert]
  constructor
  · rintro ⟨x, hx⟩; split_ifs at hx
    · exact Or.inl (Option.some.inj hx).symm
    · exact Or.inr ⟨x, hx⟩
  · rintro (rfl | ⟨x, hx⟩)
    · exact ⟨t, by simp⟩
    · exact ⟨x, by simp [show x ≠ t from fun h ↦ by simp [h, ht] at hx, hx]⟩

/-- Computable partial inverse `preimage? f y`: unique `x` with `f.toFun x = some y`, or `none`. -/
def preimage? (f : PartialPerm n) (y : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun x ↦ f.toFun x == some y
/-- Definitional unfolding of `PartialPerm.preimage?`. -/
lemma preimage?_def (f : PartialPerm n) (y : Fin n) :
    f.preimage? y = (List.finRange n).find? fun x ↦ f.toFun x == some y := rfl
/-- `f.preimage? y = some x` if and only if `f.toFun x = some y`. -/
@[simp, grind =]
lemma preimage?_eq_some_iff {f : PartialPerm n} {x y : Fin n} :
    f.preimage? y = some x ↔ f.toFun x = some y := by
  refine ⟨fun h ↦ by simpa using List.find?_some h, fun h ↦ ?_⟩
  have his : (f.preimage? y).isSome := by
    rw [preimage?, List.find?_isSome]; exact ⟨x, List.mem_finRange x, by simp [h]⟩
  obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp his
  have hx'p : f.toFun x' = some y := by simpa using List.find?_some hx'
  rwa [f.injOn_isSome hx'p h] at hx'
/-- `f.preimage? y = none` if and only if `y ∉ f.img`. -/
@[simp, grind =]
lemma preimage?_eq_none_iff {f : PartialPerm n} {y : Fin n} :
    f.preimage? y = none ↔ y ∉ f.img := by
  simp only [preimage?, List.find?_eq_none, List.mem_finRange, true_implies, beq_iff_eq,
    mem_img_iff, not_exists]
/-- `(f.preimage? y).isSome` holds if and only if `y ∈ f.img`. -/
lemma preimage?_isSome_iff {f : PartialPerm n} {y : Fin n} :
    (f.preimage? y).isSome ↔ y ∈ f.img := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨x, hx⟩ ↦ mem_img_iff.mpr ⟨x, preimage?_eq_some_iff.mp hx⟩,
    fun hy ↦ let ⟨x, hx⟩ := mem_img_iff.mp hy; ⟨x, preimage?_eq_some_iff.mpr hx⟩⟩

/-- When `f.dom = Finset.univ`, the image `f.img` is also `Finset.univ`. -/
lemma img_eq_univ_of_dom_eq_univ {f : PartialPerm n} (hdom : f.dom = Finset.univ) :
    f.img = Finset.univ :=
  Finset.eq_univ_of_card _
    (by rw [← f.card_dom_eq_card_img, hdom, Finset.card_univ, Fintype.card_fin])

/-- Converts a full-domain partial permutation (`f.dom = Finset.univ`) into `Equiv.Perm (Fin n)`. -/
def toPerm (f : PartialPerm n) (hdom : f.dom = Finset.univ) : Perm (Fin n) where
  toFun x := (f.toFun x).get (mem_dom_iff.mp (hdom ▸ Finset.mem_univ x))
  invFun y := (f.preimage? y).get
    (preimage?_isSome_iff.mpr (img_eq_univ_of_dom_eq_univ hdom ▸ Finset.mem_univ y))
  left_inv x := by
    dsimp only; set y := (f.toFun x).get (mem_dom_iff.mp (hdom ▸ Finset.mem_univ x))
    exact f.injOn_isSome (preimage?_eq_some_iff.mp (Option.some_get
      (preimage?_isSome_iff.mpr (img_eq_univ_of_dom_eq_univ hdom ▸ Finset.mem_univ y))).symm)
      (Option.some_get _).symm
  right_inv y := by
    dsimp only; set x := (f.preimage? y).get
      (preimage?_isSome_iff.mpr (img_eq_univ_of_dom_eq_univ hdom ▸ Finset.mem_univ y))
    have hfx : f.toFun x = some ((f.toFun x).get (mem_dom_iff.mp (hdom ▸ Finset.mem_univ x))) :=
      (Option.some_get _).symm
    exact Option.some.inj (hfx.symm.trans (preimage?_eq_some_iff.mp (Option.some_get _).symm))

/-- A full-domain partial permutation `f` recovers `some (f.toPerm hdom x)` at every `x`. -/
lemma toFun_eq_some_toPerm (f : PartialPerm n) (hdom : f.dom = Finset.univ) (x : Fin n) :
    f.toFun x = some (f.toPerm hdom x) := (Option.some_get _).symm
/-- Evaluation of `PartialPerm.toPerm` at a point `x` with `f.toFun x = some y`. -/
lemma toPerm_apply (f : PartialPerm n) (hdom : f.dom = Finset.univ) {x y : Fin n}
    (h : f.toFun x = some y) : f.toPerm hdom x = y :=
  Option.some.inj ((f.toFun_eq_some_toPerm hdom x).symm.trans h)
/-- Inverse evaluation of `PartialPerm.toPerm` at `x` with `f.toFun y = some x`. -/
lemma toPerm_symm_apply (f : PartialPerm n) (hdom : f.dom = Finset.univ) {x y : Fin n}
    (h : f.toFun y = some x) : (f.toPerm hdom).symm x = y :=
  (f.toPerm hdom).injective (by simp [f.toPerm_apply hdom h])

end Basic

section IterPreimage

variable {n : ℕ}

/-- Forward iteration `applyPow f k x` applies `f.toFun` `k` times from `x`, returning `none` if
any step leaves `f.dom`. -/
def applyPow (f : PartialPerm n) : ℕ → Fin n → Option (Fin n)
  | 0, x => some x
  | k + 1, x => match f.applyPow k x with | none => none | some y => f.toFun y

/-- Zero-step forward iteration `applyPow f 0 x` equals `some x`. -/
@[simp, grind =]
lemma applyPow_zero (f : PartialPerm n) (x : Fin n) : f.applyPow 0 x = some x := rfl
/-- Successor recurrence for `PartialPerm.applyPow` expressed with `Option.bind`. -/
lemma applyPow_succ (f : PartialPerm n) (k : ℕ) (x : Fin n) :
    f.applyPow (k + 1) x = (f.applyPow k x).bind f.toFun := by
  cases h : f.applyPow k x <;> simp [applyPow, h]
/-- One-step forward iteration `applyPow f 1 x` equals `f.toFun x`. -/
@[simp, grind =]
lemma applyPow_one (f : PartialPerm n) (x : Fin n) : f.applyPow 1 x = f.toFun x := by
  simp [applyPow]
/-- Additivity law for forward iteration `PartialPerm.applyPow`. -/
lemma applyPow_add (f : PartialPerm n) (j k : ℕ) (x : Fin n) :
    f.applyPow (j + k) x = (f.applyPow j x).bind (f.applyPow k) := by
  induction k with
  | zero => cases f.applyPow j x <;> rfl
  | succ k ih =>
    rw [← Nat.add_assoc, applyPow_succ, ih, Option.bind_assoc]
    congr 1; funext y; exact (f.applyPow_succ k y).symm
/-- Left-step recurrence for `PartialPerm.applyPow`. -/
lemma applyPow_succ_left (f : PartialPerm n) (k : ℕ) (x : Fin n) :
    f.applyPow (k + 1) x = (f.toFun x).bind (f.applyPow k) := by
  rw [Nat.add_comm, applyPow_add, applyPow_one]

/-- Forward iteration is injective on inputs reaching the same output in `k` steps. -/
lemma injOn_applyPow (f : PartialPerm n) (k : ℕ) {x y z : Fin n}
    (hx : f.applyPow k x = some z) (hy : f.applyPow k y = some z) : x = y := by
  induction k generalizing z with
  | zero => simp only [applyPow_zero, Option.some.injEq] at hx hy; exact hx.trans hy.symm
  | succ k ih =>
    rw [applyPow_succ, Option.bind_eq_some_iff] at hx hy
    rcases hx with ⟨a, hxa, haz⟩; rcases hy with ⟨b, hyb, hbz⟩
    exact ih hxa ((f.injOn_isSome haz hbz) ▸ hyb)

/-- Splits `applyPow f k x = some z` at `j ≤ k`. -/
lemma applyPow_eq_some_of_le (f : PartialPerm n) {j k : ℕ} (hjk : j ≤ k) {x z : Fin n}
    (hk : f.applyPow k x = some z) :
    ∃ y : Fin n, f.applyPow j x = some y ∧ f.applyPow (k - j) y = some z := by
  have hk' : f.applyPow (j + (k - j)) x = some z := by rwa [Nat.add_sub_of_le hjk]
  rwa [applyPow_add, Option.bind_eq_some_iff] at hk'

/-- Reaching `c` (`f.toFun c = none`) at step `k` forces `applyPow f m x = none` for `m > k`. -/
lemma applyPow_eq_none_of_lt (f : PartialPerm n) {k m : ℕ} (hkm : k < m) {x c : Fin n}
    (hk : f.applyPow k x = some c) (hc : f.toFun c = none) : f.applyPow m x = none := by
  rw [show m = k + 1 + (m - (k + 1)) by omega, applyPow_add, applyPow_succ, hk,
    Option.bind_some, hc, Option.bind_none]

/-- When `f.toFun c = none` and `f.applyPow k x = some c`, iterates up to `k` are distinct. -/
lemma applyPow_inj_on_le (f : PartialPerm n) {k : ℕ} {x c : Fin n}
    (hc : f.toFun c = none) (hk : f.applyPow k x = some c)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hEq : f.applyPow i x = f.applyPow j x) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi hEq.symm (Nat.le_of_not_ge hij)).symm
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rfl
  · obtain ⟨y₁, hy₁, _⟩ := f.applyPow_eq_some_of_le hi hk
    obtain ⟨y₂, hy₂, hy₂c⟩ := f.applyPow_eq_some_of_le hj hk
    have hshort : f.applyPow (i + (k - j)) x = some c := by
      rw [applyPow_add, hy₁, Option.bind_some, Option.some.inj (hy₁.symm.trans (hEq.trans hy₂)),
        hy₂c]
    exact absurd ((f.applyPow_eq_none_of_lt (by omega) hshort hc).symm.trans hk) (by simp)

/-- Any forward `f`-path ending at `c` with `f.toFun c = none` has length `< n`. -/
lemma lt_of_applyPow_eq_some (f : PartialPerm n) {k : ℕ} {x c : Fin n}
    (hc : f.toFun c = none) (hk : f.applyPow k x = some c) : k < n := by
  have his : ∀ {i : ℕ}, i ≤ k → (f.applyPow i x).isSome := fun hi ↦
    Option.isSome_iff_exists.mpr (let ⟨y, hy, _⟩ := f.applyPow_eq_some_of_le hi hk; ⟨y, hy⟩)
  have hle : k + 1 ≤ (Finset.univ : Finset (Fin n)).card := by
    refine Finset.le_card_of_inj_on_range
      (fun i ↦ if hi : i ≤ k then (f.applyPow i x).get (his hi) else c)
      (fun _ _ ↦ Finset.mem_univ _) fun i hi j hj hval ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp hi; have hjk : j ≤ k := Nat.lt_succ_iff.mp hj
    simp only [hik, ↓reduceDIte, hjk] at hval
    exact f.applyPow_inj_on_le hc hk hik hjk ((Option.some_get (his hik)).symm.trans
      ((congrArg some hval).trans (Option.some_get (his hjk))))
  simpa using hle

/-- Auxiliary bounded backward-search `iterPreimageAux f k c` via `f.preimage?`. -/
def iterPreimageAux (f : PartialPerm n) : ℕ → Fin n → Fin n
  | 0, c => c
  | k + 1, c => match f.preimage? c with | none => c | some x => f.iterPreimageAux k x
/-- Base step of `PartialPerm.iterPreimageAux`. -/
@[simp, grind =]
lemma iterPreimageAux_zero (f : PartialPerm n) (c : Fin n) : f.iterPreimageAux 0 c = c := rfl
/-- Recursive step of `PartialPerm.iterPreimageAux`. -/
lemma iterPreimageAux_succ (f : PartialPerm n) (k : ℕ) (c : Fin n) :
    f.iterPreimageAux (k + 1) c =
      match f.preimage? c with | none => c | some x => f.iterPreimageAux k x := rfl
/-- Iterated preimage $f^*(c)$ of `c : Fin n`, walking backwards at most `n` steps. -/
def iterPreimage (f : PartialPerm n) (c : Fin n) : Fin n := f.iterPreimageAux n c
/-- Definitional unfolding of `PartialPerm.iterPreimage`. -/
lemma iterPreimage_def (f : PartialPerm n) (c : Fin n) :
    f.iterPreimage c = f.iterPreimageAux n c := rfl

private lemma applyPow_iterPreimageAux (f : PartialPerm n) (k : ℕ) (c : Fin n) :
    ∃ m ≤ k, f.applyPow m (f.iterPreimageAux k c) = some c ∧
      (m = k ∨ f.iterPreimageAux k c ∉ f.img) := by
  induction k generalizing c with
  | zero => exact ⟨0, le_rfl, rfl, Or.inl rfl⟩
  | succ k ih =>
    rw [iterPreimageAux_succ]
    cases hpre : f.preimage? c with
    | none => exact ⟨0, Nat.zero_le _, rfl, Or.inr (preimage?_eq_none_iff.mp hpre)⟩
    | some x =>
      obtain ⟨m, hm, hpow, hcase⟩ := ih x
      exact ⟨m + 1, Nat.succ_le_succ hm,
        by rw [applyPow_succ, hpow, Option.bind_some, preimage?_eq_some_iff.mp hpre],
        hcase.imp (congrArg Nat.succ) id⟩

/-- If `f.toFun c = none`, then `f.iterPreimage c ∉ f.img`. -/
theorem iterPreimage_notMem_img {f : PartialPerm n} {c : Fin n} (hc : f.toFun c = none) :
    f.iterPreimage c ∉ f.img := by
  obtain ⟨_, _, hpow, hcase⟩ := applyPow_iterPreimageAux f n c
  exact hcase.elim (fun hm ↦ ((f.lt_of_applyPow_eq_some hc hpow).ne hm).elim) id
/-- If `c ∉ f.img`, then `f.iterPreimage c = c`. -/
theorem iterPreimage_eq_self_of_notMem_img :
    ∀ {n : ℕ} {f : PartialPerm n} {c : Fin n}, c ∉ f.img → f.iterPreimage c = c
  | 0, _, c, _ => c.elim0
  | _ + 1, f, c, hc => by rw [iterPreimage, iterPreimageAux_succ, preimage?_eq_none_iff.mpr hc]
/-- If `f.toFun c = none`, then `f.iterPreimage c` reaches `c` in `< n` steps of `applyPow`. -/
theorem exists_applyPow_iterPreimage {f : PartialPerm n} {c : Fin n} (hc : f.toFun c = none) :
    ∃ k < n, f.applyPow k (f.iterPreimage c) = some c := by
  obtain ⟨m, _, hpow, _⟩ := applyPow_iterPreimageAux f n c
  exact ⟨m, f.lt_of_applyPow_eq_some hc hpow, hpow⟩

private lemma eq_of_notMem_img_of_applyPow_eq {f : PartialPerm n} {s₁ s₂ c : Fin n}
    (hs₁ : s₁ ∉ f.img) (hs₂ : s₂ ∉ f.img) {k₁ k₂ : ℕ}
    (hk₁ : f.applyPow k₁ s₁ = some c) (hk₂ : f.applyPow k₂ s₂ = some c) :
    k₁ = k₂ ∧ s₁ = s₂ := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂ s₁ s₂
  · exact (this hs₂ hs₁ hk₂ hk₁ (Nat.le_of_not_ge hle)).imp Eq.symm Eq.symm
  have hk₂' : f.applyPow ((k₂ - k₁) + k₁) s₂ = some c := by rwa [Nat.sub_add_cancel hle]
  rw [applyPow_add, Option.bind_eq_some_iff] at hk₂'
  rcases hk₂' with ⟨y, hy, hyc⟩
  have hsy : s₁ = y := f.injOn_applyPow k₁ hk₁ hyc; subst hsy
  rcases Nat.eq_zero_or_pos (k₂ - k₁) with h0 | hpos
  · rw [h0, applyPow_zero, Option.some.injEq] at hy; exact ⟨by omega, hy.symm⟩
  · have hstep : f.applyPow ((k₂ - k₁ - 1) + 1) s₂ = some s₁ := by rwa [Nat.sub_add_cancel hpos]
    rw [applyPow_succ, Option.bind_eq_some_iff] at hstep
    rcases hstep with ⟨z, _, hzs⟩; exact (hs₁ (mem_img_iff.mpr ⟨z, hzs⟩)).elim

/-- Uniqueness of the backward endpoint: `s ∉ f.img` reaching `c` (`f.toFun c = none`) equals
`f.iterPreimage c`. -/
theorem eq_iterPreimage_of_applyPow {f : PartialPerm n} {c s : Fin n}
    (hc : f.toFun c = none) (hs : s ∉ f.img) (hpow : ∃ k : ℕ, f.applyPow k s = some c) :
    s = f.iterPreimage c := by
  obtain ⟨k, hk⟩ := hpow; obtain ⟨_, _, hm⟩ := f.exists_applyPow_iterPreimage hc
  exact (eq_of_notMem_img_of_applyPow_eq hs (f.iterPreimage_notMem_img hc) hk hm).2

/-- `PartialPerm.iterPreimage` is injective on `f.domᶜ`. -/
theorem injOn_iterPreimage (f : PartialPerm n) :
    Set.InjOn f.iterPreimage (f.domᶜ : Finset (Fin n)) := by
  intro c₁ hc₁ c₂ hc₂ hEq
  have hc₁' : f.toFun c₁ = none := notMem_dom_iff.mp (Finset.mem_compl.mp (Finset.mem_coe.mp hc₁))
  have hc₂' : f.toFun c₂ = none := notMem_dom_iff.mp (Finset.mem_compl.mp (Finset.mem_coe.mp hc₂))
  obtain ⟨k₁, _, hk₁⟩ := f.exists_applyPow_iterPreimage hc₁'
  obtain ⟨k₂, _, hk₂⟩ := f.exists_applyPow_iterPreimage hc₂'
  rw [← hEq] at hk₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd ((f.applyPow_eq_none_of_lt hlt hk₁ hc₁').symm.trans hk₂) (by simp)
  · exact Option.some.inj (hk₁.symm.trans hk₂)
  · exact absurd ((f.applyPow_eq_none_of_lt hgt hk₂ hc₂').symm.trans hk₁) (by simp)

/-- `PartialPerm.iterPreimage` defines a bijection from `f.domᶜ` onto `f.imgᶜ`. -/
theorem bijOn_iterPreimage (f : PartialPerm n) :
    Set.BijOn f.iterPreimage (f.domᶜ : Finset (Fin n)) (f.imgᶜ : Finset (Fin n)) := by
  have hmaps : Set.MapsTo f.iterPreimage (f.domᶜ : Finset (Fin n)) (f.imgᶜ : Finset (Fin n)) :=
    fun _ hc ↦ Finset.mem_coe.mpr (Finset.mem_compl.mpr (f.iterPreimage_notMem_img
      (notMem_dom_iff.mp (Finset.mem_compl.mp (Finset.mem_coe.mp hc)))))
  exact ⟨hmaps, f.injOn_iterPreimage, Finset.surjOn_of_injOn_of_card_le f.iterPreimage hmaps
    f.injOn_iterPreimage f.card_compl_dom_eq_card_compl_img.ge⟩

end IterPreimage

section PathBoundAndStep

variable {n : ℕ}

private lemma lt_of_le_of_toFun_eq_some {f : PartialPerm n} {t x y : Fin n}
    (hinv : ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v → u < v ∨ (u < t ∧ v ≤ u))
    (hfx : f.toFun x = some y) (hyt : y ≤ t) : x < t := by
  rcases hinv x (mem_dom_iff_exists.mpr ⟨y, hfx⟩) y hfx with hxy | ⟨hxt, _⟩
  · exact lt_of_lt_of_le hxy hyt
  · exact hxt

/-- Path-bound lemma: under the exceedance-or-bounded-deficiency invariant relative to `t`, any
`x` reaching `t` under `f.applyPow` satisfies `x ≤ t`. -/
theorem le_of_applyPow_eq_some {f : PartialPerm n} {t x : Fin n} {k : ℕ}
    (hinv : ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v → u < v ∨ (u < t ∧ v ≤ u))
    (hk : f.applyPow k x = some t) : x ≤ t := by
  induction k generalizing x with
  | zero => simp only [applyPow_zero, Option.some.injEq] at hk; exact hk.le
  | succ k ih =>
    rw [applyPow_succ_left, Option.bind_eq_some_iff] at hk
    rcases hk with ⟨y, hxy, hyt⟩; exact (lt_of_le_of_toFun_eq_some hinv hxy (ih hyt)).le

/-- Strict path-bound lemma: every `x` reaching `t` in at least one step satisfies `x < t`. -/
theorem lt_of_applyPow_succ_eq_some {f : PartialPerm n} {t x : Fin n} {k : ℕ}
    (hinv : ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v → u < v ∨ (u < t ∧ v ≤ u))
    (hk : f.applyPow (k + 1) x = some t) : x < t := by
  rw [applyPow_succ_left, Option.bind_eq_some_iff] at hk
  rcases hk with ⟨y, hxy, hyt⟩
  exact lt_of_le_of_toFun_eq_some hinv hxy (le_of_applyPow_eq_some hinv hyt)

/-- Under the path-bound invariant at `t ∉ f.dom`, `f.iterPreimage t ≤ t`. -/
theorem iterPreimage_le_of_notMem_dom {f : PartialPerm n} {t : Fin n}
    (hinv : ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v → u < v ∨ (u < t ∧ v ≤ u))
    (ht : t ∉ f.dom) : f.iterPreimage t ≤ t := by
  obtain ⟨_, _, hk⟩ := f.exists_applyPow_iterPreimage (notMem_dom_iff.mp ht)
  exact le_of_applyPow_eq_some hinv hk

/-- Under the path-bound invariant at `t ∉ f.dom`, if `t ∈ f.img` then `f.iterPreimage t < t`. -/
theorem iterPreimage_lt_of_mem_img {f : PartialPerm n} {t : Fin n}
    (hinv : ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v → u < v ∨ (u < t ∧ v ≤ u))
    (ht : t ∉ f.dom) (htimg : t ∈ f.img) : f.iterPreimage t < t := by
  obtain ⟨k, _, hk⟩ := f.exists_applyPow_iterPreimage (notMem_dom_iff.mp ht)
  cases k with
  | zero =>
    simp only [applyPow_zero, Option.some.injEq] at hk
    rw [← hk] at htimg; exact (f.iterPreimage_notMem_img (notMem_dom_iff.mp ht) htimg).elim
  | succ k => exact lt_of_applyPow_succ_eq_some hinv hk

private lemma applyPow_extend_eq_of_applyPow {f : PartialPerm n} {t d s c : Fin n}
    (ht : f.toFun t = none) (hd : d ∉ f.img) {k : ℕ}
    (hk : f.applyPow k s = some c) : (f.extend t d ht hd).applyPow k s = some c := by
  induction k generalizing s with
  | zero => simpa using hk
  | succ k ih =>
    rw [applyPow_succ_left, Option.bind_eq_some_iff] at hk ⊢
    rcases hk with ⟨y, hsy, hyc⟩
    have hst : s ≠ t := by rintro rfl; simp [ht] at hsy
    exact ⟨y, by simp [hst, hsy], ih hyc⟩

private lemma iterPreimage_extend_eq_of_ne_img {f : PartialPerm n} {t d u : Fin n}
    (ht : f.toFun t = none) (hd : d ∉ f.img)
    (hu : u ∉ (f.extend t d ht hd).dom) (hne_img : f.iterPreimage u ≠ d) :
    (f.extend t d ht hd).iterPreimage u = f.iterPreimage u := by
  have hut : u ≠ t := fun h ↦ hu (by simp [h])
  have hu_none : f.toFun u = none := notMem_dom_iff.mp (fun h ↦ hu (by simp [h]))
  have hs_not : f.iterPreimage u ∉ (f.extend t d ht hd).img := by
    rw [img_extend, Finset.mem_insert, not_or]; exact ⟨hne_img, f.iterPreimage_notMem_img hu_none⟩
  obtain ⟨k, _, hk⟩ := f.exists_applyPow_iterPreimage hu_none
  exact (eq_iterPreimage_of_applyPow (by simp [hut, hu_none]) hs_not
    ⟨k, applyPow_extend_eq_of_applyPow ht hd hk⟩).symm

/-- Self-closing at `t` leaves `iterPreimage u` unchanged for every `u` outside `f'.dom`. -/
theorem iterPreimage_extend_self_ne (f : PartialPerm n) {t : Fin n} (ht : f.toFun t = none)
    (hnot : f.iterPreimage t ∉ f.img) :
    ∀ u ∉ (f.extend t (f.iterPreimage t) ht hnot).dom,
      (f.extend t (f.iterPreimage t) ht hnot).iterPreimage u = f.iterPreimage u := by
  intro u hu
  have hut : u ≠ t := fun h ↦ hu (by simp [h])
  have hne : f.iterPreimage u ≠ f.iterPreimage t := fun hEq ↦ hut (f.injOn_iterPreimage
    (Finset.mem_compl.mpr (fun h ↦ hu (by simp [h])))
    (Finset.mem_compl.mpr (notMem_dom_iff.mpr ht)) hEq)
  exact iterPreimage_extend_eq_of_ne_img ht hnot hu hne

private lemma pow_perm_eq_of_applyPow_extend {f f' : PartialPerm n} {s : Fin n}
    (σ : Perm (Fin n)) (hf : ∀ x ∈ f.dom, f'.toFun x = f.toFun x)
    (hσ : ∀ x ∈ f'.dom, f'.toFun x = some (σ x)) :
    ∀ {j : ℕ} {y : Fin n}, f.applyPow j s = some y → (σ ^ j) s = y := by
  intro j; induction j with
  | zero => intro y hy; simpa using hy
  | succ j ih =>
    intro y hy; rw [applyPow_succ, Option.bind_eq_some_iff] at hy
    rcases hy with ⟨z, hsz, hzy⟩
    have hfz' : f'.toFun z = some y := (hf z (mem_dom_iff_exists.mpr ⟨y, hzy⟩)).trans hzy
    have hσz : σ z = y :=
      Option.some.inj ((hσ z (mem_dom_iff_exists.mpr ⟨y, hfz'⟩)).symm.trans hfz')
    rw [pow_succ', Perm.mul_apply, ih hsz, hσz]

private lemma agree_on_dom_extend {f : PartialPerm n} {t d : Fin n}
    (ht : f.toFun t = none) (hd : d ∉ f.img) :
    ∀ u ∈ f.dom, (f.extend t d ht hd).toFun u = f.toFun u := by
  intro u hu
  have hut : u ≠ t := fun h ↦ by simp [h, notMem_dom_iff.mpr ht] at hu
  simp [hut]

/-- Membership characterization of `σ.permOrbit t` after self-closing `t ↦ f.iterPreimage t`. -/
theorem mem_permOrbit_of_extend_self {f : PartialPerm n} {t x : Fin n} (ht : f.toFun t = none)
    (hnot : f.iterPreimage t ∉ f.img) (σ : Perm (Fin n))
    (hσ : ∀ u ∈ (f.extend t (f.iterPreimage t) ht hnot).dom,
      (f.extend t (f.iterPreimage t) ht hnot).toFun u = some (σ u)) :
    x ∈ σ.permOrbit t ↔ ∃ k : ℕ, f.applyPow k (f.iterPreimage t) = some x := by
  set s := f.iterPreimage t; set f' := f.extend t s ht hnot
  have hagree := agree_on_dom_extend ht hnot
  obtain ⟨m, _, hm⟩ := f.exists_applyPow_iterPreimage ht
  have hpow_m : (σ ^ m) s = t := pow_perm_eq_of_applyPow_extend σ hagree hσ hm
  have hσt : σ t = s := Option.some.inj ((hσ t (by simp [f'])).symm.trans (by simp [f']))
  have hperiod : (σ ^ (m + 1)) s = s := by rw [pow_succ', Perm.mul_apply, hpow_m, hσt]
  have hpow_mod : ∀ r : ℕ, (σ ^ r) s = (σ ^ (r % (m + 1))) s := fun r ↦ by
    have hmul : ∀ q : ℕ, (σ ^ ((m + 1) * q)) s = s := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hperiod, ih]
    conv_lhs => rw [(Nat.mod_add_div r (m + 1)).symm, pow_add, Perm.mul_apply, hmul]
  have hst : σ.SameCycle s t := ⟨(m : ℤ), by simpa using hpow_m⟩
  constructor
  · intro hx; obtain ⟨r, hr⟩ := (hst.trans (mem_permOrbit.mp hx)).exists_nat_pow_eq
    have hrem_le : r % (m + 1) ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt r (Nat.succ_pos m))
    obtain ⟨y, hy, _⟩ := f.applyPow_eq_some_of_le hrem_le hm
    exact ⟨r % (m + 1), by
      rw [hy, ← pow_perm_eq_of_applyPow_extend σ hagree hσ hy, ← hpow_mod, hr]⟩
  · rintro ⟨k, hk⟩
    exact mem_permOrbit.mpr
      (hst.symm.trans ⟨(k : ℤ), by simpa using pow_perm_eq_of_applyPow_extend σ hagree hσ hk⟩)

/-- Set-level characterization of `σ.permOrbit t` after self-closing `t ↦ f.iterPreimage t`. -/
theorem permOrbit_of_extend_self {f : PartialPerm n} {t : Fin n} (ht : f.toFun t = none)
    (hnot : f.iterPreimage t ∉ f.img) (σ : Perm (Fin n))
    (hσ : ∀ u ∈ (f.extend t (f.iterPreimage t) ht hnot).dom,
      (f.extend t (f.iterPreimage t) ht hnot).toFun u = some (σ u)) :
    (σ.permOrbit t : Set (Fin n)) = {x | ∃ k : ℕ, f.applyPow k (f.iterPreimage t) = some x} :=
  Set.ext fun _ ↦ mem_permOrbit_of_extend_self ht hnot σ hσ

/-- Combined with the path-bound invariant at `t`, self-closing makes `t` the maximum of
`σ.permOrbit t`. -/
theorem permOrbit_le_of_extend_self {f : PartialPerm n} {t : Fin n} (ht : f.toFun t = none)
    (hnot : f.iterPreimage t ∉ f.img)
    (hinv : ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v → u < v ∨ (u < t ∧ v ≤ u))
    (σ : Perm (Fin n))
    (hσ : ∀ u ∈ (f.extend t (f.iterPreimage t) ht hnot).dom,
      (f.extend t (f.iterPreimage t) ht hnot).toFun u = some (σ u)) :
    ∀ x ∈ σ.permOrbit t, x ≤ t := by
  intro x hx; obtain ⟨k, hk⟩ := (mem_permOrbit_of_extend_self ht hnot σ hσ).mp hx
  obtain ⟨m, _, hm⟩ := f.exists_applyPow_iterPreimage ht
  have hk_le : k ≤ m := by
    by_contra hgt
    exact absurd ((f.applyPow_eq_none_of_lt (Nat.lt_of_not_ge hgt) hm ht).symm.trans hk) (by simp)
  obtain ⟨y, hy, hyt⟩ := f.applyPow_eq_some_of_le hk_le hm
  exact le_of_applyPow_eq_some hinv ((Option.some.inj (hk.symm.trans hy)) ▸ hyt)

/-- Every element `y ≠ t` in `σ.permOrbit t` after self-closing fails to be its orbit maximum. -/
theorem not_permOrbit_le_of_mem_permOrbit_extend_self {f : PartialPerm n} {t : Fin n}
    (ht : f.toFun t = none) (hnot : f.iterPreimage t ∉ f.img)
    (hinv : ∀ u ∈ f.dom, ∀ v : Fin n, f.toFun u = some v → u < v ∨ (u < t ∧ v ≤ u))
    (σ : Perm (Fin n))
    (hσ : ∀ u ∈ (f.extend t (f.iterPreimage t) ht hnot).dom,
      (f.extend t (f.iterPreimage t) ht hnot).toFun u = some (σ u))
    {y : Fin n} (hy : y ∈ σ.permOrbit t) (hy_ne : y ≠ t) :
    ¬ ∀ x ∈ σ.permOrbit y, x ≤ y := fun hmax ↦
  hy_ne (le_antisymm (permOrbit_le_of_extend_self ht hnot hinv σ hσ y hy)
    (hmax t (mem_permOrbit.mpr (mem_permOrbit.mp hy).symm)))

/-- Path-merging `t ↦ f.iterPreimage t'` updates `iterPreimage t'` to `f.iterPreimage t`. -/
theorem iterPreimage_extend_merge_eq (f : PartialPerm n) {t t' : Fin n}
    (ht : f.toFun t = none) (ht' : f.toFun t' = none) (hne : t' ≠ t)
    (hnot : f.iterPreimage t' ∉ f.img) :
    (f.extend t (f.iterPreimage t') ht hnot).iterPreimage t' = f.iterPreimage t := by
  set s := f.iterPreimage t; set f' := f.extend t (f.iterPreimage t') ht hnot
  have hne_ss' : s ≠ f.iterPreimage t' := fun hEq ↦ hne.symm (f.injOn_iterPreimage
    (Finset.mem_compl.mpr (notMem_dom_iff.mpr ht))
    (Finset.mem_compl.mpr (notMem_dom_iff.mpr ht')) hEq)
  have hs_not : s ∉ f'.img := by
    rw [img_extend, Finset.mem_insert, not_or]; exact ⟨hne_ss', f.iterPreimage_notMem_img ht⟩
  obtain ⟨k, _, hk⟩ := f.exists_applyPow_iterPreimage ht
  obtain ⟨k', _, hk'⟩ := f.exists_applyPow_iterPreimage ht'
  have hstep : f'.applyPow (k + 1 + k') s = some t' := by
    rw [applyPow_add, applyPow_succ, applyPow_extend_eq_of_applyPow ht hnot hk, Option.bind_some]
    simpa [f'] using applyPow_extend_eq_of_applyPow ht hnot hk'
  exact (eq_iterPreimage_of_applyPow (by simp [f', hne, ht']) hs_not ⟨k + 1 + k', hstep⟩).symm

/-- Path-merging `t ↦ f.iterPreimage t'` leaves `iterPreimage u` unchanged for `u ≠ t'` outside
the extended domain. -/
theorem iterPreimage_extend_merge_ne (f : PartialPerm n) {t t' : Fin n}
    (ht : f.toFun t = none) (ht' : f.toFun t' = none)
    (hnot : f.iterPreimage t' ∉ f.img) :
    ∀ u ∉ (f.extend t (f.iterPreimage t') ht hnot).dom, u ≠ t' →
      (f.extend t (f.iterPreimage t') ht hnot).iterPreimage u = f.iterPreimage u := by
  intro u hu hut'
  have hne : f.iterPreimage u ≠ f.iterPreimage t' := fun hEq ↦ hut' (f.injOn_iterPreimage
    (Finset.mem_compl.mpr (fun h ↦ hu (by simp [h])))
    (Finset.mem_compl.mpr (notMem_dom_iff.mpr ht')) hEq)
  exact iterPreimage_extend_eq_of_ne_img ht hnot hu hne

/-- After path-merging `t ↦ f.iterPreimage t'`, any extending `σ` places `t'` in `σ.permOrbit t`. -/
theorem mem_permOrbit_of_extend_merge {f : PartialPerm n} {t t' : Fin n}
    (ht : f.toFun t = none) (ht' : f.toFun t' = none) (hnot : f.iterPreimage t' ∉ f.img)
    (σ : Perm (Fin n))
    (hσ : ∀ u ∈ (f.extend t (f.iterPreimage t') ht hnot).dom,
      (f.extend t (f.iterPreimage t') ht hnot).toFun u = some (σ u)) :
    t' ∈ σ.permOrbit t := by
  set s' := f.iterPreimage t'; set f' := f.extend t s' ht hnot
  have hσt : σ t = s' := Option.some.inj ((hσ t (by simp [f'])).symm.trans (by simp [f']))
  obtain ⟨k', _, hk'⟩ := f.exists_applyPow_iterPreimage ht'
  exact mem_permOrbit.mpr ⟨((k' + 1 : ℕ) : ℤ), by
    rw [zpow_natCast, pow_succ, Perm.mul_apply, hσt,
      pow_perm_eq_of_applyPow_extend σ (agree_on_dom_extend ht hnot) hσ hk']⟩

/-- After path-merging `t ↦ f.iterPreimage t'` with `t < t'`, `t` is not the maximum of
`σ.permOrbit t`. -/
theorem not_permOrbit_le_of_extend_merge {f : PartialPerm n} {t t' : Fin n}
    (ht : f.toFun t = none) (ht' : f.toFun t' = none) (hnot : f.iterPreimage t' ∉ f.img)
    (hlt : t < t') (σ : Perm (Fin n))
    (hσ : ∀ u ∈ (f.extend t (f.iterPreimage t') ht hnot).dom,
      (f.extend t (f.iterPreimage t') ht hnot).toFun u = some (σ u)) :
    ¬ ∀ x ∈ σ.permOrbit t, x ≤ t :=
  fun hmax ↦ absurd (hmax t' (mem_permOrbit_of_extend_merge ht ht' hnot σ hσ)) (not_le_of_gt hlt)

end PathBoundAndStep

section CycleMaxCharacterization

variable {n : ℕ}

private def ChainStep (f f' : PartialPerm n) (t : Fin n) (ht : f.toFun t = none) : Prop :=
  f' = f.extend t (f.iterPreimage t) ht (f.iterPreimage_notMem_img ht) ∨
  ∃ (t' : Fin n) (ht' : f.toFun t' = none),
    t < t' ∧ f.iterPreimage t' < t ∧
    f' = f.extend t (f.iterPreimage t') ht (f.iterPreimage_notMem_img ht')

private lemma chain_step_notMem_dom {f₀ : PartialPerm n}
    {ts : List (Fin n)} (hts_sorted : ts.Pairwise (· < ·))
    (hts_mem : ∀ x : Fin n, x ∈ ts ↔ x ∉ f₀.dom) {F : Fin (ts.length + 1) → PartialPerm n}
    {k : ℕ} (hk : k < ts.length)
    (hdom : ∀ x : Fin n, x ∈ (F ⟨k, Nat.lt_trans hk (Nat.lt_succ_self _)⟩).dom ↔
      x ∈ f₀.dom ∨ ∃ (j : ℕ) (hj : j < k), ts[j]'(lt_trans hj hk) = x) :
    ts[k] ∉ (F ⟨k, Nat.lt_trans hk (Nat.lt_succ_self _)⟩).dom := by
  rw [hdom]; rintro (h₀ | ⟨j, hj, hEq⟩)
  · exact (hts_mem ts[k]).mp (List.getElem_mem _) h₀
  · exact (hts_sorted.rel_getElem_of_lt (lt_trans hj hk) hk hj).ne hEq

private lemma chain_dom_and_agree {f₀ : PartialPerm n}
    (ts : List (Fin n)) (hts_sorted : ts.Pairwise (· < ·))
    (hts_mem : ∀ x : Fin n, x ∈ ts ↔ x ∉ f₀.dom)
    (F : Fin (ts.length + 1) → PartialPerm n) (hF₀ : F 0 = f₀)
    (hstep : ∀ (r : Fin ts.length) (ht : (F r.castSucc).toFun ts[r] = none),
      ChainStep (F r.castSucc) (F r.succ) ts[r] ht) :
    (∀ (k : ℕ) (hk : k ≤ ts.length) (x : Fin n),
      x ∈ (F ⟨k, Nat.lt_succ_of_le hk⟩).dom ↔
        x ∈ f₀.dom ∨ ∃ (j : ℕ) (hj : j < k), ts[j]'(lt_of_lt_of_le hj hk) = x) ∧
    (∀ (k : ℕ) (hk : k ≤ ts.length) (x : Fin n),
      x ∈ (F ⟨k, Nat.lt_succ_of_le hk⟩).dom →
      (F (Fin.last ts.length)).toFun x = (F ⟨k, Nat.lt_succ_of_le hk⟩).toFun x) := by
  have hdom : ∀ (k : ℕ) (hk : k ≤ ts.length) (x : Fin n),
      x ∈ (F ⟨k, Nat.lt_succ_of_le hk⟩).dom ↔
        x ∈ f₀.dom ∨ ∃ (j : ℕ) (hj : j < k), ts[j]'(lt_of_lt_of_le hj hk) = x := by
    intro k; induction k with
    | zero => intro _ x; change x ∈ (F 0).dom ↔ _; simp [hF₀]
    | succ k ih =>
      intro hk x; let r : Fin ts.length := ⟨k, hk⟩
      have ht : (F r.castSucc).toFun ts[r] = none :=
        notMem_dom_iff.mp (chain_step_notMem_dom hts_sorted hts_mem hk (ih (Nat.le_of_succ_le hk)))
      have hdom_succ : (F r.succ).dom = insert ts[r] (F r.castSucc).dom := by
        rcases hstep r ht with hsc | ⟨t', _, _, _, hpm⟩ <;> [simp [hsc]; simp [hpm]]
      change x ∈ (F r.succ).dom ↔ _; rw [hdom_succ, Finset.mem_insert]
      change x = ts[k] ∨ x ∈ (F ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).dom ↔ _
      rw [ih (Nat.le_of_succ_le hk)]
      refine ⟨?_, ?_⟩
      · rintro (rfl | h₀ | ⟨j, hj, hEq⟩)
        · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
        · exact Or.inl h₀
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hEq⟩
      · rintro (h₀ | ⟨j, hj, hEq⟩)
        · exact Or.inr (Or.inl h₀)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          exacts [Or.inr (Or.inr ⟨j, hlt, hEq⟩), Or.inl hEq.symm]
  have hstep_agree : ∀ (k : ℕ) (hk : k ≤ ts.length) (x : Fin n),
      x ∈ (F ⟨k, Nat.lt_succ_of_le hk⟩).dom → ∀ (m : ℕ) (hm : m ≤ ts.length), k ≤ m →
      (F ⟨m, Nat.lt_succ_of_le hm⟩).toFun x = (F ⟨k, Nat.lt_succ_of_le hk⟩).toFun x := by
    intro k hk x hx m; induction m with
    | zero => intro hm hkm; obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm; rfl
    | succ m ih =>
      intro hm hkm; rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
      · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt; let r : Fin ts.length := ⟨m, hm⟩
        have hxt : x ≠ ts[r] := by
          intro hEq; subst hEq
          rcases (hdom k hk ts[r]).mp hx with h₀ | ⟨j, hj, hEq⟩
          · exact (hts_mem ts[r]).mp (List.getElem_mem _) h₀
          · exact (hts_sorted.rel_getElem_of_lt (lt_of_lt_of_le hj hk) hm
              (lt_of_lt_of_le hj hkm')).ne hEq
        have ht : (F r.castSucc).toFun ts[r] = none := notMem_dom_iff.mp
          (chain_step_notMem_dom hts_sorted hts_mem hm (hdom m (Nat.le_of_succ_le hm)))
        have hto : (F r.succ).toFun x = (F r.castSucc).toFun x := by
          rcases hstep r ht with hsc | ⟨t', _, _, _, hpm⟩ <;>
            [rw [hsc, extend_toFun]; rw [hpm, extend_toFun]] <;>
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hxt
        exact hto.trans (ih (Nat.le_of_succ_le hm) hkm')
      · rfl
  exact ⟨hdom, fun k hk x hx ↦ hstep_agree k hk x hx ts.length le_rfl hk⟩

/-- The final partial permutation in a sequential extension chain over `f₀.domᶜ` has full domain
`Finset.univ`. -/
theorem dom_chain_last_eq_univ {f₀ : PartialPerm n}
    (ts : List (Fin n)) (hts_sorted : ts.Pairwise (· < ·))
    (hts_mem : ∀ x : Fin n, x ∈ ts ↔ x ∉ f₀.dom)
    (F : Fin (ts.length + 1) → PartialPerm n) (hF₀ : F 0 = f₀)
    (hstep : ∀ (r : Fin ts.length) (ht : (F r.castSucc).toFun ts[r] = none),
      F r.succ = (F r.castSucc).extend ts[r] ((F r.castSucc).iterPreimage ts[r]) ht
        ((F r.castSucc).iterPreimage_notMem_img ht) ∨
      ∃ (t' : Fin n) (ht' : (F r.castSucc).toFun t' = none),
        ts[r] < t' ∧ (F r.castSucc).iterPreimage t' < ts[r] ∧
        F r.succ = (F r.castSucc).extend ts[r] ((F r.castSucc).iterPreimage t') ht
          ((F r.castSucc).iterPreimage_notMem_img ht')) :
    (F (Fin.last ts.length)).dom = Finset.univ := by
  have hdom := (chain_dom_and_agree ts hts_sorted hts_mem F hF₀ hstep).1
  ext x; simp only [Finset.mem_univ, iff_true]
  change x ∈ (F ⟨ts.length, Nat.lt_succ_of_le le_rfl⟩).dom; rw [hdom ts.length le_rfl]
  by_cases hx : x ∈ f₀.dom
  · exact Or.inl hx
  · obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp ((hts_mem x).mpr hx); exact Or.inr ⟨j, hj, hEq⟩

private lemma chain_pathBound {f₀ : PartialPerm n}
    (hexc : ∀ x ∈ f₀.dom, ∀ y : Fin n, f₀.toFun x = some y → x < y)
    (ts : List (Fin n)) (hts_sorted : ts.Pairwise (· < ·))
    (hts_mem : ∀ x : Fin n, x ∈ ts ↔ x ∉ f₀.dom)
    (F : Fin (ts.length + 1) → PartialPerm n) (hF₀ : F 0 = f₀)
    (hstep : ∀ (r : Fin ts.length) (ht : (F r.castSucc).toFun ts[r] = none),
      ChainStep (F r.castSucc) (F r.succ) ts[r] ht) :
    ∀ (r : Fin ts.length) (u : Fin n), u ∈ (F r.castSucc).dom → ∀ v : Fin n,
      (F r.castSucc).toFun u = some v → u < v ∨ (u < ts[r] ∧ v ≤ u) := by
  have hdom := (chain_dom_and_agree ts hts_sorted hts_mem F hF₀ hstep).1
  intro ⟨k, hk⟩; induction k with
  | zero =>
    intro u hu v huv; have hz : (⟨0, hk⟩ : Fin ts.length).castSucc = 0 := rfl
    rw [hz, hF₀] at hu huv; exact Or.inl (hexc u hu v huv)
  | succ k ih =>
    have hk' : k < ts.length := Nat.lt_of_succ_lt hk; have ih' := ih hk'
    have hlt_step : ts[k] < ts[k + 1] := hts_sorted.rel_getElem_of_lt hk' hk (Nat.lt_succ_self k)
    let rk : Fin ts.length := ⟨k, hk'⟩
    have hrk_not : ts[rk] ∉ (F rk.castSucc).dom :=
      chain_step_notMem_dom hts_sorted hts_mem hk' (hdom k hk'.le)
    have ht : (F rk.castSucc).toFun ts[rk] = none := notMem_dom_iff.mp hrk_not
    intro u hu v huv; change u ∈ (F rk.succ).dom at hu; change (F rk.succ).toFun u = some v at huv
    have hd_le : ∃ d : Fin n, d ≤ ts[rk] ∧ (∀ x : Fin n, (F rk.succ).toFun x =
        if x = ts[rk] then some d else (F rk.castSucc).toFun x) := by
      rcases hstep rk ht with hsc | ⟨t', _, _, hdt', hpm⟩
      · exact ⟨_, iterPreimage_le_of_notMem_dom ih' hrk_not, fun x ↦ by rw [hsc, extend_toFun]⟩
      · exact ⟨_, hdt'.le, fun x ↦ by rw [hpm, extend_toFun]⟩
    rcases hd_le with ⟨d, hd, hfun⟩; rw [hfun] at huv
    by_cases hut : u = ts[rk]
    · subst hut; simp only [↓reduceIte, Option.some.injEq] at huv; subst huv
      exact Or.inr ⟨hlt_step, hd⟩
    · simp only [hut, ↓reduceIte] at huv
      exact (ih' u (mem_dom_iff_exists.mpr ⟨v, huv⟩) v huv).imp id
        fun ⟨hutk, hvu⟩ ↦ ⟨lt_trans hutk hlt_step, hvu⟩

private lemma chain_sigma_at_step {f₀ : PartialPerm n}
    {ts : List (Fin n)} {F : Fin (ts.length + 1) → PartialPerm n}
    (hdom : ∀ (k : ℕ) (hk : k ≤ ts.length) (x : Fin n),
      x ∈ (F ⟨k, Nat.lt_succ_of_le hk⟩).dom ↔
        x ∈ f₀.dom ∨ ∃ (j : ℕ) (hj : j < k), ts[j]'(lt_of_lt_of_le hj hk) = x)
    (hagree : ∀ (k : ℕ) (hk : k ≤ ts.length) (x : Fin n),
      x ∈ (F ⟨k, Nat.lt_succ_of_le hk⟩).dom →
      (F (Fin.last ts.length)).toFun x = (F ⟨k, Nat.lt_succ_of_le hk⟩).toFun x)
    (σ : Perm (Fin n))
    (hσ : ∀ x ∈ (F (Fin.last ts.length)).dom, (F (Fin.last ts.length)).toFun x = some (σ x))
    (r : Fin ts.length) {d : Fin n} (hd : d ∉ (F r.castSucc).img)
    (ht : (F r.castSucc).toFun ts[r] = none)
    (hsucc : F r.succ = (F r.castSucc).extend ts[r] d ht hd) : σ ts[r] = d := by
  have hmem_last : ts[r] ∈ (F (Fin.last ts.length)).dom := by
    change ts[r] ∈ (F ⟨ts.length, Nat.lt_succ_of_le le_rfl⟩).dom
    rw [hdom ts.length le_rfl]; exact Or.inr ⟨r.1, r.isLt, rfl⟩
  have hmem_succ : ts[r] ∈ (F r.succ).dom := by
    rw [hsucc, dom_extend]; exact Finset.mem_insert_self _ _
  have hft : (F r.succ).toFun ts[r] = some d := by rw [hsucc, extend_toFun]; simp
  exact Option.some.inj
    (((hagree (r.1 + 1) r.isLt ts[r] hmem_succ).symm.trans (hσ ts[r] hmem_last)).symm.trans hft)

/-- General cycle-maximum characterization along a sequential extension chain: for every
`v : Fin n`, all elements of `σ.permOrbit v` are at most `v` if and only if `v = ts[r]` for some
step `r` where `σ v = (F r.castSucc).iterPreimage v` (the self-close branch). -/
theorem permOrbit_le_iff_selfClose_of_chain {f₀ : PartialPerm n}
    (hexc : ∀ x ∈ f₀.dom, ∀ y : Fin n, f₀.toFun x = some y → x < y)
    (ts : List (Fin n)) (hts_sorted : ts.Pairwise (· < ·))
    (hts_mem : ∀ x : Fin n, x ∈ ts ↔ x ∉ f₀.dom)
    (F : Fin (ts.length + 1) → PartialPerm n) (hF₀ : F 0 = f₀)
    (hstep : ∀ (r : Fin ts.length) (ht : (F r.castSucc).toFun ts[r] = none),
      F r.succ = (F r.castSucc).extend ts[r] ((F r.castSucc).iterPreimage ts[r]) ht
        ((F r.castSucc).iterPreimage_notMem_img ht) ∨
      ∃ (t' : Fin n) (ht' : (F r.castSucc).toFun t' = none),
        ts[r] < t' ∧ (F r.castSucc).iterPreimage t' < ts[r] ∧
        F r.succ = (F r.castSucc).extend ts[r] ((F r.castSucc).iterPreimage t') ht
          ((F r.castSucc).iterPreimage_notMem_img ht'))
    (σ : Perm (Fin n))
    (hσ : ∀ x ∈ (F (Fin.last ts.length)).dom, (F (Fin.last ts.length)).toFun x = some (σ x))
    (v : Fin n) :
    (∀ x ∈ σ.permOrbit v, x ≤ v) ↔
      ∃ r : Fin ts.length, ts[r] = v ∧ σ v = (F r.castSucc).iterPreimage v := by
  have hda := chain_dom_and_agree ts hts_sorted hts_mem F hF₀ hstep
  have hdom := hda.1; have hagree := hda.2
  have hinv := chain_pathBound hexc ts hts_sorted hts_mem F hF₀ hstep
  have hσ_of_step : ∀ (k : ℕ) (hk : k ≤ ts.length) (x : Fin n),
      x ∈ (F ⟨k, Nat.lt_succ_of_le hk⟩).dom →
      (F ⟨k, Nat.lt_succ_of_le hk⟩).toFun x = some (σ x) := fun k hk x hx ↦ by
    have hx_last : x ∈ (F (Fin.last ts.length)).dom := by
      change x ∈ (F ⟨ts.length, Nat.lt_succ_of_le le_rfl⟩).dom; rw [hdom ts.length le_rfl]
      exact (hdom k hk x).mp hx |>.imp id fun ⟨j, hj, hEq⟩ ↦ ⟨j, lt_of_lt_of_le hj hk, hEq⟩
    exact (hagree k hk x hx).symm.trans (hσ x hx_last)
  have hnot_dom0 : ∀ hv : v ∈ f₀.dom, ¬ ∀ x ∈ σ.permOrbit v, x ≤ v := fun hv hmax ↦
    absurd (hmax (σ v) ((apply_mem_permOrbit_iff σ v v).mpr (self_mem_permOrbit σ v)))
      (not_le_of_gt (hexc v hv (σ v) (hF₀ ▸ hσ_of_step 0 (Nat.zero_le _) v (hF₀ ▸ hv))))
  constructor
  · intro hmax; have hv_not : v ∉ f₀.dom := fun hv ↦ hnot_dom0 hv hmax
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp ((hts_mem v).mpr hv_not)
    let r : Fin ts.length := ⟨j, hj⟩
    have ht : (F r.castSucc).toFun ts[r] = none :=
      notMem_dom_iff.mp (chain_step_notMem_dom hts_sorted hts_mem hj (hdom j (Nat.le_of_lt hj)))
    rcases hstep r ht with hsc | ⟨t', ht', hlt, _, hpm⟩
    · refine ⟨r, hEq, ?_⟩
      have hσv := chain_sigma_at_step hdom hagree σ hσ r
        ((F r.castSucc).iterPreimage_notMem_img ht) ht hsc
      have htsr : ts[r] = v := hEq; rwa [htsr] at hσv
    · exact (not_permOrbit_le_of_extend_merge ht ht'
        ((F r.castSucc).iterPreimage_notMem_img ht') hlt σ
        (hpm ▸ hσ_of_step (j + 1) hj) (hEq ▸ hmax)).elim
  · rintro ⟨r, htsr, hσv⟩
    have hr_not : ts[r] ∉ (F r.castSucc).dom :=
      chain_step_notMem_dom hts_sorted hts_mem r.isLt (hdom r.1 (Nat.le_of_lt r.isLt))
    have ht : (F r.castSucc).toFun ts[r] = none := notMem_dom_iff.mp hr_not
    rcases hstep r ht with hsc | ⟨t', ht', hlt, _, hpm⟩
    · rw [← htsr]; exact permOrbit_le_of_extend_self ht
        ((F r.castSucc).iterPreimage_notMem_img ht) (hinv r) σ (hsc ▸ hσ_of_step (r.1 + 1) r.isLt)
    · have hσt := chain_sigma_at_step hdom hagree σ hσ r
        ((F r.castSucc).iterPreimage_notMem_img ht') ht hpm
      exact (hlt.ne' ((F r.castSucc).injOn_iterPreimage
        (Finset.mem_compl.mpr (notMem_dom_iff.mpr ht'))
        (Finset.mem_compl.mpr hr_not) (by rw [← hσt, htsr, hσv]))).elim

/-- Predicate-parameterized cycle-maximum characterization along a sequential extension chain over
`ts`: `v` is the maximum of `σ.permOrbit v` if and only if `v ∈ f₀.domᶜ` and `selfClose v` holds. -/
theorem permOrbit_le_iff_of_selfClosePred {f₀ : PartialPerm n}
    (hexc : ∀ x ∈ f₀.dom, ∀ y : Fin n, f₀.toFun x = some y → x < y)
    (ts : List (Fin n)) (hts_sorted : ts.Pairwise (· < ·))
    (hts_mem : ∀ x : Fin n, x ∈ ts ↔ x ∉ f₀.dom)
    (F : Fin (ts.length + 1) → PartialPerm n) (hF₀ : F 0 = f₀)
    (selfClose : Fin n → Prop)
    (hstep : ∀ (r : Fin ts.length) (ht : (F r.castSucc).toFun ts[r] = none),
      (selfClose ts[r] →
        F r.succ = (F r.castSucc).extend ts[r] ((F r.castSucc).iterPreimage ts[r]) ht
          ((F r.castSucc).iterPreimage_notMem_img ht)) ∧
      (¬ selfClose ts[r] →
        ∃ (t' : Fin n) (ht' : (F r.castSucc).toFun t' = none),
          ts[r] < t' ∧ (F r.castSucc).iterPreimage t' < ts[r] ∧
          F r.succ = (F r.castSucc).extend ts[r] ((F r.castSucc).iterPreimage t') ht
            ((F r.castSucc).iterPreimage_notMem_img ht')))
    (σ : Perm (Fin n))
    (hσ : ∀ x ∈ (F (Fin.last ts.length)).dom, (F (Fin.last ts.length)).toFun x = some (σ x))
    (v : Fin n) :
    (∀ x ∈ σ.permOrbit v, x ≤ v) ↔ v ∈ f₀.domᶜ ∧ selfClose v := by
  have hstep' : ∀ (r : Fin ts.length) (ht : (F r.castSucc).toFun ts[r] = none),
      ChainStep (F r.castSucc) (F r.succ) ts[r] ht := fun r ht ↦ by
    by_cases hsc : selfClose ts[r]
    · exact Or.inl ((hstep r ht).1 hsc)
    · exact Or.inr ((hstep r ht).2 hsc)
  have hda := chain_dom_and_agree ts hts_sorted hts_mem F hF₀ hstep'
  have hdom := hda.1; have hagree := hda.2
  rw [permOrbit_le_iff_selfClose_of_chain hexc ts hts_sorted hts_mem F hF₀ hstep' σ hσ v]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, rfl, hσv⟩
    refine ⟨Finset.mem_compl.mpr ((hts_mem ts[r]).mp (List.getElem_mem _)), ?_⟩
    by_contra hnot
    have hr_not : ts[r] ∉ (F r.castSucc).dom :=
      chain_step_notMem_dom hts_sorted hts_mem r.isLt (hdom r.1 (Nat.le_of_lt r.isLt))
    have ht : (F r.castSucc).toFun ts[r] = none := notMem_dom_iff.mp hr_not
    obtain ⟨t', ht', hlt, _, hpm⟩ := (hstep r ht).2 hnot
    have hσt := chain_sigma_at_step hdom hagree σ hσ r
      ((F r.castSucc).iterPreimage_notMem_img ht') ht hpm
    exact hlt.ne' ((F r.castSucc).injOn_iterPreimage
      (Finset.mem_compl.mpr (notMem_dom_iff.mpr ht')) (Finset.mem_compl.mpr hr_not)
      (hσt.symm.trans hσv))
  · rintro ⟨hv_compl, hsc⟩
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp ((hts_mem v).mpr (Finset.mem_compl.mp hv_compl))
    let r : Fin ts.length := ⟨j, hj⟩
    have ht : (F r.castSucc).toFun ts[r] = none :=
      notMem_dom_iff.mp (chain_step_notMem_dom hts_sorted hts_mem hj (hdom j (Nat.le_of_lt hj)))
    have hσt := chain_sigma_at_step hdom hagree σ hσ r
      ((F r.castSucc).iterPreimage_notMem_img ht) ht ((hstep r ht).1 (hEq.symm ▸ hsc))
    have htsr : ts[r] = v := hEq; rw [htsr] at hσt; exact ⟨r, htsr, hσt⟩

/-- Specialization of `permOrbit_le_iff_of_selfClosePred` using `(f₀.domᶜ).sort` directly as the
strictly increasing traversal of `f₀.domᶜ`. -/
theorem permOrbit_le_iff_of_sort_chain {f₀ : PartialPerm n}
    (hexc : ∀ x ∈ f₀.dom, ∀ y : Fin n, f₀.toFun x = some y → x < y)
    (F : Fin ((f₀.domᶜ).sort.length + 1) → PartialPerm n) (hF₀ : F 0 = f₀)
    (selfClose : Fin n → Prop)
    (hstep : ∀ (r : Fin (f₀.domᶜ).sort.length)
        (ht : (F r.castSucc).toFun (f₀.domᶜ).sort[r] = none),
      (selfClose (f₀.domᶜ).sort[r] →
        F r.succ = (F r.castSucc).extend (f₀.domᶜ).sort[r]
          ((F r.castSucc).iterPreimage (f₀.domᶜ).sort[r]) ht
          ((F r.castSucc).iterPreimage_notMem_img ht)) ∧
      (¬ selfClose (f₀.domᶜ).sort[r] →
        ∃ (t' : Fin n) (ht' : (F r.castSucc).toFun t' = none),
          (f₀.domᶜ).sort[r] < t' ∧ (F r.castSucc).iterPreimage t' < (f₀.domᶜ).sort[r] ∧
          F r.succ = (F r.castSucc).extend (f₀.domᶜ).sort[r] ((F r.castSucc).iterPreimage t') ht
            ((F r.castSucc).iterPreimage_notMem_img ht')))
    (σ : Perm (Fin n))
    (hσ : ∀ x ∈ (F (Fin.last (f₀.domᶜ).sort.length)).dom,
      (F (Fin.last (f₀.domᶜ).sort.length)).toFun x = some (σ x))
    (v : Fin n) :
    (∀ x ∈ σ.permOrbit v, x ≤ v) ↔ v ∈ f₀.domᶜ ∧ selfClose v :=
  permOrbit_le_iff_of_selfClosePred hexc (f₀.domᶜ).sort
    (Finset.sortedLT_sort f₀.domᶜ).pairwise (fun x ↦ by simp) F hF₀ selfClose hstep σ hσ v

end CycleMaxCharacterization

section FinFourWitnesses

/-- Concrete partial permutation on `Fin 4` sending `0 ↦ 3`, `1 ↦ 2`, and leaving `2, 3`
unassigned. -/
def finFourSample : PartialPerm 4 where
  toFun | 0 => some 3 | 1 => some 2 | 2 => none | 3 => none
  injOn_isSome := by decide

/-- Witness verifying the domain, image, inversion bottom count, and iterated preimages of
`finFourSample`. -/
theorem finFourSample_basic_witness :
    finFourSample.dom = {0, 1} ∧ finFourSample.img = {2, 3} ∧
    finFourSample.inversionBottoms.count 2 = 1 ∧
    finFourSample.iterPreimage 2 = 1 ∧ finFourSample.iterPreimage 3 = 0 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  rw [count_inversionBottoms_of_toFun_eq_some (j := 1) (b := 2) rfl]; decide

/-- Witness verifying self-close and path-merge extensions of `finFourSample`, including orbit
maxima of the resulting total `Fin 4` permutations. -/
theorem finFourSample_extension_witness :
    let ht2 : finFourSample.toFun 2 = none := rfl
    let hnot2 : finFourSample.iterPreimage 2 ∉ finFourSample.img := by decide
    let hnot3 : finFourSample.iterPreimage 3 ∉ finFourSample.img := by decide
    let fSelf := finFourSample.extend 2 (finFourSample.iterPreimage 2) ht2 hnot2
    let fMerge := finFourSample.extend 2 (finFourSample.iterPreimage 3) ht2 hnot3
    let hfSelf3 : fSelf.toFun 3 = none := rfl
    let hfMerge3 : fMerge.toFun 3 = none := rfl
    let hnotS3 : fSelf.iterPreimage 3 ∉ fSelf.img := fSelf.iterPreimage_notMem_img hfSelf3
    let hnotM3 : fMerge.iterPreimage 3 ∉ fMerge.img := fMerge.iterPreimage_notMem_img hfMerge3
    let σSelf := (fSelf.extend 3 (fSelf.iterPreimage 3) hfSelf3 hnotS3).toPerm (by decide)
    let σMerge := (fMerge.extend 3 (fMerge.iterPreimage 3) hfMerge3 hnotM3).toPerm (by decide)
    fSelf.iterPreimage 3 = 0 ∧ fMerge.iterPreimage 3 = 1 ∧
    (∀ x ∈ σSelf.permOrbit 2, x ≤ 2) ∧ (∀ x ∈ σMerge.permOrbit 3, x ≤ 3) ∧
    ¬ (∀ x ∈ σMerge.permOrbit 2, x ≤ 2) := by
  intro ht2 hnot2 hnot3 fSelf fMerge hfSelf3 hfMerge3 hnotS3 hnotM3 σSelf σMerge
  have ht3 : finFourSample.toFun 3 = none := rfl
  refine ⟨iterPreimage_extend_self_ne finFourSample ht2 hnot2 3 (by decide),
    iterPreimage_extend_merge_eq finFourSample ht2 ht3 (by decide) hnot3, ?_, ?_, ?_⟩
  · have hσ : ∀ u ∈ fSelf.dom, fSelf.toFun u = some (σSelf u) := fun u hu ↦ by
      have hu' : u ≠ 3 := by rintro rfl; revert hu; decide
      simpa [hu'] using toFun_eq_some_toPerm
        (fSelf.extend 3 (fSelf.iterPreimage 3) hfSelf3 hnotS3) (by decide) u
    exact permOrbit_le_of_extend_self ht2 hnot2 (by decide) σSelf hσ
  · exact permOrbit_le_of_extend_self hfMerge3 hnotM3 (by decide) σMerge
      (fun u _ ↦ toFun_eq_some_toPerm _ (by decide) u)
  · have hσ : ∀ u ∈ fMerge.dom, fMerge.toFun u = some (σMerge u) := fun u hu ↦ by
      have hu' : u ≠ 3 := by rintro rfl; revert hu; decide
      simpa [hu'] using toFun_eq_some_toPerm
        (fMerge.extend 3 (fMerge.iterPreimage 3) hfMerge3 hnotM3) (by decide) u
    exact not_permOrbit_le_of_extend_merge ht2 ht3 hnot3 (by decide) σMerge hσ

/-- Witness applying `permOrbit_le_iff_of_selfClosePred` directly to a two-step chain starting
from `finFourSample` (path-merge at `2`, self-close at `3`). -/
theorem finFourSample_chain_witness :
    let ht2 : finFourSample.toFun 2 = none := rfl
    let hnot3 : finFourSample.iterPreimage 3 ∉ finFourSample.img := by decide
    let f1 := finFourSample.extend 2 (finFourSample.iterPreimage 3) ht2 hnot3
    let hf13 : f1.toFun 3 = none := rfl
    let hnot13 : f1.iterPreimage 3 ∉ f1.img := f1.iterPreimage_notMem_img hf13
    let f2 := f1.extend 3 (f1.iterPreimage 3) hf13 hnot13
    let σ := f2.toPerm (by decide)
    ∀ v : Fin 4, (∀ x ∈ σ.permOrbit v, x ≤ v) ↔ v = 3 := by
  intro ht2 hnot3 f1 hf13 hnot13 f2 σ v
  let F : Fin ([2, 3].length + 1) → PartialPerm 4
    | 0 => finFourSample | 1 => f1 | 2 => f2
  have hstep : ∀ (r : Fin ([2, 3] : List (Fin 4)).length)
      (ht : (F r.castSucc).toFun ([2, 3] : List (Fin 4))[r] = none),
      ((([2, 3] : List (Fin 4))[r] = 3) → F r.succ = (F r.castSucc).extend
          ([2, 3] : List (Fin 4))[r] ((F r.castSucc).iterPreimage ([2, 3] : List (Fin 4))[r]) ht
          ((F r.castSucc).iterPreimage_notMem_img ht)) ∧
      (¬ (([2, 3] : List (Fin 4))[r] = 3) → ∃ (t' : Fin 4) (ht' : (F r.castSucc).toFun t' = none),
          ([2, 3] : List (Fin 4))[r] < t' ∧
          (F r.castSucc).iterPreimage t' < ([2, 3] : List (Fin 4))[r] ∧
          F r.succ = (F r.castSucc).extend ([2, 3] : List (Fin 4))[r]
            ((F r.castSucc).iterPreimage t') ht ((F r.castSucc).iterPreimage_notMem_img ht')) := by
    intro r ht; fin_cases r
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨3, rfl, by decide, by decide, rfl⟩⟩
    · exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
  rw [permOrbit_le_iff_of_selfClosePred (by decide) [2, 3] (by decide) (by decide) F rfl
    (fun x ↦ x = 3) hstep σ (fun x _ ↦ toFun_eq_some_toPerm f2 (by decide) x) v]
  exact ⟨And.right, by rintro rfl; exact ⟨by decide, rfl⟩⟩

end FinFourWitnesses

end PartialPerm

end Papers.arxiv_2111_02973

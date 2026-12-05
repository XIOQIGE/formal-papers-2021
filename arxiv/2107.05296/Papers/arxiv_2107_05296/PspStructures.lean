module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar, Felipe Ferreira Santos,
   "Separating LREC from LFP", arXiv:2107.05296, https://arxiv.org/abs/2107.05296. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05296.ConsistentOffset
public import Papers.arxiv_2107_05296.Game
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree-Group `PSP` Structures, Offset Bijections, and Constant-Rank `LREC_=` Evaluation

This module formalizes Section 3.2 (`game.tex`, `arXiv:2107.05296`)
of Dawar and Ferreira Santos, *Separating LREC from LFP*: the tree-group `PSP` instances
`P(h, p, s, t)` (Definition `def:structures`), their upward-closure characterization, a compiling
witness showing why `u ≠ v` is needed in the definition of `R`, offset bijections `bij(ρ)` and
their partial-isomorphism property, and a constant-rank (`5`), degree-`q` `LREC_=` evaluation
sentence used to refute the literal `p ≥ n` threshold of Lemma `lem:main-game`.

## Main definitions

* `Papers.arxiv_2107_05296.rootNode`: root vertex of `TreeNode h`.
* `Papers.arxiv_2107_05296.pspInstanceStruct`: the `pspLanguage.Structure` on
  `TreeNode h × ZMod p` for `P(h, p, s, t)` (Definition `def:structures`).
* `Papers.arxiv_2107_05296.offsetBij`, `offsetPartialInj`: offset bijections `bij(ρ)`.
* `Papers.arxiv_2107_05296.evalPspSentence`: rank-`5`, degree-`q` `LREC_=` sentence evaluating
  `P(h, p, s, t)` whenever `(2 * p + 2) ^ h ≤ (Nat.card (TreeNode h × ZMod p) + 1) ^ q - 1`.

## Main results

* `Papers.arxiv_2107_05296.upwardClosure_pspInstance_iff`, `isPositivePSP_pspInstance_iff`:
  exact upward-closure and positivity characterization of `P(h, p, s, t)`.
* `Papers.arxiv_2107_05296.pspInstanceStructRaw_nonunique_upwardClosure`: witness that omitting
  `u ≠ v` in `R` breaks uniqueness of upward-closure values at the root.
* `Papers.arxiv_2107_05296.offsetPartialInj_isPartialIso`: consistent offset functions zero on
  leaves and shifting the root by `t' - t` induce partial isomorphisms.
* `Papers.arxiv_2107_05296.evalPspSentence_realize_iff`: exact evaluation of `P(h, p, s, t)`
  by `evalPspSentence q` under sufficient iteration budget.
-/

public section

namespace Papers.arxiv_2107_05296

open FirstOrder Language Structure Cslib.Pebbling

/-! ### Tree-group `PSP` structures (`def:structures`, `game.tex:217-236`) -/

/-- The root vertex of the complete binary tree of height `h`. -/
@[expose] def rootNode (h : ℕ) : TreeNode h :=
  ⟨[], Nat.zero_le h⟩

theorem height_rootNode (h : ℕ) : height (rootNode h) = h := by
  simp [height_eq_sub_length, rootNode]

theorem leafBelow_rootNode (h : ℕ) : leafBelow (rootNode h) = Finset.univ := by
  ext l
  simp [mem_leafBelow_iff, rootNode]

theorem card_pspUniverse (h p : ℕ) [NeZero p] :
    Nat.card (TreeNode h × ZMod p) = (2 ^ (h + 1) - 1) * p := by
  have : Finite (TreeNode h) := finite_treeNode h
  have : Fintype (TreeNode h) := Fintype.ofFinite (TreeNode h)
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  congr 1
  have huniv : (Finset.univ : Finset (TreeNode h)) = allVertices h := by
    ext v; simp [mem_allVertices]
  rw [← Finset.card_univ, huniv, card_allVertices]

/-- **Definition `def:structures`** (`game.tex:217-229`): the `PSP` structure `P(h, p, s, t)` on
universe `TreeNode h × ZMod p`. Following the prose of `game.tex:231-235` and `extender.tex:6`,
`R((u, a), (v, b), (w, c))` holds iff `a + b = c`, `u` and `v` are children of `w`, and
`u ≠ v`. -/
@[expose, instance_reducible]
def pspInstanceStruct (h p : ℕ) (s : (Fin h → Bool) → ZMod p) (t : ZMod p) :
    pspLanguage.Structure (TreeNode h × ZMod p) where
  funMap {n} f _ :=
    match n, f with
    | 0, _ => (rootNode h, t)
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 1, _ => ∃ l : Fin h → Bool, (xs 0).1 = leafNode l ∧ (xs 0).2 = s l
    | 3, _ =>
        (xs 0).2 + (xs 1).2 = (xs 2).2 ∧
        IsChild (xs 2).1 (xs 0).1 ∧
        IsChild (xs 2).1 (xs 1).1 ∧
        (xs 0).1 ≠ (xs 1).1
    | 0, r => PEmpty.elim r
    | 2, r => PEmpty.elim r
    | _ + 4, r => PEmpty.elim r

theorem pspInstance_rel_iff {h p : ℕ} {s : (Fin h → Bool) → ZMod p} {t : ZMod p}
    (x₀ x₁ x₂ : TreeNode h × ZMod p) :
    @RelMap pspLanguage _ (pspInstanceStruct h p s t) 3 pspRel ![x₀, x₁, x₂] ↔
      x₀.2 + x₁.2 = x₂.2 ∧ IsChild x₂.1 x₀.1 ∧ IsChild x₂.1 x₁.1 ∧ x₀.1 ≠ x₁.1 :=
  Iff.rfl

theorem pspInstance_source_iff {h p : ℕ} {s : (Fin h → Bool) → ZMod p} {t : ZMod p}
    (x : TreeNode h × ZMod p) :
    @RelMap pspLanguage _ (pspInstanceStruct h p s t) 1 pspSource ![x] ↔
      ∃ l : Fin h → Bool, x.1 = leafNode l ∧ x.2 = s l :=
  Iff.rfl

theorem pspInstance_target {h p : ℕ} {s : (Fin h → Bool) → ZMod p} {t : ZMod p} :
    @funMap pspLanguage _ (pspInstanceStruct h p s t) 0 pspTarget Fin.elim0 = (rootNode h, t) :=
  rfl

/-- Two distinct children of `w` are `child w hw false` and `child w hw true` in some order. -/
theorem distinct_children_eq {h : ℕ} {w u v : TreeNode h}
    (hu : IsChild w u) (hv : IsChild w v) (hne : u ≠ v) :
    ∃ hw : w.path.length < h,
      (u = child w hw false ∧ v = child w hw true) ∨
      (u = child w hw true ∧ v = child w hw false) := by
  rcases hu with ⟨b₁, hb₁⟩
  rcases hv with ⟨b₂, hb₂⟩
  have hw : w.path.length < h := by
    have := u.length_le
    rw [hb₁, List.length_append, List.length_singleton] at this
    omega
  refine ⟨hw, ?_⟩
  cases b₁ <;> cases b₂
  · exact absurd (BinaryTreeVertex.ext (hb₁.trans hb₂.symm)) hne
  · exact Or.inl ⟨BinaryTreeVertex.ext hb₁, BinaryTreeVertex.ext hb₂⟩
  · exact Or.inr ⟨BinaryTreeVertex.ext hb₁, BinaryTreeVertex.ext hb₂⟩
  · exact absurd (BinaryTreeVertex.ext (hb₁.trans hb₂.symm)) hne

/-- Characterization of the upward closure in `P(h, p, s, t)` (`game.tex:231-235`): for each
vertex `v`, the unique value `a` with `(v, a)` in the upward closure is `leafSum s v`. -/
theorem upwardClosure_pspInstance_iff (h p : ℕ) (s : (Fin h → Bool) → ZMod p) (t : ZMod p)
    (v : TreeNode h) (a : ZMod p) :
    @UpwardClosure (TreeNode h × ZMod p) (pspInstanceStruct h p s t) (v, a) ↔
      a = leafSum s v := by
  let : pspLanguage.Structure (TreeNode h × ZMod p) := pspInstanceStruct h p s t
  constructor
  · intro hup
    have hgen : ∀ x : TreeNode h × ZMod p, UpwardClosure (TreeNode h × ZMod p) x →
        x.2 = leafSum s x.1 := by
      intro x hx
      induction hx with
      | base hs =>
        rcases hs with ⟨l, hv, ha⟩
        simp only [Matrix.cons_val_zero] at hv ha
        rw [ha, hv, leafSum_leafNode]
      | step _ _ hrel iha ihb =>
        rcases hrel with ⟨hsum, hcu, hcv, hne⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum hcu hcv hne
        obtain ⟨hw, ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩⟩ := distinct_children_eq hcu hcv hne
        · rw [← hsum, iha, ihb, hu0, hv1]
          exact (isClosedConsistent_leafSum (allVertices h) s _ hw (mem_allVertices _)
            (mem_allVertices _) (mem_allVertices _)).symm
        · rw [← hsum, iha, ihb, hu1, hv0, add_comm]
          exact (isClosedConsistent_leafSum (allVertices h) s _ hw (mem_allVertices _)
            (mem_allVertices _) (mem_allVertices _)).symm
    exact hgen (v, a) hup
  · rintro rfl
    have hgen : ∀ k : ℕ, ∀ v : TreeNode h, height v = k →
        UpwardClosure (TreeNode h × ZMod p) (v, leafSum s v) := by
      intro k
      induction k with
      | zero =>
        intro v hk
        have hlen : v.path.length = h := by
          have := v.length_le; rw [height_eq_sub_length] at hk; omega
        let l : Fin h → Bool := fun i => v.path[i.val]'(by omega)
        have hveq : v = leafNode l :=
          BinaryTreeVertex.ext (by
            apply List.ext_getElem
            · simp [leafNode_path, hlen]
            · intro i hi₁ hi₂
              simp [leafNode_path, l])
        refine UpwardClosure.base ⟨l, hveq, ?_⟩
        simp only [Matrix.cons_val_zero]
        rw [hveq, leafSum_leafNode]
      | succ k ih =>
        intro v hk
        have hv : v.path.length < h := by
          have := v.length_le; rw [height_eq_sub_length] at hk; omega
        have h0 := ih (child v hv false) (by have := height_child_add_one v hv false; omega)
        have h1 := ih (child v hv true) (by have := height_child_add_one v hv true; omega)
        have hsum : leafSum s (child v hv false) + leafSum s (child v hv true) = leafSum s v :=
          (isClosedConsistent_leafSum (allVertices h) s v hv (mem_allVertices _)
            (mem_allVertices _) (mem_allVertices _)).symm
        exact UpwardClosure.step h0 h1 ⟨hsum, ⟨false, rfl⟩, ⟨true, rfl⟩,
          child_ne_child v hv Bool.false_ne_true⟩
    exact hgen (height v) v rfl

/-- Positivity characterization (`game.tex:235-236`): `P(h, p, s, t)` is a positive instance of
`PSP` iff `t = ∑ l, s l`. -/
theorem isPositivePSP_pspInstance_iff (h p : ℕ) (s : (Fin h → Bool) → ZMod p) (t : ZMod p) :
    @IsPositivePSP (TreeNode h × ZMod p) (pspInstanceStruct h p s t) ↔
      t = ∑ l : Fin h → Bool, s l := by
  rw [isPositivePSP_iff, pspInstance_target, upwardClosure_pspInstance_iff, leafSum_eq_sum,
    leafBelow_rootNode]

/-! ### Witness for omitting `u ≠ v` in `def:structures` (`game.tex:225-226`) -/

/-- Literal version of `def:structures` omitting the distinctness condition `u ≠ v` on children. -/
@[expose, instance_reducible]
def pspInstanceStructRaw (h p : ℕ) (s : (Fin h → Bool) → ZMod p) (t : ZMod p) :
    pspLanguage.Structure (TreeNode h × ZMod p) where
  funMap {n} f _ :=
    match n, f with
    | 0, _ => (rootNode h, t)
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 1, _ => ∃ l : Fin h → Bool, (xs 0).1 = leafNode l ∧ (xs 0).2 = s l
    | 3, _ =>
        (xs 0).2 + (xs 1).2 = (xs 2).2 ∧
        IsChild (xs 2).1 (xs 0).1 ∧
        IsChild (xs 2).1 (xs 1).1
    | 0, r => PEmpty.elim r
    | 2, r => PEmpty.elim r
    | _ + 4, r => PEmpty.elim r

/-- Without `u ≠ v` in `R`, two distinct values `(root, 0)` and `(root, 1)` lie in the upward
closure of `S` for `h = 1, p = 3`, contradicting the uniqueness property stated at
`game.tex:231-235`. -/
theorem pspInstanceStructRaw_nonunique_upwardClosure :
    let s : (Fin 1 → Bool) → ZMod 3 := fun l => if l 0 then 1 else 0
    let : pspLanguage.Structure (TreeNode 1 × ZMod 3) := pspInstanceStructRaw 1 3 s 0
    UpwardClosure (TreeNode 1 × ZMod 3) (rootNode 1, (0 : ZMod 3)) ∧
    UpwardClosure (TreeNode 1 × ZMod 3) (rootNode 1, (1 : ZMod 3)) := by
  let s : (Fin 1 → Bool) → ZMod 3 := fun l => if l 0 then 1 else 0
  let : pspLanguage.Structure (TreeNode 1 × ZMod 3) := pspInstanceStructRaw 1 3 s 0
  let l₀ : Fin 1 → Bool := fun _ => false
  let l₁ : Fin 1 → Bool := fun _ => true
  have h₀ : UpwardClosure (TreeNode 1 × ZMod 3) (leafNode l₀, (0 : ZMod 3)) :=
    UpwardClosure.base ⟨l₀, rfl, rfl⟩
  have h₁ : UpwardClosure (TreeNode 1 × ZMod 3) (leafNode l₁, (1 : ZMod 3)) :=
    UpwardClosure.base ⟨l₁, rfl, rfl⟩
  have hc₀ : IsChild (rootNode 1) (leafNode l₀) := ⟨false, rfl⟩
  have hc₁ : IsChild (rootNode 1) (leafNode l₁) := ⟨true, rfl⟩
  exact ⟨UpwardClosure.step h₀ h₀ ⟨by decide, hc₀, hc₀⟩,
    UpwardClosure.step h₀ h₁ ⟨by decide, hc₀, hc₁⟩⟩

/-! ### Offset bijections `bij(ρ)` (`game.tex:265-275`) -/

/-- The bijection `bij(ρ) : TreeNode h × ZMod p ≃ TreeNode h × ZMod p` defined by
`(v, a) ↦ (v, a + ρ v)`. -/
@[expose] def offsetBij {h p : ℕ} (ρ : TreeNode h → ZMod p) :
    TreeNode h × ZMod p ≃ TreeNode h × ZMod p where
  toFun x := (x.1, x.2 + ρ x.1)
  invFun x := (x.1, x.2 - ρ x.1)
  left_inv x := by simp
  right_inv x := by simp

theorem offsetBij_apply {h p : ℕ} (ρ : TreeNode h → ZMod p) (x : TreeNode h × ZMod p) :
    offsetBij ρ x = (x.1, x.2 + ρ x.1) :=
  rfl

theorem offsetBij_fst {h p : ℕ} (ρ : TreeNode h → ZMod p) (x : TreeNode h × ZMod p) :
    (offsetBij ρ x).1 = x.1 :=
  rfl

theorem offsetBij_snd {h p : ℕ} (ρ : TreeNode h → ZMod p) (x : TreeNode h × ZMod p) :
    (offsetBij ρ x).2 = x.2 + ρ x.1 :=
  rfl

theorem offsetBij_zero {h p : ℕ} (x : TreeNode h × ZMod p) :
    offsetBij (0 : TreeNode h → ZMod p) x = x := by
  simp [offsetBij]

theorem offsetBij_add {h p : ℕ} (ρ₁ ρ₂ : TreeNode h → ZMod p) (x : TreeNode h × ZMod p) :
    offsetBij (ρ₁ + ρ₂) x = offsetBij ρ₁ (offsetBij ρ₂ x) := by
  exact Prod.ext rfl (by simp only [offsetBij, Equiv.coe_fn_mk, Pi.add_apply]; ring)

theorem offsetBij_iterate {h p : ℕ} (ρ : TreeNode h → ZMod p) (d : ℕ) (x : TreeNode h × ZMod p) :
    (offsetBij ρ)^[d] x = offsetBij ((d : ZMod p) • ρ) x := by
  induction d with
  | zero =>
    simp [offsetBij]
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [offsetBij, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul, Nat.cast_succ, add_mul,
      one_mul]
    exact Prod.ext rfl (by ring)

/-- Partial injection induced by an offset function `ρ` on a finite domain `dom`. -/
@[expose] def offsetPartialInj {h p : ℕ} (dom : Finset (TreeNode h × ZMod p))
    (ρ : TreeNode h → ZMod p) : PartialInj (TreeNode h × ZMod p) where
  dom := dom
  toFun := offsetBij ρ
  injOn := (offsetBij ρ).injective.injOn

theorem offsetPartialInj_dom {h p : ℕ} (dom : Finset (TreeNode h × ZMod p))
    (ρ : TreeNode h → ZMod p) : (offsetPartialInj dom ρ).dom = dom := rfl

theorem offsetPartialInj_toFun {h p : ℕ} (dom : Finset (TreeNode h × ZMod p))
    (ρ : TreeNode h → ZMod p) : (offsetPartialInj dom ρ).toFun = offsetBij ρ := rfl

/-- A consistent offset function `ρ` on `X` that is zero on leaves in `X` and maps `rootNode h`
to `t' - t` induces a partial isomorphism from `P(h, p, s, t)` to `P(h, p, s, t')` on any domain
`dom` containing `(rootNode h, t)` whose tree vertices lie in `X`. -/
theorem offsetPartialInj_isPartialIso {h p : ℕ} {s : (Fin h → Bool) → ZMod p} {t t' : ZMod p}
    {X : Finset (TreeNode h)} {dom : Finset (TreeNode h × ZMod p)} {ρ : TreeNode h → ZMod p}
    (hdom : ∀ x ∈ dom, x.1 ∈ X)
    (hroot_dom : (rootNode h, t) ∈ dom)
    (hcons : ConsistentOn X ρ)
    (hroot_val : ρ (rootNode h) = t' - t)
    (hleaf : ∀ v ∈ X, IsLeaf v → ρ v = 0) :
    (offsetPartialInj dom ρ).IsPartialIso
      (pspInstanceStruct h p s t) (pspInstanceStruct h p s t') := by
  refine ⟨fun c => ?_, fun {a} R xs hxs => ?_⟩
  · cases c
    refine ⟨hroot_dom, ?_⟩
    change (rootNode h, t + ρ (rootNode h)) = (rootNode h, t')
    rw [hroot_val]
    simp
  · match a, R with
    | 0, r => exact PEmpty.elim r
    | 2, r => exact PEmpty.elim r
    | _ + 4, r => exact PEmpty.elim r
    | 1, PUnit.unit =>
      change (∃ l : Fin h → Bool, (xs 0).1 = leafNode l ∧ (xs 0).2 = s l) ↔
        (∃ l : Fin h → Bool, (xs 0).1 = leafNode l ∧ (xs 0).2 + ρ (xs 0).1 = s l)
      have hx0 : (xs 0).1 ∈ X := hdom (xs 0) (hxs 0)
      constructor
      · rintro ⟨l, hl, hs⟩
        have hzero : ρ (xs 0).1 = 0 := hleaf _ hx0 (hl ▸ isLeaf_leafNode l)
        exact ⟨l, hl, by simp [hs, hzero]⟩
      · rintro ⟨l, hl, hs⟩
        have hzero : ρ (xs 0).1 = 0 := hleaf _ hx0 (hl ▸ isLeaf_leafNode l)
        exact ⟨l, hl, by simpa [hzero] using hs⟩
    | 3, PUnit.unit =>
      change ((xs 0).2 + (xs 1).2 = (xs 2).2 ∧ IsChild (xs 2).1 (xs 0).1 ∧
          IsChild (xs 2).1 (xs 1).1 ∧ (xs 0).1 ≠ (xs 1).1) ↔
        (((xs 0).2 + ρ (xs 0).1) + ((xs 1).2 + ρ (xs 1).1) = (xs 2).2 + ρ (xs 2).1 ∧
          IsChild (xs 2).1 (xs 0).1 ∧ IsChild (xs 2).1 (xs 1).1 ∧ (xs 0).1 ≠ (xs 1).1)
      have h0X : (xs 0).1 ∈ X := hdom (xs 0) (hxs 0)
      have h1X : (xs 1).1 ∈ X := hdom (xs 1) (hxs 1)
      have h2X : (xs 2).1 ∈ X := hdom (xs 2) (hxs 2)
      refine ⟨fun ⟨hsum, hc0, hc1, hne⟩ => ⟨?_, hc0, hc1, hne⟩,
        fun ⟨hsum, hc0, hc1, hne⟩ => ⟨?_, hc0, hc1, hne⟩⟩
      · obtain ⟨ρ', hρ'cl, hρ'eq⟩ := hcons
        obtain ⟨hw, ⟨he0, he1⟩ | ⟨he1, he0⟩⟩ := distinct_children_eq hc0 hc1 hne
        · have hρeq : ρ (xs 2).1 = ρ (xs 0).1 + ρ (xs 1).1 := by
            rw [← hρ'eq h2X, ← hρ'eq h0X, ← hρ'eq h1X, he0, he1]
            exact hρ'cl (xs 2).1 hw (subset_closure X h2X)
              (he0 ▸ subset_closure X h0X) (he1 ▸ subset_closure X h1X)
          rw [hρeq, ← hsum]; ring
        · have hρeq : ρ (xs 2).1 = ρ (xs 0).1 + ρ (xs 1).1 := by
            rw [← hρ'eq h2X, ← hρ'eq h0X, ← hρ'eq h1X, he0, he1, add_comm]
            exact hρ'cl (xs 2).1 hw (subset_closure X h2X)
              (he0 ▸ subset_closure X h1X) (he1 ▸ subset_closure X h0X)
          rw [hρeq, ← hsum]; ring
      · obtain ⟨ρ', hρ'cl, hρ'eq⟩ := hcons
        obtain ⟨hw, ⟨he0, he1⟩ | ⟨he1, he0⟩⟩ := distinct_children_eq hc0 hc1 hne
        · have hρeq : ρ (xs 2).1 = ρ (xs 0).1 + ρ (xs 1).1 := by
            rw [← hρ'eq h2X, ← hρ'eq h0X, ← hρ'eq h1X, he0, he1]
            exact hρ'cl (xs 2).1 hw (subset_closure X h2X)
              (he0 ▸ subset_closure X h0X) (he1 ▸ subset_closure X h1X)
          rw [hρeq] at hsum
          have hadd : (xs 0).2 + (xs 1).2 + (ρ (xs 0).1 + ρ (xs 1).1) =
              (xs 2).2 + (ρ (xs 0).1 + ρ (xs 1).1) := by
            rw [← hsum]; ring
          exact add_right_cancel hadd
        · have hρeq : ρ (xs 2).1 = ρ (xs 0).1 + ρ (xs 1).1 := by
            rw [← hρ'eq h2X, ← hρ'eq h0X, ← hρ'eq h1X, he0, he1, add_comm]
            exact hρ'cl (xs 2).1 hw (subset_closure X h2X)
              (he0 ▸ subset_closure X h1X) (he1 ▸ subset_closure X h0X)
          rw [hρeq] at hsum
          have hadd : (xs 0).2 + (xs 1).2 + (ρ (xs 0).1 + ρ (xs 1).1) =
              (xs 2).2 + (ρ (xs 0).1 + ρ (xs 1).1) := by
            rw [← hsum]; ring
          exact add_right_cancel hadd

/-! ### Constant-rank, degree-`q` `LREC_=` evaluator for `P(h, p, s, t)` -/

/-- Number-predicate formula `r = 0` (`¬ ∃ s, s < r`), rank `0`, `iterDeg = 0`. -/
private def numEqZero {e m : ℕ} (r : Fin m) : LrecFormula pspLanguage e m :=
  .neg (.exNum (.ltNum (Fin.last m) r.castSucc))

private theorem realize_numEqZero {M : Type*} [pspLanguage.Structure M]
    {e m : ℕ} (r : Fin m) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    (numEqZero r).Realize α β ↔ (β r).val = 0 := by
  simp only [numEqZero, LrecFormula.realize_neg, LrecFormula.realize_exNum,
    LrecFormula.realize_ltNum, Fin.snoc_last, Fin.snoc_castSucc, not_exists]
  constructor
  · intro h
    by_contra hne
    exact h ⟨0, Nat.succ_pos _⟩ (by simp [Fin.lt_def, Nat.pos_of_ne_zero hne])
  · intro h s hs
    simp only [Fin.lt_def, h] at hs
    omega

/-- Number-predicate formula `s = r + 1`, rank `0`, `iterDeg = 0`. -/
private def numIsSucc {e m : ℕ} (r s : Fin m) : LrecFormula pspLanguage e m :=
  .conj (.ltNum r s)
    (.neg (.exNum (.conj (.ltNum r.castSucc (Fin.last m)) (.ltNum (Fin.last m) s.castSucc))))

private theorem realize_numIsSucc {M : Type*} [pspLanguage.Structure M]
    {e m : ℕ} (r s : Fin m) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    (numIsSucc r s).Realize α β ↔ (β s).val = (β r).val + 1 := by
  simp only [numIsSucc, LrecFormula.realize_conj, LrecFormula.realize_ltNum,
    LrecFormula.realize_neg, LrecFormula.realize_exNum, Fin.snoc_last, Fin.snoc_castSucc,
    not_exists]
  constructor
  · rintro ⟨hlt, hno⟩
    rw [Fin.lt_def] at hlt
    by_contra hne
    have hmid : (β r).val + 1 < (β s).val := by omega
    have hltN : (β r).val + 1 < Nat.card M + 1 := lt_trans hmid (β s).isLt
    exact hno ⟨(β r).val + 1, hltN⟩ ⟨by simp [Fin.lt_def], by simp [Fin.lt_def, hmid]⟩
  · intro heq
    refine ⟨by rw [Fin.lt_def]; omega, fun t ⟨h1, h2⟩ => ?_⟩
    rw [Fin.lt_def] at h1 h2
    omega

/-- Number-predicate formula `p > 0`, rank `0`, `iterDeg = 0`. -/
private def numIsPos {e m : ℕ} (p : Fin m) : LrecFormula pspLanguage e m :=
  .exNum (.ltNum (Fin.last m) p.castSucc)

private theorem realize_numIsPos {M : Type*} [pspLanguage.Structure M]
    {e m : ℕ} (p : Fin m) (α : Fin e → M) (β : Fin m → Fin (Nat.card M + 1)) :
    (numIsPos p).Realize α β ↔ 0 < (β p).val := by
  simp only [numIsPos, LrecFormula.realize_exNum, LrecFormula.realize_ltNum, Fin.snoc_last,
    Fin.snoc_castSucc, Fin.lt_def]
  constructor
  · rintro ⟨s, hs⟩; omega
  · intro h; exact ⟨⟨0, Nat.succ_pos _⟩, h⟩

/-- Number-predicate formula `p = 2`, rank `0`, `iterDeg = 0`. -/
private def numEqTwo {e m : ℕ} (p : Fin m) : LrecFormula pspLanguage e m :=
  .exNum (.exNum (.conj (numEqZero (Fin.last m).castSucc)
    (.conj (numIsSucc (Fin.last m).castSucc (Fin.last (m + 1)))
      (numIsSucc (Fin.last (m + 1)) p.castSucc.castSucc))))

private theorem realize_numEqTwo {M : Type*} [pspLanguage.Structure M]
    (h2 : 2 ≤ Nat.card M) {e m : ℕ} (p : Fin m) (α : Fin e → M)
    (β : Fin m → Fin (Nat.card M + 1)) :
    (numEqTwo p).Realize α β ↔ (β p).val = 2 := by
  simp only [numEqTwo, LrecFormula.realize_exNum, LrecFormula.realize_conj, realize_numEqZero,
    realize_numIsSucc, Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨r₀, r₁, h0, h1, h2'⟩; omega
  · intro hp
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl, rfl, by simp [hp]⟩

/-- Edge formula `φE(x₀, x₁, y₀, y₁)` for the AND-OR evaluation graph on `U × U` (`e = 0, ce = 2,
m = 1, cn = 0`):
- from an OR-node `(w, w)`: edges to `(u, v)` with `u ≠ v ∧ R(u, v, w)`;
- from an AND-node `(u, v)` (`u ≠ v` with `∃ w, R(u, v, w)`): edges to `(u, u)` and `(v, v)`. -/
private def evalPhiE : LrecFormula pspLanguage 4 1 :=
  .disj
    -- OR -> AND: x₀ = x₁ ∧ y₀ ≠ y₁ ∧ R(y₀, y₁, x₀)
    (.conj (.eqElem (.var 0) (.var 1))
      (.conj (.neg (.eqElem (.var 2) (.var 3)))
        (.rel pspRel ![.var 2, .var 3, .var 0])))
    -- AND -> OR: x₀ ≠ x₁ ∧ (∃ w, R(x₀, x₁, w)) ∧ ((y₀ = x₀ ∧ y₁ = x₀) ∨ (y₀ = x₁ ∧ y₁ = x₁))
    (.conj (.neg (.eqElem (.var 0) (.var 1)))
      (.conj (.exElem (.rel pspRel ![.var 0, .var 1, .var 4]))
        (.disj
          (.conj (.eqElem (.var 2) (.var 0)) (.eqElem (.var 3) (.var 0)))
          (.conj (.eqElem (.var 2) (.var 1)) (.eqElem (.var 3) (.var 1))))))

/-- Equality equivalence relation `φSim(x₀, x₁, y₀, y₁) := x₀ = y₀ ∧ x₁ = y₁`. -/
private def evalPhiSim : LrecFormula pspLanguage 4 1 :=
  .conj (.eqElem (.var 0) (.var 2)) (.eqElem (.var 1) (.var 3))

/-- Label formula `φC(x₀, x₁; ν, p₀)` (`e = 0, ce = 2, m = 1, cn = 0, d = 1`):
- for OR-node (`x₀ = x₁`): `S(x₀) ∨ p₀ > 0`;
- for AND-node (`x₀ ≠ x₁`): `p₀ = 2`. -/
private def evalPhiC : LrecFormula pspLanguage 2 2 :=
  .disj
    (.conj (.eqElem (.var 0) (.var 1))
      (.disj (.rel pspSource ![.var 0]) (numIsPos 1)))
    (.conj (.neg (.eqElem (.var 0) (.var 1)))
      (numEqTwo 1))

/-- Explicit rank-`5`, degree-`q` `LREC_=` sentence that evaluates `P(h, p, s, t)` whenever the
iteration counter `(Nat.card U + 1) ^ q - 1` is at least `(2 * p + 2) ^ h`. -/
def evalPspSentence (q : ℕ) : LrecSentence pspLanguage :=
  .exNum
    (.conj
      (.countEq .verum 0)
      (.lrec 2 0 1 q (by omega) (by omega)
        evalPhiE evalPhiSim evalPhiC
        ![.const pspTarget, .const pspTarget]
        Fin.elim0
        (fun _ => 0)))

theorem evalPspSentence_rank (q : ℕ) : (evalPspSentence q).rank = 5 := by
  simp [evalPspSentence, evalPhiE, evalPhiSim, evalPhiC, numIsPos, numEqTwo, numEqZero, numIsSucc,
    LrecFormula.rank_exNum, LrecFormula.rank_conj, LrecFormula.rank_countEq, LrecFormula.rank_verum,
    LrecFormula.rank_lrec, LrecFormula.rank_disj, LrecFormula.rank_neg, LrecFormula.rank_eqElem,
    LrecFormula.rank_rel, LrecFormula.rank_exElem, LrecFormula.rank_ltNum]

theorem evalPspSentence_iterDeg (q : ℕ) : (evalPspSentence q).iterDeg = q := by
  simp [evalPspSentence, evalPhiE, evalPhiSim, evalPhiC, numIsPos, numEqTwo, numEqZero, numIsSucc,
    LrecFormula.iterDeg_exNum, LrecFormula.iterDeg_conj, LrecFormula.iterDeg_countEq,
    LrecFormula.iterDeg_verum, LrecFormula.iterDeg_lrec, LrecFormula.iterDeg_disj,
    LrecFormula.iterDeg_neg, LrecFormula.iterDeg_eqElem, LrecFormula.iterDeg_rel,
    LrecFormula.iterDeg_exElem, LrecFormula.iterDeg_ltNum]

private theorem realize_evalPhiE {M : Type*} [pspLanguage.Structure M]
    (u v : (Fin 2 → M) × (Fin 0 → Fin (Nat.card M + 1)))
    (β : Fin 1 → Fin (Nat.card M + 1)) :
    evalPhiE.Realize (Fin.append (Fin.append Fin.elim0 u.1) v.1)
        (Fin.append (Fin.append β u.2) v.2) ↔
      (u.1 0 = u.1 1 ∧ v.1 0 ≠ v.1 1 ∧ RelMap pspRel ![v.1 0, v.1 1, u.1 0]) ∨
      (u.1 0 ≠ u.1 1 ∧ (∃ w : M, RelMap pspRel ![u.1 0, u.1 1, w]) ∧
        ((v.1 0 = u.1 0 ∧ v.1 1 = u.1 0) ∨ (v.1 0 = u.1 1 ∧ v.1 1 = u.1 1))) := by
  have h0 : Fin.append (Fin.append (Fin.elim0 : Fin 0 → M) u.1) v.1 0 = u.1 0 := rfl
  have h1 : Fin.append (Fin.append (Fin.elim0 : Fin 0 → M) u.1) v.1 1 = u.1 1 := rfl
  have h2 : Fin.append (Fin.append (Fin.elim0 : Fin 0 → M) u.1) v.1 2 = v.1 0 := rfl
  have h3 : Fin.append (Fin.append (Fin.elim0 : Fin 0 → M) u.1) v.1 3 = v.1 1 := rfl
  simp only [evalPhiE, LrecFormula.realize_disj, LrecFormula.realize_conj, LrecFormula.realize_neg,
    LrecFormula.realize_eqElem, LrecFormula.realize_rel, LrecFormula.realize_exElem,
    ElemTerm.eval_var, h0, h1, h2, h3]
  refine or_congr (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    (and_congr Iff.rfl (and_congr (exists_congr fun w => ?_) Iff.rfl))
  · refine iff_of_eq (congrArg (RelMap pspRel) (funext fun i => ?_))
    fin_cases i <;> rfl
  · refine iff_of_eq (congrArg (RelMap pspRel) (funext fun i => ?_))
    fin_cases i <;> rfl

private theorem realize_evalPhiSim {M : Type*} [pspLanguage.Structure M]
    (u v : (Fin 2 → M) × (Fin 0 → Fin (Nat.card M + 1)))
    (β : Fin 1 → Fin (Nat.card M + 1)) :
    evalPhiSim.Realize (Fin.append (Fin.append Fin.elim0 u.1) v.1)
        (Fin.append (Fin.append β u.2) v.2) ↔ u = v := by
  have h0 : Fin.append (Fin.append (Fin.elim0 : Fin 0 → M) u.1) v.1 0 = u.1 0 := rfl
  have h1 : Fin.append (Fin.append (Fin.elim0 : Fin 0 → M) u.1) v.1 1 = u.1 1 := rfl
  have h2 : Fin.append (Fin.append (Fin.elim0 : Fin 0 → M) u.1) v.1 2 = v.1 0 := rfl
  have h3 : Fin.append (Fin.append (Fin.elim0 : Fin 0 → M) u.1) v.1 3 = v.1 1 := rfl
  simp only [evalPhiSim, LrecFormula.realize_conj, LrecFormula.realize_eqElem, ElemTerm.eval_var,
    h0, h1, h2, h3]
  constructor
  · rintro ⟨e0, e1⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => Fin.elim0 i)
    fin_cases i
    · exact e0
    · exact e1
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- When `G.sim` is equality, `chiHat G C u ℓ` reduces directly to `chi ⟨G.edge⟩ C u ℓ`. -/
private theorem chiHat_eq_chi_of_sim_eq {V : Type*} (G : SemiGraph V) (C : V → Set ℕ)
    (hsim : ∀ u v, G.sim u v ↔ u = v) :
    ∀ ℓ u, chiHat G C u ℓ ↔ chi ⟨G.edge⟩ C u ℓ := by
  have heqv : ∀ u v, G.equivRel u v ↔ u = v := by
    intro u v
    constructor
    · intro h
      induction h with
      | rel _ _ hr => exact (hsim _ _).mp hr
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl; exact Relation.EqvGen.refl _
  let e : V ≃ G.Quot :=
    Equiv.ofBijective (Quotient.mk G.setoid)
      ⟨fun _ _ h => (heqv _ _).mp ((Quotient.eq (r := G.setoid)).mp h),
       fun c => Quotient.inductionOn c fun v => ⟨v, rfl⟩⟩
  have hqedge : ∀ u v, G.quotEdge u v ↔ G.edge u v := by
    intro u v
    constructor
    · rintro ⟨a', b', ha', hb', he⟩
      rw [(heqv _ _).mp ha', (heqv _ _).mp hb']; exact he
    · intro he; exact ⟨u, v, Relation.EqvGen.refl u, Relation.EqvGen.refl v, he⟩
  have he_apply : ∀ x : V, e x = Quotient.mk G.setoid x := fun _ => rfl
  have hqlabel : ∀ u, G.quotLabel C (e u) = C u := by
    intro u; ext m
    rw [he_apply, SemiGraph.mem_quotLabel_mk]
    exact ⟨fun ⟨a, ha, hm⟩ => ((heqv _ _).mp ha) ▸ hm, fun hm => ⟨u, Relation.EqvGen.refl u, hm⟩⟩
  have hdeg : ∀ u, inDegree G.quotGraph (e u) = inDegree ⟨G.edge⟩ u := by
    intro u
    simp only [inDegree_eq_ncard]
    have hset : e '' {v : V | G.edge v u} = {c : G.Quot | G.quotGraph.edge c (e u)} := by
      ext c
      obtain ⟨v, rfl⟩ := e.surjective c
      simp only [Set.mem_image, Set.mem_ofPred_eq, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
      rw [he_apply, he_apply, SemiGraph.quotGraph_edge_mk]
      exact (hqedge v u).symm
    rw [← hset, Set.ncard_image_of_injective _ e.injective]
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro u
    cases ℓ with
    | zero =>
      simp only [chiHat_zero, chi_zero]
      change 0 ∈ G.quotLabel C (e u) ↔ 0 ∈ C u
      rw [hqlabel u]
    | succ ℓ' =>
      simp only [chiHat_succ, chi_succ]
      change Set.ncard {c : G.Quot | G.quotGraph.edge (e u) c ∧
          chi G.quotGraph (G.quotLabel C) c (ℓ' / inDegree G.quotGraph c)} ∈ G.quotLabel C (e u) ↔
        Set.ncard {v : V | G.edge u v ∧ chi ⟨G.edge⟩ C v (ℓ' / inDegree ⟨G.edge⟩ v)} ∈ C u
      rw [hqlabel u]
      have hset : e '' {v : V | G.edge u v ∧ chi ⟨G.edge⟩ C v (ℓ' / inDegree ⟨G.edge⟩ v)} =
          {c : G.Quot | G.quotGraph.edge (e u) c ∧
            chi G.quotGraph (G.quotLabel C) c (ℓ' / inDegree G.quotGraph c)} := by
        ext c
        obtain ⟨v, rfl⟩ := e.surjective c
        simp only [Set.mem_image, Set.mem_ofPred_eq, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
        rw [hdeg v, he_apply, he_apply, SemiGraph.quotGraph_edge_mk]
        refine and_congr (hqedge u v).symm ?_
        have hlt : ℓ' / inDegree ⟨G.edge⟩ v < ℓ' + 1 := Nat.lt_succ_of_le (Nat.div_le_self _ _)
        exact (ih _ hlt v).symm
      rw [← hset, Set.ncard_image_of_injective _ e.injective]

/-- Exact evaluation theorem for `evalPspSentence q` on `P(h, p, s, t)`: whenever `h ≥ 1`,
`p ≥ 2`, and `(2 * p + 2) ^ h ≤ (Nat.card (TreeNode h × ZMod p) + 1) ^ q - 1`, `evalPspSentence q`
holds on `P(h, p, s, t)` iff `P(h, p, s, t)` is a positive `PSP` instance. -/
theorem evalPspSentence_realize_iff (h p q : ℕ) (hh : 1 ≤ h) (hp : 2 ≤ p)
    (s : (Fin h → Bool) → ZMod p) (t : ZMod p)
    (hbudget : (2 * p + 2) ^ h ≤ (Nat.card (TreeNode h × ZMod p) + 1) ^ q - 1) :
    @LrecFormula.SentenceRealize pspLanguage (evalPspSentence q)
        (TreeNode h × ZMod p) (pspInstanceStruct h p s t) ↔
      @IsPositivePSP (TreeNode h × ZMod p) (pspInstanceStruct h p s t) := by
  have : NeZero p := ⟨by omega⟩
  have : Finite (TreeNode h) := finite_treeNode h
  have : Fintype (TreeNode h) := Fintype.ofFinite (TreeNode h)
  let : pspLanguage.Structure (TreeNode h × ZMod p) := pspInstanceStruct h p s t
  let U := TreeNode h × ZMod p
  let N := Nat.card U
  have hN_eq : N = (2 ^ (h + 1) - 1) * p := card_pspUniverse h p
  have h2p_le_N : 2 * p ≤ N := by
    rw [hN_eq]
    have hpow : 4 ≤ 2 ^ (h + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hsub : 3 ≤ 2 ^ (h + 1) - 1 := by omega
    nlinarith
  have h2_le_N : 2 ≤ N := by omega
  simp only [LrecFormula.sentenceRealize_iff, evalPspSentence, LrecFormula.realize_exNum,
    LrecFormula.realize_conj, LrecFormula.realize_countEq, LrecFormula.realize_lrec,
    LrecFormula.realize_verum]
  have hcount : ∀ r : Fin (N + 1),
      Set.ncard {x : U | True} =
        ((Fin.snoc (Fin.elim0 : Fin 0 → Fin (N + 1)) r : Fin 1 → Fin (N + 1)) 0).val ↔
      r = Fin.last N := by
    intro r
    have hset : {x : U | True} = Set.univ := Set.ext fun _ => by simp
    have h0 : (Fin.snoc (Fin.elim0 : Fin 0 → Fin (N + 1)) r : Fin 1 → Fin (N + 1)) 0 = r := by
      simp [Fin.snoc]
    rw [hset, Set.ncard_univ, h0]
    exact ⟨fun hr => Fin.ext hr.symm, fun hr => by rw [hr]; rfl⟩
  change (∃ r : Fin (N + 1), Set.ncard {x : U | True} =
      ((Fin.snoc (Fin.elim0 : Fin 0 → Fin (N + 1)) r : Fin 1 → Fin (N + 1)) 0).val ∧
      _) ↔ _
  simp only [hcount, exists_eq_left]
  let β : Fin 1 → Fin (N + 1) := Fin.snoc Fin.elim0 (Fin.last N)
  let G := LrecFormula.inducedSemiGraph (ce := 2) (cn := 0)
    evalPhiE evalPhiSim (Fin.elim0 : Fin 0 → U) β
  let C := LrecFormula.inducedLabel (ce := 2) (cn := 0) (d := 1)
    evalPhiC (Fin.elim0 : Fin 0 → U) β
  let V := (Fin 2 → U) × (Fin 0 → Fin (N + 1))
  let D : DirectedGraph V := ⟨G.edge⟩
  have hsim : ∀ u v : V, G.sim u v ↔ u = v := fun u v => realize_evalPhiSim u v β
  have hℓ0 : encodeTuple N (fun _ : Fin q => β 0) = (N + 1) ^ q - 1 := by
    have hβ0 : (β 0).val = N := rfl
    simp only [encodeTuple_eq_sum, hβ0]
    have hsum : ∀ k : ℕ, ∑ i : Fin k, (N + 1) ^ i.val * N = (N + 1) ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc, Fin.val_last]
        simp only [Fin.val_castSucc]
        rw [ih]
        have hpos : 1 ≤ (N + 1) ^ k := Nat.one_le_pow k (N + 1) (Nat.succ_pos N)
        rw [pow_succ, mul_add, mul_one]
        omega
    exact hsum q
  change chiHat G C (fun i => ((![ElemTerm.const pspTarget, ElemTerm.const pspTarget] :
      Fin 2 → ElemTerm pspLanguage 0) i).eval Fin.elim0, fun i => β (Fin.elim0 i))
      (encodeTuple N (fun _ : Fin q => β 0)) ↔ IsPositivePSP U
  rw [chiHat_eq_chi_of_sim_eq G C hsim, hℓ0]
  -- Helper vertex constructor `mkV x y`.
  let mkV (x y : U) : V := (![x, y], Fin.elim0)
  have hmkV_eq : ∀ u : V, u = mkV (u.1 0) (u.1 1) := fun u =>
    Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => Fin.elim0 i)
  have hedge_iff : ∀ u v : V, D.edge u v ↔
      (u.1 0 = u.1 1 ∧ v.1 0 ≠ v.1 1 ∧ RelMap pspRel ![v.1 0, v.1 1, u.1 0]) ∨
      (u.1 0 ≠ u.1 1 ∧ (∃ w : U, RelMap pspRel ![u.1 0, u.1 1, w]) ∧
        (v = mkV (u.1 0) (u.1 0) ∨ v = mkV (u.1 1) (u.1 1))) := by
    intro u v
    change evalPhiE.Realize _ _ ↔ _
    rw [realize_evalPhiE]
    refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · left; rw [hmkV_eq v, h0, h1]
      · right; rw [hmkV_eq v, h0, h1]
    · rintro (rfl | rfl)
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
  have hlabel_diag : ∀ (x : U) (m : ℕ), m ≤ N →
      (m ∈ C (mkV x x) ↔ RelMap pspSource ![x] ∨ 0 < m) := by
    intro x m hm
    simp only [C, LrecFormula.mem_inducedLabel]
    constructor
    · rintro ⟨p₀, hp₀, hreal⟩
      rw [encodeTuple_fin_one] at hp₀
      have h0 : Fin.append (Fin.elim0 : Fin 0 → U) (mkV x x).1 0 = x := rfl
      have h1 : Fin.append (Fin.elim0 : Fin 0 → U) (mkV x x).1 1 = x := rfl
      have hp1 : Fin.append (Fin.append β (mkV x x).2) p₀ 1 = p₀ 0 := rfl
      simp only [evalPhiC, LrecFormula.realize_disj, LrecFormula.realize_conj,
        LrecFormula.realize_neg, LrecFormula.realize_eqElem, LrecFormula.realize_rel,
        ElemTerm.eval_var, h0, h1, realize_numIsPos, realize_numEqTwo h2_le_N, hp1, hp₀,
        not_true_eq_false, false_and, or_false, true_and] at hreal
      rcases hreal with hs | hpos
      · left
        convert hs using 1
        funext i; fin_cases i; rfl
      · exact Or.inr hpos
    · intro hor
      refine ⟨fun _ : Fin 1 => ⟨m, Nat.lt_succ_of_le hm⟩, encodeTuple_fin_one N _, ?_⟩
      have h0 : Fin.append (Fin.elim0 : Fin 0 → U) (mkV x x).1 0 = x := rfl
      have h1 : Fin.append (Fin.elim0 : Fin 0 → U) (mkV x x).1 1 = x := rfl
      have hp1 : Fin.append (Fin.append β (mkV x x).2)
          (fun _ : Fin 1 => ⟨m, Nat.lt_succ_of_le hm⟩) 1 = ⟨m, Nat.lt_succ_of_le hm⟩ := rfl
      simp only [evalPhiC, LrecFormula.realize_disj, LrecFormula.realize_conj,
        LrecFormula.realize_neg, LrecFormula.realize_eqElem, LrecFormula.realize_rel,
        ElemTerm.eval_var, h0, h1, realize_numIsPos, realize_numEqTwo h2_le_N, hp1, true_and]
      left
      rcases hor with hs | hpos
      · left
        convert hs using 1
        funext i; fin_cases i; rfl
      · exact Or.inr hpos
  have hlabel_off : ∀ (x y : U), x ≠ y → ∀ m : ℕ, m ∈ C (mkV x y) ↔ m = 2 := by
    intro x y hxy m
    simp only [C, LrecFormula.mem_inducedLabel]
    constructor
    · rintro ⟨p₀, hp₀, hreal⟩
      rw [encodeTuple_fin_one] at hp₀
      have h0 : Fin.append (Fin.elim0 : Fin 0 → U) (mkV x y).1 0 = x := rfl
      have h1 : Fin.append (Fin.elim0 : Fin 0 → U) (mkV x y).1 1 = y := rfl
      have hp1 : Fin.append (Fin.append β (mkV x y).2) p₀ 1 = p₀ 0 := rfl
      simp only [evalPhiC, LrecFormula.realize_disj, LrecFormula.realize_conj,
        LrecFormula.realize_neg, LrecFormula.realize_eqElem, LrecFormula.realize_rel,
        ElemTerm.eval_var, h0, h1, realize_numIsPos, realize_numEqTwo h2_le_N, hp1, hxy,
        false_and, false_or, not_false_eq_true, true_and] at hreal
      omega
    · rintro rfl
      refine ⟨fun _ : Fin 1 => ⟨2, by omega⟩, encodeTuple_fin_one N _, ?_⟩
      have h0 : Fin.append (Fin.elim0 : Fin 0 → U) (mkV x y).1 0 = x := rfl
      have h1 : Fin.append (Fin.elim0 : Fin 0 → U) (mkV x y).1 1 = y := rfl
      have hp1 : Fin.append (Fin.append β (mkV x y).2) (fun _ : Fin 1 => ⟨2, by omega⟩) 1 =
          ⟨2, by omega⟩ := rfl
      simp only [evalPhiC, LrecFormula.realize_disj, LrecFormula.realize_conj,
        LrecFormula.realize_neg, LrecFormula.realize_eqElem, LrecFormula.realize_rel,
        ElemTerm.eval_var, h0, h1, realize_numIsPos, realize_numEqTwo h2_le_N, hp1, hxy,
        not_false_eq_true, true_and]
      exact Or.inr trivial
  -- Bound in-degree of AND-nodes (equals 1 when related to some parent `w`).
  have hindeg_and : ∀ (x y w : U), RelMap pspRel ![x, y, w] → inDegree D (mkV x y) = 1 := by
    intro x y w hrel
    have hrel0 := (pspInstance_rel_iff x y w).mp hrel
    have hxy : x ≠ y := fun heq => hrel0.2.2.2 (congrArg Prod.fst heq)
    have hset : {u : V | D.edge u (mkV x y)} = {mkV w w} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hedge_iff]
      constructor
      · rintro (⟨heq, _, hrel'⟩ | ⟨_, _, h1 | h2⟩)
        · have hrel'0 := (pspInstance_rel_iff x y (u.1 0)).mp hrel'
          have hw_eq : u.1 0 = w := by
            rcases hrel0.2.1 with ⟨b₁, hb₁⟩
            rcases hrel'0.2.1 with ⟨b₂, hb₂⟩
            have hpath : (u.1 0).1.path = w.1.path := by
              have := congrArg List.dropLast (hb₂.symm.trans hb₁)
              simpa [List.dropLast_concat] using this
            exact Prod.ext (BinaryTreeVertex.ext hpath) (by rw [← hrel'0.1, ← hrel0.1])
          rw [hmkV_eq u, ← heq, hw_eq]
        · exact absurd ((congrArg (fun z : V => z.1 0) h1).trans
            (congrArg (fun z : V => z.1 1) h1).symm) hxy
        · exact absurd ((congrArg (fun z : V => z.1 0) h2).trans
            (congrArg (fun z : V => z.1 1) h2).symm) hxy
      · rintro rfl
        exact Or.inl ⟨rfl, hxy, hrel⟩
    simp [inDegree_eq_ncard, hset]
  -- Bound in-degree of OR-nodes (at most `2 * p`, and at least `1` for non-root nodes).
  have hindeg_or : ∀ (x : U) (hx : x.1.path ≠ []),
      1 ≤ inDegree D (mkV x x) ∧ inDegree D (mkV x x) ≤ 2 * p := by
    intro x hx
    let par := parent x.1 hx
    let sib := sibling x.1 hx
    have hpar_x : IsChild par x.1 :=
      ⟨x.1.path.getLast hx, (List.dropLast_append_getLast hx).symm⟩
    have hpar_sib : IsChild par sib := ⟨!(x.1.path.getLast hx), rfl⟩
    have hne_xsib : x.1 ≠ sib := by
      intro heq
      have hlast := congrArg (fun v : TreeNode h => v.path.getLast?) heq
      simp only [sib, sibling_path, List.getLast?_concat, List.getLast?_eq_some_getLast hx,
        Option.some.injEq] at hlast
      exact Bool.not_ne_self _ hlast.symm
    have hpos : 1 ≤ inDegree D (mkV x x) := by
      have hmem : mkV x (sib, 0) ∈ {u : V | D.edge u (mkV x x)} := by
        rw [Set.mem_ofPred_eq, hedge_iff]
        refine Or.inr ⟨fun heq => hne_xsib (congrArg Prod.fst heq),
          ⟨(par, x.2 + 0), rfl, hpar_x, hpar_sib, hne_xsib⟩, Or.inl rfl⟩
      exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem⟩)
    have hsub : {u : V | D.edge u (mkV x x)} ⊆
        (Set.range (fun b : ZMod p => mkV x (sib, b))) ∪
        (Set.range (fun b : ZMod p => mkV (sib, b) x)) := by
      intro u hu
      rw [Set.mem_ofPred_eq, hedge_iff] at hu
      rcases hu with ⟨_, hne, _⟩ | ⟨hne, ⟨w, hrel⟩, heq | heq⟩
      · exact absurd rfl hne
      · have hrel0 := (pspInstance_rel_iff (u.1 0) (u.1 1) w).mp hrel
        have hu0 : u.1 0 = x := (congrArg (fun z : V => z.1 0) heq).symm
        have hw_par : w.1 = par := by
          rcases hrel0.2.1 with ⟨b, hb⟩
          rw [hu0] at hb
          exact (BinaryTreeVertex.ext (by
            have := congrArg List.dropLast hb
            simpa [par, parent_path, List.dropLast_concat] using this)).symm
        have hu1_sib : (u.1 1).1 = sib := by
          obtain ⟨hwlt, ⟨hc0, hc1⟩ | ⟨hc1, hc0⟩⟩ :=
            distinct_children_eq hrel0.2.1 hrel0.2.2.1 hrel0.2.2.2
          · have hlast : x.1.path.getLast hx = false := by
              have hpath : x.1.path = w.1.path ++ [false] := congrArg BinaryTreeVertex.path
                (hu0 ▸ hc0)
              have hget := congrArg (fun l => l.getLast?) hpath
              simpa [List.getLast?_eq_some_getLast hx] using hget
            exact BinaryTreeVertex.ext (by
              have hp := congrArg BinaryTreeVertex.path hc1
              simpa [sib, sibling_path, child_path, par, parent_path, hw_par, hlast] using hp)
          · have hlast : x.1.path.getLast hx = true := by
              have hpath : x.1.path = w.1.path ++ [true] := congrArg BinaryTreeVertex.path
                (hu0 ▸ hc1)
              have hget := congrArg (fun l => l.getLast?) hpath
              simpa [List.getLast?_eq_some_getLast hx] using hget
            exact BinaryTreeVertex.ext (by
              have hp := congrArg BinaryTreeVertex.path hc0
              simpa [sib, sibling_path, child_path, par, parent_path, hw_par, hlast] using hp)
        left
        refine ⟨(u.1 1).2, ?_⟩
        rw [hmkV_eq u, hu0]
        exact congrArg (mkV x) (Prod.ext hu1_sib.symm rfl)
      · have hrel0 := (pspInstance_rel_iff (u.1 0) (u.1 1) w).mp hrel
        have hu1 : u.1 1 = x := (congrArg (fun z : V => z.1 0) heq).symm
        have hw_par : w.1 = par := by
          rcases hrel0.2.2.1 with ⟨b, hb⟩
          rw [hu1] at hb
          exact (BinaryTreeVertex.ext (by
            have := congrArg List.dropLast hb
            simpa [par, parent_path, List.dropLast_concat] using this)).symm
        have hu0_sib : (u.1 0).1 = sib := by
          obtain ⟨hwlt, ⟨hc0, hc1⟩ | ⟨hc1, hc0⟩⟩ :=
            distinct_children_eq hrel0.2.1 hrel0.2.2.1 hrel0.2.2.2
          · have hlast : x.1.path.getLast hx = true := by
              have hpath : x.1.path = w.1.path ++ [true] := congrArg BinaryTreeVertex.path
                (hu1 ▸ hc1)
              have hget := congrArg (fun l => l.getLast?) hpath
              simpa [List.getLast?_eq_some_getLast hx] using hget
            exact BinaryTreeVertex.ext (by
              have hp := congrArg BinaryTreeVertex.path hc0
              simpa [sib, sibling_path, child_path, par, parent_path, hw_par, hlast] using hp)
          · have hlast : x.1.path.getLast hx = false := by
              have hpath : x.1.path = w.1.path ++ [false] := congrArg BinaryTreeVertex.path
                (hu1 ▸ hc0)
              have hget := congrArg (fun l => l.getLast?) hpath
              simpa [List.getLast?_eq_some_getLast hx] using hget
            exact BinaryTreeVertex.ext (by
              have hp := congrArg BinaryTreeVertex.path hc1
              simpa [sib, sibling_path, child_path, par, parent_path, hw_par, hlast] using hp)
        right
        refine ⟨(u.1 0).2, ?_⟩
        rw [hmkV_eq u, hu1]
        exact congrArg (fun z => mkV z x) (Prod.ext hu0_sib.symm rfl)
    have hle : inDegree D (mkV x x) ≤ 2 * p := by
      calc inDegree D (mkV x x)
          ≤ Set.ncard ((Set.range (fun b : ZMod p => mkV x (sib, b))) ∪
              (Set.range (fun b : ZMod p => mkV (sib, b) x))) :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ Set.ncard (Set.range (fun b : ZMod p => mkV x (sib, b))) +
            Set.ncard (Set.range (fun b : ZMod p => mkV (sib, b) x)) :=
            Set.ncard_union_le _ _
        _ ≤ Nat.card (ZMod p) + Nat.card (ZMod p) := by
            gcongr <;>
              exact (by rw [← Set.image_univ]; exact (Set.ncard_image_le
                (Set.toFinite Set.univ)).trans (by rw [Set.ncard_univ]))
        _ = 2 * p := by rw [Nat.card_zmod]; omega
    exact ⟨hpos, hle⟩
  -- Bound out-degree of OR-nodes (at most `2 * p ≤ N`).
  have houtdeg_or : ∀ (x : U),
      Set.ncard {v : V | D.edge (mkV x x) v} ≤ 2 * p := by
    intro x
    by_cases hlt : x.1.path.length < h
    · let c₀ := child x.1 hlt false
      let c₁ := child x.1 hlt true
      have hsub : {v : V | D.edge (mkV x x) v} ⊆
          (Set.range (fun a : ZMod p => mkV (c₀, a) (c₁, x.2 - a))) ∪
          (Set.range (fun a : ZMod p => mkV (c₁, a) (c₀, x.2 - a))) := by
        intro v hv
        rw [Set.mem_ofPred_eq, hedge_iff] at hv
        rcases hv with ⟨_, _, hrel⟩ | ⟨hne, _, _⟩
        · have hrel0 := (pspInstance_rel_iff (v.1 0) (v.1 1) x).mp hrel
          obtain ⟨_, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ :=
            distinct_children_eq hrel0.2.1 hrel0.2.2.1 hrel0.2.2.2
          · left
            refine ⟨(v.1 0).2, ?_⟩
            rw [hmkV_eq v]
            have hsum := hrel0.1
            have hv1 : (v.1 1).2 = x.2 - (v.1 0).2 := eq_sub_of_add_eq' hsum
            refine Prod.ext (funext fun i => ?_) rfl
            fin_cases i
            · exact Prod.ext h0.symm rfl
            · exact Prod.ext h1.symm hv1.symm
          · right
            refine ⟨(v.1 0).2, ?_⟩
            rw [hmkV_eq v]
            have hsum := hrel0.1
            have hv1 : (v.1 1).2 = x.2 - (v.1 0).2 := eq_sub_of_add_eq' hsum
            refine Prod.ext (funext fun i => ?_) rfl
            fin_cases i
            · exact Prod.ext h1.symm rfl
            · exact Prod.ext h0.symm hv1.symm
        · exact absurd rfl hne
      calc Set.ncard {v : V | D.edge (mkV x x) v}
          ≤ Set.ncard ((Set.range (fun a : ZMod p => mkV (c₀, a) (c₁, x.2 - a))) ∪
              (Set.range (fun a : ZMod p => mkV (c₁, a) (c₀, x.2 - a)))) :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ Set.ncard (Set.range (fun a : ZMod p => mkV (c₀, a) (c₁, x.2 - a))) +
            Set.ncard (Set.range (fun a : ZMod p => mkV (c₁, a) (c₀, x.2 - a))) :=
            Set.ncard_union_le _ _
        _ ≤ Nat.card (ZMod p) + Nat.card (ZMod p) := by
            gcongr <;>
              exact (by rw [← Set.image_univ]; exact (Set.ncard_image_le
                (Set.toFinite Set.univ)).trans (by rw [Set.ncard_univ]))
        _ = 2 * p := by rw [Nat.card_zmod]; omega
    · have hemp : {v : V | D.edge (mkV x x) v} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hv
        rw [hedge_iff] at hv
        rcases hv with ⟨_, _, hrel⟩ | ⟨hne, _, _⟩
        · have hrel0 := (pspInstance_rel_iff (v.1 0) (v.1 1) x).mp hrel
          obtain ⟨hw, _⟩ := distinct_children_eq hrel0.2.1 hrel0.2.2.1 hrel0.2.2.2
          exact hlt hw
        · exact hne rfl
      simp [hemp]
  -- Inductive evaluation of `chi D C (mkV (v, a) (v, a)) ℓ`.
  have heval : ∀ d : ℕ, ∀ (v : TreeNode h) (a : ZMod p) (ℓ : ℕ),
      height v = d → (2 * p + 2) ^ d ≤ ℓ + 1 →
      (chi D C (mkV (v, a) (v, a)) ℓ ↔ a = leafSum s v) := by
    intro d
    induction d with
    | zero =>
      intro v a ℓ hk _
      have hlen : v.path.length = h := by
        have := v.length_le; rw [height_eq_sub_length] at hk; omega
      have hno_edge : ∀ w : V, ¬ D.edge (mkV (v, a) (v, a)) w := by
        intro w hw
        rw [hedge_iff] at hw
        rcases hw with ⟨_, _, hrel⟩ | ⟨hne, _, _⟩
        · have hrel0 := (pspInstance_rel_iff (w.1 0) (w.1 1) (v, a)).mp hrel
          dsimp only at hrel0
          obtain ⟨hwlt, _⟩ := distinct_children_eq hrel0.2.1 hrel0.2.2.1 hrel0.2.2.2
          omega
        · exact hne rfl
      have hsrc : RelMap pspSource ![(v, a)] ↔ a = leafSum s v := by
        let l : Fin h → Bool := fun i => v.path[i.val]'(by omega)
        have hveq : v = leafNode l :=
          BinaryTreeVertex.ext (by
            apply List.ext_getElem
            · simp [leafNode_path, hlen]
            · intro i hi₁ hi₂; simp [leafNode_path, l])
        rw [hveq, leafSum_leafNode, pspInstance_source_iff]
        constructor
        · rintro ⟨l', hl', ha⟩
          dsimp only at hl' ha
          have hll : l' = l := by
            funext i
            have := congrArg (fun u : TreeNode h => u.path[i.val]?) hl'
            simpa [leafNode_path] using this.symm
          rw [ha, hll]
        · rintro rfl; exact ⟨l, rfl, rfl⟩
      cases ℓ with
      | zero =>
        rw [chi_zero, hlabel_diag (v, a) 0 (Nat.zero_le _)]
        simp [hsrc]
      | succ ℓ' =>
        rw [chi_succ]
        have hemp : {w : V | D.edge (mkV (v, a) (v, a)) w ∧
            chi D C w (ℓ' / inDegree D w)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun w hw => hno_edge w hw.1
        rw [hemp, Set.ncard_empty, hlabel_diag (v, a) 0 (Nat.zero_le _)]
        simp [hsrc]
    | succ d ih =>
      intro v a ℓ hk hℓ
      have hvlt : v.path.length < h := by
        have := v.length_le; rw [height_eq_sub_length] at hk; omega
      have hnot_src : ¬ RelMap pspSource ![(v, a)] := by
        rintro ⟨l, hl, _⟩
        have := congrArg (fun u : TreeNode h => u.path.length) hl
        simp [leafNode_path] at this
        omega
      have hℓ_ge2 : 2 ≤ ℓ := by
        have hpow : 2 * p + 2 ≤ (2 * p + 2) ^ (d + 1) := by
          calc 2 * p + 2 = (2 * p + 2) ^ 1 := (pow_one _).symm
            _ ≤ (2 * p + 2) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
      rw [chi_succ]
      have hcard_le_N : Set.ncard {w : V | D.edge (mkV (v, a) (v, a)) w ∧
          chi D C w (ℓ' / inDegree D w)} ≤ N := by
        calc Set.ncard {w : V | D.edge (mkV (v, a) (v, a)) w ∧
              chi D C w (ℓ' / inDegree D w)}
            ≤ Set.ncard {w : V | D.edge (mkV (v, a) (v, a)) w} :=
              Set.ncard_le_ncard (fun _ hw => hw.1) (Set.toFinite _)
          _ ≤ 2 * p := houtdeg_or (v, a)
          _ ≤ N := h2p_le_N
      rw [hlabel_diag (v, a) _ hcard_le_N]
      simp only [hnot_src, false_or, Set.ncard_pos (Set.toFinite _)]
      -- Now evaluate `chi D C w (ℓ' / inDegree D w)` for an AND-node `w` with edge from `(v, a)`.
      have hℓ'_ge1 : 1 ≤ ℓ' := by omega
      obtain ⟨ℓ'', rfl⟩ := Nat.exists_eq_add_of_le' hℓ'_ge1
      have hdiv_budget : (2 * p + 2) ^ d ≤ ℓ'' / (2 * p) + 1 := by
        have hpow_eq : (2 * p + 2) ^ (d + 1) = (2 * p) * (2 * p + 2) ^ d + 2 * (2 * p + 2) ^ d := by
          rw [pow_succ']; ring
        have h1 : 1 ≤ (2 * p + 2) ^ d := Nat.one_le_pow _ _ (by omega)
        have hmul : (2 * p) * ((2 * p + 2) ^ d - 1) ≤ ℓ'' := by
          rw [Nat.mul_sub_left_distrib, mul_one]
          omega
        have hdiv : (2 * p + 2) ^ d - 1 ≤ ℓ'' / (2 * p) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < 2 * p)).mpr (by rw [mul_comm]; exact hmul)
        omega
      constructor
      · rintro ⟨w, hEw, hchiw⟩
        rw [hedge_iff] at hEw
        rcases hEw with ⟨_, hne_w, hrel⟩ | ⟨hne, _, _⟩
        · have hweq : w = mkV (w.1 0) (w.1 1) := hmkV_eq w
          rw [hweq] at hchiw
          rw [hindeg_and (w.1 0) (w.1 1) (v, a) hrel, Nat.div_one, chi_succ,
            hlabel_off (w.1 0) (w.1 1) hne_w] at hchiw
          have hout_sub : {z : V | D.edge (mkV (w.1 0) (w.1 1)) z ∧
              chi D C z (ℓ'' / inDegree D z)} ⊆
              {mkV (w.1 0) (w.1 0), mkV (w.1 1) (w.1 1)} := by
            intro z hz
            have hEz := hz.1
            rw [hedge_iff] at hEz
            rcases hEz with ⟨hcontra, _, _⟩ | ⟨_, _, h1 | h2⟩
            · exact absurd hcontra hne_w
            · exact h1 ▸ Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ h2
          have hpair_ne : mkV (w.1 0) (w.1 0) ≠ mkV (w.1 1) (w.1 1) := fun heq =>
            hne_w (congrArg (fun z : V => z.1 0) heq)
          have hpair_card : Set.ncard ({mkV (w.1 0) (w.1 0), mkV (w.1 1) (w.1 1)} : Set V) = 2 :=
            Set.ncard_pair hpair_ne
          have hset_eq : {z : V | D.edge (mkV (w.1 0) (w.1 1)) z ∧
              chi D C z (ℓ'' / inDegree D z)} =
              {mkV (w.1 0) (w.1 0), mkV (w.1 1) (w.1 1)} :=
            Set.eq_of_subset_of_ncard_le hout_sub (by rw [hpair_card, hchiw]) (Set.toFinite _)
          have hm0 : chi D C (mkV (w.1 0) (w.1 0)) (ℓ'' / inDegree D (mkV (w.1 0) (w.1 0))) :=
            (hset_eq.symm ▸ Set.mem_insert _ _).2
          have hm1 : chi D C (mkV (w.1 1) (w.1 1)) (ℓ'' / inDegree D (mkV (w.1 1) (w.1 1))) :=
            (hset_eq.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)).2
          have hrel0 := (pspInstance_rel_iff (w.1 0) (w.1 1) (v, a)).mp hrel
          dsimp only at hrel0
          obtain ⟨_, ⟨hc0, hc1⟩ | ⟨hc1, hc0⟩⟩ :=
            distinct_children_eq hrel0.2.1 hrel0.2.2.1 hrel0.2.2.2
          · have h0_ne : (w.1 0).1.path ≠ [] := by rw [hc0]; simp [child_path]
            have h1_ne : (w.1 1).1.path ≠ [] := by rw [hc1]; simp [child_path]
            have hd0 := hindeg_or (w.1 0) h0_ne
            have hd1 := hindeg_or (w.1 1) h1_ne
            have hb0 : (2 * p + 2) ^ d ≤ ℓ'' / inDegree D (mkV (w.1 0) (w.1 0)) + 1 :=
              le_trans hdiv_budget (Nat.add_le_add_right (Nat.div_le_div_left hd0.2 hd0.1) 1)
            have hb1 : (2 * p + 2) ^ d ≤ ℓ'' / inDegree D (mkV (w.1 1) (w.1 1)) + 1 :=
              le_trans hdiv_budget (Nat.add_le_add_right (Nat.div_le_div_left hd1.2 hd1.1) 1)
            have hv0 := (ih (w.1 0).1 (w.1 0).2 _
              (by rw [hc0]; have := height_child_add_one v hvlt false; omega) hb0).mp hm0
            have hv1 := (ih (w.1 1).1 (w.1 1).2 _
              (by rw [hc1]; have := height_child_add_one v hvlt true; omega) hb1).mp hm1
            rw [← hrel0.1, hv0, hv1, hc0, hc1]
            exact (isClosedConsistent_leafSum (allVertices h) s v hvlt (mem_allVertices _)
              (mem_allVertices _) (mem_allVertices _)).symm
          · have h0_ne : (w.1 0).1.path ≠ [] := by rw [hc1]; simp [child_path]
            have h1_ne : (w.1 1).1.path ≠ [] := by rw [hc0]; simp [child_path]
            have hd0 := hindeg_or (w.1 0) h0_ne
            have hd1 := hindeg_or (w.1 1) h1_ne
            have hb0 : (2 * p + 2) ^ d ≤ ℓ'' / inDegree D (mkV (w.1 0) (w.1 0)) + 1 :=
              le_trans hdiv_budget (Nat.add_le_add_right (Nat.div_le_div_left hd0.2 hd0.1) 1)
            have hb1 : (2 * p + 2) ^ d ≤ ℓ'' / inDegree D (mkV (w.1 1) (w.1 1)) + 1 :=
              le_trans hdiv_budget (Nat.add_le_add_right (Nat.div_le_div_left hd1.2 hd1.1) 1)
            have hv0 := (ih (w.1 0).1 (w.1 0).2 _
              (by rw [hc1]; have := height_child_add_one v hvlt true; omega) hb0).mp hm0
            have hv1 := (ih (w.1 1).1 (w.1 1).2 _
              (by rw [hc0]; have := height_child_add_one v hvlt false; omega) hb1).mp hm1
            rw [← hrel0.1, hv0, hv1, hc1, hc0, add_comm]
            exact (isClosedConsistent_leafSum (allVertices h) s v hvlt (mem_allVertices _)
              (mem_allVertices _) (mem_allVertices _)).symm
        · exact absurd rfl hne
      · rintro rfl
        let c₀ := child v hvlt false
        let c₁ := child v hvlt true
        let x₀ : U := (c₀, leafSum s c₀)
        let x₁ : U := (c₁, leafSum s c₁)
        have hsum : leafSum s c₀ + leafSum s c₁ = leafSum s v :=
          (isClosedConsistent_leafSum (allVertices h) s v hvlt (mem_allVertices _)
            (mem_allVertices _) (mem_allVertices _)).symm
        have hrel : RelMap pspRel ![x₀, x₁, (v, leafSum s v)] :=
          ⟨hsum, ⟨false, rfl⟩, ⟨true, rfl⟩, child_ne_child v hvlt Bool.false_ne_true⟩
        have hne_x : x₀ ≠ x₁ := fun heq =>
          child_ne_child v hvlt Bool.false_ne_true (congrArg Prod.fst heq)
        refine ⟨mkV x₀ x₁, (hedge_iff _ _).mpr (Or.inl ⟨rfl, hne_x, hrel⟩), ?_⟩
        rw [hindeg_and x₀ x₁ (v, leafSum s v) hrel, Nat.div_one, chi_succ,
          hlabel_off x₀ x₁ hne_x]
        have hd0 := hindeg_or x₀ (by simp [x₀, c₀, child_path])
        have hd1 := hindeg_or x₁ (by simp [x₁, c₁, child_path])
        have hb0 : (2 * p + 2) ^ d ≤ ℓ'' / inDegree D (mkV x₀ x₀) + 1 :=
          le_trans hdiv_budget (Nat.add_le_add_right (Nat.div_le_div_left hd0.2 hd0.1) 1)
        have hb1 : (2 * p + 2) ^ d ≤ ℓ'' / inDegree D (mkV x₁ x₁) + 1 :=
          le_trans hdiv_budget (Nat.add_le_add_right (Nat.div_le_div_left hd1.2 hd1.1) 1)
        have hchi0 : chi D C (mkV x₀ x₀) (ℓ'' / inDegree D (mkV x₀ x₀)) :=
          (ih c₀ (leafSum s c₀) _ (by
            dsimp only [c₀]; have := height_child_add_one v hvlt false; omega) hb0).mpr rfl
        have hchi1 : chi D C (mkV x₁ x₁) (ℓ'' / inDegree D (mkV x₁ x₁)) :=
          (ih c₁ (leafSum s c₁) _ (by
            dsimp only [c₁]; have := height_child_add_one v hvlt true; omega) hb1).mpr rfl
        have hset_eq : {z : V | D.edge (mkV x₀ x₁) z ∧ chi D C z (ℓ'' / inDegree D z)} =
            {mkV x₀ x₀, mkV x₁ x₁} := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · intro hz
            have hEz := hz.1
            rw [hedge_iff] at hEz
            rcases hEz with ⟨hcontra, _, _⟩ | ⟨_, _, h1 | h2⟩
            · exact absurd hcontra hne_x
            · exact Or.inl h1
            · exact Or.inr h2
          · rintro (rfl | rfl)
            · exact ⟨(hedge_iff _ _).mpr (Or.inr ⟨hne_x, ⟨_, hrel⟩, Or.inl rfl⟩), hchi0⟩
            · exact ⟨(hedge_iff _ _).mpr (Or.inr ⟨hne_x, ⟨_, hrel⟩, Or.inr rfl⟩), hchi1⟩
        rw [hset_eq]
        exact Set.ncard_pair (fun heq => hne_x (congrArg (fun z : V => z.1 0) heq))
  have hstart : (fun i : Fin 2 =>
      ((![ElemTerm.const pspTarget, ElemTerm.const pspTarget] :
        Fin 2 → ElemTerm pspLanguage 0) i).eval Fin.elim0,
      fun i : Fin 0 => β (Fin.elim0 i)) = mkV (rootNode h, t) (rootNode h, t) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => Fin.elim0 i)
    fin_cases i <;> rfl
  rw [hstart, heval h (rootNode h) t ((N + 1) ^ q - 1) (height_rootNode h)
      (by dsimp only [N, U]; omega),
    isPositivePSP_pspInstance_iff, leafSum_eq_sum, leafBelow_rootNode]

end Papers.arxiv_2107_05296

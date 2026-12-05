module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Romain Azaïs, "Isomorphic
   unordered labeled trees up to substitution ciphering", arXiv:2105.05685 (v1),
   https://arxiv.org/abs/2105.05685, DOI: https://doi.org/10.1007/978-3-030-79987-8_27. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05685.Defs
public import Mathlib.Basic.PEquiv
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic

/-!
# Search-State Definitions: `PEquiv`-Backed Partial Bijections, Bags, and Collections

This module defines the search-space and algorithm-state data structures for Sections 3–4 of
Florian Ingels and Romain Azaïs, *"Isomorphic unordered labeled trees up to substitution
ciphering"* (`arXiv:2105.05685v1`), under standard Lean axioms:

1. **Partial bijections (`ss:extension`)**: `PartialBij E F` backed by `Mathlib.Basic.PEquiv`
   (`E ≃. F`) with totalization-free guarded lookups `PartialBij.apply` and
   `PartialBij.symmApply`, compatibility predicate `extBijPred`, boolean decision `extBijBool`, and
   extension `extBijExtend`.
2. **Candidate bags (`ss:bags`, `ss:map`)**: `Bag V₁ V₂`, `Bag.size`, `Bag.ConsistentWith`,
   `Bag.searchCard`, and child-splitting sets `Bag.splitBagInterLeft`, `Bag.splitBagInterRight`,
   `Bag.splitBagDiffLeft`, `Bag.splitBagDiffRight`.
3. **Collections and algorithm state (`ss:bags`, `ss:preprocessing`)**: `IsMonoBlock`,
   `CollectionLevel`, `Collection`, and `AlgoState`.

## Main declarations

- `Papers.arxiv_2105_05685.PartialBij`, `Papers.arxiv_2105_05685.extBijPred`,
  `Papers.arxiv_2105_05685.extBijBool`, `Papers.arxiv_2105_05685.extBijExtend`
- `Papers.arxiv_2105_05685.Bag`, `Papers.arxiv_2105_05685.IsMonoBlock`,
  `Papers.arxiv_2105_05685.CollectionLevel`, `Papers.arxiv_2105_05685.Collection`,
  `Papers.arxiv_2105_05685.AlgoState`

## Source correspondence

Corresponds to the Section 3 and Section 4.2 state types in
`article.tex`:
- Section 3.1 (`ss:extension`): `PartialBij`, `extBijPred`, `extBijBool`, `extBijExtend`.
- Section 3.2 (`ss:bags`): `Bag`, `IsMonoBlock`, `CollectionLevel`, `Collection`.
- Section 3.3–3.4 (`ss:map`, `ss:preprocessing`) & Section 4.2 (`ss:exp`): `AlgoState`,
  `Bag.searchCard`, `Collection.searchCard`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 1. Partial Bijections on `PEquiv` and `\textsc{ExtBij}` (§3.1) -/

/-- A partial bijection `ψ` from `E` to `F`, backed by Mathlib's `PEquiv` (`E ≃. F`) together
with its finite domain `dom : Finset E`. -/
structure PartialBij (E F : Type*) where
  /-- Underlying Mathlib partial equivalence `E ≃. F`. -/
  toPEquiv : E ≃. F
  /-- The finite domain `S_ψ` of mapped elements. -/
  dom : Finset E
  /-- Exact agreement of `dom` with the support of `toPEquiv`. -/
  mem_dom_iff' : ∀ a : E, a ∈ dom ↔ (toPEquiv a).isSome

namespace PartialBij

variable {E F : Type*}

@[ext]
theorem ext {ψ₁ ψ₂ : PartialBij E F} (h : ψ₁.toPEquiv = ψ₂.toPEquiv) : ψ₁ = ψ₂ := by
  have hdom : ψ₁.dom = ψ₂.dom := by
    ext a; rw [ψ₁.mem_dom_iff', ψ₂.mem_dom_iff', h]
  rcases ψ₁ with ⟨p₁, d₁, hd₁⟩
  rcases ψ₂ with ⟨p₂, d₂, hd₂⟩
  subst h; subst hdom; rfl

/-- The empty partial bijection `∅ ↦ ∅`. -/
def empty : PartialBij E F := ⟨⊥, ∅, fun a ↦ by simp⟩

@[simp, grind =]
theorem empty_dom : (empty : PartialBij E F).dom = ∅ := by
  rw [empty]

@[simp, grind =]
theorem empty_toPEquiv : (empty : PartialBij E F).toPEquiv = ⊥ := by
  rw [empty]

theorem mem_dom_iff_isSome (ψ : PartialBij E F) {a : E} :
    a ∈ ψ.dom ↔ (ψ.toPEquiv a).isSome := ψ.mem_dom_iff' a

/-- Totalization-free value lookup `ψ(a)` guarded by `ha : a ∈ ψ.dom`. -/
def apply (ψ : PartialBij E F) (a : E) (ha : a ∈ ψ.dom) : F :=
  (ψ.toPEquiv a).get ((ψ.mem_dom_iff' a).mp ha)

@[simp, grind =]
theorem toPEquiv_of_mem (ψ : PartialBij E F) {a : E} (ha : a ∈ ψ.dom) :
    ψ.toPEquiv a = some (ψ.apply a ha) := by
  simp [apply]

theorem toPEquiv_eq_none_of_notMem (ψ : PartialBij E F) {a : E} (ha : a ∉ ψ.dom) :
    ψ.toPEquiv a = none := by
  rw [← Option.not_isSome_iff_eq_none, ← ψ.mem_dom_iff_isSome]
  exact ha

theorem toPEquiv_eq_some_iff (ψ : PartialBij E F) {a : E} {b : F} :
    ψ.toPEquiv a = some b ↔ ∃ ha : a ∈ ψ.dom, ψ.apply a ha = b := by
  constructor
  · intro h
    have ha : a ∈ ψ.dom := (ψ.mem_dom_iff_isSome).mpr (by simp [h])
    refine ⟨ha, Option.some.inj ((ψ.toPEquiv_of_mem ha).symm.trans h)⟩
  · rintro ⟨ha, rfl⟩
    exact ψ.toPEquiv_of_mem ha

theorem ext_apply {ψ₁ ψ₂ : PartialBij E F} (hdom : ψ₁.dom = ψ₂.dom)
    (happ : ∀ (a : E) (h₁ : a ∈ ψ₁.dom) (h₂ : a ∈ ψ₂.dom),
      ψ₁.apply a h₁ = ψ₂.apply a h₂) : ψ₁ = ψ₂ := by
  refine ext (PEquiv.ext fun a ↦ ?_)
  by_cases h₁ : a ∈ ψ₁.dom
  · have h₂ : a ∈ ψ₂.dom := hdom ▸ h₁
    rw [ψ₁.toPEquiv_of_mem h₁, ψ₂.toPEquiv_of_mem h₂, happ a h₁ h₂]
  · have h₂ : a ∉ ψ₂.dom := hdom ▸ h₁
    rw [ψ₁.toPEquiv_eq_none_of_notMem h₁, ψ₂.toPEquiv_eq_none_of_notMem h₂]

theorem eq_of_apply_eq {ψ : PartialBij E F} {x y : E} (hx : x ∈ ψ.dom) (hy : y ∈ ψ.dom)
    (h : ψ.apply x hx = ψ.apply y hy) : x = y := by
  have hx' : ψ.apply x hx ∈ ψ.toPEquiv x := Option.mem_def.mpr (ψ.toPEquiv_of_mem hx)
  have hy' : ψ.apply x hx ∈ ψ.toPEquiv y := Option.mem_def.mpr (h ▸ ψ.toPEquiv_of_mem hy)
  exact ψ.toPEquiv.inj hx' hy'

/-- The finite image `ψ(S_ψ)` of a partial bijection `ψ`. -/
def img [DecidableEq F] (ψ : PartialBij E F) : Finset F :=
  ψ.dom.biUnion fun a ↦ (ψ.toPEquiv a).toFinset

theorem img_def [DecidableEq F] (ψ : PartialBij E F) :
    ψ.img = ψ.dom.biUnion fun a ↦ (ψ.toPEquiv a).toFinset := by
  rw [img]

@[simp, grind =]
theorem mem_img_iff [DecidableEq F] {ψ : PartialBij E F} {b : F} :
    b ∈ ψ.img ↔ ∃ a, ψ.toPEquiv a = some b := by
  simp only [img, Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def]
  exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, (ψ.mem_dom_iff_isSome).mpr (by simp [ha]), ha⟩⟩

theorem mem_img_iff_exists [DecidableEq F] {ψ : PartialBij E F} {b : F} :
    b ∈ ψ.img ↔ ∃ (a : E) (ha : a ∈ ψ.dom), ψ.apply a ha = b := by
  rw [mem_img_iff]
  simp only [ψ.toPEquiv_eq_some_iff]

theorem mem_img_iff_symm_isSome [DecidableEq F] {ψ : PartialBij E F} {b : F} :
    b ∈ ψ.img ↔ (ψ.toPEquiv.symm b).isSome := by
  rw [mem_img_iff, Option.isSome_iff_exists]
  exact exists_congr fun a ↦ ψ.toPEquiv.eq_some_iff.symm

@[simp, grind =]
theorem empty_img [DecidableEq F] : (empty : PartialBij E F).img = ∅ := by simp [img]

theorem apply_mem_img [DecidableEq F] {ψ : PartialBij E F} {a : E} (ha : a ∈ ψ.dom) :
    ψ.apply a ha ∈ ψ.img :=
  mem_img_iff.mpr ⟨a, ψ.toPEquiv_of_mem ha⟩

/-- The inverse partial bijection `ψ⁻¹` from `F` to `E`. -/
def symm [DecidableEq F] (ψ : PartialBij E F) : PartialBij F E :=
  ⟨ψ.toPEquiv.symm, ψ.img, fun _ ↦ mem_img_iff_symm_isSome⟩

@[simp, grind =]
theorem symm_dom [DecidableEq F] (ψ : PartialBij E F) : ψ.symm.dom = ψ.img := by
  rw [symm]

@[simp, grind =]
theorem symm_toPEquiv [DecidableEq F] (ψ : PartialBij E F) :
    ψ.symm.toPEquiv = ψ.toPEquiv.symm := by
  rw [symm]

/-- Totalization-free inverse lookup `ψ⁻¹(b)` guarded by `hb : b ∈ ψ.img`. -/
def symmApply [DecidableEq F] (ψ : PartialBij E F) (b : F) (hb : b ∈ ψ.img) : E :=
  ψ.symm.apply b hb

theorem symmApply_spec [DecidableEq F] {ψ : PartialBij E F} {b : F} (hb : b ∈ ψ.img) :
    ψ.toPEquiv (ψ.symmApply b hb) = some b := by
  rw [← ψ.toPEquiv.eq_some_iff]
  exact ψ.symm.toPEquiv_of_mem hb

theorem symmApply_mem_dom [DecidableEq F] {ψ : PartialBij E F} {b : F} (hb : b ∈ ψ.img) :
    ψ.symmApply b hb ∈ ψ.dom :=
  (ψ.mem_dom_iff_isSome).mpr (by simp [symmApply_spec hb])

@[simp, grind =]
theorem apply_symmApply [DecidableEq F] {ψ : PartialBij E F} {b : F} (hb : b ∈ ψ.img) :
    ψ.apply (ψ.symmApply b hb) (ψ.symmApply_mem_dom hb) = b :=
  Option.some.inj ((ψ.toPEquiv_of_mem (ψ.symmApply_mem_dom hb)).symm.trans (symmApply_spec hb))

@[simp, grind =]
theorem symmApply_apply [DecidableEq F] {ψ : PartialBij E F} {a : E} (ha : a ∈ ψ.dom) :
    ψ.symmApply (ψ.apply a ha) (ψ.apply_mem_img ha) = a :=
  eq_of_apply_eq (ψ.symmApply_mem_dom (ψ.apply_mem_img ha)) ha
    (apply_symmApply (ψ.apply_mem_img ha))

@[simp, grind =]
theorem card_img [DecidableEq F] (ψ : PartialBij E F) : ψ.img.card = ψ.dom.card := by
  classical
  refine Finset.card_bij (fun b hb ↦ ψ.symmApply b hb)
    (fun b hb ↦ symmApply_mem_dom hb) ?_ ?_
  · intro b₁ hb₁ b₂ hb₂ heq
    have h₁ := symmApply_spec hb₁
    have h₂ := symmApply_spec hb₂
    rw [heq] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  · intro a ha
    exact ⟨ψ.apply a ha, apply_mem_img ha, symmApply_apply ha⟩

/-- A partial bijection `ψ` is extended by `Φ : E → F` if `ψ.apply x hx = Φ x` for every
`x ∈ ψ.dom`. -/
def ExtendsBy (ψ : PartialBij E F) (Φ : E → F) : Prop :=
  ∀ (x : E) (hx : x ∈ ψ.dom), ψ.apply x hx = Φ x

theorem extendsBy_def (ψ : PartialBij E F) (Φ : E → F) :
    ψ.ExtendsBy Φ ↔ ∀ (x : E) (hx : x ∈ ψ.dom), ψ.apply x hx = Φ x := Iff.rfl

theorem extendsBy_iff_toPEquiv (ψ : PartialBij E F) (Φ : E → F) :
    ψ.ExtendsBy Φ ↔ ∀ x b, ψ.toPEquiv x = some b → Φ x = b := by
  refine ⟨fun h x b hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨hx', rfl⟩ := (ψ.toPEquiv_eq_some_iff).mp hx
    exact (h x hx').symm
  · exact (h x (ψ.apply x hx) (ψ.toPEquiv_of_mem hx)).symm

theorem ExtendsBy.apply_eq {ψ : PartialBij E F} {Φ : E → F} (h : ψ.ExtendsBy Φ)
    {x : E} (hx : x ∈ ψ.dom) : ψ.apply x hx = Φ x := h x hx

theorem ExtendsBy.symmApply_eq {ψ : PartialBij E F} {Φ : E → F} (h : ψ.ExtendsBy Φ)
    [DecidableEq F] {b : F} (hb : b ∈ ψ.img) : Φ (ψ.symmApply b hb) = b := by
  rw [← h.apply_eq (ψ.symmApply_mem_dom hb), ψ.apply_symmApply hb]

@[simp]
theorem empty_extendsBy (Φ : E → F) : (empty : PartialBij E F).ExtendsBy Φ :=
  fun x hx ↦ False.elim (Finset.notMem_empty x hx)

theorem ExtendsBy.eq_of_dom_eq_univ [Fintype E] {ψ : PartialBij E F} {Φ : E → F}
    (h : ψ.ExtendsBy Φ) (hdom : ψ.dom = Finset.univ) (x : E) :
    ψ.apply x (hdom ▸ Finset.mem_univ x) = Φ x :=
  h x (hdom ▸ Finset.mem_univ x)

/-- Restrict an equivalence `e : E ≃ F` to a finite subset `S : Finset E` as a `PartialBij`. -/
def ofEquiv [DecidableEq E] (S : Finset E) (e : E ≃ F) : PartialBij E F where
  toPEquiv :=
    { toFun := fun a ↦ if a ∈ S then some (e a) else none
      invFun := fun b ↦ if e.symm b ∈ S then some (e.symm b) else none
      inv := fun a b ↦ by
        by_cases ha : a ∈ S <;> by_cases hb : e.symm b ∈ S
        · simp only [ha, hb, ↓reduceIte, Option.some.injEq]
          exact e.symm_apply_eq.trans eq_comm
        · simp only [ha, hb, ↓reduceIte, reduceCtorEq, false_iff, Option.some.injEq]
          rintro rfl; exact hb (by simpa only [Equiv.symm_apply_apply] using ha)
        · simp only [ha, hb, ↓reduceIte, Option.some.injEq, reduceCtorEq, iff_false]
          rintro rfl; exact ha hb
        · simp only [ha, hb, ↓reduceIte, reduceCtorEq] }
  dom := S
  mem_dom_iff' := fun a ↦ by by_cases ha : a ∈ S <;> simp [ha]

@[simp, grind =]
theorem ofEquiv_dom [DecidableEq E] (S : Finset E) (e : E ≃ F) :
    (ofEquiv S e).dom = S := by
  rw [ofEquiv]

@[simp, grind =]
theorem ofEquiv_apply [DecidableEq E] (S : Finset E) (e : E ≃ F) {a : E}
    (ha : a ∈ (ofEquiv S e).dom) : (ofEquiv S e).apply a ha = e a := by
  have haS : a ∈ S := ofEquiv_dom S e ▸ ha
  have hsome : (ofEquiv S e).toPEquiv a = some (e a) := by
    change (if a ∈ S then some (e a) else none) = some (e a)
    simp [haS]
  exact Option.some.inj (((ofEquiv S e).toPEquiv_of_mem ha).symm.trans hsome)

theorem ofEquiv_extendsBy [DecidableEq E] (S : Finset E) (e : E ≃ F) :
    (ofEquiv S e).ExtendsBy e :=
  fun _ ha ↦ ofEquiv_apply S e ha

end PartialBij

section ExtBij

variable {E F : Type*}

/-- The compatibility predicate `\textsc{ExtBij}(a, b, ψ)` (§3.1):
`(a ∈ S_ψ → ψ(a) = b) ∧ (a ∉ S_ψ → ∀ s ∈ S_ψ, ψ(s) ≠ b)`. -/
def extBijPred (a : E) (b : F) (ψ : PartialBij E F) : Prop :=
  (∀ ha : a ∈ ψ.dom, ψ.apply a ha = b) ∧
    (a ∉ ψ.dom → ∀ (s : E) (hs : s ∈ ψ.dom), ψ.apply s hs ≠ b)

theorem extBijPred_def (a : E) (b : F) (ψ : PartialBij E F) :
    extBijPred a b ψ ↔
      (∀ ha : a ∈ ψ.dom, ψ.apply a ha = b) ∧
        (a ∉ ψ.dom → ∀ (s : E) (hs : s ∈ ψ.dom), ψ.apply s hs ≠ b) := Iff.rfl

theorem extBijPred_iff_toPEquiv (a : E) (b : F) (ψ : PartialBij E F) :
    extBijPred a b ψ ↔
      ψ.toPEquiv a = some b ∨ (ψ.toPEquiv a = none ∧ ψ.toPEquiv.symm b = none) := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases ha : a ∈ ψ.dom
    · exact Or.inl ((ψ.toPEquiv_eq_some_iff).mpr ⟨ha, h1 ha⟩)
    · refine Or.inr ⟨ψ.toPEquiv_eq_none_of_notMem ha, ?_⟩
      by_contra hne
      rcases Option.ne_none_iff_exists'.mp hne with ⟨s, hs⟩
      rw [ψ.toPEquiv.eq_some_iff] at hs
      obtain ⟨hsdom, hsb⟩ := (ψ.toPEquiv_eq_some_iff).mp hs
      exact h2 ha s hsdom hsb
  · rintro (hab | ⟨ha, hb⟩)
    · obtain ⟨ha', rfl⟩ := (ψ.toPEquiv_eq_some_iff).mp hab
      exact ⟨fun _ ↦ rfl, fun hna ↦ False.elim (hna ha')⟩
    · have hna : a ∉ ψ.dom := fun ha' ↦ by
        rw [ψ.toPEquiv_of_mem ha'] at ha; cases ha
      refine ⟨fun ha' ↦ False.elim (hna ha'), fun _ s hs hsb ↦ ?_⟩
      have hsb' : ψ.toPEquiv s = some b := hsb ▸ ψ.toPEquiv_of_mem hs
      rw [← ψ.toPEquiv.eq_some_iff] at hsb'
      rw [hb] at hsb'; cases hsb'

theorem extBijPred_iff_mem_or_notMem [DecidableEq F] (a : E) (b : F) (ψ : PartialBij E F) :
    extBijPred a b ψ ↔ (∃ ha : a ∈ ψ.dom, ψ.apply a ha = b) ∨ (a ∉ ψ.dom ∧ b ∉ ψ.img) := by
  rw [extBijPred_iff_toPEquiv, ψ.toPEquiv_eq_some_iff, ← Option.not_isSome_iff_eq_none,
    ← Option.not_isSome_iff_eq_none, ← ψ.mem_dom_iff_isSome, ← ψ.mem_img_iff_symm_isSome]

instance instDecidableExtBijPred [DecidableEq F] (a : E) (b : F)
    (ψ : PartialBij E F) : Decidable (extBijPred a b ψ) :=
  decidable_of_iff' _ (extBijPred_iff_toPEquiv a b ψ)

/-- Boolean decision procedure for `extBijPred a b ψ`. -/
def extBijBool [DecidableEq F] (a : E) (b : F) (ψ : PartialBij E F) : Bool :=
  decide (extBijPred a b ψ)

theorem extBijBool_def [DecidableEq F] (a : E) (b : F) (ψ : PartialBij E F) :
    extBijBool a b ψ = decide (extBijPred a b ψ) := by
  rw [extBijBool]

@[simp, grind =]
theorem extBijBool_eq_true_iff [DecidableEq F] (a : E) (b : F)
    (ψ : PartialBij E F) : extBijBool a b ψ = true ↔ extBijPred a b ψ := decide_eq_true_iff

@[simp, grind =]
theorem extBijBool_eq_false_iff [DecidableEq F] (a : E) (b : F)
    (ψ : PartialBij E F) : extBijBool a b ψ = false ↔ ¬extBijPred a b ψ :=
  decide_eq_false_iff_not

/-- Extend `ψ : PartialBij E F` by `(a, b)` when `extBijPred a b ψ` holds. -/
def extBijExtend [DecidableEq E] [DecidableEq F] (a : E) (b : F) (ψ : PartialBij E F)
    (h : extBijPred a b ψ) : PartialBij E F where
  toPEquiv :=
    { toFun := fun x ↦ if x = a then some b else ψ.toPEquiv x
      invFun := fun y ↦ if y = b then some a else ψ.toPEquiv.symm y
      inv := fun x y ↦ by
        rcases (extBijPred_iff_toPEquiv a b ψ).mp h with hsome | ⟨hna, hnb⟩
        · by_cases hx : x = a <;> by_cases hy : y = b
          · simp [hx, hy]
          · have hinv : ψ.toPEquiv.symm y ≠ some a := fun heq ↦ by
              rw [ψ.toPEquiv.eq_some_iff, hsome] at heq
              exact hy (Option.some.inj heq).symm
            simp [hx, hy, hinv, Ne.symm hy]
          · have hfwd : ψ.toPEquiv x ≠ some b := fun heq ↦
              hx (ψ.toPEquiv.inj heq hsome)
            simp [hx, hy, hfwd, Ne.symm hx]
          · simp [hx, hy, ψ.toPEquiv.eq_some_iff]
        · by_cases hx : x = a <;> by_cases hy : y = b
          · simp [hx, hy]
          · have hinv : ψ.toPEquiv.symm y ≠ some a := fun heq ↦ by
              rw [ψ.toPEquiv.eq_some_iff, hna] at heq; cases heq
            simp [hx, hy, hinv, Ne.symm hy]
          · have hfwd : ψ.toPEquiv x ≠ some b := fun heq ↦ by
              rw [← ψ.toPEquiv.eq_some_iff, hnb] at heq; cases heq
            simp [hx, hy, hfwd, Ne.symm hx]
          · simp [hx, hy, ψ.toPEquiv.eq_some_iff] }
  dom := insert a ψ.dom
  mem_dom_iff' := fun x ↦ by
    by_cases hx : x = a
    · simp [hx]
    · simp [hx, ψ.mem_dom_iff_isSome]

@[simp, grind =]
theorem extBijExtend_dom [DecidableEq E] [DecidableEq F] (a : E) (b : F)
    (ψ : PartialBij E F) (h : extBijPred a b ψ) :
    (extBijExtend a b ψ h).dom = insert a ψ.dom := by
  rw [extBijExtend]

@[grind =]
theorem extBijExtend_toPEquiv_self [DecidableEq E] [DecidableEq F] (a : E) (b : F)
    (ψ : PartialBij E F) (h : extBijPred a b ψ) :
    (extBijExtend a b ψ h).toPEquiv a = some b := by
  change (if a = a then some b else ψ.toPEquiv a) = some b; simp

theorem extBijExtend_toPEquiv_of_ne [DecidableEq E] [DecidableEq F] (a : E) (b : F)
    (ψ : PartialBij E F) (h : extBijPred a b ψ) {s : E} (hs : s ≠ a) :
    (extBijExtend a b ψ h).toPEquiv s = ψ.toPEquiv s := by
  change (if s = a then some b else ψ.toPEquiv s) = ψ.toPEquiv s; simp [hs]

theorem extBijExtend_toPEquiv_of_mem [DecidableEq E] [DecidableEq F] (a : E) (b : F)
    (ψ : PartialBij E F) (h : extBijPred a b ψ) {s : E} (hs : s ∈ ψ.dom) :
    (extBijExtend a b ψ h).toPEquiv s = ψ.toPEquiv s := by
  by_cases hsa : s = a
  · subst hsa; rw [extBijExtend_toPEquiv_self, ψ.toPEquiv_of_mem hs, h.1 hs]
  · exact extBijExtend_toPEquiv_of_ne a b ψ h hsa

@[simp, grind =]
theorem extBijExtend_apply_self [DecidableEq E] [DecidableEq F] (a : E) (b : F)
    (ψ : PartialBij E F) (h : extBijPred a b ψ)
    (ha : a ∈ (extBijExtend a b ψ h).dom :=
      extBijExtend_dom a b ψ h ▸ Finset.mem_insert_self a ψ.dom) :
    (extBijExtend a b ψ h).apply a ha = b := by
  have hsome := (extBijExtend a b ψ h).toPEquiv_of_mem ha
  rw [extBijExtend_toPEquiv_self] at hsome
  exact Option.some.inj hsome.symm

theorem extBijExtend_apply_of_mem [DecidableEq E] [DecidableEq F] (a : E) (b : F)
    (ψ : PartialBij E F) (h : extBijPred a b ψ) {s : E} (hs : s ∈ ψ.dom)
    (hs' : s ∈ (extBijExtend a b ψ h).dom :=
      extBijExtend_dom a b ψ h ▸ Finset.mem_insert_of_mem hs) :
    (extBijExtend a b ψ h).apply s hs' = ψ.apply s hs := by
  have h1 := (extBijExtend a b ψ h).toPEquiv_of_mem hs'
  rw [extBijExtend_toPEquiv_of_mem a b ψ h hs, ψ.toPEquiv_of_mem hs] at h1
  exact Option.some.inj h1.symm

theorem extBijExtend_apply_of_ne [DecidableEq E] [DecidableEq F] (a : E) (b : F)
    (ψ : PartialBij E F) (h : extBijPred a b ψ) {s : E}
    (hs' : s ∈ (extBijExtend a b ψ h).dom) (hne : s ≠ a) :
    (extBijExtend a b ψ h).apply s hs' =
      ψ.apply s ((Finset.mem_insert.mp (extBijExtend_dom a b ψ h ▸ hs')).resolve_left hne) :=
  extBijExtend_apply_of_mem a b ψ h _ hs'

@[simp]
theorem extBijExtend_img [DecidableEq E] [DecidableEq F] (a : E) (b : F)
    (ψ : PartialBij E F) (h : extBijPred a b ψ) :
    (extBijExtend a b ψ h).img = insert b ψ.img := by
  ext y
  simp only [PartialBij.mem_img_iff, Finset.mem_insert]
  constructor
  · rintro ⟨x, hx⟩
    by_cases hxa : x = a
    · subst hxa; rw [extBijExtend_toPEquiv_self] at hx; exact Or.inl (Option.some.inj hx).symm
    · rw [extBijExtend_toPEquiv_of_ne a b ψ h hxa] at hx; exact Or.inr ⟨x, hx⟩
  · rintro (hy | ⟨x, hx⟩)
    · rw [hy]; exact ⟨a, extBijExtend_toPEquiv_self a b ψ h⟩
    · have hxd : x ∈ ψ.dom := (ψ.mem_dom_iff_isSome).mpr (by simp [hx])
      exact ⟨x, (extBijExtend_toPEquiv_of_mem a b ψ h hxd).trans hx⟩

end ExtBij

/-! ### 2. Candidate Bags (§3.2–§3.3) -/

/-- A bag `B = (P_i, Q_j)` consists of nonempty candidate subsets `left : Finset V₁` and
`right : Finset V₂` of equal cardinality `#P_i = #Q_j`. -/
structure Bag (V₁ V₂ : Type*) where
  /-- Left subset `P_i` of candidate nodes in `T₁`. -/
  left : Finset V₁
  /-- Right subset `Q_j` of candidate nodes in `T₂`. -/
  right : Finset V₂
  /-- Nonemptiness of the left candidate set `P_i`. -/
  nonempty_left : left.Nonempty
  /-- Equal cardinality `#P_i = #Q_j`. -/
  card_eq : left.card = right.card

namespace Bag

variable {V₁ V₂ : Type*}

@[ext]
theorem ext {B₁ B₂ : Bag V₁ V₂} (hl : B₁.left = B₂.left) (hr : B₁.right = B₂.right) :
    B₁ = B₂ := by
  rcases B₁ with ⟨l₁, r₁, _, _⟩
  rcases B₂ with ⟨l₂, r₂, _, _⟩
  subst hl; subst hr; rfl

/-- The common cardinality `#B = #P_i = #Q_j` of a bag `B = (P_i, Q_j)`. -/
def size (B : Bag V₁ V₂) : ℕ := B.left.card
theorem size_def (B : Bag V₁ V₂) : B.size = B.left.card := by rw [size]
theorem size_eq_right (B : Bag V₁ V₂) : B.size = B.right.card := B.card_eq
theorem size_pos (B : Bag V₁ V₂) : 0 < B.size := B.nonempty_left.card_pos
theorem nonempty_right (B : Bag V₁ V₂) : B.right.Nonempty :=
  Finset.card_pos.mp (B.card_eq ▸ B.size_pos)

/-- A bag `B = (P_i, Q_j)` is consistent with `Φ : V₁ → V₂` if `Φ` maps `P_i` into `Q_j`. -/
def ConsistentWith (B : Bag V₁ V₂) (Φ : V₁ → V₂) : Prop := ∀ u ∈ B.left, Φ u ∈ B.right

theorem consistentWith_def (B : Bag V₁ V₂) (Φ : V₁ → V₂) :
    B.ConsistentWith Φ ↔ ∀ u ∈ B.left, Φ u ∈ B.right := Iff.rfl

/-- Number of candidate node mappings associated with a single bag `B`: `(#B)!`. -/
def searchCard (B : Bag V₁ V₂) : ℕ := B.size.factorial

theorem searchCard_def (B : Bag V₁ V₂) : B.searchCard = B.size.factorial := by rw [searchCard]

/-- Left child intersection `P_u = P_i ∩ C_u` when splitting a bag `B = (P_i, Q_j)`. -/
def splitBagInterLeft [DecidableEq V₁] (B : Bag V₁ V₂) (Cu : Finset V₁) : Finset V₁ :=
  B.left ∩ Cu

/-- Right child intersection `Q_v = Q_j ∩ C_v` when splitting a bag `B = (P_i, Q_j)`. -/
def splitBagInterRight [DecidableEq V₂] (B : Bag V₁ V₂) (Cv : Finset V₂) : Finset V₂ :=
  B.right ∩ Cv

/-- Left complement `P_i \ P_u` when splitting a bag `B = (P_i, Q_j)` by `C_u : Finset V₁`. -/
def splitBagDiffLeft [DecidableEq V₁] (B : Bag V₁ V₂) (Cu : Finset V₁) : Finset V₁ :=
  B.left \ B.splitBagInterLeft Cu

/-- Right complement `Q_j \ Q_v` when splitting a bag `B = (P_i, Q_j)` by `C_v : Finset V₂`. -/
def splitBagDiffRight [DecidableEq V₂] (B : Bag V₁ V₂) (Cv : Finset V₂) : Finset V₂ :=
  B.right \ B.splitBagInterRight Cv

@[simp, grind =]
theorem splitBagInterLeft_def [DecidableEq V₁] (B : Bag V₁ V₂) (Cu : Finset V₁) :
    B.splitBagInterLeft Cu = B.left ∩ Cu := by rw [splitBagInterLeft]

@[simp, grind =]
theorem splitBagInterRight_def [DecidableEq V₂] (B : Bag V₁ V₂) (Cv : Finset V₂) :
    B.splitBagInterRight Cv = B.right ∩ Cv := by rw [splitBagInterRight]

@[simp, grind =]
theorem splitBagDiffLeft_def [DecidableEq V₁] (B : Bag V₁ V₂) (Cu : Finset V₁) :
    B.splitBagDiffLeft Cu = B.left \ (B.left ∩ Cu) := by
  rw [splitBagDiffLeft, splitBagInterLeft]

@[simp, grind =]
theorem splitBagDiffRight_def [DecidableEq V₂] (B : Bag V₁ V₂) (Cv : Finset V₂) :
    B.splitBagDiffRight Cv = B.right \ (B.right ∩ Cv) := by
  rw [splitBagDiffRight, splitBagInterRight]

end Bag

/-! ### 3. Monochromatic Blocks, Collections, and Algorithm State (§3.2, §4.2) -/

/-- A finite subset `P : Finset V` is a monochromatic block of size `n` under `l : V → α`. -/
def IsMonoBlock {V α : Type*} (l : V → α) (n : ℕ) (P : Finset V) : Prop :=
  P.card = n ∧ ∃ a, ∀ u ∈ P, l u = a

theorem isMonoBlock_def {V α : Type*} (l : V → α) (n : ℕ) (P : Finset V) :
    IsMonoBlock l n P ↔ P.card = n ∧ ∃ a, ∀ u ∈ P, l u = a := Iff.rfl

/-- A level `C(n) = (C₁(n), C₂(n))` of a collection at block size `n : ℕ`. -/
structure CollectionLevel (V₁ V₂ : Type*) (n : ℕ) where
  /-- Family `C₁(n)` of left candidate node blocks of size `n`. -/
  left : Finset (Finset V₁)
  /-- Family `C₂(n)` of right candidate node blocks of size `n`. -/
  right : Finset (Finset V₂)
  /-- Condition (i): `#C₁(n) = #C₂(n)`. -/
  card_eq : left.card = right.card
  /-- Condition (ii): every `P ∈ C₁(n)` has `#P = n`. -/
  card_left_mem : ∀ P ∈ left, P.card = n
  /-- Condition (iii): every `Q ∈ C₂(n)` has `#Q = n`. -/
  card_right_mem : ∀ Q ∈ right, Q.card = n

namespace CollectionLevel

variable {V₁ V₂ : Type*} {n : ℕ}

@[ext]
theorem ext {L₁ L₂ : CollectionLevel V₁ V₂ n} (hl : L₁.left = L₂.left) (hr : L₁.right = L₂.right) :
    L₁ = L₂ := by
  rcases L₁ with ⟨l₁, r₁, _, _, _⟩
  rcases L₂ with ⟨l₂, r₂, _, _, _⟩
  subst hl; subst hr; rfl

/-- The common multiplicity `#C(n) = #C₁(n) = #C₂(n)`. -/
def count (L : CollectionLevel V₁ V₂ n) : ℕ := L.left.card
theorem count_def (L : CollectionLevel V₁ V₂ n) : L.count = L.left.card := by rw [count]
theorem count_eq_right (L : CollectionLevel V₁ V₂ n) : L.count = L.right.card := by
  rw [count_def, L.card_eq]

/-- The empty collection level `(∅, ∅)` at size `n`. -/
def empty (n : ℕ) : CollectionLevel V₁ V₂ n :=
  ⟨∅, ∅, rfl, fun P hP ↦ False.elim (Finset.notMem_empty P hP),
    fun Q hQ ↦ False.elim (Finset.notMem_empty Q hQ)⟩

@[simp, grind =]
theorem empty_left (n : ℕ) : (empty n : CollectionLevel V₁ V₂ n).left = ∅ := by rw [empty]

@[simp, grind =]
theorem empty_right (n : ℕ) : (empty n : CollectionLevel V₁ V₂ n).right = ∅ := by rw [empty]

@[simp, grind =]
theorem empty_count (n : ℕ) : (empty n : CollectionLevel V₁ V₂ n).count = 0 := by
  rw [count_def, empty_left, Finset.card_empty]

theorem eq_empty_of_count_eq_zero {L : CollectionLevel V₁ V₂ n} (h : L.count = 0) :
    L = empty n := by
  have hl : L.left = ∅ := Finset.card_eq_zero.mp h
  have hr : L.right = ∅ := Finset.card_eq_zero.mp (L.card_eq.symm.trans h)
  rw [empty]
  exact ext hl hr

/-- Label-homogeneity for `C(n)`. -/
def WellLabeled {α₁ α₂ : Type*} (l₁ : V₁ → α₁) (l₂ : V₂ → α₂)
    (L : CollectionLevel V₁ V₂ n) : Prop :=
  (∀ P ∈ L.left, ∃ a, ∀ u ∈ P, l₁ u = a) ∧ (∀ Q ∈ L.right, ∃ b, ∀ v ∈ Q, l₂ v = b)

theorem wellLabeled_def {α₁ α₂ : Type*} (l₁ : V₁ → α₁) (l₂ : V₂ → α₂)
    (L : CollectionLevel V₁ V₂ n) :
    L.WellLabeled l₁ l₂ ↔
      (∀ P ∈ L.left, ∃ a, ∀ u ∈ P, l₁ u = a) ∧ (∀ Q ∈ L.right, ∃ b, ∀ v ∈ Q, l₂ v = b) :=
  Iff.rfl

/-- Consistency of a collection level `C(n)` with `Φ : V₁ → V₂`. -/
def ConsistentWith [DecidableEq V₂] (L : CollectionLevel V₁ V₂ n) (Φ : V₁ → V₂) : Prop :=
  ∀ P ∈ L.left, P.image Φ ∈ L.right

theorem consistentWith_def [DecidableEq V₂] (L : CollectionLevel V₁ V₂ n) (Φ : V₁ → V₂) :
    L.ConsistentWith Φ ↔ ∀ P ∈ L.left, P.image Φ ∈ L.right := Iff.rfl

end CollectionLevel

/-- A collection `C` over node types `V₁` and `V₂` with finite block-size support. -/
structure Collection (V₁ V₂ : Type*) where
  /-- Finite set of block sizes `n` where `C(n)` may be nonempty. -/
  support : Finset ℕ
  /-- The level `C(n) = (C₁(n), C₂(n))` for each `n : ℕ`. -/
  level : ∀ n : ℕ, CollectionLevel V₁ V₂ n
  /-- Outside `support`, `#C(n) = 0`. -/
  count_eq_zero_of_notMem : ∀ n ∉ support, (level n).count = 0

namespace Collection

variable {V₁ V₂ : Type*}

@[ext]
theorem ext {C₁ C₂ : Collection V₁ V₂} (hs : C₁.support = C₂.support)
    (hl : ∀ n, C₁.level n = C₂.level n) : C₁ = C₂ := by
  rcases C₁ with ⟨s₁, l₁, h₁⟩
  rcases C₂ with ⟨s₂, l₂, h₂⟩
  subst hs
  have hl' : l₁ = l₂ := funext hl
  subst hl'
  rfl

/-- The multiplicity function `n ↦ #C(n)` of a collection `C`. -/
def count (C : Collection V₁ V₂) (n : ℕ) : ℕ := (C.level n).count
theorem count_def (C : Collection V₁ V₂) (n : ℕ) : C.count n = (C.level n).count := by rw [count]

theorem level_left_eq_empty_of_notMem (C : Collection V₁ V₂) {n : ℕ} (hn : n ∉ C.support) :
    (C.level n).left = ∅ :=
  Finset.card_eq_zero.mp (C.count_eq_zero_of_notMem n hn)

theorem level_right_eq_empty_of_notMem (C : Collection V₁ V₂) {n : ℕ} (hn : n ∉ C.support) :
    (C.level n).right = ∅ :=
  Finset.card_eq_zero.mp ((C.level n).card_eq.symm.trans (C.count_eq_zero_of_notMem n hn))

theorem mem_support_of_count_pos (C : Collection V₁ V₂) {n : ℕ} (h : 0 < C.count n) :
    n ∈ C.support := by
  by_contra hn
  have h0 : C.count n = 0 := C.count_eq_zero_of_notMem n hn
  omega

/-- The empty collection `(∅, ∅)` at every block size `n`. -/
def empty : Collection V₁ V₂ :=
  ⟨∅, CollectionLevel.empty, fun _ _ ↦ CollectionLevel.empty_count _⟩

@[simp, grind =]
theorem empty_support : (empty : Collection V₁ V₂).support = ∅ := by rw [empty]

@[simp, grind =]
theorem empty_level (n : ℕ) :
    (empty : Collection V₁ V₂).level n = CollectionLevel.empty n := by rw [empty]

@[simp, grind =]
theorem empty_count (n : ℕ) : (empty : Collection V₁ V₂).count n = 0 := by
  rw [count_def, empty_level, CollectionLevel.empty_count]

/-- A collection `C` is well-labeled if every level `C(n)` is well-labeled. -/
def WellLabeled {α₁ α₂ : Type*} (l₁ : V₁ → α₁) (l₂ : V₂ → α₂) (C : Collection V₁ V₂) : Prop :=
  ∀ n, (C.level n).WellLabeled l₁ l₂

theorem wellLabeled_def {α₁ α₂ : Type*} (l₁ : V₁ → α₁) (l₂ : V₂ → α₂)
    (C : Collection V₁ V₂) :
    C.WellLabeled l₁ l₂ ↔ ∀ n, (C.level n).WellLabeled l₁ l₂ := Iff.rfl

/-- A collection `C` is consistent with `Φ` if every level `C(n)` is consistent with `Φ`. -/
def ConsistentWith [DecidableEq V₂] (C : Collection V₁ V₂) (Φ : V₁ → V₂) : Prop :=
  ∀ n, (C.level n).ConsistentWith Φ

theorem consistentWith_def [DecidableEq V₂] (C : Collection V₁ V₂) (Φ : V₁ → V₂) :
    C.ConsistentWith Φ ↔ ∀ n, (C.level n).ConsistentWith Φ := Iff.rfl

/-- Total number of left blocks across all levels of `C`. -/
def totalBlocks (C : Collection V₁ V₂) : ℕ := ∑ n ∈ C.support, C.count n

theorem totalBlocks_def (C : Collection V₁ V₂) :
    C.totalBlocks = ∑ n ∈ C.support, C.count n := by rw [totalBlocks]

/-- Search-space factor `∏_{n ∈ C.support} (n!)^{#C(n)} (#C(n))!` of a collection `C`. -/
def searchCard (C : Collection V₁ V₂) : ℕ :=
  ∏ n ∈ C.support, ((n.factorial) ^ C.count n * (C.count n).factorial)

theorem searchCard_def (C : Collection V₁ V₂) :
    C.searchCard = ∏ n ∈ C.support, ((n.factorial) ^ C.count n * (C.count n).factorial) := by
  rw [searchCard]

theorem searchCard_eq_prod_of_subset (C : Collection V₁ V₂) {S : Finset ℕ}
    (hS : C.support ⊆ S) :
    C.searchCard = ∏ n ∈ S, ((n.factorial) ^ C.count n * (C.count n).factorial) := by
  rw [searchCard_def]
  refine Finset.prod_subset hS fun n _ hn ↦ ?_
  have hc : C.count n = 0 := C.count_eq_zero_of_notMem n hn
  rw [hc, pow_zero, Nat.factorial_zero, mul_one]

end Collection

/-- Mutable state of the tree-ciphering preprocessing algorithm (§3):
current partial node bijection `nodeBij` (`φ`), partial label bijection `labelBij` (`f`),
active candidate bags `bags` (`𝔹`), and active candidate collections `collections` (`ℂ`). -/
structure AlgoState (V₁ V₂ α₁ α₂ : Type*) where
  /-- Current partial node bijection `φ` from `V₁` to `V₂`. -/
  nodeBij : PartialBij V₁ V₂
  /-- Current partial label bijection `f` from `α₁` to `α₂`. -/
  labelBij : PartialBij α₁ α₂
  /-- Active candidate bags `𝔹`. -/
  bags : List (Bag V₁ V₂)
  /-- Active candidate collections `ℂ`. -/
  collections : List (Collection V₁ V₂)

namespace AlgoState

@[ext]
theorem ext {V₁ V₂ α₁ α₂ : Type*} {s₁ s₂ : AlgoState V₁ V₂ α₁ α₂}
    (hn : s₁.nodeBij = s₂.nodeBij) (hl : s₁.labelBij = s₂.labelBij)
    (hb : s₁.bags = s₂.bags) (hc : s₁.collections = s₂.collections) : s₁ = s₂ := by
  rcases s₁ with ⟨_, _, _, _⟩
  rcases s₂ with ⟨_, _, _, _⟩
  subst hn; subst hl; subst hb; subst hc; rfl

end AlgoState

end Papers.arxiv_2105_05685

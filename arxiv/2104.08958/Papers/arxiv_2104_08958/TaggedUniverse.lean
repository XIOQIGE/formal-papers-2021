module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McAllester, "Dependent Type Theory as
   Related to the Bourbaki Notions of Structure and Isomorphism", arXiv:2104.08958,
   https://arxiv.org/abs/2104.08958. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.ZFC.Class

import Mathlib.SetTheory.ZFC.Rank
import Mathlib.Logic.Equiv.Basic

/-!
# Tagged ZFC Universe and Semantic Operations for Bourbaki Type Theory

This module builds the set-theoretic semantic universe for Bourbaki Type Theory (BTT)
(`main.tex:368-447`) directly on Mathlib's `ZFSet.{u}` (the universe `V` of ZFC sets) and
`ZFClass.{u}` (classes over `V`).

Every element of `V` created by BTT carries one of four pairwise-disjoint tags (`boolean`,
`pair`, `function`, `set`), encoded as Kuratowski pairs `ZFSet.pair tag payload`, while proper
classes are represented as `SemVal.cls C` (`C : ZFClass.{u}`), keeping sets strictly disjoint
from classes (`main.tex:382-386`).

## Main definitions

- `valBool`, `valPair`, `valFun`, `valSet`: tagged values in `ZFSet.{u}`.
- `fstVal`, `sndVal`, `appVal`, `mkFunVal`, `unSetVal`: semantic decoders and lambda-graph
  constructor.
- `SemVal`: unified semantic denotation (`SemVal.elem v` for elements of `V`, `SemVal.cls C` for
  classes over `V`), with membership `bttMem`.
- `semSett`, `semBool`, `semSigma`, `semPiSet`, `semSub`, `semBijSet`: semantic interpretations
  of `Set`, `Bool`, `Σ`, `Π`, `S`, and bijections `Bi[A, B]`.
- `idBij`, `compBij`, `invBij`: identity, composition, and inverse on `semBijSet`.

## Main results

- Tag injectivity and pairwise disjointness lemmas.
- `mem_semSigmaSet`, `bttMem_semSigma`, `mem_semPiSet`, `bttMem_semSub`, `mem_semBijSet`:
  exact membership characterizations.
- `exists_disjoint_valSet_bij`, `exists_disjoint_valPair_bij`, `exists_swap_bij`: existence of
  bijections moving any set to a range disjoint from an arbitrary target set (and tags), or
  mapping any chosen element to an arbitrary value `v : ZFSet.{u}`.
-/

public section

namespace Papers.arxiv_2104_08958

universe u

section Tags

/-- Von Neumann ordinal `0 = ∅` used as the Boolean tag. -/
def tagBool : ZFSet.{u} := ∅

/-- Von Neumann ordinal `1 = {∅}` used as the pair tag. -/
def tagPair : ZFSet.{u} := insert tagBool tagBool

/-- Von Neumann ordinal `2 = {0, 1}` used as the function tag. -/
def tagFun : ZFSet.{u} := insert tagPair tagPair

/-- Von Neumann ordinal `3 = {0, 1, 2}` used as the set tag. -/
def tagSet : ZFSet.{u} := insert tagFun tagFun

private lemma tagBool_mem_tagPair : tagBool.{u} ∈ tagPair.{u} := by
  simp [tagPair]

private lemma tagPair_mem_tagFun : tagPair.{u} ∈ tagFun.{u} := by
  simp [tagFun]

private lemma tagBool_mem_tagFun : tagBool.{u} ∈ tagFun.{u} := by
  simp [tagFun, tagBool_mem_tagPair]

private lemma tagFun_mem_tagSet : tagFun.{u} ∈ tagSet.{u} := by
  simp [tagSet]

private lemma tagPair_mem_tagSet : tagPair.{u} ∈ tagSet.{u} := by
  simp [tagSet, tagPair_mem_tagFun]

private lemma tagBool_mem_tagSet : tagBool.{u} ∈ tagSet.{u} := by
  simp [tagSet, tagBool_mem_tagFun]

/-- The Boolean tag differs from the pair tag. -/
theorem tagBool_ne_tagPair : tagBool.{u} ≠ tagPair.{u} := fun h ↦
  ZFSet.mem_irrefl _ (h ▸ tagBool_mem_tagPair)

/-- The Boolean tag differs from the function tag. -/
theorem tagBool_ne_tagFun : tagBool.{u} ≠ tagFun.{u} := fun h ↦
  ZFSet.mem_irrefl _ (h ▸ tagBool_mem_tagFun)

/-- The Boolean tag differs from the set tag. -/
theorem tagBool_ne_tagSet : tagBool.{u} ≠ tagSet.{u} := fun h ↦
  ZFSet.mem_irrefl _ (h ▸ tagBool_mem_tagSet)

/-- The pair tag differs from the function tag. -/
theorem tagPair_ne_tagFun : tagPair.{u} ≠ tagFun.{u} := fun h ↦
  ZFSet.mem_irrefl _ (h ▸ tagPair_mem_tagFun)

/-- The pair tag differs from the set tag. -/
theorem tagPair_ne_tagSet : tagPair.{u} ≠ tagSet.{u} := fun h ↦
  ZFSet.mem_irrefl _ (h ▸ tagPair_mem_tagSet)

/-- The function tag differs from the set tag. -/
theorem tagFun_ne_tagSet : tagFun.{u} ≠ tagSet.{u} := fun h ↦
  ZFSet.mem_irrefl _ (h ▸ tagFun_mem_tagSet)

end Tags

section TaggedValues

/-- A Boolean truth value tagged as `"boolean"` in `V = ZFSet.{u}`. -/
def valBool (b : Bool) : ZFSet.{u} :=
  ZFSet.pair tagBool (if b then tagPair else tagBool)

/-- A pair tagged as `"pair"` in `V = ZFSet.{u}`. -/
def valPair (a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair tagPair (ZFSet.pair a b)

/-- A function graph tagged as `"function"` in `V = ZFSet.{u}`. -/
def valFun (g : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair tagFun g

/-- A set tagged as `"set"` in `V = ZFSet.{u}`. -/
def valSet (s : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair tagSet s

/-- Injectivity of `valBool`. -/
@[simp] theorem valBool_inj {b₁ b₂ : Bool} : valBool.{u} b₁ = valBool.{u} b₂ ↔ b₁ = b₂ := by
  constructor
  · intro h
    have h2 : (if b₁ then tagPair.{u} else tagBool.{u}) =
        (if b₂ then tagPair.{u} else tagBool.{u}) :=
      (ZFSet.pair_inj.mp h).2
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd h2 tagBool_ne_tagPair
    · exact absurd h2.symm tagBool_ne_tagPair
    · rfl
  · rintro rfl; rfl

/-- Injectivity of `valPair`. -/
@[simp] theorem valPair_inj {a₁ b₁ a₂ b₂ : ZFSet.{u}} :
    valPair a₁ b₁ = valPair a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  simp [valPair]

/-- Injectivity of `valFun`. -/
@[simp] theorem valFun_inj {g₁ g₂ : ZFSet.{u}} : valFun g₁ = valFun g₂ ↔ g₁ = g₂ := by
  simp [valFun]

/-- Injectivity of `valSet`. -/
@[simp] theorem valSet_inj {s₁ s₂ : ZFSet.{u}} : valSet s₁ = valSet s₂ ↔ s₁ = s₂ := by
  simp [valSet]

/-- Boolean values are disjoint from pair values. -/
@[simp] theorem valBool_ne_valPair (b : Bool) (x y : ZFSet.{u}) :
    valBool b ≠ valPair x y := fun h ↦ tagBool_ne_tagPair (ZFSet.pair_inj.mp h).1

/-- Boolean values are disjoint from function values. -/
@[simp] theorem valBool_ne_valFun (b : Bool) (g : ZFSet.{u}) :
    valBool b ≠ valFun g := fun h ↦ tagBool_ne_tagFun (ZFSet.pair_inj.mp h).1

/-- Boolean values are disjoint from set values. -/
@[simp] theorem valBool_ne_valSet (b : Bool) (s : ZFSet.{u}) :
    valBool b ≠ valSet s := fun h ↦ tagBool_ne_tagSet (ZFSet.pair_inj.mp h).1

/-- Pair values are disjoint from function values. -/
@[simp] theorem valPair_ne_valFun (x y g : ZFSet.{u}) :
    valPair x y ≠ valFun g := fun h ↦ tagPair_ne_tagFun (ZFSet.pair_inj.mp h).1

/-- Pair values are disjoint from set values. -/
@[simp] theorem valPair_ne_valSet (x y s : ZFSet.{u}) :
    valPair x y ≠ valSet s := fun h ↦ tagPair_ne_tagSet (ZFSet.pair_inj.mp h).1

/-- Function values are disjoint from set values. -/
@[simp] theorem valFun_ne_valSet (g s : ZFSet.{u}) :
    valFun g ≠ valSet s := fun h ↦ tagFun_ne_tagSet (ZFSet.pair_inj.mp h).1

/-- First projection on tagged pairs (defaulting to `∅` off tagged pairs). -/
noncomputable def fstVal (p : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ a b, p = valPair a b then h.choose else ∅

/-- Second projection on tagged pairs (defaulting to `∅` off tagged pairs). -/
noncomputable def sndVal (p : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ a b, p = valPair a b then h.choose_spec.choose else ∅

/-- First projection of a tagged pair. -/
@[simp] theorem fstVal_valPair (a b : ZFSet.{u}) : fstVal (valPair a b) = a := by
  classical
  have h : ∃ x y, valPair a b = valPair x y := ⟨a, b, rfl⟩
  simp only [fstVal]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (valPair_inj.mp h.choose_spec.choose_spec).1.symm

/-- Second projection of a tagged pair. -/
@[simp] theorem sndVal_valPair (a b : ZFSet.{u}) : sndVal (valPair a b) = b := by
  classical
  have h : ∃ x y, valPair a b = valPair x y := ⟨a, b, rfl⟩
  simp only [sndVal]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (valPair_inj.mp h.choose_spec.choose_spec).2.symm

/-- Rebuilding a tagged pair from its projections. -/
theorem valPair_fstVal_sndVal {p a b : ZFSet.{u}} (h : p = valPair a b) :
    valPair (fstVal p) (sndVal p) = p := by
  subst h
  simp

/-- Extracts the underlying `ZFSet` from a tagged set value (defaulting to `∅` off sets). -/
noncomputable def unSetVal (x : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ s, x = valSet s then h.choose else ∅

/-- `unSetVal` inverts `valSet`. -/
@[simp] theorem unSetVal_valSet (s : ZFSet.{u}) : unSetVal (valSet s) = s := by
  classical
  have h : ∃ t, valSet s = valSet t := ⟨s, rfl⟩
  simp only [unSetVal]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (valSet_inj.mp h.choose_spec).symm

/-- Application of a tagged function graph `f` to an argument `a` (defaulting to `∅` if `f` is
not a tagged function with a unique output at `a`). -/
noncomputable def appVal (f a : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ g, f = valFun g ∧ ∃ b, ZFSet.pair a b ∈ g then
    h.choose_spec.2.choose
  else ∅

/-- Evaluation of `appVal` on a graph with a unique pair `(a, b)`. -/
theorem appVal_valFun_unique {g a b : ZFSet.{u}}
    (hb : ZFSet.pair a b ∈ g) (huniq : ∀ b', ZFSet.pair a b' ∈ g → b' = b) :
    appVal (valFun g) a = b := by
  classical
  have h : ∃ g', valFun g = valFun g' ∧ ∃ b', ZFSet.pair a b' ∈ g' := ⟨g, rfl, b, hb⟩
  simp only [appVal]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hg : h.choose = g := (valFun_inj.mp h.choose_spec.1).symm
  have hmem : ZFSet.pair a h.choose_spec.2.choose ∈ g :=
    Eq.mp (congrArg (ZFSet.pair a h.choose_spec.2.choose ∈ ·) hg) h.choose_spec.2.choose_spec
  exact huniq _ hmem

/-- Constructs a tagged function value with domain `s` and mapping `a ↦ F a`. -/
noncomputable def mkFunVal (s : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable (n := 1) (fun v ↦ F (v 0))
  valFun (ZFSet.map F s)

/-- Evaluating `mkFunVal s F` at an argument `a ∈ s` yields `F a`. -/
theorem appVal_mkFunVal {s a : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} (ha : a ∈ s) :
    appVal (mkFunVal s F) a = F a := by
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable (n := 1) (fun v ↦ F (v 0))
  refine appVal_valFun_unique ?_ ?_
  · exact ZFSet.mem_map.mpr ⟨a, ha, rfl⟩
  · intro b' hb'
    obtain ⟨z, _, hz⟩ := ZFSet.mem_map.mp hb'
    obtain ⟨hza, hfb⟩ := ZFSet.pair_inj.mp hz
    rw [← hfb, hza]

/-- Extensionality of `mkFunVal` on the domain `s`. -/
theorem mkFunVal_congr {s : ZFSet.{u}} {F G : ZFSet.{u} → ZFSet.{u}}
    (h : ∀ a ∈ s, F a = G a) : mkFunVal s F = mkFunVal s G := by
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable (n := 1) (fun v ↦ F (v 0))
  let _ : ZFSet.Definable₁ G := Classical.allZFSetDefinable (n := 1) (fun v ↦ G (v 0))
  apply congrArg valFun
  ext z
  simp only [ZFSet.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by rw [h a ha]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by rw [h a ha]⟩

end TaggedValues

section SemValSection

/-- A semantic denotation in BTT: either an element of the ZFC universe `V = ZFSet.{u}` or a
proper class `ZFClass.{u}` over `V` (`main.tex:368-386`). -/
inductive SemVal : Type (u + 1) where
  /-- An element of the universe `V = ZFSet.{u}` (including tagged sets). -/
  | elem (v : ZFSet.{u}) : SemVal
  /-- A class over `V` (tagged `"class"`). -/
  | cls (C : ZFClass.{u}) : SemVal

/-- Whether a semantic denotation is a class (rather than an element of `V`). -/
def SemVal.isCls : SemVal.{u} → Bool
  | .elem _ => false
  | .cls _ => true

/-- Extracts the underlying `ZFSet` from a `SemVal` (defaulting to `∅` on classes). -/
def SemVal.toElem : SemVal.{u} → ZFSet.{u}
  | .elem v => v
  | .cls _ => ∅

/-- `SemVal.isCls` on `.elem`. -/
@[simp] theorem SemVal.isCls_elem (v : ZFSet.{u}) : (SemVal.elem v).isCls = false := by rfl

/-- `SemVal.isCls` on `.cls`. -/
@[simp] theorem SemVal.isCls_cls (C : ZFClass.{u}) : (SemVal.cls C).isCls = true := by rfl

/-- `SemVal.toElem` on `.elem`. -/
@[simp] theorem SemVal.toElem_elem (v : ZFSet.{u}) : (SemVal.elem v).toElem = v := by rfl

/-- `SemVal.toElem` on `.cls`. -/
@[simp] theorem SemVal.toElem_cls (C : ZFClass.{u}) : (SemVal.cls C).toElem = ∅ := by rfl

/-- Membership `x ∈ S` in BTT semantics: for a tagged set `valSet s`, membership in `s`; for a
class `C`, membership `x ∈ C` (`main.tex:392`). -/
def bttMem (x : ZFSet.{u}) : SemVal.{u} → Prop
  | .elem v => ∃ s, v = valSet s ∧ x ∈ s
  | .cls C => x ∈ C

/-- Membership in a tagged set `SemVal.elem (valSet s)`. -/
@[simp] theorem bttMem_valSet (x s : ZFSet.{u}) :
    bttMem x (.elem (valSet s)) ↔ x ∈ s := by
  simp [bttMem]

/-- Membership in a class `SemVal.cls C`. -/
@[simp] theorem bttMem_cls (x : ZFSet.{u}) (C : ZFClass.{u}) :
    bttMem x (.cls C) ↔ x ∈ C := by rfl

/-- The semantic class `Set` (`U_0`) consisting of all tagged sets (`main.tex:395`). -/
def semSett : SemVal.{u} :=
  .cls { v : ZFSet.{u} | ∃ s : ZFSet.{u}, v = valSet s }

/-- Membership in `semSett` characterizes tagged sets. -/
@[simp] theorem bttMem_semSett (v : ZFSet.{u}) :
    bttMem v semSett ↔ ∃ s : ZFSet.{u}, v = valSet s := by
  simp [semSett, bttMem]

/-- `semSett` is a proper class (`SemVal.isCls = true`). -/
@[simp] theorem semSett_isCls : semSett.{u}.isCls = true := by rfl

/-- The underlying `ZFSet` of the two tagged Boolean truth values (`main.tex:397-398`). -/
def semBoolSet : ZFSet.{u} :=
  {valBool false, valBool true}

/-- The semantic set `Bool` (`main.tex:397`). -/
def semBool : SemVal.{u} :=
  .elem (valSet semBoolSet)

/-- Membership in `semBoolSet` characterizes tagged Booleans. -/
theorem mem_semBoolSet (v : ZFSet.{u}) :
    v ∈ semBoolSet.{u} ↔ ∃ b : Bool, v = valBool b := by
  simp only [semBoolSet, ZFSet.mem_pair]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩
    cases b <;> simp

/-- Membership in `semBool` characterizes tagged Booleans. -/
@[simp] theorem bttMem_semBool (v : ZFSet.{u}) :
    bttMem v semBool.{u} ↔ ∃ b : Bool, v = valBool b := by
  simp [semBool, mem_semBoolSet]

/-- `valBool b` belongs to `semBoolSet`. -/
@[simp] theorem valBool_mem_semBoolSet (b : Bool) : valBool.{u} b ∈ semBoolSet.{u} :=
  (mem_semBoolSet _).mpr ⟨b, rfl⟩

/-- `semBool` is a set (an element of `semSett`). -/
theorem semBool_mem_semSett : bttMem semBool.toElem semSett.{u} :=
  ⟨semBoolSet, rfl⟩

/-- The set-level dependent pair set `{ valPair a b | a ∈ s, b ∈ t a }` (`main.tex:400-402`). -/
noncomputable def semSigmaSet (s : ZFSet.{u}) (t : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  let inner : ZFSet.{u} → ZFSet.{u} := fun a ↦
    let _ : ZFSet.Definable₁ (fun b ↦ valPair a b) :=
      Classical.allZFSetDefinable (n := 1) (fun v ↦ valPair a (v 0))
    ZFSet.image (fun b ↦ valPair a b) (t a)
  let _ : ZFSet.Definable₁ inner :=
    Classical.allZFSetDefinable (n := 1) (fun v ↦ inner (v 0))
  ZFSet.sUnion (ZFSet.image inner s)

/-- Membership in `semSigmaSet s t`. -/
theorem mem_semSigmaSet {s : ZFSet.{u}} {t : ZFSet.{u} → ZFSet.{u}} {p : ZFSet.{u}} :
    p ∈ semSigmaSet s t ↔ ∃ a ∈ s, ∃ b ∈ t a, p = valPair a b := by
  simp only [semSigmaSet, ZFSet.mem_sUnion, ZFSet.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hmem⟩
    let _ : ZFSet.Definable₁ (fun b ↦ valPair a b) :=
      Classical.allZFSetDefinable (n := 1) (fun v ↦ valPair a (v 0))
    obtain ⟨b, hb, rfl⟩ := ZFSet.mem_image.mp hmem
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
    let _ : ZFSet.Definable₁ (fun b ↦ valPair a b) :=
      Classical.allZFSetDefinable (n := 1) (fun v ↦ valPair a (v 0))
    exact ZFSet.mem_image.mpr ⟨b, hb, rfl⟩

/-- A tagged pair belongs to `semSigmaSet s t` iff its components belong to `s` and `t a`. -/
@[simp] theorem valPair_mem_semSigmaSet {s : ZFSet.{u}} {t : ZFSet.{u} → ZFSet.{u}}
    {a b : ZFSet.{u}} :
    valPair a b ∈ semSigmaSet s t ↔ a ∈ s ∧ b ∈ t a := by
  rw [mem_semSigmaSet]
  constructor
  · rintro ⟨a', ha', b', hb', heq⟩
    obtain ⟨rfl, rfl⟩ := valPair_inj.mp heq
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- Semantic dependent pair constructor `Σ_{x:σ} τ[x]` returning a set when `σ` and all fibers
`τ[a]` are non-class elements, and a class otherwise (`main.tex:400-403`). -/
noncomputable def semSigma (σ : SemVal.{u}) (τ : ZFSet.{u} → SemVal.{u}) : SemVal.{u} := by
  classical
  exact match σ with
  | .elem v =>
    if ∀ a, (τ a).isCls = false then
      if h : ∃ s, v = valSet s then
        .elem (valSet (semSigmaSet h.choose (fun a ↦ unSetVal (τ a).toElem)))
      else
        .elem ∅
    else
      .cls { p | ∃ a b, p = valPair a b ∧ bttMem a (.elem v) ∧ bttMem b (τ a) }
  | .cls C =>
    .cls { p | ∃ a b, p = valPair a b ∧ a ∈ C ∧ bttMem b (τ a) }

/-- Unified membership characterization for `semSigma` at both set and class levels. -/
theorem bttMem_semSigma {σ : SemVal.{u}} {τ : ZFSet.{u} → SemVal.{u}} {p : ZFSet.{u}} :
    bttMem p (semSigma σ τ) ↔
      ∃ a b, p = valPair a b ∧ bttMem a σ ∧ bttMem b (τ a) := by
  classical
  cases σ with
  | cls C =>
    simp [semSigma, bttMem]
  | elem v =>
    simp only [semSigma]
    split_ifs with hnc hset
    · have hs : v = valSet hset.choose := hset.choose_spec
      rw [bttMem_valSet, mem_semSigmaSet]
      have hfib : ∀ a b, b ∈ unSetVal (τ a).toElem ↔ bttMem b (τ a) := by
        intro a b
        cases hta : τ a with
        | cls _ =>
          have := hnc a; rw [hta] at this; exact Bool.noConfusion this
        | elem u =>
          by_cases hu : ∃ t, u = valSet t
          · obtain ⟨t, rfl⟩ := hu; simp
          · have h0 : unSetVal u = ∅ := by
              simp only [unSetVal, dite_eq_right_of_eq_false (eq_false hu)]
            simp only [SemVal.toElem_elem, h0, ZFSet.notMem_empty, false_iff]
            rintro ⟨t, ht, _⟩; exact hu ⟨t, ht⟩
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, b, rfl, ⟨hset.choose, hs, ha⟩, (hfib a b).mp hb⟩
      · rintro ⟨a, b, rfl, ⟨s', hs', ha'⟩, hb⟩
        have hss : s' = hset.choose := valSet_inj.mp (hs'.symm.trans hs)
        subst hss
        exact ⟨a, ha', b, (hfib a b).mpr hb, rfl⟩
    · constructor
      · rintro ⟨s, hs, _⟩
        have hmem : ({tagSet.{u}} : ZFSet.{u}) ∈ valSet s := by simp [valSet, ZFSet.pair]
        rw [← hs] at hmem; exact absurd hmem (ZFSet.notMem_empty _)
      · rintro ⟨a, b, _, ⟨s, hs, _⟩, _⟩; exact absurd ⟨s, hs⟩ hset
    · simp [bttMem]

/-- When `σ` is a tagged set and no fiber `τ a` is a class, `semSigma` produces a tagged set. -/
theorem semSigma_valSet_of_mem {s : ZFSet.{u}} {τ : ZFSet.{u} → SemVal.{u}}
    (hnc : ∀ a, (τ a).isCls = false) (_hmem : ∀ a ∈ s, ∃ t, τ a = .elem (valSet t)) :
    semSigma (.elem (valSet s)) τ =
      .elem (valSet (semSigmaSet s (fun a ↦ unSetVal (τ a).toElem))) := by
  classical
  have h : ∃ s', valSet s = valSet s' := ⟨s, rfl⟩
  simp only [semSigma, dite_eq_left_of_eq_true (eq_true h)]
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hnc hn)]
  have hs : h.choose = s := (valSet_inj.mp h.choose_spec).symm
  rw [hs]

/-- When `σ` and all `τ a` are tagged sets, `semSigma` produces a tagged set. -/
theorem semSigma_valSet {s : ZFSet.{u}} {t : ZFSet.{u} → ZFSet.{u}} :
    semSigma (.elem (valSet s)) (fun a ↦ .elem (valSet (t a))) =
      .elem (valSet (semSigmaSet s t)) := by
  rw [semSigma_valSet_of_mem (fun _ ↦ rfl) (fun a _ ↦ ⟨t a, rfl⟩)]
  simp

/-- `semSigma` produces a class whenever its base `σ` is a class. -/
theorem semSigma_isCls_of_left {σ : SemVal.{u}} {τ : ZFSet.{u} → SemVal.{u}}
    (h : σ.isCls = true) : (semSigma σ τ).isCls = true := by
  cases σ with
  | elem _ => simp [SemVal.isCls] at h
  | cls _ => rfl

/-- `semSigma` produces a class whenever any fiber `τ a` is a class. -/
theorem semSigma_isCls_of_right {σ : SemVal.{u}} {τ : ZFSet.{u} → SemVal.{u}} {a : ZFSet.{u}}
    (h : (τ a).isCls = true) : (semSigma σ τ).isCls = true := by
  classical
  cases σ with
  | cls _ => rfl
  | elem v =>
    have hn : ¬ ∀ x, (τ x).isCls = false := fun hnc ↦ by
      have := hnc a; rw [h] at this; exact Bool.noConfusion this
    simp only [semSigma, hn, ↓reduceIte, SemVal.isCls_cls]

/-- `semSigma` produces a non-class element whenever its base and all fibers are non-class. -/
theorem semSigma_isCls_false {σ : SemVal.{u}} {τ : ZFSet.{u} → SemVal.{u}}
    (hσ : σ.isCls = false) (hτ : ∀ a, (τ a).isCls = false) :
    (semSigma σ τ).isCls = false := by
  classical
  cases σ with
  | cls _ => simp [SemVal.isCls] at hσ
  | elem v =>
    simp only [semSigma]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hτ hn)]
    split_ifs <;> rfl

/-- Predicate characterizing a ZFC graph of a dependent function from `s` into `u`. -/
def IsDepFuncGraph (s : ZFSet.{u}) (u : ZFSet.{u} → ZFSet.{u}) (g : ZFSet.{u}) : Prop :=
  (∀ z ∈ g, ∃ a ∈ s, ∃ b ∈ u a, z = ZFSet.pair a b) ∧
    (∀ a ∈ s, ∃! b, ZFSet.pair a b ∈ g)

/-- The set-level dependent function space `Π_{x:s} u[x]` (`main.tex:411-417`). -/
noncomputable def semPiSet (s : ZFSet.{u}) (u : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  let _ : ZFSet.Definable₁ u := Classical.allZFSetDefinable (n := 1) (fun v ↦ u (v 0))
  let codUnion := ZFSet.sUnion (ZFSet.image u s)
  let graphs := ZFSet.sep (IsDepFuncGraph s u) (ZFSet.powerset (ZFSet.prod s codUnion))
  let _ : ZFSet.Definable₁ valFun := Classical.allZFSetDefinable (n := 1) (fun v ↦ valFun (v 0))
  ZFSet.image valFun graphs

/-- Membership in `semPiSet s u`. -/
theorem mem_semPiSet {s : ZFSet.{u}} {u : ZFSet.{u} → ZFSet.{u}} {f : ZFSet.{u}} :
    f ∈ semPiSet s u ↔ ∃ g, f = valFun g ∧ IsDepFuncGraph s u g := by
  simp only [semPiSet, ZFSet.mem_image, ZFSet.mem_sep, ZFSet.mem_powerset]
  constructor
  · rintro ⟨g, ⟨_, hg⟩, rfl⟩
    exact ⟨g, rfl, hg⟩
  · rintro ⟨g, rfl, hg⟩
    refine ⟨g, ⟨?_, hg⟩, rfl⟩
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hg.1 z hz
    rw [ZFSet.pair_mem_prod]
    refine ⟨ha, ZFSet.mem_sUnion.mpr ⟨u a, ?_, hb⟩⟩
    let _ : ZFSet.Definable₁ u := Classical.allZFSetDefinable (n := 1) (fun v ↦ u (v 0))
    exact ZFSet.mem_image.mpr ⟨a, ha, rfl⟩

/-- Applying a member of `semPiSet s u` at `a ∈ s` lands in `u a`. -/
theorem appVal_mem_of_mem_semPiSet {s : ZFSet.{u}} {u : ZFSet.{u} → ZFSet.{u}}
    {f a : ZFSet.{u}} (hf : f ∈ semPiSet s u) (ha : a ∈ s) :
    appVal f a ∈ u a := by
  obtain ⟨g, rfl, hdom, huniq⟩ := mem_semPiSet.mp hf
  obtain ⟨b, hb, hbu⟩ := huniq a ha
  rw [appVal_valFun_unique hb hbu]
  obtain ⟨a', _, b', hb', heq⟩ := hdom _ hb
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
  exact hb'

/-- `mkFunVal s F` belongs to `semPiSet s u` iff `F a ∈ u a` for all `a ∈ s`. -/
theorem mkFunVal_mem_semPiSet {s : ZFSet.{u}} {u : ZFSet.{u} → ZFSet.{u}}
    {F : ZFSet.{u} → ZFSet.{u}} :
    mkFunVal s F ∈ semPiSet s u ↔ ∀ a ∈ s, F a ∈ u a := by
  rw [mem_semPiSet]
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable (n := 1) (fun v ↦ F (v 0))
  constructor
  · rintro ⟨g, hg, hdom, _⟩ a ha
    have heq : ZFSet.map F s = g := valFun_inj.mp hg
    have hmem : ZFSet.pair a (F a) ∈ g := heq ▸ ZFSet.mem_map.mpr ⟨a, ha, rfl⟩
    obtain ⟨a', _, b', hb', hpair⟩ := hdom _ hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpair
    exact hb'
  · intro hF
    refine ⟨ZFSet.map F s, rfl, ?_, fun a ha ↦ ZFSet.map_unique ha⟩
    intro z hz
    obtain ⟨a, ha, rfl⟩ := ZFSet.mem_map.mp hz
    exact ⟨a, ha, F a, hF a ha, rfl⟩

/-- Every member of `semPiSet s u` is reconstructed from its values via `mkFunVal`. -/
theorem eq_mkFunVal_of_mem_semPiSet {s : ZFSet.{u}} {u : ZFSet.{u} → ZFSet.{u}}
    {f : ZFSet.{u}} (hf : f ∈ semPiSet s u) :
    f = mkFunVal s (appVal f) := by
  obtain ⟨g, rfl, hdom, huniq⟩ := mem_semPiSet.mp hf
  let _ : ZFSet.Definable₁ (appVal (valFun g)) :=
    Classical.allZFSetDefinable (n := 1) (fun v ↦ appVal (valFun g) (v 0))
  apply congrArg valFun
  ext z
  simp only [ZFSet.mem_map]
  constructor
  · intro hz
    obtain ⟨a, ha, b, _, rfl⟩ := hdom z hz
    obtain ⟨b₀, hb₀, hbu⟩ := huniq a ha
    have hb_eq : b = b₀ := hbu b hz
    subst hb_eq
    exact ⟨a, ha, by rw [appVal_valFun_unique hb₀ hbu]⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b₀, hb₀, hbu⟩ := huniq a ha
    rwa [appVal_valFun_unique hb₀ hbu]

/-- Extensionality for members of `semPiSet s u`. -/
theorem ext_semPiSet {s : ZFSet.{u}} {u : ZFSet.{u} → ZFSet.{u}} {f₁ f₂ : ZFSet.{u}}
    (hf₁ : f₁ ∈ semPiSet s u) (hf₂ : f₂ ∈ semPiSet s u)
    (h : ∀ a ∈ s, appVal f₁ a = appVal f₂ a) : f₁ = f₂ := by
  rw [eq_mkFunVal_of_mem_semPiSet hf₁, eq_mkFunVal_of_mem_semPiSet hf₂]
  exact mkFunVal_congr h

/-- Two function spaces sharing an element have identical domains. -/
theorem dom_eq_of_mem_semPiSet_inter {s₁ s₂ : ZFSet.{u}} {u₁ u₂ : ZFSet.{u} → ZFSet.{u}}
    {f : ZFSet.{u}} (h₁ : f ∈ semPiSet s₁ u₁) (h₂ : f ∈ semPiSet s₂ u₂) : s₁ = s₂ := by
  obtain ⟨g₁, rfl, hdom₁, huniq₁⟩ := mem_semPiSet.mp h₁
  obtain ⟨g₂, hg, hdom₂, huniq₂⟩ := mem_semPiSet.mp h₂
  obtain rfl : g₁ = g₂ := valFun_inj.mp hg
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, _⟩ := huniq₁ a ha
    obtain ⟨a', ha', _, _, heq⟩ := hdom₂ _ hb
    exact (ZFSet.pair_inj.mp heq).1 ▸ ha'
  · intro ha
    obtain ⟨b, hb, _⟩ := huniq₂ a ha
    obtain ⟨a', ha', _, _, heq⟩ := hdom₁ _ hb
    exact (ZFSet.pair_inj.mp heq).1 ▸ ha'

/-- Semantic subset/subclass comprehension `S_{x:σ} P(x)` (`main.tex:426-428`). -/
noncomputable def semSub (σ : SemVal.{u}) (P : ZFSet.{u} → Prop) : SemVal.{u} := by
  classical
  exact match σ with
  | .elem v =>
    if h : ∃ s, v = valSet s then
      .elem (valSet (ZFSet.sep P h.choose))
    else
      .elem v
  | .cls C => .cls { a | a ∈ C ∧ P a }

/-- `semSub` on a tagged set is `ZFSet.sep`. -/
theorem semSub_valSet (s : ZFSet.{u}) (P : ZFSet.{u} → Prop) :
    semSub (.elem (valSet s)) P = .elem (valSet (ZFSet.sep P s)) := by
  classical
  have h : ∃ t, valSet s = valSet t := ⟨s, rfl⟩
  simp only [semSub]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hs : h.choose = s := (valSet_inj.mp h.choose_spec).symm
  rw [hs]

/-- `semSub` on a class returns a class. -/
theorem semSub_cls (C : ZFClass.{u}) (P : ZFSet.{u} → Prop) :
    semSub (.cls C) P = .cls { a | a ∈ C ∧ P a } := by rfl

/-- `semSub` on a non-set element returns that element unchanged. -/
theorem semSub_of_not_valSet {v : ZFSet.{u}} (h : ∀ s, v ≠ valSet s) (P : ZFSet.{u} → Prop) :
    semSub (.elem v) P = .elem v := by
  classical
  have hn : ¬ ∃ s, v = valSet s := fun ⟨s, hs⟩ ↦ h s hs
  simp only [semSub, dite_eq_right_of_eq_false (eq_false hn)]

/-- Membership in `semSub σ P`. -/
theorem bttMem_semSub {σ : SemVal.{u}} {P : ZFSet.{u} → Prop} {x : ZFSet.{u}} :
    bttMem x (semSub σ P) ↔ bttMem x σ ∧ P x := by
  classical
  cases σ with
  | cls C =>
    simp [semSub, bttMem]
  | elem v =>
    by_cases h : ∃ s, v = valSet s
    · obtain ⟨s, rfl⟩ := h
      rw [semSub_valSet]
      simp [bttMem, ZFSet.mem_sep]
    · simp only [semSub, dite_eq_right_of_eq_false (eq_false h), bttMem]
      constructor
      · rintro ⟨s, rfl, _⟩; exact absurd ⟨s, rfl⟩ h
      · rintro ⟨⟨s, rfl, _⟩, _⟩; exact absurd ⟨s, rfl⟩ h

end SemValSection

section Bijections

/-- The set `Bi[A, B]` of all tagged bijections from `A` to `B` (`main.tex:929`). -/
noncomputable def semBijSet (A B : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep
    (fun f ↦
      (∀ x ∈ A, ∀ y ∈ A, appVal f x = appVal f y → x = y) ∧
      (∀ y ∈ B, ∃ x ∈ A, appVal f x = y))
    (semPiSet A (fun _ ↦ B))

/-- Membership in `semBijSet A B`. -/
theorem mem_semBijSet {A B f : ZFSet.{u}} :
    f ∈ semBijSet A B ↔
      f ∈ semPiSet A (fun _ ↦ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, appVal f x = appVal f y → x = y) ∧
      (∀ y ∈ B, ∃ x ∈ A, appVal f x = y) := by
  simp [semBijSet, ZFSet.mem_sep]

/-- The identity bijection on `A`. -/
noncomputable def idBij (A : ZFSet.{u}) : ZFSet.{u} :=
  mkFunVal A id

/-- `idBij A` belongs to `semBijSet A A`. -/
theorem idBij_mem_semBijSet (A : ZFSet.{u}) : idBij A ∈ semBijSet A A := by
  rw [mem_semBijSet]
  refine ⟨mkFunVal_mem_semPiSet.mpr (fun a ha ↦ ha), ?_, ?_⟩
  · intro x hx y hy hxy
    simpa [idBij, appVal_mkFunVal hx, appVal_mkFunVal hy] using hxy
  · intro y hy
    exact ⟨y, hy, by simp [idBij, appVal_mkFunVal hy]⟩

/-- Applying `idBij A` to `a ∈ A` returns `a`. -/
@[simp] theorem appVal_idBij {A a : ZFSet.{u}} (ha : a ∈ A) :
    appVal (idBij A) a = a :=
  appVal_mkFunVal ha

/-- Composition of tagged bijections `f : A ≃ B` and `g : B ≃ C`. -/
noncomputable def compBij (A f g : ZFSet.{u}) : ZFSet.{u} :=
  mkFunVal A (fun x ↦ appVal g (appVal f x))

/-- Applying `compBij A f g` to `x ∈ A`. -/
@[simp] theorem appVal_compBij {A f g x : ZFSet.{u}} (hx : x ∈ A) :
    appVal (compBij A f g) x = appVal g (appVal f x) :=
  appVal_mkFunVal hx

/-- Composition of tagged bijections is a tagged bijection. -/
theorem compBij_mem_semBijSet {A B C f g : ZFSet.{u}}
    (hf : f ∈ semBijSet A B) (hg : g ∈ semBijSet B C) :
    compBij A f g ∈ semBijSet A C := by
  obtain ⟨hfPi, hfInj, hfSurj⟩ := mem_semBijSet.mp hf
  obtain ⟨hgPi, hgInj, hgSurj⟩ := mem_semBijSet.mp hg
  rw [mem_semBijSet]
  refine ⟨mkFunVal_mem_semPiSet.mpr fun a ha ↦
    appVal_mem_of_mem_semPiSet hgPi (appVal_mem_of_mem_semPiSet hfPi ha), ?_, ?_⟩
  · intro x hx y hy hxy
    rw [appVal_compBij hx, appVal_compBij hy] at hxy
    exact hfInj x hx y hy (hgInj _ (appVal_mem_of_mem_semPiSet hfPi hx)
      _ (appVal_mem_of_mem_semPiSet hfPi hy) hxy)
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := hgSurj z hz
    obtain ⟨x, hx, rfl⟩ := hfSurj y hy
    exact ⟨x, hx, appVal_compBij hx⟩

/-- Inverse of a tagged bijection `f ∈ semBijSet A B`. -/
noncomputable def invBij (A B f : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact mkFunVal B (fun y ↦
    if h : ∃ x ∈ A, appVal f x = y then h.choose else ∅)

/-- Evaluating `invBij A B f` at `f(x)` recovers `x`. -/
theorem appVal_invBij_apply {A B f x : ZFSet.{u}}
    (hf : f ∈ semBijSet A B) (hx : x ∈ A) :
    appVal (invBij A B f) (appVal f x) = x := by
  classical
  obtain ⟨hfPi, hfInj, _⟩ := mem_semBijSet.mp hf
  have hfx : appVal f x ∈ B := appVal_mem_of_mem_semPiSet hfPi hx
  have hex : ∃ x' ∈ A, appVal f x' = appVal f x := ⟨x, hx, rfl⟩
  simp only [invBij, appVal_mkFunVal hfx]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hfInj hex.choose hex.choose_spec.1 x hx hex.choose_spec.2

/-- Evaluating `f` at `invBij A B f y` recovers `y`. -/
theorem appVal_apply_invBij {A B f y : ZFSet.{u}}
    (hf : f ∈ semBijSet A B) (hy : y ∈ B) :
    appVal f (appVal (invBij A B f) y) = y := by
  classical
  obtain ⟨_, _, hfSurj⟩ := mem_semBijSet.mp hf
  have hex : ∃ x ∈ A, appVal f x = y := hfSurj y hy
  simp only [invBij, appVal_mkFunVal hy]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2

/-- `invBij A B f` belongs to `semBijSet B A`. -/
theorem invBij_mem_semBijSet {A B f : ZFSet.{u}} (hf : f ∈ semBijSet A B) :
    invBij A B f ∈ semBijSet B A := by
  classical
  obtain ⟨hfPi, _, hfSurj⟩ := mem_semBijSet.mp hf
  rw [mem_semBijSet]
  refine ⟨mkFunVal_mem_semPiSet.mpr ?_, ?_, ?_⟩
  · intro y hy
    have hex : ∃ x ∈ A, appVal f x = y := hfSurj y hy
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec.1
  · intro y₁ hy₁ y₂ hy₂ h12
    have h1 := appVal_apply_invBij hf hy₁
    have h2 := appVal_apply_invBij hf hy₂
    rw [← h1, ← h2, h12]
  · intro x hx
    exact ⟨appVal f x, appVal_mem_of_mem_semPiSet hfPi hx, appVal_invBij_apply hf hx⟩

/-- Left identity for `compBij`. -/
theorem compBij_idBij_left {A B f : ZFSet.{u}} (hf : f ∈ semBijSet A B) :
    compBij A (idBij A) f = f := by
  have hfPi := (mem_semBijSet.mp hf).1
  refine ext_semPiSet (mem_semBijSet.mp (compBij_mem_semBijSet (idBij_mem_semBijSet A) hf)).1
    hfPi ?_
  intro x hx
  simp [appVal_compBij hx, appVal_idBij hx]

/-- Right identity for `compBij`. -/
theorem compBij_idBij_right {A B f : ZFSet.{u}} (hf : f ∈ semBijSet A B) :
    compBij A f (idBij B) = f := by
  have hfPi := (mem_semBijSet.mp hf).1
  refine ext_semPiSet (mem_semBijSet.mp (compBij_mem_semBijSet hf (idBij_mem_semBijSet B))).1
    hfPi ?_
  intro x hx
  simp [appVal_compBij hx, appVal_idBij (appVal_mem_of_mem_semPiSet hfPi hx)]

/-- Left inverse law for `invBij`. -/
theorem compBij_invBij_left {A B f : ZFSet.{u}} (hf : f ∈ semBijSet A B) :
    compBij A f (invBij A B f) = idBij A := by
  refine ext_semPiSet
    (mem_semBijSet.mp (compBij_mem_semBijSet hf (invBij_mem_semBijSet hf))).1
    (mem_semBijSet.mp (idBij_mem_semBijSet A)).1 ?_
  intro x hx
  simp [appVal_compBij hx, appVal_invBij_apply hf hx, appVal_idBij hx]

/-- Right inverse law for `invBij`. -/
theorem compBij_invBij_right {A B f : ZFSet.{u}} (hf : f ∈ semBijSet A B) :
    compBij B (invBij A B f) f = idBij B := by
  refine ext_semPiSet
    (mem_semBijSet.mp (compBij_mem_semBijSet (invBij_mem_semBijSet hf) hf)).1
    (mem_semBijSet.mp (idBij_mem_semBijSet B)).1 ?_
  intro y hy
  simp [appVal_compBij hy, appVal_apply_invBij hf hy, appVal_idBij hy]

/-- Equivalence between `semBijSet A B` and Mathlib bijections `↥A ≃ ↥B`. -/
noncomputable def semBijEquiv (A B : ZFSet.{u}) :
    { f : ZFSet.{u} // f ∈ semBijSet A B } ≃ (A ≃ B) := by
  classical
  exact
    { toFun := fun f ↦
        { toFun := fun x ↦
            ⟨appVal f.1 x.1, appVal_mem_of_mem_semPiSet (mem_semBijSet.mp f.2).1 x.2⟩
          invFun := fun y ↦
            ⟨appVal (invBij A B f.1) y.1,
              appVal_mem_of_mem_semPiSet (mem_semBijSet.mp (invBij_mem_semBijSet f.2)).1 y.2⟩
          left_inv := fun x ↦ Subtype.ext (appVal_invBij_apply f.2 x.2)
          right_inv := fun y ↦ Subtype.ext (appVal_apply_invBij f.2 y.2) }
      invFun := fun e ↦
        ⟨mkFunVal A (fun x ↦ if hx : x ∈ A then (e ⟨x, hx⟩).1 else ∅), by
          rw [mem_semBijSet]
          refine ⟨mkFunVal_mem_semPiSet.mpr fun x hx ↦ ?_, ?_, ?_⟩
          · rw [dite_eq_left_of_eq_true (eq_true hx)]
            exact (e ⟨x, hx⟩).2
          · intro x hx y hy hxy
            rw [appVal_mkFunVal hx, appVal_mkFunVal hy,
              dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy)] at hxy
            exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
          · intro y hy
            refine ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, ?_⟩
            rw [appVal_mkFunVal (e.symm ⟨y, hy⟩).2,
              dite_eq_left_of_eq_true (eq_true (e.symm ⟨y, hy⟩).2)]
            simp⟩
      left_inv := fun f ↦ by
        apply Subtype.ext
        refine ext_semPiSet ?_ (mem_semBijSet.mp f.2).1 ?_
        · exact mkFunVal_mem_semPiSet.mpr fun x hx ↦ by
            rw [dite_eq_left_of_eq_true (eq_true hx)]
            exact appVal_mem_of_mem_semPiSet (mem_semBijSet.mp f.2).1 hx
        · intro x hx
          rw [appVal_mkFunVal hx, dite_eq_left_of_eq_true (eq_true hx)]
          rfl
      right_inv := fun e ↦ by
        ext ⟨x, hx⟩
        simp [appVal_mkFunVal hx, dite_eq_left_of_eq_true (eq_true hx)] }

private lemma not_mem_of_rank_le {x B : ZFSet.{u}} (h : B.rank ≤ x.rank) : x ∉ B :=
  fun hx ↦ not_lt_of_ge h (ZFSet.rank_lt_of_mem hx)

private lemma rank_lt_pair_left (a b : ZFSet.{u}) : a.rank < (ZFSet.pair a b).rank := by
  have h1 : a ∈ ({a} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  have h2 : ({a} : ZFSet.{u}) ∈ ZFSet.pair a b := by simp [ZFSet.pair]
  exact lt_trans (ZFSet.rank_lt_of_mem h1) (ZFSet.rank_lt_of_mem h2)

private lemma rank_lt_pair_right (a b : ZFSet.{u}) : b.rank < (ZFSet.pair a b).rank := by
  have h1 : b ∈ ({a, b} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
  have h2 : ({a, b} : ZFSet.{u}) ∈ ZFSet.pair a b := by simp [ZFSet.pair]
  exact lt_trans (ZFSet.rank_lt_of_mem h1) (ZFSet.rank_lt_of_mem h2)

/-- For any sets `A` and `B`, there exists a set `A'` and a bijection `f ∈ semBijSet A A'` such
that every element of `A'` is a `valSet`-tagged value not belonging to `B` (and hence also
disjoint from all `valBool`, `valPair`, and `valFun` values). -/
theorem exists_disjoint_valSet_bij (A B : ZFSet.{u}) :
    ∃ A' f, f ∈ semBijSet A A' ∧
      (∀ y ∈ A', y ∉ B ∧ ∃ t, y = valSet t) := by
  let F : ZFSet.{u} → ZFSet.{u} := fun x ↦ valSet (ZFSet.pair B x)
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable (n := 1) (fun v ↦ F (v 0))
  refine ⟨ZFSet.image F A, mkFunVal A F, ?_, ?_⟩
  · rw [mem_semBijSet]
    refine ⟨mkFunVal_mem_semPiSet.mpr fun a ha ↦ ZFSet.mem_image.mpr ⟨a, ha, rfl⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [appVal_mkFunVal hx, appVal_mkFunVal hy] at hxy
      exact (ZFSet.pair_inj.mp (valSet_inj.mp hxy)).2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := ZFSet.mem_image.mp hy
      exact ⟨x, hx, appVal_mkFunVal hx⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := ZFSet.mem_image.mp hy
    refine ⟨?_, ZFSet.pair B x, rfl⟩
    apply not_mem_of_rank_le
    exact le_of_lt (lt_trans (rank_lt_pair_left B x) (rank_lt_pair_right tagSet (ZFSet.pair B x)))

/-- For any sets `A` and `B`, there exists a set `A'` and a bijection `f ∈ semBijSet A A'` such
that every element of `A'` is a `valPair`-tagged value not belonging to `B` (and hence disjoint
from all `valSet`, `valBool`, and `valFun` values). -/
theorem exists_disjoint_valPair_bij (A B : ZFSet.{u}) :
    ∃ A' f, f ∈ semBijSet A A' ∧
      (∀ y ∈ A', y ∉ B ∧ ∃ a b, y = valPair a b) := by
  let F : ZFSet.{u} → ZFSet.{u} := fun x ↦ valPair B x
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable (n := 1) (fun v ↦ F (v 0))
  refine ⟨ZFSet.image F A, mkFunVal A F, ?_, ?_⟩
  · rw [mem_semBijSet]
    refine ⟨mkFunVal_mem_semPiSet.mpr fun a ha ↦ ZFSet.mem_image.mpr ⟨a, ha, rfl⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [appVal_mkFunVal hx, appVal_mkFunVal hy] at hxy
      exact (valPair_inj.mp hxy).2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := ZFSet.mem_image.mp hy
      exact ⟨x, hx, appVal_mkFunVal hx⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := ZFSet.mem_image.mp hy
    refine ⟨?_, B, x, rfl⟩
    apply not_mem_of_rank_le
    exact le_of_lt (lt_trans (rank_lt_pair_left B x) (rank_lt_pair_right tagPair (ZFSet.pair B x)))

/-- For any set `A`, element `a ∈ A`, and arbitrary target value `v : ZFSet.{u}`, there exists a
set `A'` and a bijection `f ∈ semBijSet A A'` with `appVal f a = v`. -/
theorem exists_swap_bij {A a : ZFSet.{u}} (ha : a ∈ A) (v : ZFSet.{u}) :
    ∃ A' f, f ∈ semBijSet A A' ∧ appVal f a = v := by
  classical
  let sw : ZFSet.{u} → ZFSet.{u} := Equiv.swap a v
  let _ : ZFSet.Definable₁ sw := Classical.allZFSetDefinable (n := 1) (fun w ↦ sw (w 0))
  refine ⟨ZFSet.image sw A, mkFunVal A sw, ?_, ?_⟩
  · rw [mem_semBijSet]
    refine ⟨mkFunVal_mem_semPiSet.mpr fun x hx ↦ ZFSet.mem_image.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [appVal_mkFunVal hx, appVal_mkFunVal hy] at hxy
      exact (Equiv.swap a v).injective hxy
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := ZFSet.mem_image.mp hy
      exact ⟨x, hx, appVal_mkFunVal hx⟩
  · rw [appVal_mkFunVal ha]
    exact Equiv.swap_apply_left a v

/-- Fresh von Neumann tag (`4 = insert tagSet tagSet`) distinct from all four BTT value tags. -/
def tagFresh : ZFSet.{u} :=
  insert tagSet tagSet

private lemma tagSet_mem_tagFresh : tagSet.{u} ∈ tagFresh.{u} := by
  simp [tagFresh]

private lemma tagFresh_rank_gt :
    tagBool.{u}.rank < tagPair.{u}.rank ∧ tagPair.{u}.rank < tagFun.{u}.rank ∧
      tagFun.{u}.rank < tagSet.{u}.rank ∧ tagSet.{u}.rank < tagFresh.{u}.rank :=
  ⟨ZFSet.rank_lt_of_mem tagBool_mem_tagPair, ZFSet.rank_lt_of_mem tagPair_mem_tagFun,
    ZFSet.rank_lt_of_mem tagFun_mem_tagSet, ZFSet.rank_lt_of_mem tagSet_mem_tagFresh⟩

/-- `tagFresh` differs from `tagBool`. -/
theorem tagFresh_ne_tagBool : tagFresh.{u} ≠ tagBool.{u} := by
  intro h; have hr := tagFresh_rank_gt.{u}
  have heq : tagFresh.{u}.rank = tagBool.{u}.rank := congrArg ZFSet.rank h
  exact ne_of_gt (lt_trans (lt_trans (lt_trans hr.1 hr.2.1) hr.2.2.1) hr.2.2.2) heq

/-- `tagFresh` differs from `tagPair`. -/
theorem tagFresh_ne_tagPair : tagFresh.{u} ≠ tagPair.{u} := by
  intro h; have hr := tagFresh_rank_gt.{u}
  have heq : tagFresh.{u}.rank = tagPair.{u}.rank := congrArg ZFSet.rank h
  exact ne_of_gt (lt_trans (lt_trans hr.2.1 hr.2.2.1) hr.2.2.2) heq

/-- `tagFresh` differs from `tagFun`. -/
theorem tagFresh_ne_tagFun : tagFresh.{u} ≠ tagFun.{u} := by
  intro h; have hr := tagFresh_rank_gt.{u}
  have heq : tagFresh.{u}.rank = tagFun.{u}.rank := congrArg ZFSet.rank h
  exact ne_of_gt (lt_trans hr.2.2.1 hr.2.2.2) heq

/-- `tagFresh` differs from `tagSet`. -/
theorem tagFresh_ne_tagSet : tagFresh.{u} ≠ tagSet.{u} := by
  intro h; have hr := tagFresh_rank_gt.{u}
  have heq : tagFresh.{u}.rank = tagSet.{u}.rank := congrArg ZFSet.rank h
  exact ne_of_gt hr.2.2.2 heq

/-- For any sets `A` and `B`, there exists a set `A'` and a bijection `f ∈ semBijSet A A'` whose
elements all lie outside `B` and outside all tagged Booleans, pairs, functions, and sets. -/
theorem exists_fresh_bij (A B : ZFSet.{u}) :
    ∃ A' f, f ∈ semBijSet A A' ∧
      ∀ y ∈ A', y ∉ B ∧ (∀ b, y ≠ valBool b) ∧ (∀ a b, y ≠ valPair a b) ∧
        (∀ g, y ≠ valFun g) ∧ (∀ s, y ≠ valSet s) := by
  let F : ZFSet.{u} → ZFSet.{u} := fun x ↦ ZFSet.pair tagFresh (ZFSet.pair B x)
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable (n := 1) (fun v ↦ F (v 0))
  refine ⟨ZFSet.image F A, mkFunVal A F, ?_, ?_⟩
  · rw [mem_semBijSet]
    refine ⟨mkFunVal_mem_semPiSet.mpr fun a ha ↦ ZFSet.mem_image.mpr ⟨a, ha, rfl⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [appVal_mkFunVal hx, appVal_mkFunVal hy] at hxy
      exact (ZFSet.pair_inj.mp (ZFSet.pair_inj.mp hxy).2).2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := ZFSet.mem_image.mp hy
      exact ⟨x, hx, appVal_mkFunVal hx⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := ZFSet.mem_image.mp hy
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply not_mem_of_rank_le
      exact le_of_lt
        (lt_trans (rank_lt_pair_left B x) (rank_lt_pair_right tagFresh (ZFSet.pair B x)))
    · intro b h; exact tagFresh_ne_tagBool (ZFSet.pair_inj.mp h).1
    · intro a b h; exact tagFresh_ne_tagPair (ZFSet.pair_inj.mp h).1
    · intro g h; exact tagFresh_ne_tagFun (ZFSet.pair_inj.mp h).1
    · intro s h; exact tagFresh_ne_tagSet (ZFSet.pair_inj.mp h).1

/-- A tagged set `valSet s` is never the empty set `∅`. -/
@[simp] theorem valSet_ne_empty (s : ZFSet.{u}) : valSet s ≠ ∅ := by
  intro h
  have hmem : ({tagSet.{u}} : ZFSet.{u}) ∈ valSet s := by simp [valSet, ZFSet.pair]
  rw [h] at hmem
  exact ZFSet.notMem_empty _ hmem

/-- A tagged pair `valPair a b` is never the empty set `∅`. -/
@[simp] theorem valPair_ne_empty (a b : ZFSet.{u}) : valPair a b ≠ ∅ := by
  intro h
  have hmem : ({tagPair.{u}} : ZFSet.{u}) ∈ valPair a b := by simp [valPair, ZFSet.pair]
  rw [h] at hmem
  exact ZFSet.notMem_empty _ hmem

/-- A tagged Boolean `valBool b` is never the empty set `∅`. -/
@[simp] theorem valBool_ne_empty (b : Bool) : valBool.{u} b ≠ ∅ := by
  intro h
  have hmem : ({tagBool.{u}} : ZFSet.{u}) ∈ valBool.{u} b := by simp [valBool, ZFSet.pair]
  rw [h] at hmem
  exact ZFSet.notMem_empty _ hmem

/-- A tagged function `valFun g` is never the empty set `∅`. -/
@[simp] theorem valFun_ne_empty (g : ZFSet.{u}) : valFun.{u} g ≠ ∅ := by
  intro h
  have hmem : ({tagFun.{u}} : ZFSet.{u}) ∈ valFun.{u} g := by simp [valFun, ZFSet.pair]
  rw [h] at hmem
  exact ZFSet.notMem_empty _ hmem

/-- Decoding `∅` as a set yields `∅`. -/
@[simp] theorem unSetVal_empty : unSetVal (∅ : ZFSet.{u}) = ∅ := by
  classical
  have h : ¬ ∃ s, (∅ : ZFSet.{u}) = valSet s := fun ⟨s, hs⟩ ↦ valSet_ne_empty s hs.symm
  simp only [unSetVal, dite_eq_right_of_eq_false (eq_false h)]

/-- `fstVal` returns `∅` on any value that is not a tagged pair. -/
theorem fstVal_of_not_valPair {p : ZFSet.{u}} (h : ∀ a b, p ≠ valPair a b) : fstVal p = ∅ := by
  classical
  have hn : ¬ ∃ a b, p = valPair a b := fun ⟨a, b, hab⟩ ↦ h a b hab
  simp only [fstVal, dite_eq_right_of_eq_false (eq_false hn)]

/-- `sndVal` returns `∅` on any value that is not a tagged pair. -/
theorem sndVal_of_not_valPair {p : ZFSet.{u}} (h : ∀ a b, p ≠ valPair a b) : sndVal p = ∅ := by
  classical
  have hn : ¬ ∃ a b, p = valPair a b := fun ⟨a, b, hab⟩ ↦ h a b hab
  simp only [sndVal, dite_eq_right_of_eq_false (eq_false hn)]

/-- `unSetVal` returns `∅` on any value that is not a tagged set. -/
theorem unSetVal_of_not_valSet {p : ZFSet.{u}} (h : ∀ s, p ≠ valSet s) : unSetVal p = ∅ := by
  classical
  have hn : ¬ ∃ s, p = valSet s := fun ⟨s, hs⟩ ↦ h s hs
  simp only [unSetVal, dite_eq_right_of_eq_false (eq_false hn)]

end Bijections

end Papers.arxiv_2104_08958

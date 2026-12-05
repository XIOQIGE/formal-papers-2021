module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2105_00188.Carriers
public import Papers.arxiv_2105_00188.CategoryAlgebraExamples
public import Papers.arxiv_2105_00188.LRMultisemigroup
public import Papers.arxiv_2105_00188.ModalQuantale
public import Papers.arxiv_2105_00188.PowersetQuantale
public import Papers.arxiv_2105_00188.Convolution
public import Papers.arxiv_2105_00188.ValueQuantales
public import Papers.arxiv_2105_00188.ModalAlgebra
public import Papers.arxiv_2105_00188.Interchange

/-!
# Relational, Shuffle, Heaplet, and Modal Convolution Examples

Formalizes concrete examples and counterexamples from Sections 2, 3, 4, 6, 7, and 11 of Uli
Fahrenberg, Christian Johnsen, Georg Struth, and Krzysztof Ziemiański,
*$\ell r$-Multisemigroups and Modal Convolution Algebras* (`arXiv:2105.00188v1`).

## Main declarations

- `RelSubtype`, `Conv.convDom_pairGroupoid_apply`, `Conv.convCod_pairGroupoid_apply`,
  `matrixEquivConvFin2`, `matrix_fin2_dom`, `matrix_fin2_cod`: preorders, equivalences,
  pair groupoids, and $2 \times 2$ matrices.
- `ShuffleWord`, `WordShuffle`, `Heaplet`: shuffle multimonoid and separation-logic heaplets.
- `diagRel`, `fdia_diagRel`, `bdia_diagRel`, `bbox_diagRel`, `fbox_diagRel`, `diagConv`,
  `conv_pairGroupoid_fdia_diagConv`, `matrix_fin2_fdia`, `probUnit_domElements_eq`,
  `matrix_fin2_libDom_probUnit`: Kripke, weighted-relation, and probabilistic examples.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)
open CategoryTheory

universe u v w

/-! ### 1. Subrelations, Pair Groupoid, Posets, and $2 \times 2$ Matrices -/

/-- Subtype of pairs belonging to a relation `R : Set (X × X)`. -/
@[ext]
structure RelSubtype {X : Type u} (R : Set (X × X)) : Type u where
  /-- Ordered pair `(x, y)`. -/ val : X × X
  /-- Witness `val ∈ R`. -/ mem : val ∈ R

namespace RelSubtype

/-- Multimagma composition on `RelSubtype R` inherited from `X × X`. -/
instance instMultimagma {X : Type u} (R : Set (X × X)) : Multimagma (RelSubtype R) where
  mcomp p q := {r : RelSubtype R | p.val.2 = q.val.1 ∧ r.val = (p.val.1, q.val.2)}

@[simp]
lemma mem_mcomp_iff {X : Type u} {R : Set (X × X)} {p q r : RelSubtype R} :
    r ∈ mcomp p q ↔ p.val.2 = q.val.1 ∧ r.val = (p.val.1, q.val.2) := by rfl

/-- Partiality of `RelSubtype R` for every relation `R`. -/
theorem isPartialOp {X : Type u} (R : Set (X × X)) : IsPartialOp (RelSubtype R) := by
  rw [isPartialOp_iff]; rintro p q _ ⟨_, hr₁⟩ _ ⟨_, hr₂⟩; exact RelSubtype.ext (hr₁.trans hr₂.symm)

/-- Transitive relations yield partial multisemigroups. -/
@[expose, instance_reducible]
def multisemigroupOfTrans {X : Type u} {R : Set (X × X)}
    (hTrans : ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R) :
    Multisemigroup (RelSubtype R) where
  mcomp_assoc p q s := by
    ext r; simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_mcomp_iff]
    refine ⟨fun ⟨u, ⟨hpq, hu⟩, hus, hr⟩ ↦ ?_, fun ⟨v, ⟨hqs, hv⟩, hpv, hr⟩ ↦ ?_⟩
    · have hqs : q.val.2 = s.val.1 := by rw [hu] at hus; exact hus
      exact ⟨⟨(q.val.1, s.val.2), hTrans q.mem (by rw [hqs]; exact s.mem)⟩, ⟨hqs, rfl⟩,
        hpq, by rw [hr, hu]⟩
    · have hpq : p.val.2 = q.val.1 := by rw [hv] at hpv; exact hpv
      exact ⟨⟨(p.val.1, q.val.2), hTrans p.mem (by rw [hpq]; exact q.mem)⟩, ⟨hpq, rfl⟩,
        hqs, by rw [hr, hv]⟩

/-- Any transitive relation satisfies `IsLocalMultimagma`. -/
theorem isLocalMultimagma_of_trans {X : Type u} {R : Set (X × X)}
    (hTrans : ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R) :
    IsLocalMultimagma (RelSubtype R) := by
  rw [isLocalMultimagma_iff]; rintro u p q s ⟨_, hu⟩ hqs
  rcases defined_iff.mp hqs with ⟨_, hqs', _⟩
  have hus : u.val.2 = s.val.1 := by rw [hu]; exact hqs'
  exact defined_iff.mpr ⟨⟨(u.val.1, s.val.2), hTrans u.mem (by rw [hus]; exact s.mem)⟩, hus, rfl⟩

lemma mcomp_singleton_ext {X : Type u} {R : Set (X × X)} {p q t : RelSubtype R}
    (h : p.val.2 = q.val.1 ∧ t.val = (p.val.1, q.val.2)) : mcomp p q = {t} := by
  ext r; simp only [mem_mcomp_iff, Set.mem_singleton_iff, RelSubtype.ext_iff]
  exact ⟨fun ⟨_, hr⟩ ↦ hr.trans h.2.symm, fun hr ↦ ⟨h.1, hr.trans h.2⟩⟩

/-- Reflexive relations yield $\ell r$-multimagmas on `RelSubtype R`. -/
@[expose, instance_reducible]
def lrMultimagmaOfPreorder {X : Type u} {R : Set (X × X)}
    (hRefl : ∀ x : X, (x, x) ∈ R) : LRMultimagma (RelSubtype R) where
  leftMap p := ⟨(p.val.1, p.val.1), hRefl p.val.1⟩
  rightMap p := ⟨(p.val.2, p.val.2), hRefl p.val.2⟩
  defined_imp_right_eq_left _ _ h := by
    rcases defined_iff.mp h with ⟨_, hpq, _⟩; exact RelSubtype.ext (Prod.ext hpq hpq)
  leftMap_mcomp_self p := mcomp_singleton_ext ⟨rfl, rfl⟩
  self_mcomp_rightMap p := mcomp_singleton_ext ⟨rfl, rfl⟩

/-- Preorders yield local partial $\ell r$-multisemigroups. -/
@[expose, instance_reducible]
def localLRMultisemigroupOfPreorder {X : Type u} {R : Set (X × X)}
    (hRefl : ∀ x : X, (x, x) ∈ R)
    (hTrans : ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R) :
    LocalLRMultisemigroup (RelSubtype R) where
  __ := multisemigroupOfTrans hTrans
  __ := lrMultimagmaOfPreorder hRefl
  lr_local := isLRLocal_iff.mpr fun p q h ↦ by
    have hpq : p.val.2 = q.val.1 := congrArg (fun u : RelSubtype R ↦ u.val.1) h
    exact defined_iff.mpr
      ⟨⟨(p.val.1, q.val.2), hTrans p.mem (by rw [hpq]; exact q.mem)⟩, hpq, rfl⟩

/-- Partiality for the preorder `LocalLRMultisemigroup` instance on `RelSubtype R`. -/
theorem isPartialOp_ofPreorder {X : Type u} {R : Set (X × X)}
    (hRefl : ∀ x : X, (x, x) ∈ R)
    (hTrans : ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R) :
    @IsPartialOp (RelSubtype R) (localLRMultisemigroupOfPreorder hRefl hTrans).toMultimagma :=
  isPartialOp R

/-- Equivalence relations admit two-sided inverses for every morphism. -/
theorem exists_inverse_of_symm {X : Type u} {R : Set (X × X)}
    (hRefl : ∀ x : X, (x, x) ∈ R)
    (hTrans : ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R)
    (hSymm : ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, x) ∈ R) (p : RelSubtype R) :
    let _ : LocalLRMultisemigroup (RelSubtype R) := localLRMultisemigroupOfPreorder hRefl hTrans
    ∃ q : RelSubtype R, mcomp p q = {leftMap p} ∧ mcomp q p = {rightMap p} := by
  let _ : LocalLRMultisemigroup (RelSubtype R) := localLRMultisemigroupOfPreorder hRefl hTrans
  exact ⟨⟨(p.val.2, p.val.1), hSymm p.mem⟩,
    mcomp_singleton_ext ⟨rfl, rfl⟩, mcomp_singleton_ext ⟨rfl, rfl⟩⟩

/-- Groupoid structure on `LocalPartialCat (RelSubtype R)` when `R` is an equivalence
relation. -/
@[instance_reducible]
noncomputable def groupoidOfEquiv {X : Type u} {R : Set (X × X)}
    (hRefl : ∀ x : X, (x, x) ∈ R)
    (hTrans : ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R)
    (hSymm : ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, x) ∈ R) :
    let _ : LocalLRMultisemigroup (RelSubtype R) := localLRMultisemigroupOfPreorder hRefl hTrans
    let _ : Category (LocalPartialCat (RelSubtype R)) :=
      LocalPartialCat.category (isPartialOp_ofPreorder hRefl hTrans)
    Groupoid (LocalPartialCat (RelSubtype R)) :=
  let _ : LocalLRMultisemigroup (RelSubtype R) := localLRMultisemigroupOfPreorder hRefl hTrans
  let _ : Category (LocalPartialCat (RelSubtype R)) :=
    LocalPartialCat.category (isPartialOp_ofPreorder hRefl hTrans)
  { inv f := ⟨⟨(f.1.val.2, f.1.val.1), hSymm f.1.mem⟩, f.2.2, f.2.1⟩
    inv_comp f := Subtype.ext <| isPartialOp_iff.mp (isPartialOp_ofPreorder hRefl hTrans) _ _
      (LocalPartialCat.category_comp_mem _ _ f) ⟨rfl, (congrArg RelSubtype.val f.2.2).symm⟩
    comp_inv f := Subtype.ext <| isPartialOp_iff.mp (isPartialOp_ofPreorder hRefl hTrans) _ _
      (LocalPartialCat.category_comp_mem _ f _) ⟨rfl, (congrArg RelSubtype.val f.2.1).symm⟩ }

/-- Equivalence `RelSubtype Set.univ ≃ X × X`. -/
def equivPairGroupoid (X : Type u) : RelSubtype (Set.univ : Set (X × X)) ≃ X × X :=
  ⟨fun p ↦ p.val, fun p ↦ ⟨p, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end RelSubtype

private lemma pair_eq_of_mem_leftUnits {X : Type u} {a b : X}
    (h : (a, b) ∈ leftUnits (X × X)) : a = b :=
  (mem_pairGroupoid_leftImage_iff.mp
    ((mem_leftImage_iff (A := {(a, b)})).mpr ⟨(a, b), rfl, mem_leftUnits_iff.mp h⟩)).1

private lemma pair_leftMap_eq {X : Type u} (p : X × X) : leftMap p = (p.1, p.1) := by
  rcases mem_pairGroupoid_leftImage_iff.mp ((mem_leftImage_iff (A := {p})).mpr ⟨p, rfl, rfl⟩)
    with ⟨h12, _, hy⟩
  have h1 := congrArg Prod.fst (Set.mem_singleton_iff.mp hy)
  exact Prod.ext h1 (h12.symm.trans h1)

private lemma pair_rightMap_eq {X : Type u} (p : X × X) : rightMap p = (p.2, p.2) := by
  rcases mem_pairGroupoid_rightImage_iff.mp ((mem_rightImage_iff (A := {p})).mpr ⟨p, rfl, rfl⟩)
    with ⟨h12, _, hx⟩
  have h2 := congrArg Prod.snd (Set.mem_singleton_iff.mp hx)
  exact Prod.ext h2 (h12.symm.trans h2)

private lemma fst_eq_snd_of_leftMap_eq {X : Type u} {a b : X} {p : X × X}
    (h : leftMap p = (a, b)) : a = b := by
  rw [pair_leftMap_eq] at h; exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)

private lemma pair_mem_mcomp_iff {X : Type u} {p q r : X × X} :
    r ∈ mcomp p q ↔ p.2 = q.1 ∧ r = (p.1, q.2) := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩; rcases r with ⟨r₁, r₂⟩
  have h := mem_pairGroupoid_mcompSet_iff (R := {(p₁, p₂)}) (S := {(q₁, q₂)}) (p := (r₁, r₂))
  simp only [mem_mcompSet_iff, Set.mem_singleton_iff] at h
  refine ⟨fun hr ↦ ?_, fun ⟨hpq, hr⟩ ↦ ?_⟩
  · rcases h.mp ⟨_, rfl, _, rfl, hr⟩ with ⟨_, h1, h2⟩; simp_all
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr; dsimp at hpq; subst hpq
    rcases h.mpr ⟨p₂, rfl, rfl⟩ with ⟨_, rfl, _, rfl, hmem⟩; exact hmem

namespace Conv

/-- On `X × X`, `convDom` collapses to `dom (⨆ c, f (a, c))` on `a = b` and `⊥`
off-diagonal. -/
theorem convDom_pairGroupoid_apply {X : Type u} {Q : Type v} [CompleteLattice Q]
    [ModalPrequantale Q] (f : Conv (X × X) Q) (a b : X) :
    convDom leftMap ModalPrequantale.dom f (a, b) =
      (have := Classical.propDecidable (a = b)
       if a = b then ModalPrequantale.dom (⨆ c : X, f (a, c)) else ⊥) := by
  rw [convDom_apply]; by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, ModalPrequantale.dom_iSup]
    refine le_antisymm (iSup₂_le fun ⟨p₁, p₂⟩ hp ↦ ?_) (iSup_le fun c ↦
      le_iSup₂_of_le (a, c) (pair_leftMap_eq (a, c)) le_rfl)
    rw [pair_leftMap_eq] at hp; obtain rfl : p₁ = a := congrArg Prod.fst hp
    exact le_iSup_of_le p₂ le_rfl
  · simp only [hab, ↓reduceIte, iSup_eq_bot]
    exact fun p hp ↦ False.elim (hab (fst_eq_snd_of_leftMap_eq hp))

/-- On `X × X`, `convCod` collapses to `cod (⨆ c, f (c, a))` on `a = b` and `⊥`
off-diagonal. -/
theorem convCod_pairGroupoid_apply {X : Type u} {Q : Type v} [CompleteLattice Q]
    [ModalPrequantale Q] (f : Conv (X × X) Q) (a b : X) :
    convCod rightMap ModalPrequantale.cod f (a, b) =
      (have := Classical.propDecidable (a = b)
       if a = b then ModalPrequantale.cod (⨆ c : X, f (c, a)) else ⊥) := by
  rw [convCod_apply]; by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, ModalPrequantale.cod_iSup]
    refine le_antisymm (iSup₂_le fun ⟨p₁, p₂⟩ hp ↦ ?_) (iSup_le fun c ↦
      le_iSup₂_of_le (c, a) (pair_rightMap_eq (c, a)) le_rfl)
    rw [pair_rightMap_eq] at hp; obtain rfl : p₂ = a := congrArg Prod.snd hp
    exact le_iSup_of_le p₁ le_rfl
  · simp only [hab, ↓reduceIte, iSup_eq_bot]; intro p hp; rw [pair_rightMap_eq] at hp
    exact False.elim (hab ((congrArg Prod.fst hp).symm.trans (congrArg Prod.snd hp)))

end Conv

/-- Equivalence `Matrix (Fin 2) (Fin 2) Q ≃ Conv (Fin 2 × Fin 2) Q`. -/
def matrixEquivConvFin2 (Q : Type v) : Matrix (Fin 2) (Fin 2) Q ≃ Conv (Fin 2 × Fin 2) Q :=
  ⟨fun M ↦ Conv.ofFun fun p ↦ M p.1 p.2, fun f ↦ Matrix.of fun i j ↦ f (i, j),
    fun _ ↦ by ext i j; rfl, fun _ ↦ by ext ⟨i, j⟩; rfl⟩

@[simp] lemma matrixEquivConvFin2_apply {Q : Type v} (M : Matrix (Fin 2) (Fin 2) Q)
    (i j : Fin 2) : matrixEquivConvFin2 Q M (i, j) = M i j := by rfl

@[simp] lemma matrixEquivConvFin2_symm_apply {Q : Type v} (f : Conv (Fin 2 × Fin 2) Q)
    (i j : Fin 2) : (matrixEquivConvFin2 Q).symm f i j = f (i, j) := by rfl

private lemma iSup_fin2 {Q : Type v} [CompleteLattice Q] (f : Fin 2 → Q) :
    (⨆ c : Fin 2, f c) = f 0 ⊔ f 1 :=
  le_antisymm (iSup_le fun c ↦ by fin_cases c <;> [exact le_sup_left; exact le_sup_right])
    (sup_le (le_iSup f 0) (le_iSup f 1))

/-- Explicit $2 \times 2$ matrix domain formula. -/
theorem matrix_fin2_dom {Q : Type v} [CompleteLattice Q] [ModalPrequantale Q] (α β γ δ : Q) :
    (matrixEquivConvFin2 Q).symm (ModalPrequantale.dom (matrixEquivConvFin2 Q !![α, β; γ, δ])) =
      !![ModalPrequantale.dom (α ⊔ β), ⊥; ⊥, ModalPrequantale.dom (γ ⊔ δ)] := by
  ext i j; rw [matrixEquivConvFin2_symm_apply, Conv.dom_def, Conv.convDom_pairGroupoid_apply]
  fin_cases i <;> fin_cases j <;> simp [iSup_fin2]

/-- Explicit $2 \times 2$ matrix codomain formula. -/
theorem matrix_fin2_cod {Q : Type v} [CompleteLattice Q] [ModalPrequantale Q] (α β γ δ : Q) :
    (matrixEquivConvFin2 Q).symm (ModalPrequantale.cod (matrixEquivConvFin2 Q !![α, β; γ, δ])) =
      !![ModalPrequantale.cod (α ⊔ γ), ⊥; ⊥, ModalPrequantale.cod (β ⊔ δ)] := by
  ext i j; rw [matrixEquivConvFin2_symm_apply, Conv.cod_def, Conv.convCod_pairGroupoid_apply]
  fin_cases i <;> fin_cases j <;> simp [iSup_fin2]

/-! ### 2. Shuffle Multimonoid and Heaplets -/

/-- Wrapper for words `List α` equipped with shuffle multiplication. -/
@[ext]
structure ShuffleWord (α : Type u) : Type u where
  /-- Wrap a list. -/ ofList ::
  /-- Underlying list. -/ toList : List α
  deriving DecidableEq

/-- Equivalence `ShuffleWord α ≃ List α`. -/
def ShuffleWord.equivList (α : Type u) : ShuffleWord α ≃ List α :=
  ⟨ShuffleWord.toList, ShuffleWord.ofList, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Inductive shuffle relation `WordShuffle u v w`: `w` interleaves `u` and `v`. -/
inductive WordShuffle {α : Type u} : List α → List α → List α → Prop
  | /-- Empty shuffle. -/ nil : WordShuffle [] [] []
  | /-- Left step. -/ left (a : α) {u v w : List α} :
      WordShuffle u v w → WordShuffle (a :: u) v (a :: w)
  | /-- Right step. -/ right (b : α) {u v w : List α} :
      WordShuffle u v w → WordShuffle u (b :: v) (b :: w)

namespace ShuffleWord

private lemma wordShuffle_nil_left {α : Type u} {v w : List α} : WordShuffle [] v w ↔ v = w := by
  refine ⟨fun h ↦ ?_, by
    rintro rfl; induction v with | nil => exact .nil | cons b _ ih => exact .right b ih⟩
  induction v generalizing w with
  | nil => cases h; rfl
  | cons b _ ih => cases h with | right _ h' => exact congrArg (b :: ·) (ih h')

private lemma wordShuffle_nil_right {α : Type u} {u w : List α} : WordShuffle u [] w ↔ u = w := by
  refine ⟨fun h ↦ ?_, by
    rintro rfl; induction u with | nil => exact .nil | cons a _ ih => exact .left a ih⟩
  induction u generalizing w with
  | nil => cases h; rfl
  | cons a _ ih => cases h with | left _ h' => exact congrArg (a :: ·) (ih h')

private lemma wordShuffle_length {α : Type u} {u v w : List α} (h : WordShuffle u v w) :
    w.length = u.length + v.length := by
  induction h with
  | nil => rfl | left _ _ ih => simp [ih]; omega | right _ _ ih => simp [ih]; omega

private lemma wordShuffle_sublist {α : Type u} {u v w : List α} (h : WordShuffle u v w) :
    List.Sublist u w ∧ List.Sublist v w := by
  induction h with
  | nil => exact ⟨.slnil, .slnil⟩ | left _ _ ih => exact ⟨ih.1.cons_cons _, ih.2.cons _⟩
  | right _ _ ih => exact ⟨ih.1.cons _, ih.2.cons_cons _⟩

private lemma wordShuffle_nonempty {α : Type u} (u v : List α) :
    ∃ w : List α, WordShuffle u v w := by
  induction u with
  | nil => exact ⟨v, wordShuffle_nil_left.mpr rfl⟩
  | cons a _ ih => obtain ⟨w, hw⟩ := ih; exact ⟨a :: w, .left a hw⟩

private lemma wordShuffle_assoc_lr {α : Type u} {u v t w z : List α}
    (h₁ : WordShuffle u v t) (h₂ : WordShuffle t w z) :
    ∃ s : List α, WordShuffle v w s ∧ WordShuffle u s z := by
  induction h₂ generalizing u v with
  | nil =>
    have hl := wordShuffle_length h₁; cases u <;> cases v <;> simp at hl; exact ⟨[], .nil, .nil⟩
  | left c _ ih => cases h₁ with
    | left _ huv => obtain ⟨s, hvs, hus⟩ := ih huv; exact ⟨s, hvs, .left c hus⟩
    | right _ huv => obtain ⟨s, hvs, hus⟩ := ih huv; exact ⟨c :: s, .left c hvs, .right c hus⟩
  | right c _ ih => obtain ⟨s, hvs, hus⟩ := ih h₁; exact ⟨c :: s, .right c hvs, .right c hus⟩

private lemma wordShuffle_assoc_rl {α : Type u} {u v w s z : List α}
    (h₁ : WordShuffle v w s) (h₂ : WordShuffle u s z) :
    ∃ t : List α, WordShuffle u v t ∧ WordShuffle t w z := by
  induction h₂ generalizing v w with
  | nil =>
    have hl := wordShuffle_length h₁; cases v <;> cases w <;> simp at hl; exact ⟨[], .nil, .nil⟩
  | left c _ ih => obtain ⟨t, huv, htz⟩ := ih h₁; exact ⟨c :: t, .left c huv, .left c htz⟩
  | right c _ ih => cases h₁ with
    | left _ hvw => obtain ⟨t, huv, htz⟩ := ih hvw; exact ⟨c :: t, .right c huv, .left c htz⟩
    | right _ hvw => obtain ⟨t, huv, htz⟩ := ih hvw; exact ⟨t, huv, .right c htz⟩

/-- Shuffle multimagma on `ShuffleWord α`. -/
instance instMultimagma {α : Type u} : Multimagma (ShuffleWord α) where
  mcomp u v := {w : ShuffleWord α | WordShuffle u.toList v.toList w.toList}

@[simp] lemma mem_mcomp_iff {α : Type u} {u v w : ShuffleWord α} :
    w ∈ mcomp u v ↔ WordShuffle u.toList v.toList w.toList := by rfl

/-- Multisemigroup structure on `ShuffleWord α`. -/
instance instMultisemigroup {α : Type u} : Multisemigroup (ShuffleWord α) where
  mcomp_assoc a b c := by
    ext z; simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_mcomp_iff]
    refine ⟨fun ⟨u, hu, hz⟩ ↦ ?_, fun ⟨v, hv, hz⟩ ↦ ?_⟩
    · obtain ⟨s, hvs, hus⟩ := wordShuffle_assoc_lr hu hz; exact ⟨⟨s⟩, hvs, hus⟩
    · obtain ⟨t, huv, htz⟩ := wordShuffle_assoc_rl hv hz; exact ⟨⟨t⟩, huv, htz⟩

/-- $\ell r$-multimagma structure on `ShuffleWord α` with unit `⟨[]⟩`. -/
instance instLRMultimagma {α : Type u} : LRMultimagma (ShuffleWord α) where
  leftMap _ := ⟨[]⟩
  rightMap _ := ⟨[]⟩
  defined_imp_right_eq_left _ _ _ := rfl
  leftMap_mcomp_self _ := by ext z; simp [ShuffleWord.ext_iff, wordShuffle_nil_left, eq_comm]
  self_mcomp_rightMap _ := by ext z; simp [ShuffleWord.ext_iff, wordShuffle_nil_right, eq_comm]

@[simp] private lemma leftMap_eq {α : Type u} (w : ShuffleWord α) : leftMap w = ⟨[]⟩ := by rfl

/-- $\ell r$-multisemigroup structure on `ShuffleWord α`. -/
instance instLRMultisemigroup {α : Type u} : LRMultisemigroup (ShuffleWord α) := {}

/-- Local $\ell r$-multisemigroup structure on `ShuffleWord α` with unit `⟨[]⟩`. -/
instance instLocalLRMultisemigroup {α : Type u} : LocalLRMultisemigroup (ShuffleWord α) where
  lr_local := isLRLocal_iff.mpr fun u v _ ↦ by
    obtain ⟨w, hw⟩ := wordShuffle_nonempty u.toList v.toList; exact defined_iff.mpr ⟨⟨w⟩, hw⟩

/-- Finite decomposability of `ShuffleWord α`. -/
theorem isFinitelyDecomposable (α : Type u) : IsFinitelyDecomposable (ShuffleWord α) := by
  rw [isFinitelyDecomposable_iff]; intro w
  refine ((List.finite_toSet w.toList.sublists).image ofList |>.prod
    ((List.finite_toSet w.toList.sublists).image ofList)).subset ?_
  rintro ⟨u, v⟩ hu; have hsub := wordShuffle_sublist hu
  exact ⟨⟨u.toList, List.mem_sublists.mpr hsub.1, rfl⟩,
    ⟨v.toList, List.mem_sublists.mpr hsub.2, rfl⟩⟩

/-- Finite $\ell r$-fibres hold for `ShuffleWord α` iff `α` is empty. -/
theorem hasFiniteLRFibres_iff (α : Type u) : HasFiniteLRFibres (ShuffleWord α) ↔ IsEmpty α := by
  rw [Papers.arxiv_2105_00188.hasFiniteLRFibres_iff]
  refine ⟨fun ⟨hL, _⟩ ↦ ⟨fun a ↦ ?_⟩, fun _ ↦ ?_⟩
  · have hinj : Function.Injective (fun n : ℕ ↦ (⟨List.replicate n a⟩ : ShuffleWord α)) :=
      fun _ _ h ↦ by simpa using congrArg (List.length ∘ ShuffleWord.toList) h
    exact (Set.infinite_range_of_injective hinj).mono
      (by rintro _ ⟨_, rfl⟩; exact leftMap_eq _) (hL ⟨[]⟩)
  · have : Finite (ShuffleWord α) := Finite.of_injective toList (fun _ _ h ↦ ShuffleWord.ext h)
    exact ⟨fun _ ↦ Set.toFinite _, fun _ ↦ Set.toFinite _⟩

/-- `ShuffleWord Bool` is not partial. -/
theorem not_isPartialOp_bool : ¬ IsPartialOp (ShuffleWord Bool) := by
  rw [isPartialOp_iff]; intro h
  cases congrArg toList (h ⟨[false]⟩ ⟨[true]⟩ (.left false (.right true .nil))
    (.right true (.left false .nil)))

/-- Domain elements of `Conv (ShuffleWord α) Q` are supported only at `⟨[]⟩`. -/
theorem mem_domElements_conv_iff {α : Type u} {Q : Type v} [CompleteLattice Q]
    [ModalPrequantale Q] (f : Conv (ShuffleWord α) Q) :
    f ∈ domElements (Conv (ShuffleWord α) Q) ↔
      (∀ w : ShuffleWord α, w ≠ ⟨[]⟩ → f w = ⊥) ∧ f ⟨[]⟩ ∈ domElements Q := by
  have hlu : leftUnits (ShuffleWord α) = {⟨[]⟩} := by ext w; simp [mem_leftUnits_iff, eq_comm]
  rw [Conv.mem_domElements_iff, hlu]; simp

private lemma wordShuffle_append {α : Type u} {u₁ v₁ w₁ u₂ v₂ w₂ : List α}
    (h₁ : WordShuffle u₁ v₁ w₁) (h₂ : WordShuffle u₂ v₂ w₂) :
    WordShuffle (u₁ ++ u₂) (v₁ ++ v₂) (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | left a _ ih => exact .left a ih
  | right b _ ih => exact .right b ih

/-- Concatenation $\ell r$-multisemigroup `(ShuffleWord α, ++, ⟨[]⟩, ⟨[]⟩)` used as `lr₀` in
`ShuffleWord.instLocalInterchangeLRMultisemigroup`. -/
@[expose, instance_reducible]
def concatLR {α : Type u} : LRMultisemigroup (ShuffleWord α) where
  mcomp u v := {⟨u.toList ++ v.toList⟩}
  leftMap _ := ⟨[]⟩
  rightMap _ := ⟨[]⟩
  defined_imp_right_eq_left _ _ _ := rfl
  leftMap_mcomp_self _ := by ext z; simp [ShuffleWord.ext_iff, eq_comm]
  self_mcomp_rightMap _ := by ext z; simp [ShuffleWord.ext_iff, eq_comm]
  mcomp_assoc a b c := by
    ext z; simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hu, hz⟩ ↦ ⟨⟨b.toList ++ c.toList⟩, rfl, by
        simpa [hu, List.append_assoc] using hz⟩,
      fun ⟨_, hv, hz⟩ ↦ ⟨⟨a.toList ++ b.toList⟩, rfl, by
        simpa [hv, List.append_assoc] using hz⟩⟩

/-- Local interchange $\ell r$-multisemigroup structure on `ShuffleWord α`, pairing
sequential concatenation `⊙₀` with concurrent shuffle `⊙₁`. -/
instance instLocalInterchangeLRMultisemigroup {α : Type u} :
    LocalInterchangeLRMultisemigroup (ShuffleWord α) where
  lr₀ := concatLR
  lr₁ := instLRMultisemigroup
  interchange_mcomp w x y z u hu := by
    rw [Hyperop.mem_hopSet_iff] at hu ⊢
    rcases hu with ⟨a, ha, b, hb, hab⟩
    have ha' : WordShuffle w.toList x.toList a.toList := ha
    have hb' : WordShuffle y.toList z.toList b.toList := hb
    have hab' : u = ⟨a.toList ++ b.toList⟩ := hab
    subst hab'
    exact ⟨⟨w.toList ++ y.toList⟩, rfl, ⟨x.toList ++ z.toList⟩, rfl, wordShuffle_append ha' hb'⟩
  lr_local₀ := (@isLRLocal_iff (ShuffleWord α) concatLR.toLRMultimagma).mpr fun u v _ ↦
    (@defined_iff (ShuffleWord α) concatLR.toMultimagma u v).mpr ⟨⟨u.toList ++ v.toList⟩, rfl⟩
  lr_local₁ := instLocalLRMultisemigroup.lr_local

end ShuffleWord

/-- Partial functions `A → Option B` modeling separation-logic heaplets. -/
@[ext]
structure Heaplet (A : Type u) (B : Type v) : Type (max u v) where
  /-- Wrap `A → Option B`. -/ ofFun ::
  /-- Underlying map. -/ toFun : A → Option B

namespace Heaplet

/-- Equivalence `Heaplet A B ≃ (A → Option B)`. -/
def equivFun (A : Type u) (B : Type v) : Heaplet A B ≃ (A → Option B) :=
  ⟨toFun, ofFun, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Empty heaplet `ε`. -/
def empty {A : Type u} {B : Type v} : Heaplet A B := ⟨fun _ ↦ none⟩

/-- Disjoint-domain heaplet union on `Heaplet A B`. -/
instance instMultimagma {A : Type u} {B : Type v} : Multimagma (Heaplet A B) where
  mcomp f g :=
    {h : Heaplet A B |
      (∀ a : A, f.toFun a = none ∨ g.toFun a = none) ∧
      ∀ a : A, h.toFun a = (f.toFun a <|> g.toFun a)}

@[simp] lemma mem_mcomp_iff {A : Type u} {B : Type v} {f g h : Heaplet A B} :
    h ∈ mcomp f g ↔ (∀ a : A, f.toFun a = none ∨ g.toFun a = none) ∧
      ∀ a : A, h.toFun a = (f.toFun a <|> g.toFun a) := by rfl

private lemma or_none_right {α : Type*} (o : Option α) : (o <|> none) = o := by cases o <;> rfl
private lemma or_none_left {α : Type*} (o : Option α) : (none <|> o) = o := rfl
private lemma or_assoc' {α : Type*} (x y z : Option α) :
    ((x <|> y) <|> z) = (x <|> (y <|> z)) := by cases x <;> rfl

private lemma opt_or_disj_l {α : Type*} {a b c : Option α}
    (h1 : a = none ∨ b = none) (h2 : (a <|> b) = none ∨ c = none) :
    (b = none ∨ c = none) ∧ (a = none ∨ (b <|> c) = none) := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma opt_or_disj_r {α : Type*} {a b c : Option α}
    (h1 : b = none ∨ c = none) (h2 : a = none ∨ (b <|> c) = none) :
    (a = none ∨ b = none) ∧ ((a <|> b) = none ∨ c = none) := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Multisemigroup structure on `Heaplet A B`. -/
instance instMultisemigroup {A : Type u} {B : Type v} : Multisemigroup (Heaplet A B) where
  mcomp_assoc f g k := by
    ext h; simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_mcomp_iff]
    refine ⟨fun ⟨u, ⟨hfg, hu⟩, huk, hh⟩ ↦ ?_, fun ⟨v, ⟨hgk, hv⟩, hfv, hh⟩ ↦ ?_⟩
    · exact ⟨⟨fun a ↦ g.toFun a <|> k.toFun a⟩,
        ⟨fun a ↦ (opt_or_disj_l (hfg a) (by simpa [hu a] using huk a)).1, fun _ ↦ rfl⟩,
        fun a ↦ (opt_or_disj_l (hfg a) (by simpa [hu a] using huk a)).2,
        fun a ↦ by rw [hh a, hu a, or_assoc']⟩
    · exact ⟨⟨fun a ↦ f.toFun a <|> g.toFun a⟩,
        ⟨fun a ↦ (opt_or_disj_r (hgk a) (by simpa [hv a] using hfv a)).1, fun _ ↦ rfl⟩,
        fun a ↦ (opt_or_disj_r (hgk a) (by simpa [hv a] using hfv a)).2,
        fun a ↦ by rw [hh a, hv a, or_assoc']⟩

/-- $\ell r$-multimagma structure on `Heaplet A B` with unique unit `empty`. -/
instance instLRMultimagma {A : Type u} {B : Type v} : LRMultimagma (Heaplet A B) where
  leftMap _ := empty
  rightMap _ := empty
  defined_imp_right_eq_left _ _ _ := rfl
  leftMap_mcomp_self _ := by ext h; simp [empty, Heaplet.ext_iff, funext_iff, or_none_left]
  self_mcomp_rightMap _ := by ext h; simp [empty, Heaplet.ext_iff, funext_iff, or_none_right]

@[simp] private lemma leftMap_eq {A : Type u} {B : Type v} (f : Heaplet A B) :
    leftMap f = empty := by rfl

/-- $\ell r$-multisemigroup structure on `Heaplet A B` with unique unit `empty`. -/
instance instLRMultisemigroup {A : Type u} {B : Type v} : LRMultisemigroup (Heaplet A B) := {}

/-- Partiality of disjoint heaplet union. -/
theorem isPartialOp (A : Type u) (B : Type v) : IsPartialOp (Heaplet A B) := by
  rw [isPartialOp_iff]; rintro f g _ ⟨_, hh₁⟩ _ ⟨_, hh₂⟩
  exact Heaplet.ext (funext fun a ↦ (hh₁ a).trans (hh₂ a).symm)

/-- Commutativity of disjoint heaplet union (`Hyperop.IsComm`). -/
theorem isComm (A : Type u) (B : Type v) : Hyperop.IsComm (mcomp (X := Heaplet A B)) := by
  rw [Hyperop.isComm_iff]; intro f g; ext h; simp only [mem_mcomp_iff]
  refine ⟨fun ⟨hd, hh⟩ ↦ ⟨fun a ↦ (hd a).symm, fun a ↦ ?_⟩,
    fun ⟨hd, hh⟩ ↦ ⟨fun a ↦ (hd a).symm, fun a ↦ ?_⟩⟩ <;>
    · rw [hh a]; rcases hd a with ha | ha <;> simp [ha, or_none_right, or_none_left]

/-- Failure of $\ell r$-locality for heaplets when `A` and `B` are nonempty. -/
theorem not_isLRLocal {A : Type u} {B : Type v} [Nonempty A] [Nonempty B] :
    ¬ IsLRLocal (Heaplet A B) := by
  rw [isLRLocal_iff]; intro h; obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
  rcases defined_iff.mp (h (x := ⟨fun _ ↦ some b₀⟩) (y := ⟨fun _ ↦ some b₀⟩) rfl)
    with ⟨_, hdisj, _⟩
  rcases hdisj a₀ with hnone | hnone <;> cases hnone

private lemma leftUnits_eq_singleton (A : Type u) (B : Type v) :
    leftUnits (Heaplet A B) = {empty} := by
  ext f; simp [mem_leftUnits_iff, leftMap_eq, eq_comm]

/-- Domain elements of `PowQuantale (Heaplet A B)` are trivial (`{⊥, 1}`). -/
theorem domElements_powQuantale (A : Type u) (B : Type v) :
    domElements (PowQuantale (Heaplet A B)) = {⊥, 1} := by
  ext X; rw [PowQuantale.domElements_eq_subidentities, Set.mem_ofPred_eq, leftUnits_eq_singleton]
  refine ⟨fun hX ↦ ?_, ?_⟩
  · by_cases hmem : empty ∈ X.toSet
    · refine .inr <| PowQuantale.ext ?_
      rw [PowQuantale.toSet_one, leftUnits_eq_singleton]
      exact Set.Subset.antisymm hX (Set.singleton_subset_iff.mpr hmem)
    · refine .inl <| PowQuantale.ext ?_
      rw [PowQuantale.toSet_bot]
      exact Set.eq_empty_of_subset_empty fun x hx ↦
        hmem (Set.mem_singleton_iff.mp (hX hx) ▸ hx)
  · rintro (rfl | rfl)
    · exact Set.empty_subset _
    · rw [PowQuantale.toSet_one, leftUnits_eq_singleton]

/-- Domain elements of `Conv (Heaplet A B) Q` are functions supported only at `empty`. -/
theorem mem_domElements_conv_iff {A : Type u} {B : Type v} {Q : Type w}
    [CompleteLattice Q] [ModalPrequantale Q] (f : Conv (Heaplet A B) Q) :
    f ∈ domElements (Conv (Heaplet A B) Q) ↔
      (∀ h : Heaplet A B, h ≠ empty → f h = ⊥) ∧ f empty ∈ domElements Q := by
  rw [Conv.mem_domElements_iff, leftUnits_eq_singleton]; simp

/-- Failure of `powDom` locality in `PowQuantale (Heaplet A B)` when `A`, `B` are nonempty. -/
theorem powQuantale_powDom_locality_ne {A : Type u} {B : Type v} [Nonempty A] [Nonempty B] :
    let b₀ := Classical.arbitrary B
    let H : PowQuantale (Heaplet A B) := .ofSet {⟨fun _ ↦ some b₀⟩}
    PowQuantale.powDom (H * PowQuantale.powDom H) ≠ PowQuantale.powDom (H * H) := by
  intro b₀ H h; obtain ⟨a₀⟩ := ‹Nonempty A›
  have h1 : PowQuantale.powDom (H * PowQuantale.powDom H) = 1 := by
    apply PowQuantale.ext; ext x
    simp only [PowQuantale.toSet_powDom, PowQuantale.toSet_mul, PowQuantale.toSet_one,
      mem_leftImage_iff, mem_mcompSet_iff, Set.mem_singleton_iff, mem_leftUnits_iff, leftMap_eq, H]
    exact ⟨fun ⟨_, ⟨_, rfl, _, ⟨_, rfl, rfl⟩, _⟩, hx⟩ ↦ hx, fun hx ↦
      ⟨⟨fun _ ↦ some b₀⟩, ⟨⟨fun _ ↦ some b₀⟩, rfl, empty, ⟨⟨fun _ ↦ some b₀⟩, rfl, rfl⟩,
        ⟨fun _ ↦ .inr rfl, fun _ ↦ (or_none_right _).symm⟩⟩, hx⟩⟩
  have h2 : PowQuantale.powDom (H * H) = ⊥ := by
    apply PowQuantale.ext; ext x
    simp only [PowQuantale.toSet_powDom, PowQuantale.toSet_mul, PowQuantale.toSet_bot,
      mem_leftImage_iff, mem_mcompSet_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, H]
    rintro ⟨_, ⟨_, rfl, _, rfl, hdisj, _⟩, _⟩; rcases hdisj a₀ with h | h <;> cases h
  have hmem : empty ∈ (1 : PowQuantale (Heaplet A B)).toSet := mem_leftUnits_iff.mpr rfl
  rw [h1, h2] at h; rwa [h] at hmem

/-- `PowQuantale (Heaplet A B)` admits no `ModalQuantale` extending
`PowQuantale.instUnitalQuantale`. -/
theorem powQuantale_not_modalQuantale {A : Type u} {B : Type v} [Nonempty A] [Nonempty B] :
    ∀ (M : ModalQuantale (PowQuantale (Heaplet A B))),
      M.toUnitalQuantale = PowQuantale.instUnitalQuantale → False := by
  obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
  refine not_modalQuantale_of_singleton_unit (e := empty) (a := ⟨fun _ ↦ some b₀⟩)
    (leftUnits_eq_singleton A B) ?_
  ext z; simp only [mem_mcomp_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hdisj, _⟩; rcases hdisj a₀ with h | h <;> cases h

private lemma heaplet_delta_sq_bot {A : Type u} {B : Type v} {Q : Type w} [CompleteLattice Q]
    [One Q] [NonUnitalPrequantale Q] (a₀ : A) (b₀ : B) :
    let h₀ : Heaplet A B := ⟨fun _ ↦ some b₀⟩
    (Conv.delta h₀ : Conv (Heaplet A B) Q) * Conv.delta h₀ = ⊥ := by
  intro h₀; ext x; rw [Conv.mul_apply, Conv.bot_apply]
  refine le_antisymm (iSup₂_le fun u v ↦ iSup_le fun hx ↦ ?_) bot_le
  by_cases hu : u = h₀
  · subst hu; by_cases hv : v = h₀
    · subst hv; rcases hx with ⟨hd, _⟩; rcases hd a₀ with h | h <;> cases h
    · simp [Conv.delta_apply, Conv.propVal_neg hv]
  · simp [Conv.delta_apply, Conv.propVal_neg hu]

private lemma heaplet_delta_mul_empty_ge {A : Type u} {B : Type v} {Q : Type w}
    [CompleteLattice Q] [UnitalQuantale Q] (b₀ : B) (g : Conv (Heaplet A B) Q) :
    g empty ≤
      ((Conv.delta (⟨fun _ ↦ some b₀⟩ : Heaplet A B) : Conv (Heaplet A B) Q) * g)
        ⟨fun _ ↦ some b₀⟩ := by
  rw [Conv.mul_apply]; refine le_iSup₂_of_le ⟨fun _ ↦ some b₀⟩ empty (le_iSup_of_le
    ⟨fun _ ↦ .inr rfl, fun _ ↦ (or_none_right _).symm⟩ ?_)
  rw [Conv.delta_apply, Conv.propVal_pos rfl, one_mul]

/-- Failure of `dom` locality in `Conv (Heaplet A B) Q` when `A, B` are nonempty and `1 ≠ ⊥`. -/
theorem conv_dom_locality_ne {A : Type u} {B : Type v} {Q : Type w} [Nonempty A] [Nonempty B]
    [CompleteLattice Q] [ModalQuantale Q] (h1 : (1 : Q) ≠ ⊥) :
    let b₀ := Classical.arbitrary B
    let f : Conv (Heaplet A B) Q := Conv.delta ⟨fun _ ↦ some b₀⟩
    ModalPrequantale.dom (f * ModalPrequantale.dom f) ≠ ModalPrequantale.dom (f * f) := by
  intro b₀ f h; obtain ⟨a₀⟩ := ‹Nonempty A›; let h₀ : Heaplet A B := ⟨fun _ ↦ some b₀⟩
  have hf1 : f h₀ = 1 := by dsimp only [f]; rw [Conv.delta_apply, Conv.propVal_pos rfl]
  have hL : ModalPrequantale.dom (f * ModalPrequantale.dom f) empty = 1 := by
    rw [Conv.dom_apply]; refine le_antisymm (iSup₂_le fun _ _ ↦ ModalPrequantale.dom_le_one _) ?_
    refine le_iSup₂_of_le h₀ (leftMap_eq h₀) (ModalPrequantale.dom_one.symm.le.trans <|
      ModalPrequantale.dom_mono <| (le_trans ?_ (heaplet_delta_mul_empty_ge b₀ _)))
    rw [Conv.dom_apply]
    exact le_iSup₂_of_le h₀ (leftMap_eq h₀) (by rw [hf1, ModalPrequantale.dom_one])
  have hR : ModalPrequantale.dom (f * f) empty = ⊥ := by
    rw [heaplet_delta_sq_bot (Q := Q) a₀ b₀, ModalPrequantale.dom_bot, Conv.bot_apply]
  exact h1 (by rw [← hL, h, hR])

/-- `Conv (Heaplet A B) Q` admits no `ModalQuantale` extending `Conv.instUnitalQuantale`
when `A, B` are nonempty and `(1 : Q) ≠ ⊥`. -/
theorem conv_not_modalQuantale {A : Type u} {B : Type v} {Q : Type w} [Nonempty A] [Nonempty B]
    [CompleteLattice Q] [UnitalQuantale Q] (h1 : (1 : Q) ≠ ⊥) :
    ∀ (M : ModalQuantale (Conv (Heaplet A B) Q)),
      M.toUnitalQuantale = Conv.instUnitalQuantale → False := by
  intro M hU; obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
  let h₀ : Heaplet A B := ⟨fun _ ↦ some b₀⟩; let f : Conv (Heaplet A B) Q := Conv.delta h₀
  have hf1 : f h₀ = 1 := by dsimp only [f]; rw [Conv.delta_apply, Conv.propVal_pos rfl]
  have hmul : ∀ u v : Conv (Heaplet A B) Q,
      @HMul.hMul _ _ _ (@instHMul _ M.toModalPrequantale.toMul) u v = u * v :=
    fun u v ↦ congrArg (fun U : UnitalQuantale (Conv (Heaplet A B) Q) ↦ U.toMul.mul u v) hU
  have hone : @OfNat.ofNat (Conv (Heaplet A B) Q) 1
      (@One.toOfNat1 _ M.toModalPrequantale.toOne) = 1 :=
    congrArg (fun U : UnitalQuantale (Conv (Heaplet A B) Q) ↦ U.toOne.one) hU
  have hdf_ne : @ModalPrequantale.dom _ _ M.toModalPrequantale f empty ≠ ⊥ := fun hempty ↦ by
    have hle1 := @ModalPrequantale.dom_le_one _ _ M.toModalPrequantale f; rw [hone] at hle1
    have hdbot : @ModalPrequantale.dom _ _ M.toModalPrequantale f = ⊥ := by
      ext x; rw [Conv.bot_apply]; by_cases hx : x = empty
      · exact hx ▸ hempty
      · refine le_antisymm ((hle1 x).trans ?_) bot_le
        rw [Conv.one_apply, Conv.propVal_neg (by rw [leftUnits_eq_singleton]; exact hx)]
    have hle := @ModalPrequantale.le_dom_mul _ _ M.toModalPrequantale f
    rw [hdbot, hmul, NonUnitalPrequantale.bot_mul] at hle
    exact h1 (le_bot_iff.mp (hf1 ▸ hle h₀))
  have hloc := @ModalQuantale.dom_locality _ _ M f f
  change @ModalPrequantale.dom _ _ M.toModalPrequantale
      (@HMul.hMul _ _ _ (@instHMul _ M.toModalPrequantale.toMul) f
        (@ModalPrequantale.dom _ _ M.toModalPrequantale f)) =
    @ModalPrequantale.dom _ _ M.toModalPrequantale
      (@HMul.hMul _ _ _ (@instHMul _ M.toModalPrequantale.toMul) f f) at hloc
  rw [hmul, hmul, heaplet_delta_sq_bot (Q := Q) a₀ b₀,
    @ModalPrequantale.dom_bot _ _ M.toModalPrequantale] at hloc
  have hle_mul := @ModalPrequantale.le_dom_mul _ _ M.toModalPrequantale
    (f * @ModalPrequantale.dom _ _ M.toModalPrequantale f)
  rw [hloc, hmul, NonUnitalPrequantale.bot_mul] at hle_mul
  exact hdf_ne (le_bot_iff.mp ((heaplet_delta_mul_empty_ge b₀ _).trans (hle_mul h₀)))

end Heaplet

/-! ### 3. Section 11 Modal Examples and Probabilistic Domain -/

section RelationalKripke

open ModalPrequantale

/-- Subidentity relation in `PowQuantale (X × X)` encoding a predicate `P : Set X`. -/
def diagRel {X : Type u} (P : Set X) : PowQuantale (X × X) :=
  PowQuantale.ofSet {p : X × X | p.1 = p.2 ∧ p.1 ∈ P}

@[simp] lemma mem_diagRel_iff {X : Type u} {P : Set X} {p : X × X} :
    p ∈ diagRel P ↔ p.1 = p.2 ∧ p.1 ∈ P := by rfl

lemma diagRel_mem_domElements {X : Type u} (P : Set X) :
    diagRel P ∈ domElements (PowQuantale (X × X)) := by
  rw [PowQuantale.domElements_eq_subidentities]
  rintro ⟨a, b⟩ ⟨hab, _⟩; dsimp at hab; subst hab; exact mem_leftUnits_iff.mpr rfl

/-- Kripke forward diamond `|R⟩ P = {a | ∃ b, (a, b) ∈ R ∧ b ∈ P}` on `PowQuantale (X × X)`. -/
theorem fdia_diagRel {X : Type u} (R : PowQuantale (X × X)) (P : Set X) :
    fdia R (diagRel P) = diagRel {a : X | ∃ b : X, (a, b) ∈ R ∧ b ∈ P} := by
  apply PowQuantale.ext; ext ⟨a, c⟩
  simp only [fdia_apply, PowQuantale.dom_apply, PowQuantale.toSet_powDom, PowQuantale.toSet_mul,
    mem_pairGroupoid_leftImage_iff, mem_pairGroupoid_mcompSet_iff, PowQuantale.mem_toSet,
    mem_diagRel_iff]
  exact ⟨fun ⟨hac, _, y, hy, _, hp⟩ ↦ ⟨hac, y, hy, hp⟩,
    fun ⟨hac, b, hy, hb⟩ ↦ ⟨hac, b, b, hy, rfl, hb⟩⟩

/-- Kripke backward diamond `⟨R| P = {b | ∃ a, (a, b) ∈ R ∧ a ∈ P}` on `PowQuantale (X × X)`. -/
theorem bdia_diagRel {X : Type u} (R : PowQuantale (X × X)) (P : Set X) :
    bdia R (diagRel P) = diagRel {b : X | ∃ a : X, (a, b) ∈ R ∧ a ∈ P} := by
  apply PowQuantale.ext; ext ⟨b, c⟩
  simp only [bdia_apply, PowQuantale.cod_apply, PowQuantale.toSet_powCod, PowQuantale.toSet_mul,
    mem_pairGroupoid_rightImage_iff, mem_pairGroupoid_mcompSet_iff, PowQuantale.mem_toSet,
    mem_diagRel_iff]
  exact ⟨fun ⟨hbc, a, y, ⟨hay, ha⟩, hyb⟩ ↦ ⟨hbc, a, hay ▸ hyb, ha⟩,
    fun ⟨hbc, a, hx, ha⟩ ↦ ⟨hbc, a, a, ⟨rfl, ha⟩, hx⟩⟩

private lemma eq_diagRel_of_domElements {X : Type u} {S : PowQuantale (X × X)} {P : Set X}
    (hdom : S ∈ domElements (PowQuantale (X × X)))
    (hsub : ∀ x : X, diagRel {x} ≤ S ↔ x ∈ P) : S = diagRel P := by
  apply PowQuantale.ext; ext ⟨a, c⟩; refine ⟨fun hac ↦ ?_, fun ⟨hac, hP⟩ ↦ ?_⟩
  · have ha := pair_eq_of_mem_leftUnits
      ((PowQuantale.domElements_eq_subidentities (X := X × X) ▸ hdom) hac)
    refine ⟨ha, (hsub a).mp (PowQuantale.le_iff.mpr fun ⟨u, v⟩ hp ↦ ?_)⟩
    rcases mem_diagRel_iff.mp hp with ⟨huv, hu⟩
    dsimp at huv hu; subst huv; rw [Set.mem_singleton_iff.mp hu]; exact ha ▸ hac
  · dsimp at hac; subst hac
    exact PowQuantale.le_iff.mp ((hsub a).mpr hP) (mem_diagRel_iff.mpr ⟨rfl, rfl⟩)

/-- Kripke backward box `|R] P = {a | ∀ b, (a, b) ∈ R → b ∈ P}` on `PowQuantale (X × X)`. -/
theorem bbox_diagRel {X : Type u} (R : PowQuantale (X × X)) (P : Set X) :
    bbox R (diagRel P) = diagRel {a : X | ∀ b : X, (a, b) ∈ R → b ∈ P} := by
  refine eq_diagRel_of_domElements (bbox_mem_domElements R (diagRel P)) fun x ↦ ?_
  rw [← bdia_le_iff_le_bbox (diagRel_mem_domElements {x}), bdia_diagRel, PowQuantale.le_iff]
  exact ⟨fun h b hxb ↦ (mem_diagRel_iff.mp (h (a := (b, b))
      (mem_diagRel_iff.mpr ⟨rfl, x, hxb, rfl⟩))).2,
    fun h ⟨u, _⟩ hp ↦ let ⟨huv, _, hy, hyx⟩ := mem_diagRel_iff.mp hp
      mem_diagRel_iff.mpr ⟨huv, h u (Set.mem_singleton_iff.mp hyx ▸ hy)⟩⟩

/-- Kripke forward box `[R| P = {b | ∀ a, (a, b) ∈ R → a ∈ P}` on `PowQuantale (X × X)`. -/
theorem fbox_diagRel {X : Type u} (R : PowQuantale (X × X)) (P : Set X) :
    fbox R (diagRel P) = diagRel {b : X | ∀ a : X, (a, b) ∈ R → a ∈ P} := by
  refine eq_diagRel_of_domElements (fbox_mem_domElements R (diagRel P)) fun y ↦ ?_
  rw [← fdia_le_iff_le_fbox (diagRel_mem_domElements {y}), fdia_diagRel, PowQuantale.le_iff]
  exact ⟨fun h a hay ↦ (mem_diagRel_iff.mp (h (a := (a, a))
      (mem_diagRel_iff.mpr ⟨rfl, y, hay, rfl⟩))).2,
    fun h ⟨u, _⟩ hp ↦ let ⟨huv, _, hx, hxy⟩ := mem_diagRel_iff.mp hp
      mem_diagRel_iff.mpr ⟨huv, h u (Set.mem_singleton_iff.mp hxy ▸ hx)⟩⟩

end RelationalKripke

section WeightedRelations

open ModalPrequantale

/-- Diagonal convolution element `⨆ c, δ_{(c, c)}^{v c}` in `Conv (X × X) Q`. -/
noncomputable def diagConv {X : Type u} {Q : Type v} [Bot Q] (v : X → Q) : Conv (X × X) Q :=
  Conv.ofFun fun p ↦ have := Classical.propDecidable (p.1 = p.2); if p.1 = p.2 then v p.1 else ⊥

@[simp] lemma diagConv_apply_self {X : Type u} {Q : Type v} [Bot Q] (v : X → Q) (c : X) :
    diagConv v (c, c) = v c := by simp [diagConv]

lemma diagConv_apply_of_ne {X : Type u} {Q : Type v} [Bot Q] (v : X → Q) {a b : X} (h : a ≠ b) :
    diagConv v (a, b) = ⊥ := by simp [diagConv, h]

private lemma matrix_fin2_diag {Q : Type v} [Bot Q] (b₁₁ b₂₂ : Q) :
    matrixEquivConvFin2 Q !![b₁₁, ⊥; ⊥, b₂₂] = diagConv ![b₁₁, b₂₂] := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [diagConv]

/-- Pointwise weighted-relation forward diamond on `Conv (X × X) Q`. -/
theorem conv_pairGroupoid_fdia_diagConv {X : Type u} {Q : Type v} [CompleteLattice Q]
    [ModalPrequantale Q] (f : Conv (X × X) Q) (v : X → Q) (a b : X) :
    fdia f (diagConv v) (a, b) =
      (have := Classical.propDecidable (a = b)
       if a = b then ⨆ c : X, fdia (f (a, c)) (v c) else ⊥) := by
  rw [Conv.fdia_apply]; by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; apply le_antisymm
    · refine iSup₂_le fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ↦ iSup_le fun hmem ↦ ?_
      rcases mem_leftImage_iff.mp hmem with ⟨_, hr, hl⟩
      obtain ⟨hpq, hr'⟩ := pair_mem_mcomp_iff.mp hr; dsimp only at hpq
      rw [hr', pair_leftMap_eq] at hl; have hpa : p₁ = a := congrArg Prod.fst hl
      by_cases hq : q₁ = q₂
      · rw [hpa, hpq, hq, diagConv_apply_self]; exact le_iSup (fun c ↦ fdia (f (a, c)) (v c)) q₂
      · rw [diagConv_apply_of_ne v hq, fdia_bot]; exact bot_le
    · refine iSup_le fun c ↦ le_iSup₂_of_le (a, c) (c, c) (le_iSup_of_le
        (mem_leftImage_iff.mpr ⟨(a, c), pair_mem_mcomp_iff.mpr ⟨rfl, rfl⟩,
          pair_leftMap_eq (a, c)⟩) (by rw [diagConv_apply_self]))
  · simp only [hab, ↓reduceIte, iSup_eq_bot]; rintro p q hmem
    rcases mem_leftImage_iff.mp hmem with ⟨_, _, hl⟩
    exact False.elim (hab (fst_eq_snd_of_leftMap_eq hl))

/-- Explicit $2 \times 2$ matrix forward diamond formula in `Conv (Fin 2 × Fin 2) Q`. -/
theorem matrix_fin2_fdia {Q : Type v} [CompleteLattice Q] [ModalPrequantale Q]
    (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₂₂ : Q) :
    (matrixEquivConvFin2 Q).symm (fdia (matrixEquivConvFin2 Q !![a₁₁, a₁₂; a₂₁, a₂₂])
        (matrixEquivConvFin2 Q !![b₁₁, ⊥; ⊥, b₂₂])) =
      !![fdia a₁₁ b₁₁ ⊔ fdia a₁₂ b₂₂, ⊥; ⊥, fdia a₂₁ b₁₁ ⊔ fdia a₂₂ b₂₂] := by
  rw [matrix_fin2_diag]; ext i j
  rw [matrixEquivConvFin2_symm_apply, conv_pairGroupoid_fdia_diagConv]
  fin_cases i <;> fin_cases j <;> simp [iSup_fin2]

end WeightedRelations

section ProbabilisticDomain

/-- Every idempotent subidentity in `ProbUnitQuantale` is `⊥` (`0`) or `1`. -/
theorem probUnit_eq_bot_or_one_of_mul_self {d : ProbUnitQuantale}
    (_hd1 : d ≤ 1) (hdd : d * d = d) : d = ⊥ ∨ d = 1 := by
  have hx : (d.toUnitInterval : ℝ) * (d.toUnitInterval : ℝ) = (d.toUnitInterval : ℝ) :=
    congrArg (fun z : ProbUnitQuantale ↦ (z.toUnitInterval : ℝ)) hdd
  rcases mul_eq_zero.mp (by linarith :
      (d.toUnitInterval : ℝ) * ((d.toUnitInterval : ℝ) - 1) = 0) with h0 | h1
  · exact .inl <| ProbUnitQuantale.ext
      (by rw [ProbUnitQuantale.toUnitInterval_bot]; exact Subtype.ext h0)
  · exact .inr <| ProbUnitQuantale.ext (by
      rw [ProbUnitQuantale.toUnitInterval_one]
      exact Subtype.ext (by change (d.toUnitInterval : ℝ) = 1; linarith))

/-- Under any `ModalPrequantale ProbUnitQuantale` sharing multiplication and unit with
`ProbUnitQuantale.instUnitalQuantale`, `domElements ProbUnitQuantale = {⊥, 1}`. -/
theorem probUnit_domElements_eq (M : ModalPrequantale ProbUnitQuantale)
    (hP : M.toPrequantale = ProbUnitQuantale.instUnitalQuantale.toPrequantale) :
    @domElements ProbUnitQuantale _ M = {⊥, 1} := by
  have hmul : ∀ a b : ProbUnitQuantale, @HMul.hMul _ _ _ (@instHMul _ M.toMul) a b = a * b :=
    fun a b ↦ congrArg (fun P : Prequantale ProbUnitQuantale ↦ P.toMul.mul a b) hP
  have hone : @OfNat.ofNat ProbUnitQuantale 1 (@One.toOfNat1 _ M.toOne) = 1 :=
    congrArg (fun P : Prequantale ProbUnitQuantale ↦ P.toOne.one) hP
  ext d; refine ⟨fun hd ↦ ?_, ?_⟩
  · have hdd : d * d = d := by
      have hms := @ModalPrequantale.dom_mul_self _ _ M d
      rw [(@mem_domElements_iff _ _ M d).mp hd] at hms; rwa [hmul] at hms
    have hd1 : d ≤ 1 := by
      have hle := @ModalPrequantale.dom_le_one _ _ M d
      rw [(@mem_domElements_iff _ _ M d).mp hd] at hle; rwa [hone] at hle
    exact probUnit_eq_bot_or_one_of_mul_self hd1 hdd
  · rintro (rfl | rfl)
    · exact (@mem_domElements_iff _ _ M ⊥).mpr (@ModalPrequantale.dom_bot _ _ M)
    · rw [@mem_domElements_iff _ _ M]; refine le_antisymm ?_ ?_
      · have hle := @ModalPrequantale.dom_le_one _ _ M 1; rwa [hone] at hle
      · have hdm := @ModalPrequantale.le_dom_mul _ _ M 1
        rw [hmul] at hdm; exact hdm.trans_eq (ProbUnitQuantale.ext (by simp))

/-- Pointwise liberal forward-diamond formula `libDom (f * diagConv v)` on `Conv (X × X) Q`. -/
theorem libDom_pairGroupoid_mul_diagConv {X : Type u} {Q : Type v} [CompleteLattice Q]
    [Prequantale Q] (f : Conv (X × X) Q) (v : X → Q) (a b : X) :
    libDom (f * diagConv v) (a, b) =
      (have := Classical.propDecidable (a = b)
       if a = b then ⨆ c : X, f (a, c) * v c else ⊥) := by
  rw [libDom_apply]; by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; apply le_antisymm
    · refine iSup₂_le fun ⟨p₁, p₂⟩ hp ↦ ?_
      rw [pair_leftMap_eq] at hp; have hp1 : p₁ = a := congrArg Prod.fst hp
      rw [Conv.mul_apply]; refine iSup₂_le fun ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ ↦ iSup_le fun hmem ↦ ?_
      obtain ⟨hyz, hpy⟩ := pair_mem_mcomp_iff.mp hmem; dsimp only at hyz
      have hya : y₁ = a := (congrArg Prod.fst hpy).symm.trans hp1
      by_cases hz : z₁ = z₂
      · rw [hya, hyz, hz, diagConv_apply_self]; exact le_iSup (fun c ↦ f (a, c) * v c) z₂
      · rw [diagConv_apply_of_ne v hz, NonUnitalPrequantale.mul_bot]; exact bot_le
    · refine iSup_le fun c ↦ le_iSup₂_of_le (a, c) (pair_leftMap_eq (a, c)) ?_
      rw [Conv.mul_apply]; exact le_iSup₂_of_le (a, c) (c, c)
        (le_iSup_of_le (pair_mem_mcomp_iff.mpr ⟨rfl, rfl⟩) (by rw [diagConv_apply_self]))
  · simp only [hab, ↓reduceIte, iSup_eq_bot]
    exact fun p hp ↦ False.elim (hab (fst_eq_snd_of_leftMap_eq hp))

/-- Liberal $2 \times 2$ matrix forward diamond on `Conv (Fin 2 × Fin 2) ProbUnitQuantale`. -/
theorem matrix_fin2_libDom_probUnit (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₂₂ : ProbUnitQuantale) :
    (matrixEquivConvFin2 ProbUnitQuantale).symm
        (libDom (matrixEquivConvFin2 ProbUnitQuantale !![a₁₁, a₁₂; a₂₁, a₂₂] *
          matrixEquivConvFin2 ProbUnitQuantale !![b₁₁, ⊥; ⊥, b₂₂])) =
      !![a₁₁ * b₁₁ ⊔ a₁₂ * b₂₂, ⊥; ⊥, a₂₁ * b₁₁ ⊔ a₂₂ * b₂₂] := by
  rw [matrix_fin2_diag]; ext i j
  rw [matrixEquivConvFin2_symm_apply, libDom_pairGroupoid_mul_diagConv]
  fin_cases i <;> fin_cases j <;> simp [iSup_fin2]

end ProbabilisticDomain

end Papers.arxiv_2105_00188

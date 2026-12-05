module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Richard J. Nowakowski,
   Carlos P. Santos, "Impartial games with entailing moves", arXiv:2101.11699 (v1),
   https://arxiv.org/abs/2101.11699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.RelClasses

/-!
# Affine Literal Forms, Outcome Diamond, and Disjunctive Sum

Formalization of the foundational literal-form syntax, outcome evaluation, conjugation, and
disjunctive sum of Section 2 ("Affine literal forms and order") of Urban Larsson,
Richard J. Nowakowski, and Carlos P. Santos, *Impartial games with entailing moves*,
arXiv:2101.11699 (v1), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.11699».AffineForm`: short affine literal forms $\mathbb{Np}^\infty$
  recursively generated from `posInf` ($\infty$) and `negInf` ($\overline{\infty}$) via finite
  nonempty option sets `leftOptions` and `rightOptions` on `AffineForm.mk`, structural induction
  `AffineForm.inductionOn`, `rank`, `birthday`, `IsOption`, `StrictFollower`, and `Follower`.
- `Papers.«arxiv-2101.11699».Outcome`: the four-element outcome diamond
  $\{\mathscr{L}, \mathscr{N}, \mathscr{P}, \mathscr{R}\}$, role-reversal `Outcome.swap`, and
  `AffineForm.outcome`.
- `Papers.«arxiv-2101.11699».AffineForm.conj`: conjugate $\overline{G}$ switching Left and
  Right roles.
- `Papers.«arxiv-2101.11699».AffineForm.Addable`, `add?`, and `instAdd`: partial disjunctive
  sum (undefined on $\infty + \overline{\infty}$) and totalized commutative disjunctive sum
  satisfying Axiom 1, associativity on finite forms, and `outcome_add_zeroForm`.

## Source correspondence

- Section 2 (`sec:formsorder`), Axiom 1 (`axiom`), and Definition 9 (`def:conjugate`) of
  `arXiv:2101.11699v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_11699

/-! ### Ordered syntax trees and short affine literal forms (`AffineForm`, $\mathbb{Np}^\infty$) -/

/-- Ordered rose-tree representation of raw affine literal forms. -/
inductive RawAffineForm : Type
  | posInf : RawAffineForm
  | negInf : RawAffineForm
  | node : List RawAffineForm → List RawAffineForm → RawAffineForm

/-- Prefix-free natural-number word encoding of `RawAffineForm`. -/
def RawAffineForm.encode : RawAffineForm → List ℕ
  | .posInf => [0]
  | .negInf => [1]
  | .node L R =>
    2 :: L.length :: R.length ::
      (L.foldr (fun x acc => x.encode ++ acc) (R.foldr (fun y acc => y.encode ++ acc) []))

private def RawAffineForm.size : RawAffineForm → ℕ
  | .posInf | .negInf => 1
  | .node L R =>
    1 + L.foldr (fun x acc => x.size + acc) 0 + R.foldr (fun y acc => y.size + acc) 0

private lemma RawAffineForm.foldr_encode_append (A : List RawAffineForm) (u s : List ℕ) :
    A.foldr (fun x acc => x.encode ++ acc) u ++ s =
      A.foldr (fun x acc => x.encode ++ acc) (u ++ s) := by
  induction A with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, List.append_assoc, ih]

private lemma RawAffineForm.mem_size_lt_left {x : RawAffineForm} :
    ∀ {L : List RawAffineForm}, x ∈ L → x.size < 1 + L.foldr (fun z acc => z.size + acc) 0
  | [], h => nomatch h
  | _ :: _, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · simp only [List.foldr_cons]; omega
    · have := RawAffineForm.mem_size_lt_left hmem; simp only [List.foldr_cons]; omega

private lemma RawAffineForm.encode_prefix_inj :
    ∀ (n : ℕ) {a b : RawAffineForm} {s t : List ℕ},
      a.size ≤ n → a.encode ++ s = b.encode ++ t → a = b ∧ s = t := by
  intro n; induction n with
  | zero => intro a _ _ _ ha _; cases a <;> simp [RawAffineForm.size] at ha
  | succ n ih =>
    intro a b s t ha heq
    cases a with
    | posInf =>
      cases b with
      | posInf =>
        simp only [RawAffineForm.encode, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at heq
        exact ⟨rfl, heq⟩
      | negInf | node _ _ => simp [RawAffineForm.encode] at heq
    | negInf =>
      cases b with
      | negInf =>
        simp only [RawAffineForm.encode, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at heq
        exact ⟨rfl, heq⟩
      | posInf | node _ _ => simp [RawAffineForm.encode] at heq
    | node L₁ R₁ =>
      cases b with
      | posInf | negInf => simp [RawAffineForm.encode] at heq
      | node L₂ R₂ =>
        simp only [RawAffineForm.encode, List.cons_append, List.cons.injEq] at heq
        obtain ⟨_, hlenL, hlenR, hrest⟩ := heq
        have hlist : ∀ (A B : List RawAffineForm) (u v : List ℕ),
            (∀ x ∈ A, x.size ≤ n) → A.length = B.length →
            A.foldr (fun x acc => x.encode ++ acc) u =
              B.foldr (fun y acc => y.encode ++ acc) v → A = B ∧ u = v := by
          intro A; induction A with
          | nil =>
            intro B _ _ _ hl hf
            cases B with | nil => exact ⟨rfl, hf⟩ | cons _ _ => cases hl
          | cons x xs ihA =>
            intro B u v hsz hl hf; cases B with
            | nil => cases hl
            | cons y ys =>
              simp only [List.foldr_cons] at hf
              obtain ⟨rfl, ht⟩ := ih (hsz x List.mem_cons_self) hf
              obtain ⟨rfl, huv⟩ := ihA ys u v
                (fun z hz => hsz z (List.mem_cons_of_mem x hz)) (Nat.succ.inj hl) ht
              exact ⟨rfl, huv⟩
        have hszL : ∀ x ∈ L₁, x.size ≤ n := fun x hx => by
          have := RawAffineForm.mem_size_lt_left hx; simp only [RawAffineForm.size] at ha; omega
        have hszR : ∀ x ∈ R₁, x.size ≤ n := fun x hx => by
          have := RawAffineForm.mem_size_lt_left hx; simp only [RawAffineForm.size] at ha; omega
        rw [RawAffineForm.foldr_encode_append L₁ _ s,
          RawAffineForm.foldr_encode_append L₂ _ t] at hrest
        obtain ⟨rfl, hrestR⟩ := hlist L₁ L₂ _ _ hszL hlenL hrest
        rw [RawAffineForm.foldr_encode_append R₁ [] s,
          RawAffineForm.foldr_encode_append R₂ [] t, List.nil_append, List.nil_append] at hrestR
        obtain ⟨rfl, rfl⟩ := hlist R₁ R₂ s t hszR hlenR hrestR
        exact ⟨rfl, rfl⟩

theorem RawAffineForm.encode_injective : Function.Injective RawAffineForm.encode := fun a b h =>
  (RawAffineForm.encode_prefix_inj a.size le_rfl (s := []) (t := []) (by simpa using h)).1

instance : LinearOrder RawAffineForm where
  le a b := a.encode ≤ b.encode
  lt a b := a.encode < b.encode
  le_refl a := le_refl a.encode
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := RawAffineForm.encode_injective (le_antisymm h₁ h₂)
  le_total a b := le_total a.encode b.encode
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  toDecidableLE a b := inferInstanceAs (Decidable (a.encode ≤ b.encode))
  toDecidableLT a b := inferInstanceAs (Decidable (a.encode < b.encode))
  toDecidableEq a b := decidable_of_iff (a.encode = b.encode) RawAffineForm.encode_injective.eq_iff

/-- Canonical normal-form predicate on raw affine syntax trees. -/
inductive RawAffineForm.IsCanonical : RawAffineForm → Prop
  | posInf : IsCanonical .posInf
  | negInf : IsCanonical .negInf
  | node {L R : List RawAffineForm}
      (hL_ne : L ≠ []) (hR_ne : R ≠ []) (hL_sort : L.SortedLT) (hR_sort : R.SortedLT)
      (hL_can : ∀ x ∈ L, IsCanonical x) (hR_can : ∀ y ∈ R, IsCanonical y) :
      IsCanonical (.node L R)

private lemma RawAffineForm.IsCanonical.node_left {L R : List RawAffineForm}
    (h : RawAffineForm.IsCanonical (.node L R)) :
    L ≠ [] ∧ L.SortedLT ∧ ∀ x ∈ L, x.IsCanonical := by
  cases h with | node hL_ne _ hL_sort _ hL_can _ => exact ⟨hL_ne, hL_sort, hL_can⟩

private lemma RawAffineForm.IsCanonical.node_right {L R : List RawAffineForm}
    (h : RawAffineForm.IsCanonical (.node L R)) :
    R ≠ [] ∧ R.SortedLT ∧ ∀ y ∈ R, y.IsCanonical := by
  cases h with | node _ hR_ne _ hR_sort _ hR_can => exact ⟨hR_ne, hR_sort, hR_can⟩

private def RawAffineForm.height : RawAffineForm → ℕ
  | .posInf | .negInf => 0
  | .node L R =>
    1 + max (L.foldr (fun x acc => max x.height acc) 0)
      (R.foldr (fun y acc => max y.height acc) 0)

/-- Short literal forms of affine normal play ($\mathbb{Np}^\infty$), generated recursively from
`posInf` ($\infty$) and `negInf` ($\overline{\infty}$) by nonempty finite option sets. -/
structure AffineForm : Type where
  private ofRaw ::
  /-- Underlying canonical rose tree. -/
  raw : RawAffineForm
  /-- Proof that `raw` is in canonical sorted normal form. -/
  isCanonical : raw.IsCanonical

namespace AffineForm

@[ext] theorem ext {G H : AffineForm} (h : G.raw = H.raw) : G = H := by
  cases G; cases H; cases h; rfl

theorem raw_injective : Function.Injective AffineForm.raw := fun _ _ => ext

instance : LinearOrder AffineForm where
  le a b := a.raw ≤ b.raw
  lt a b := a.raw < b.raw
  le_refl a := le_refl a.raw
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  le_total a b := le_total a.raw b.raw
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  toDecidableLE a b := inferInstanceAs (Decidable (a.raw ≤ b.raw))
  toDecidableLT a b := inferInstanceAs (Decidable (a.raw < b.raw))
  toDecidableEq a b := decidable_of_iff (a.raw = b.raw) raw_injective.eq_iff

/-- The positive terminating game $\infty$, an immediate win for Left. -/
def posInf : AffineForm := ⟨.posInf, .posInf⟩
/-- The negative terminating game $\overline{\infty}$, an immediate win for Right. -/
def negInf : AffineForm := ⟨.negInf, .negInf⟩
instance : Inhabited AffineForm := ⟨posInf⟩

private def rawSort (S : Finset AffineForm) : List RawAffineForm :=
  (S.image AffineForm.raw).sort (· ≤ ·)

private lemma mem_rawSort {S : Finset AffineForm} {r : RawAffineForm} :
    r ∈ rawSort S ↔ ∃ g ∈ S, g.raw = r := by rw [rawSort, Finset.mem_sort, Finset.mem_image]

private lemma rawSort_ne_nil {S : Finset AffineForm} (hS : S.Nonempty) : rawSort S ≠ [] := by
  obtain ⟨g, hg⟩ := hS; intro hnil
  exact List.not_mem_nil (hnil ▸ mem_rawSort.mpr ⟨g, hg, rfl⟩)

private lemma rawSort_isCanonical {S : Finset AffineForm} {r : RawAffineForm}
    (hr : r ∈ rawSort S) : r.IsCanonical := by
  obtain ⟨g, _, rfl⟩ := mem_rawSort.mp hr; exact g.isCanonical

/-- Construct a finite affine literal form $\{L \mid R\}$ from nonempty finite option sets. -/
def mk (L R : Finset AffineForm) (hL : L.Nonempty) (hR : R.Nonempty) : AffineForm :=
  ⟨.node (rawSort L) (rawSort R),
    .node (rawSort_ne_nil hL) (rawSort_ne_nil hR) (Finset.sortedLT_sort _) (Finset.sortedLT_sort _)
      (fun _ hx => rawSort_isCanonical hx) (fun _ hy => rawSort_isCanonical hy)⟩

private def listToFinset :
    (L : List RawAffineForm) → (∀ x ∈ L, x.IsCanonical) → Finset AffineForm
  | [], _ => ∅
  | x :: xs, h =>
    insert (⟨x, h x List.mem_cons_self⟩ : AffineForm)
      (listToFinset xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

private lemma mem_listToFinset {L : List RawAffineForm} {h : ∀ x ∈ L, x.IsCanonical}
    {g : AffineForm} : g ∈ listToFinset L h ↔ g.raw ∈ L := by
  induction L with
  | nil => simp [listToFinset]
  | cons _ _ ih =>
    rw [listToFinset, Finset.mem_insert, ih, List.mem_cons]
    exact or_congr AffineForm.ext_iff Iff.rfl

private lemma listToFinset_nonempty {L : List RawAffineForm} (hne : L ≠ [])
    (h : ∀ x ∈ L, x.IsCanonical) : (listToFinset L h).Nonempty := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons x _ => exact ⟨⟨x, h x List.mem_cons_self⟩, by simp [listToFinset]⟩

private lemma listToFinset_rawSort (S : Finset AffineForm)
    (h : ∀ x ∈ rawSort S, x.IsCanonical) : listToFinset (rawSort S) h = S := by
  ext g; rw [mem_listToFinset, mem_rawSort]
  exact ⟨fun ⟨g', hg', heq⟩ => ext heq.symm ▸ hg', fun hg => ⟨g, hg, rfl⟩⟩

private lemma rawSort_listToFinset {L : List RawAffineForm} (hsort : L.SortedLT)
    (hcan : ∀ x ∈ L, x.IsCanonical) : rawSort (listToFinset L hcan) = L := by
  have heq : (listToFinset L hcan).image AffineForm.raw = L.toFinset := by
    ext r; rw [Finset.mem_image, List.mem_toFinset]; simp only [mem_listToFinset]
    exact ⟨fun ⟨g, hg, heq⟩ => heq ▸ hg, fun hr => ⟨⟨r, hcan r hr⟩, hr, rfl⟩⟩
  unfold rawSort; rw [heq]
  exact (List.toFinset_sort (· ≤ ·) hsort.pairwise.nodup).mpr hsort.sortedLE.pairwise

/-- The finite set of Left options $G^{\mathcal{L}}$ of an affine literal form $G$. -/
def leftOptions (G : AffineForm) : Finset AffineForm :=
  match G with
  | ⟨.posInf, _⟩ | ⟨.negInf, _⟩ => ∅
  | ⟨.node L _, h⟩ => listToFinset L h.node_left.2.2

/-- The finite set of Right options $G^{\mathcal{R}}$ of an affine literal form $G$. -/
def rightOptions (G : AffineForm) : Finset AffineForm :=
  match G with
  | ⟨.posInf, _⟩ | ⟨.negInf, _⟩ => ∅
  | ⟨.node _ R, h⟩ => listToFinset R h.node_right.2.2

@[simp, grind =] theorem leftOptions_posInf : leftOptions posInf = ∅ := by rfl
@[simp, grind =] theorem rightOptions_posInf : rightOptions posInf = ∅ := by rfl
@[simp, grind =] theorem leftOptions_negInf : leftOptions negInf = ∅ := by rfl
@[simp, grind =] theorem rightOptions_negInf : rightOptions negInf = ∅ := by rfl
@[simp, grind =] theorem leftOptions_mk (L R : Finset AffineForm)
    (hL : L.Nonempty) (hR : R.Nonempty) : leftOptions (mk L R hL hR) = L := by
  simp only [mk, leftOptions, listToFinset_rawSort]
@[simp, grind =] theorem rightOptions_mk (L R : Finset AffineForm)
    (hL : L.Nonempty) (hR : R.Nonempty) : rightOptions (mk L R hL hR) = R := by
  simp only [mk, rightOptions, listToFinset_rawSort]

theorem mk_eq_mk {L₁ R₁ L₂ R₂ : Finset AffineForm}
    {hL₁ : L₁.Nonempty} {hR₁ : R₁.Nonempty} {hL₂ : L₂.Nonempty} {hR₂ : R₂.Nonempty} :
    mk L₁ R₁ hL₁ hR₁ = mk L₂ R₂ hL₂ hR₂ ↔ L₁ = L₂ ∧ R₁ = R₂ :=
  ⟨fun h => ⟨by simpa using congrArg leftOptions h, by simpa using congrArg rightOptions h⟩,
   fun ⟨h₁, h₂⟩ => by subst h₁; subst h₂; rfl⟩

@[simp] theorem posInf_ne_negInf : posInf ≠ negInf := fun h => by cases congrArg raw h
@[simp] theorem negInf_ne_posInf : negInf ≠ posInf := posInf_ne_negInf.symm
@[simp] theorem mk_ne_posInf (L R : Finset AffineForm) (hL : L.Nonempty) (hR : R.Nonempty) :
    mk L R hL hR ≠ posInf := fun h => by cases congrArg raw h
@[simp] theorem mk_ne_negInf (L R : Finset AffineForm) (hL : L.Nonempty) (hR : R.Nonempty) :
    mk L R hL hR ≠ negInf := fun h => by cases congrArg raw h
@[simp] theorem posInf_ne_mk (L R : Finset AffineForm) (hL : L.Nonempty) (hR : R.Nonempty) :
    posInf ≠ mk L R hL hR := (mk_ne_posInf L R hL hR).symm
@[simp] theorem negInf_ne_mk (L R : Finset AffineForm) (hL : L.Nonempty) (hR : R.Nonempty) :
    negInf ≠ mk L R hL hR := (mk_ne_negInf L R hL hR).symm

/-- A literal form is finite if it belongs to $\mathbb{Np}^\infty \setminus \{\infty,
\overline{\infty}\}$. -/
@[expose] def IsFiniteForm (G : AffineForm) : Prop := G ≠ posInf ∧ G ≠ negInf
theorem isFiniteForm_def (G : AffineForm) : G.IsFiniteForm ↔ G ≠ posInf ∧ G ≠ negInf := Iff.rfl
instance (G : AffineForm) : Decidable G.IsFiniteForm :=
  inferInstanceAs (Decidable (G ≠ posInf ∧ G ≠ negInf))

@[simp] theorem not_isFiniteForm_posInf : ¬ posInf.IsFiniteForm := by simp [IsFiniteForm]
@[simp] theorem not_isFiniteForm_negInf : ¬ negInf.IsFiniteForm := by simp [IsFiniteForm]
@[simp] theorem isFiniteForm_mk (L R : Finset AffineForm) (hL : L.Nonempty) (hR : R.Nonempty) :
    (mk L R hL hR).IsFiniteForm := ⟨mk_ne_posInf L R hL hR, mk_ne_negInf L R hL hR⟩

theorem isFiniteForm_iff_exists_mk {G : AffineForm} :
    G.IsFiniteForm ↔ ∃ (L R : Finset AffineForm) (hL : L.Nonempty) (hR : R.Nonempty),
      G = mk L R hL hR := by
  refine ⟨fun ⟨hne₁, hne₂⟩ => ?_, fun ⟨L, R, hL, hR, hG⟩ => hG ▸ isFiniteForm_mk L R hL hR⟩
  rcases G with ⟨r, hr⟩; cases r with
  | posInf => exact (hne₁ rfl).elim
  | negInf => exact (hne₂ rfl).elim
  | node L R =>
    refine ⟨listToFinset L hr.node_left.2.2, listToFinset R hr.node_right.2.2,
      listToFinset_nonempty hr.node_left.1 hr.node_left.2.2,
      listToFinset_nonempty hr.node_right.1 hr.node_right.2.2, ?_⟩
    apply ext; simp only [mk]
    rw [rawSort_listToFinset hr.node_left.2.1 hr.node_left.2.2,
      rawSort_listToFinset hr.node_right.2.1 hr.node_right.2.2]

@[simp] theorem leftOptions_nonempty_iff {G : AffineForm} :
    G.leftOptions.Nonempty ↔ G.IsFiniteForm := by
  refine ⟨fun hne => ⟨?_, ?_⟩, fun hfin => ?_⟩
  · rintro rfl; simp at hne
  · rintro rfl; simp at hne
  · obtain ⟨L, R, hL, hR, rfl⟩ := isFiniteForm_iff_exists_mk.mp hfin; simpa using hL

@[simp] theorem rightOptions_nonempty_iff {G : AffineForm} :
    G.rightOptions.Nonempty ↔ G.IsFiniteForm := by
  refine ⟨fun hne => ⟨?_, ?_⟩, fun hfin => ?_⟩
  · rintro rfl; simp at hne
  · rintro rfl; simp at hne
  · obtain ⟨L, R, hL, hR, rfl⟩ := isFiniteForm_iff_exists_mk.mp hfin; simpa using hR

@[simp] theorem leftOptions_eq_empty_iff {G : AffineForm} :
    G.leftOptions = ∅ ↔ G = posInf ∨ G = negInf := by
  rw [← Finset.not_nonempty_iff_eq_empty, leftOptions_nonempty_iff, IsFiniteForm]; tauto
@[simp] theorem rightOptions_eq_empty_iff {G : AffineForm} :
    G.rightOptions = ∅ ↔ G = posInf ∨ G = negInf := by
  rw [← Finset.not_nonempty_iff_eq_empty, rightOptions_nonempty_iff, IsFiniteForm]; tauto

theorem mk_leftOptions_rightOptions {G : AffineForm} (hG : G.IsFiniteForm) :
    mk G.leftOptions G.rightOptions
      (leftOptions_nonempty_iff.mpr hG) (rightOptions_nonempty_iff.mpr hG) = G := by
  obtain ⟨L, R, hL, hR, rfl⟩ := isFiniteForm_iff_exists_mk.mp hG; simp

/-- Tree height `rank` of an affine literal form: `0` on infinities, `1 + max ...` on nodes. -/
def rank (G : AffineForm) : ℕ := G.raw.height

private lemma foldr_height_eq_sup_listToFinset :
    ∀ (L : List RawAffineForm) (hcan : ∀ x ∈ L, x.IsCanonical),
      L.foldr (fun x acc => max x.height acc) 0 = (listToFinset L hcan).sup rank
  | [], _ => rfl
  | x :: xs, hcan => by
    simp only [List.foldr_cons, listToFinset, Finset.sup_insert]
    rw [foldr_height_eq_sup_listToFinset xs (fun y hy => hcan y (List.mem_cons_of_mem x hy))]; rfl

@[simp, grind =] theorem rank_posInf : posInf.rank = 0 := by
  simp [rank, posInf, RawAffineForm.height]
@[simp, grind =] theorem rank_negInf : negInf.rank = 0 := by
  simp [rank, negInf, RawAffineForm.height]
@[simp, grind =] theorem rank_mk (L R : Finset AffineForm) (hL : L.Nonempty) (hR : R.Nonempty) :
    (mk L R hL hR).rank = 1 + max (L.sup rank) (R.sup rank) := by
  simp only [rank, mk, RawAffineForm.height]
  rw [foldr_height_eq_sup_listToFinset (rawSort L) (fun _ hx => rawSort_isCanonical hx),
    foldr_height_eq_sup_listToFinset (rawSort R) (fun _ hy => rawSort_isCanonical hy),
    listToFinset_rawSort, listToFinset_rawSort]

theorem rank_pos_iff {G : AffineForm} : 0 < G.rank ↔ G.IsFiniteForm := by
  refine ⟨fun hpos => ⟨?_, ?_⟩, fun hfin => ?_⟩
  · rintro rfl; simp at hpos
  · rintro rfl; simp at hpos
  · obtain ⟨L, R, hL, hR, rfl⟩ := isFiniteForm_iff_exists_mk.mp hfin; rw [rank_mk]; omega

theorem rank_eq_zero_iff {G : AffineForm} : G.rank = 0 ↔ G = posInf ∨ G = negInf := by
  refine ⟨fun h0 => ?_, fun h => by rcases h with rfl | rfl <;> simp⟩
  by_contra h; push Not at h; have hpos : 0 < G.rank := rank_pos_iff.mpr h; omega

theorem rank_lt_of_mem_leftOptions {G G' : AffineForm} (h : G' ∈ G.leftOptions) :
    G'.rank < G.rank := by
  obtain ⟨L, R, hL, hR, rfl⟩ := isFiniteForm_iff_exists_mk.mp (leftOptions_nonempty_iff.mp ⟨G', h⟩)
  rw [leftOptions_mk] at h; rw [rank_mk]; have := Finset.le_sup (f := rank) h; omega

theorem rank_lt_of_mem_rightOptions {G G' : AffineForm} (h : G' ∈ G.rightOptions) :
    G'.rank < G.rank := by
  obtain ⟨L, R, hL, hR, rfl⟩ :=
    isFiniteForm_iff_exists_mk.mp (rightOptions_nonempty_iff.mp ⟨G', h⟩)
  rw [rightOptions_mk] at h; rw [rank_mk]; have := Finset.le_sup (f := rank) h; omega

/-- Structural recursion principle on `AffineForm`. -/
def recOnForm {motive : AffineForm → Sort*} (G : AffineForm)
    (posInf : motive posInf) (negInf : motive negInf)
    (mk : ∀ (L R : Finset AffineForm) (hL : L.Nonempty) (hR : R.Nonempty),
      (∀ x ∈ L, motive x) → (∀ y ∈ R, motive y) → motive (mk L R hL hR)) : motive G :=
  if hpos : G = AffineForm.posInf then hpos ▸ posInf
  else if hneg : G = AffineForm.negInf then hneg ▸ negInf
  else by
    have hfin : G.IsFiniteForm := ⟨hpos, hneg⟩
    have ihL : ∀ x ∈ G.leftOptions, motive x := fun x hx =>
      have : x.rank < G.rank := rank_lt_of_mem_leftOptions hx
      recOnForm x posInf negInf mk
    have ihR : ∀ y ∈ G.rightOptions, motive y := fun y hy =>
      have : y.rank < G.rank := rank_lt_of_mem_rightOptions hy
      recOnForm y posInf negInf mk
    exact mk_leftOptions_rightOptions hfin ▸
      mk G.leftOptions G.rightOptions (leftOptions_nonempty_iff.mpr hfin)
        (rightOptions_nonempty_iff.mpr hfin) ihL ihR
termination_by G.rank

/-- Structural induction principle on `AffineForm` with cases `posInf`, `negInf`, and `mk`. -/
theorem inductionOn {motive : AffineForm → Prop} (G : AffineForm)
    (posInf : motive posInf) (negInf : motive negInf)
    (mk : ∀ (L R : Finset AffineForm) (hL : L.Nonempty) (hR : R.Nonempty),
      (∀ x ∈ L, motive x) → (∀ y ∈ R, motive y) → motive (mk L R hL hR)) : motive G :=
  recOnForm G posInf negInf mk

/-- Birthday $b(G)$ of an affine literal form: day-0 forms have birthday `0`. -/
def birthday (G : AffineForm) : ℕ := G.rank - 1
theorem birthday_def (G : AffineForm) : G.birthday = G.rank - 1 := by rfl
@[simp, grind =] theorem birthday_posInf : posInf.birthday = 0 := by simp [birthday]
@[simp, grind =] theorem birthday_negInf : negInf.birthday = 0 := by simp [birthday]

theorem rank_eq_birthday_add_one {G : AffineForm} (hG : G.IsFiniteForm) :
    G.rank = G.birthday + 1 := by have hpos := rank_pos_iff.mpr hG; rw [birthday]; omega

theorem birthday_lt_of_mem_leftOptions {G G' : AffineForm}
    (hG' : G'.IsFiniteForm) (h : G' ∈ G.leftOptions) : G'.birthday < G.birthday := by
  have hlt := rank_lt_of_mem_leftOptions h
  rw [rank_eq_birthday_add_one hG',
    rank_eq_birthday_add_one (leftOptions_nonempty_iff.mp ⟨G', h⟩)] at hlt; omega

theorem birthday_lt_of_mem_rightOptions {G G' : AffineForm}
    (hG' : G'.IsFiniteForm) (h : G' ∈ G.rightOptions) : G'.birthday < G.birthday := by
  have hlt := rank_lt_of_mem_rightOptions h
  rw [rank_eq_birthday_add_one hG',
    rank_eq_birthday_add_one (rightOptions_nonempty_iff.mp ⟨G', h⟩)] at hlt; omega

/-- Single-option constructor $\{a \mid b\}$ for affine literal forms. -/
def mkPair (a b : AffineForm) : AffineForm :=
  mk {a} {b} (Finset.singleton_nonempty a) (Finset.singleton_nonempty b)

theorem mkPair_def (a b : AffineForm) :
    mkPair a b = mk {a} {b} (Finset.singleton_nonempty a) (Finset.singleton_nonempty b) := by rfl
@[simp, grind =] theorem leftOptions_mkPair (a b : AffineForm) : (mkPair a b).leftOptions = {a} :=
  leftOptions_mk _ _ _ _
@[simp, grind =] theorem rightOptions_mkPair (a b : AffineForm) : (mkPair a b).rightOptions = {b} :=
  rightOptions_mk _ _ _ _
@[simp] theorem isFiniteForm_mkPair (a b : AffineForm) : (mkPair a b).IsFiniteForm :=
  isFiniteForm_mk _ _ _ _
@[simp] theorem mkPair_eq_mkPair {a₁ b₁ a₂ b₂ : AffineForm} :
    mkPair a₁ b₁ = mkPair a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by simp [mkPair, mk_eq_mk]

/-- The affine zero form $0 = \{\overline{\infty} \mid \infty\}$. -/
def zeroForm : AffineForm := mkPair negInf posInf
/-- The moon form $\pm\infty = \{\infty \mid \overline{\infty}\}$. -/
def moonForm : AffineForm := mkPair posInf negInf
/-- The star form $* = \{0 \mid 0\}$. -/
def starForm : AffineForm := mkPair zeroForm zeroForm
/-- The form $1 = \{0 \mid \infty\}$. -/
def oneForm : AffineForm := mkPair zeroForm posInf
/-- The form $-1 = \{\overline{\infty} \mid 0\}$. -/
def negOneForm : AffineForm := mkPair negInf zeroForm

/-- Canonical nonnegative integer forms $n$: $0 = \{\overline{\infty}\mid\infty\}$ and
$n + 1 = \{n \mid \infty\}$. -/
def natForm : ℕ → AffineForm
  | 0 => zeroForm
  | n + 1 => mkPair (natForm n) posInf

@[simp, grind =] theorem natForm_zero : natForm 0 = zeroForm := by rfl
@[simp, grind =]
theorem natForm_succ (n : ℕ) : natForm (n + 1) = mkPair (natForm n) posInf := by rfl
@[simp] theorem isFiniteForm_zeroForm : zeroForm.IsFiniteForm := isFiniteForm_mkPair _ _
@[simp] theorem isFiniteForm_moonForm : moonForm.IsFiniteForm := isFiniteForm_mkPair _ _
@[simp] theorem isFiniteForm_starForm : starForm.IsFiniteForm := isFiniteForm_mkPair _ _
@[simp] theorem isFiniteForm_oneForm : oneForm.IsFiniteForm := isFiniteForm_mkPair _ _
@[simp] theorem isFiniteForm_negOneForm : negOneForm.IsFiniteForm := isFiniteForm_mkPair _ _
@[simp] theorem isFiniteForm_natForm (n : ℕ) : (natForm n).IsFiniteForm := by
  cases n <;> simp [natForm]
@[simp, grind =] theorem birthday_zeroForm : zeroForm.birthday = 0 := by
  simp [birthday, zeroForm, mkPair]
@[simp, grind =] theorem birthday_moonForm : moonForm.birthday = 0 := by
  simp [birthday, moonForm, mkPair]
@[simp, grind =] theorem birthday_starForm : starForm.birthday = 1 := by
  simp [birthday, starForm, zeroForm, mkPair]
@[simp, grind =] theorem birthday_oneForm : oneForm.birthday = 1 := by
  simp [birthday, oneForm, zeroForm, mkPair]
@[simp, grind =] theorem birthday_negOneForm : negOneForm.birthday = 1 := by
  simp [birthday, negOneForm, zeroForm, mkPair]

/-! ### Immediate options and followers -/

/-- `IsOption x y` holds when `x` is an immediate Left or Right option of `y`. -/
@[expose] def IsOption (x y : AffineForm) : Prop := x ∈ y.leftOptions ∨ x ∈ y.rightOptions
theorem isOption_def (x y : AffineForm) :
    IsOption x y ↔ x ∈ y.leftOptions ∨ x ∈ y.rightOptions := Iff.rfl

@[simp] theorem not_isOption_posInf (x : AffineForm) : ¬ IsOption x posInf := by simp [IsOption]
@[simp] theorem not_isOption_negInf (x : AffineForm) : ¬ IsOption x negInf := by simp [IsOption]
@[simp, grind =] theorem isOption_mk_iff {x : AffineForm} {L R : Finset AffineForm}
    {hL : L.Nonempty} {hR : R.Nonempty} :
    IsOption x (mk L R hL hR) ↔ x ∈ L ∨ x ∈ R := by simp [IsOption]

theorem IsOption.rank_lt {x y : AffineForm} (h : IsOption x y) : x.rank < y.rank :=
  h.elim rank_lt_of_mem_leftOptions rank_lt_of_mem_rightOptions
theorem IsOption.birthday_lt {x y : AffineForm} (hx : x.IsFiniteForm) (h : IsOption x y) :
    x.birthday < y.birthday :=
  h.elim (birthday_lt_of_mem_leftOptions hx) (birthday_lt_of_mem_rightOptions hx)
theorem wellFounded_isOption : WellFounded IsOption :=
  Subrelation.wf (fun {_ _} h => h.rank_lt) (measure rank).wf

/-- Strict follower relation (one or more option steps). -/
abbrev StrictFollower : AffineForm → AffineForm → Prop := Relation.TransGen IsOption
/-- Reflexive-transitive follower relation (zero or more option steps). -/
abbrev Follower : AffineForm → AffineForm → Prop := Relation.ReflTransGen IsOption

theorem rank_lt_of_strictFollower {x y : AffineForm} (h : StrictFollower x y) :
    x.rank < y.rank := by
  induction h with | single h₁ => exact h₁.rank_lt | tail _ h₂ ih => exact lt_trans ih h₂.rank_lt

theorem birthday_lt_of_strictFollower {x y : AffineForm}
    (hx : x.IsFiniteForm) (h : StrictFollower x y) : x.birthday < y.birthday := by
  have hlt := rank_lt_of_strictFollower h
  have hy : y.IsFiniteForm := rank_pos_iff.mp (lt_trans (rank_pos_iff.mpr hx) hlt)
  rw [rank_eq_birthday_add_one hx, rank_eq_birthday_add_one hy] at hlt; omega

theorem rank_le_of_follower {x y : AffineForm} (h : Follower x y) : x.rank ≤ y.rank :=
  (Relation.reflTransGen_iff_eq_or_transGen.mp h).elim (fun h => h ▸ le_rfl)
    (fun hst => le_of_lt (rank_lt_of_strictFollower hst))

theorem birthday_le_of_follower {x y : AffineForm} (h : Follower x y) :
    x.birthday ≤ y.birthday := by have hle := rank_le_of_follower h; rw [birthday, birthday]; omega

@[simp] theorem follower_posInf_iff {x : AffineForm} : Follower x posInf ↔ x = posInf := by
  refine ⟨fun h => ?_, fun h => h ▸ Relation.ReflTransGen.refl⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | hst
  · rfl
  · cases hst with
    | single h₁ => exact (not_isOption_posInf _ h₁).elim
    | tail _ h₂ => exact (not_isOption_posInf _ h₂).elim

@[simp] theorem follower_negInf_iff {x : AffineForm} : Follower x negInf ↔ x = negInf := by
  refine ⟨fun h => ?_, fun h => h ▸ Relation.ReflTransGen.refl⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | hst
  · rfl
  · cases hst with
    | single h₁ => exact (not_isOption_negInf _ h₁).elim
    | tail _ h₂ => exact (not_isOption_negInf _ h₂).elim

theorem follower_mk_iff {x : AffineForm} {L R : Finset AffineForm}
    {hL : L.Nonempty} {hR : R.Nonempty} :
    Follower x (mk L R hL hR) ↔
      x = mk L R hL hR ∨ (∃ y ∈ L, Follower x y) ∨ (∃ y ∈ R, Follower x y) := by
  constructor
  · intro h
    rcases (Relation.ReflTransGen.cases_tail_iff IsOption x (mk L R hL hR)).mp h with
      rfl | ⟨y, hxy, hy⟩
    · exact .inl rfl
    · exact (isOption_mk_iff.mp hy).elim
        (fun hyL => .inr (.inl ⟨y, hyL, hxy⟩)) (fun hyR => .inr (.inr ⟨y, hyR, hxy⟩))
  · rintro (rfl | ⟨y, hyL, hxy⟩ | ⟨y, hyR, hxy⟩)
    · exact Relation.ReflTransGen.refl
    · exact hxy.tail (isOption_mk_iff.mpr (.inl hyL))
    · exact hxy.tail (isOption_mk_iff.mpr (.inr hyR))

/-- Computable finite set of all followers of `G` (including `G` itself). -/
def followersFinset (G : AffineForm) : Finset AffineForm :=
  insert G
    ((G.leftOptions.attach.biUnion fun ⟨x, hx⟩ =>
        have : x.rank < G.rank := rank_lt_of_mem_leftOptions hx
        followersFinset x) ∪
      (G.rightOptions.attach.biUnion fun ⟨y, hy⟩ =>
        have : y.rank < G.rank := rank_lt_of_mem_rightOptions hy
        followersFinset y))
termination_by G.rank

@[simp] theorem mem_followersFinset {F G : AffineForm} :
    F ∈ G.followersFinset ↔ Follower F G := by
  induction G using AffineForm.inductionOn with
  | posInf => rw [followersFinset]; simp
  | negInf => rw [followersFinset]; simp
  | mk L R hL hR ihL ihR =>
    rw [followersFinset, follower_mk_iff]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Subtype.exists, leftOptions_mk, rightOptions_mk]
    exact or_congr Iff.rfl (or_congr
      ⟨fun ⟨a, ha, hFa⟩ => ⟨a, ha, (ihL a ha).mp hFa⟩,
       fun ⟨a, ha, hFa⟩ => ⟨a, ha, (ihL a ha).mpr hFa⟩⟩
      ⟨fun ⟨b, hb, hFb⟩ => ⟨b, hb, (ihR b hb).mp hFb⟩,
       fun ⟨b, hb, hFb⟩ => ⟨b, hb, (ihR b hb).mpr hFb⟩⟩)

theorem finite_setOf_follower (G : AffineForm) : {F : AffineForm | Follower F G}.Finite :=
  (G.followersFinset.finite_toSet).subset fun _ hF =>
    Finset.mem_coe.mpr (mem_followersFinset.mpr hF)

end AffineForm

/-! ### Outcome diamond (`Outcome`) -/

/-- The four perfect-play outcome classes of affine normal play:
`left` ($\mathscr{L}$), `next` ($\mathscr{N}$), `previous` ($\mathscr{P}$), and
`right` ($\mathscr{R}$). -/
inductive Outcome : Type
  | left : Outcome
  | next : Outcome
  | previous : Outcome
  | right : Outcome
  deriving DecidableEq

namespace Outcome

instance : Fintype Outcome where
  elems := {.left, .next, .previous, .right}
  complete x := by cases x <;> simp

/-- Whether Left has a winning strategy playing first in an outcome class. -/
@[expose] def leftWinsFirst : Outcome → Bool
  | .left | .next => true
  | .previous | .right => false

/-- Whether Left has a winning strategy playing second in an outcome class. -/
@[expose] def leftWinsSecond : Outcome → Bool
  | .left | .previous => true
  | .next | .right => false

/-- Construct an `Outcome` from `(leftWinsFirst, leftWinsSecond) : Bool × Bool`. -/
@[expose] def ofWins : Bool → Bool → Outcome
  | true, true => .left
  | true, false => .next
  | false, true => .previous
  | false, false => .right

@[simp, grind =] theorem leftWinsFirst_left : Outcome.left.leftWinsFirst = true := by rfl
@[simp, grind =] theorem leftWinsFirst_next : Outcome.next.leftWinsFirst = true := by rfl
@[simp, grind =] theorem leftWinsFirst_previous : Outcome.previous.leftWinsFirst = false := by rfl
@[simp, grind =] theorem leftWinsFirst_right : Outcome.right.leftWinsFirst = false := by rfl
@[simp, grind =] theorem leftWinsSecond_left : Outcome.left.leftWinsSecond = true := by rfl
@[simp, grind =] theorem leftWinsSecond_next : Outcome.next.leftWinsSecond = false := by rfl
@[simp, grind =] theorem leftWinsSecond_previous : Outcome.previous.leftWinsSecond = true := by rfl
@[simp, grind =] theorem leftWinsSecond_right : Outcome.right.leftWinsSecond = false := by rfl
@[simp, grind =] theorem ofWins_true_true : ofWins true true = .left := by rfl
@[simp, grind =] theorem ofWins_true_false : ofWins true false = .next := by rfl
@[simp, grind =] theorem ofWins_false_true : ofWins false true = .previous := by rfl
@[simp, grind =] theorem ofWins_false_false : ofWins false false = .right := by rfl
@[simp, grind =] theorem ofWins_leftWins (o : Outcome) :
    ofWins o.leftWinsFirst o.leftWinsSecond = o := by cases o <;> rfl
@[simp, grind =] theorem leftWinsFirst_ofWins (b₁ b₂ : Bool) :
    (ofWins b₁ b₂).leftWinsFirst = b₁ := by cases b₁ <;> cases b₂ <;> rfl
@[simp, grind =] theorem leftWinsSecond_ofWins (b₁ b₂ : Bool) :
    (ofWins b₁ b₂).leftWinsSecond = b₂ := by cases b₁ <;> cases b₂ <;> rfl

/-- Role-reversal involution on outcomes, swapping `left` and `right`. -/
@[expose] def swap : Outcome → Outcome
  | .left => .right
  | .next => .next
  | .previous => .previous
  | .right => .left

@[simp, grind =] theorem swap_left : Outcome.left.swap = .right := by rfl
@[simp, grind =] theorem swap_next : Outcome.next.swap = .next := by rfl
@[simp, grind =] theorem swap_previous : Outcome.previous.swap = .previous := by rfl
@[simp, grind =] theorem swap_right : Outcome.right.swap = .left := by rfl
@[simp, grind =] theorem swap_swap (o : Outcome) : o.swap.swap = o := by cases o <;> rfl
@[simp, grind =] theorem leftWinsFirst_swap (o : Outcome) :
    o.swap.leftWinsFirst = !o.leftWinsSecond := by cases o <;> rfl
@[simp, grind =] theorem leftWinsSecond_swap (o : Outcome) :
    o.swap.leftWinsSecond = !o.leftWinsFirst := by cases o <;> rfl

instance : PartialOrder Outcome where
  le o₁ o₂ := o₁.leftWinsFirst ≤ o₂.leftWinsFirst ∧ o₁.leftWinsSecond ≤ o₂.leftWinsSecond
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩
  le_antisymm o₁ o₂ h₁ h₂ := by
    have hf := le_antisymm h₁.1 h₂.1; have hs := le_antisymm h₁.2 h₂.2
    calc
      o₁ = ofWins o₁.leftWinsFirst o₁.leftWinsSecond := (ofWins_leftWins o₁).symm
      _ = ofWins o₂.leftWinsFirst o₂.leftWinsSecond := by rw [hf, hs]
      _ = o₂ := ofWins_leftWins o₂

instance : DecidableLE Outcome := fun o₁ o₂ =>
  inferInstanceAs (Decidable (o₁.leftWinsFirst ≤ o₂.leftWinsFirst ∧
    o₁.leftWinsSecond ≤ o₂.leftWinsSecond))
instance : DecidableLT Outcome := fun o₁ o₂ => decidableLTOfDecidableLE o₁ o₂

instance : BoundedOrder Outcome where
  top := .left
  le_top o := by cases o <;> decide
  bot := .right
  bot_le o := by cases o <;> decide

@[simp] theorem top_eq_left : (⊤ : Outcome) = .left := by rfl
@[simp] theorem bot_eq_right : (⊥ : Outcome) = .right := by rfl

theorem le_iff_wins {o₁ o₂ : Outcome} :
    o₁ ≤ o₂ ↔
      (o₁.leftWinsFirst = true → o₂.leftWinsFirst = true) ∧
      (o₁.leftWinsSecond = true → o₂.leftWinsSecond = true) := by
  cases o₁ <;> cases o₂ <;> decide

/-- Explicit order isomorphism between the outcome diamond `Outcome` and `Bool × Bool`. -/
def orderIsoBoolProd : Outcome ≃o Bool × Bool where
  toFun o := (o.leftWinsFirst, o.leftWinsSecond)
  invFun p := ofWins p.1 p.2
  left_inv := ofWins_leftWins
  right_inv p := by cases p with | mk b₁ b₂ => simp
  map_rel_iff' := Iff.rfl

@[simp] theorem not_next_le_previous : ¬ (Outcome.next ≤ .previous) := by decide
@[simp] theorem not_previous_le_next : ¬ (Outcome.previous ≤ .next) := by decide
theorem previous_le_iff {o : Outcome} :
    Outcome.previous ≤ o ↔ o = .left ∨ o = .previous := by cases o <;> decide
theorem previous_le_iff_leftWinsSecond {o : Outcome} :
    Outcome.previous ≤ o ↔ o.leftWinsSecond = true := by cases o <;> decide
theorem le_previous_iff {o : Outcome} :
    o ≤ Outcome.previous ↔ o = .right ∨ o = .previous := by cases o <;> decide
theorem le_previous_iff_leftWinsFirst {o : Outcome} :
    o ≤ Outcome.previous ↔ o.leftWinsFirst = false := by cases o <;> decide
@[simp] theorem swap_le_swap_iff {o₁ o₂ : Outcome} : o₁.swap ≤ o₂.swap ↔ o₂ ≤ o₁ := by
  cases o₁ <;> cases o₂ <;> decide

end Outcome

namespace AffineForm

/-! ### Outcome evaluation and conjugation on `AffineForm` -/

/-- Mutual evaluation of `(leftWinsFirst G, leftWinsSecond G)` under perfect play. -/
def evalWins (G : AffineForm) : Bool × Bool :=
  if G = posInf then (true, true)
  else if G = negInf then (false, false)
  else
    (G.leftOptions.attach.sup fun ⟨x, hx⟩ =>
       have : x.rank < G.rank := rank_lt_of_mem_leftOptions hx
       (evalWins x).2,
     G.rightOptions.attach.inf fun ⟨y, hy⟩ =>
       have : y.rank < G.rank := rank_lt_of_mem_rightOptions hy
       (evalWins y).1)
termination_by G.rank

/-- Whether Left has a winning strategy playing first in `G`. -/
def leftWinsFirst (G : AffineForm) : Bool := (evalWins G).1
/-- Whether Left has a winning strategy playing second in `G`. -/
def leftWinsSecond (G : AffineForm) : Bool := (evalWins G).2
/-- Perfect-play outcome $o(G) \in \{\mathscr{L}, \mathscr{N}, \mathscr{P}, \mathscr{R}\}$. -/
def outcome (G : AffineForm) : Outcome := Outcome.ofWins G.leftWinsFirst G.leftWinsSecond

@[simp, grind =] theorem leftWinsFirst_posInf : posInf.leftWinsFirst = true := by
  unfold leftWinsFirst; rw [evalWins]; simp
@[simp, grind =] theorem leftWinsSecond_posInf : posInf.leftWinsSecond = true := by
  unfold leftWinsSecond; rw [evalWins]; simp
@[simp, grind =] theorem leftWinsFirst_negInf : negInf.leftWinsFirst = false := by
  unfold leftWinsFirst; rw [evalWins]; simp
@[simp, grind =] theorem leftWinsSecond_negInf : negInf.leftWinsSecond = false := by
  unfold leftWinsSecond; rw [evalWins]; simp
@[simp, grind =] theorem outcome_posInf : posInf.outcome = .left := by simp [outcome]
@[simp, grind =] theorem outcome_negInf : negInf.outcome = .right := by simp [outcome]
@[simp, grind =] theorem outcome_leftWinsFirst (G : AffineForm) :
    G.outcome.leftWinsFirst = G.leftWinsFirst := by simp [outcome]
@[simp, grind =] theorem outcome_leftWinsSecond (G : AffineForm) :
    G.outcome.leftWinsSecond = G.leftWinsSecond := by simp [outcome]

private lemma finset_sup_bool_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ x ∈ s, f x = true := by
  cases h : s.sup f with
  | false =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro x hx hfx; have hle := Finset.le_sup (f := f) hx; rw [hfx, h] at hle
    exact absurd hle (by decide)
  | true =>
    simp only [true_iff]; by_contra! hall
    have hle : s.sup f ≤ false := Finset.sup_le fun x hx => by
      cases hfx : f x with | false => exact le_rfl | true => exact (hall x hx hfx).elim
    rw [h] at hle; exact absurd hle (by decide)

private lemma finset_inf_bool_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.inf f = true ↔ ∀ x ∈ s, f x = true := by
  cases h : s.inf f with
  | true =>
    simp only [true_iff]; intro x hx
    have hle := Finset.inf_le (f := f) hx; rw [h] at hle; exact eq_top_iff.mpr hle
  | false =>
    simp only [Bool.false_eq_true, false_iff, not_forall]; by_contra! hall
    have hge : true ≤ s.inf f := Finset.le_inf fun x hx => by rw [hall x hx]
    rw [h] at hge; exact absurd hge (by decide)

theorem leftWinsFirst_eq_true_iff_of_isFiniteForm {G : AffineForm} (hG : G.IsFiniteForm) :
    G.leftWinsFirst = true ↔ ∃ x ∈ G.leftOptions, x.leftWinsSecond = true := by
  unfold leftWinsFirst leftWinsSecond; rw [evalWins]
  split_ifs with h₁ h₂
  · exact (hG.1 h₁).elim
  · exact (hG.2 h₂).elim
  · simp only [finset_sup_bool_eq_true, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩

theorem leftWinsSecond_eq_true_iff_of_isFiniteForm {G : AffineForm} (hG : G.IsFiniteForm) :
    G.leftWinsSecond = true ↔ ∀ y ∈ G.rightOptions, y.leftWinsFirst = true := by
  unfold leftWinsSecond leftWinsFirst; rw [evalWins]
  split_ifs with h₁ h₂
  · exact (hG.1 h₁).elim
  · exact (hG.2 h₂).elim
  · simp only [finset_inf_bool_eq_true, Finset.mem_attach, forall_true_left, Subtype.forall]

@[simp] theorem leftWinsFirst_mk {L R : Finset AffineForm} {hL : L.Nonempty} {hR : R.Nonempty} :
    (mk L R hL hR).leftWinsFirst = true ↔ ∃ x ∈ L, x.leftWinsSecond = true := by
  simpa using leftWinsFirst_eq_true_iff_of_isFiniteForm (isFiniteForm_mk L R hL hR)
@[simp] theorem leftWinsSecond_mk {L R : Finset AffineForm} {hL : L.Nonempty} {hR : R.Nonempty} :
    (mk L R hL hR).leftWinsSecond = true ↔ ∀ y ∈ R, y.leftWinsFirst = true := by
  simpa using leftWinsSecond_eq_true_iff_of_isFiniteForm (isFiniteForm_mk L R hL hR)
@[simp] theorem leftWinsFirst_mk_eq_false {L R : Finset AffineForm}
    {hL : L.Nonempty} {hR : R.Nonempty} :
    (mk L R hL hR).leftWinsFirst = false ↔ ∀ x ∈ L, x.leftWinsSecond = false := by
  rw [Bool.eq_false_iff, Ne, leftWinsFirst_mk]; simp
@[simp] theorem leftWinsSecond_mk_eq_false {L R : Finset AffineForm}
    {hL : L.Nonempty} {hR : R.Nonempty} :
    (mk L R hL hR).leftWinsSecond = false ↔ ∃ y ∈ R, y.leftWinsFirst = false := by
  rw [Bool.eq_false_iff, Ne, leftWinsSecond_mk]; simp

theorem leftWinsFirst_eq_false_iff_of_isFiniteForm {G : AffineForm} (hG : G.IsFiniteForm) :
    G.leftWinsFirst = false ↔ ∀ x ∈ G.leftOptions, x.leftWinsSecond = false := by
  obtain ⟨L, R, hL, hR, rfl⟩ := isFiniteForm_iff_exists_mk.mp hG; simp

theorem leftWinsSecond_eq_false_iff_of_isFiniteForm {G : AffineForm} (hG : G.IsFiniteForm) :
    G.leftWinsSecond = false ↔ ∃ y ∈ G.rightOptions, y.leftWinsFirst = false := by
  obtain ⟨L, R, hL, hR, rfl⟩ := isFiniteForm_iff_exists_mk.mp hG; simp

theorem outcome_eq_iff {G : AffineForm} {o : Outcome} :
    G.outcome = o ↔ G.leftWinsFirst = o.leftWinsFirst ∧ G.leftWinsSecond = o.leftWinsSecond := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => by rw [outcome, h₁, h₂, Outcome.ofWins_leftWins]⟩
  subst h; exact ⟨(outcome_leftWinsFirst G).symm, (outcome_leftWinsSecond G).symm⟩

theorem outcome_le_outcome_iff {G H : AffineForm} :
    G.outcome ≤ H.outcome ↔
      (G.leftWinsFirst = true → H.leftWinsFirst = true) ∧
      (G.leftWinsSecond = true → H.leftWinsSecond = true) := by
  rw [Outcome.le_iff_wins, outcome_leftWinsFirst, outcome_leftWinsFirst,
    outcome_leftWinsSecond, outcome_leftWinsSecond]

@[simp, grind =] theorem leftWinsFirst_zeroForm : zeroForm.leftWinsFirst = false := by
  simp [zeroForm, mkPair]
@[simp, grind =] theorem leftWinsSecond_zeroForm : zeroForm.leftWinsSecond = true := by
  simp [zeroForm, mkPair]
@[simp, grind =] theorem outcome_zeroForm : zeroForm.outcome = .previous := by
  rw [outcome_eq_iff]; simp
@[simp, grind =] theorem leftWinsFirst_moonForm : moonForm.leftWinsFirst = true := by
  simp [moonForm, mkPair]
@[simp, grind =] theorem leftWinsSecond_moonForm : moonForm.leftWinsSecond = false := by
  simp [moonForm, mkPair]
@[simp, grind =] theorem outcome_moonForm : moonForm.outcome = .next := by
  rw [outcome_eq_iff]; simp
@[simp, grind =] theorem leftWinsFirst_starForm : starForm.leftWinsFirst = true := by
  simp [starForm, mkPair]
@[simp, grind =] theorem leftWinsSecond_starForm : starForm.leftWinsSecond = false := by
  simp [starForm, mkPair]
@[simp, grind =] theorem outcome_starForm : starForm.outcome = .next := by
  rw [outcome_eq_iff]; simp
@[simp, grind =] theorem leftWinsFirst_oneForm : oneForm.leftWinsFirst = true := by
  simp [oneForm, mkPair]
@[simp, grind =] theorem leftWinsSecond_oneForm : oneForm.leftWinsSecond = true := by
  simp [oneForm, mkPair]
@[simp, grind =] theorem outcome_oneForm : oneForm.outcome = .left := by
  rw [outcome_eq_iff]; simp
@[simp, grind =] theorem leftWinsFirst_negOneForm : negOneForm.leftWinsFirst = false := by
  simp [negOneForm, mkPair]
@[simp, grind =] theorem leftWinsSecond_negOneForm : negOneForm.leftWinsSecond = false := by
  simp [negOneForm, mkPair]
@[simp, grind =] theorem outcome_negOneForm : negOneForm.outcome = .right := by
  rw [outcome_eq_iff]; simp

/-- Conjugate $\overline{G}$ of an affine literal form $G$, switching the roles of Left and
Right. -/
def conj (G : AffineForm) : AffineForm :=
  if hpos : G = posInf then negInf
  else if hneg : G = negInf then posInf
  else
    have hfin : G.IsFiniteForm := ⟨hpos, hneg⟩
    let L' := G.rightOptions.attach.image fun ⟨y, hy⟩ =>
      have : y.rank < G.rank := rank_lt_of_mem_rightOptions hy
      conj y
    let R' := G.leftOptions.attach.image fun ⟨x, hx⟩ =>
      have : x.rank < G.rank := rank_lt_of_mem_leftOptions hx
      conj x
    have hL' : L'.Nonempty := by
      obtain ⟨y, hy⟩ := rightOptions_nonempty_iff.mpr hfin
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨y, hy⟩)⟩
    have hR' : R'.Nonempty := by
      obtain ⟨x, hx⟩ := leftOptions_nonempty_iff.mpr hfin
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x, hx⟩)⟩
    mk L' R' hL' hR'
termination_by G.rank

@[simp, grind =] theorem conj_posInf : conj posInf = negInf := by rw [conj]; simp
@[simp, grind =] theorem conj_negInf : conj negInf = posInf := by rw [conj]; simp

@[simp, grind =] theorem conj_mk (L R : Finset AffineForm) (hL : L.Nonempty) (hR : R.Nonempty) :
    conj (mk L R hL hR) =
      mk (R.image conj) (L.image conj) (hR.image conj) (hL.image conj) := by
  rw [conj]; split_ifs with h₁ h₂
  · exact (mk_ne_posInf L R hL hR h₁).elim
  · exact (mk_ne_negInf L R hL hR h₂).elim
  · rw [mk_eq_mk]; constructor <;> {
      ext z; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        leftOptions_mk, rightOptions_mk]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩ }

@[simp, grind =] theorem conj_mkPair (a b : AffineForm) :
    conj (mkPair a b) = mkPair (conj b) (conj a) := by simp [mkPair]
@[simp, grind =] theorem leftOptions_conj (G : AffineForm) :
    (conj G).leftOptions = G.rightOptions.image conj := by
  induction G using AffineForm.inductionOn <;> simp
@[simp, grind =] theorem rightOptions_conj (G : AffineForm) :
    (conj G).rightOptions = G.leftOptions.image conj := by
  induction G using AffineForm.inductionOn <;> simp

@[simp, grind =] theorem conj_conj (G : AffineForm) : conj (conj G) = G := by
  induction G using AffineForm.inductionOn with
  | posInf => simp
  | negInf => simp
  | mk L R hL hR ihL ihR =>
    rw [conj_mk, conj_mk, mk_eq_mk]
    exact ⟨by ext x; simp only [Finset.mem_image]; exact
                ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ => hx ▸ hy ▸ (ihL z hz).symm ▸ hz,
                 fun hx => ⟨conj x, ⟨x, hx, rfl⟩, ihL x hx⟩⟩,
           by ext y; simp only [Finset.mem_image]; exact
                ⟨fun ⟨x, ⟨z, hz, hx⟩, hy⟩ => hy ▸ hx ▸ (ihR z hz).symm ▸ hz,
                 fun hy => ⟨conj y, ⟨y, hy, rfl⟩, ihR y hy⟩⟩⟩

theorem conj_injective : Function.Injective conj := Function.LeftInverse.injective conj_conj

@[simp] theorem conj_eq_posInf_iff {G : AffineForm} : conj G = posInf ↔ G = negInf :=
  ⟨fun h => by simpa using congrArg conj h, fun h => by subst h; simp⟩
@[simp] theorem conj_eq_negInf_iff {G : AffineForm} : conj G = negInf ↔ G = posInf :=
  ⟨fun h => by simpa using congrArg conj h, fun h => by subst h; simp⟩
@[simp, grind =] theorem isFiniteForm_conj {G : AffineForm} :
    (conj G).IsFiniteForm ↔ G.IsFiniteForm := by simp [IsFiniteForm, and_comm]

@[simp, grind =] theorem rank_conj (G : AffineForm) : (conj G).rank = G.rank := by
  induction G using AffineForm.inductionOn with
  | posInf => simp
  | negInf => simp
  | mk L R hL hR ihL ihR =>
    rw [conj_mk, rank_mk, rank_mk, Finset.sup_image, Finset.sup_image]
    have hR' : R.sup (rank ∘ conj) = R.sup rank := Finset.sup_congr rfl fun y hy => ihR y hy
    have hL' : L.sup (rank ∘ conj) = L.sup rank := Finset.sup_congr rfl fun x hx => ihL x hx
    rw [hR', hL', max_comm]

@[simp, grind =] theorem birthday_conj (G : AffineForm) :
    (conj G).birthday = G.birthday := by simp [birthday]
@[simp, grind =] theorem conj_zeroForm : conj zeroForm = zeroForm := by simp [zeroForm]
@[simp, grind =] theorem conj_moonForm : conj moonForm = moonForm := by simp [moonForm]
@[simp, grind =] theorem conj_starForm : conj starForm = starForm := by simp [starForm]
@[simp, grind =] theorem conj_oneForm : conj oneForm = negOneForm := by simp [oneForm, negOneForm]
@[simp, grind =] theorem conj_negOneForm : conj negOneForm = oneForm := by
  simp [oneForm, negOneForm]

theorem isOption_conj_iff {x y : AffineForm} : IsOption (conj x) (conj y) ↔ IsOption x y := by
  simp only [IsOption, leftOptions_conj, rightOptions_conj, Finset.mem_image, conj_injective.eq_iff,
    exists_eq_right, or_comm]

theorem follower_conj_iff {x y : AffineForm} : Follower (conj x) (conj y) ↔ Follower x y := by
  have hmap : ∀ {u v : AffineForm}, Follower u v → Follower (conj u) (conj v) := by
    intro u v huv; induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (isOption_conj_iff.mpr hstep)
  exact ⟨fun h => by simpa using hmap h, hmap⟩

theorem conj_wins (G : AffineForm) :
    (conj G).leftWinsFirst = !G.leftWinsSecond ∧
    (conj G).leftWinsSecond = !G.leftWinsFirst := by
  induction G using AffineForm.inductionOn with
  | posInf => simp
  | negInf => simp
  | mk L R hL hR ihL ihR =>
    constructor
    · cases hls : (mk L R hL hR).leftWinsSecond
      · obtain ⟨y, hy, hyf⟩ := leftWinsSecond_mk_eq_false.mp hls
        rw [conj_mk]; exact leftWinsFirst_mk.mpr ⟨conj y, Finset.mem_image_of_mem _ hy, by
          rw [(ihR y hy).2, hyf]; rfl⟩
      · rw [conj_mk]; refine leftWinsFirst_mk_eq_false.mpr fun z hz => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rw [(ihR y hy).2, leftWinsSecond_mk.mp hls y hy]; rfl
    · cases hlf : (mk L R hL hR).leftWinsFirst
      · rw [conj_mk]; refine leftWinsSecond_mk.mpr fun z hz => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [(ihL x hx).1, leftWinsFirst_mk_eq_false.mp hlf x hx]; rfl
      · obtain ⟨x, hx, hxs⟩ := leftWinsFirst_mk.mp hlf
        rw [conj_mk]; exact leftWinsSecond_mk_eq_false.mpr ⟨conj x, Finset.mem_image_of_mem _ hx, by
          rw [(ihL x hx).1, hxs]; rfl⟩

@[simp, grind =] theorem leftWinsFirst_conj (G : AffineForm) :
    (conj G).leftWinsFirst = !G.leftWinsSecond := (conj_wins G).1
@[simp, grind =] theorem leftWinsSecond_conj (G : AffineForm) :
    (conj G).leftWinsSecond = !G.leftWinsFirst := (conj_wins G).2
@[simp, grind =] theorem outcome_conj (G : AffineForm) : (conj G).outcome = G.outcome.swap := by
  rw [outcome_eq_iff]; simp

/-! ### Disjunctive sum and Axiom 1 (Absorbing Nature of Infinities) -/

/-- `Addable G H` holds when $G + H$ is defined under Axiom 1 (not $\infty + \overline{\infty}$
or $\overline{\infty} + \infty$). -/
def Addable (G H : AffineForm) : Prop :=
  ¬ ((G = posInf ∧ H = negInf) ∨ (G = negInf ∧ H = posInf))

theorem addable_def (G H : AffineForm) :
    Addable G H ↔ ¬ ((G = posInf ∧ H = negInf) ∨ (G = negInf ∧ H = posInf)) := Iff.rfl
instance (G H : AffineForm) : Decidable (Addable G H) :=
  inferInstanceAs (Decidable (¬ ((G = posInf ∧ H = negInf) ∨ (G = negInf ∧ H = posInf))))

theorem not_addable_posInf_negInf : ¬ Addable posInf negInf := by simp [Addable]
theorem not_addable_negInf_posInf : ¬ Addable negInf posInf := by simp [Addable]
@[simp] theorem Addable.of_isFiniteForm_left {G H : AffineForm} (hG : G.IsFiniteForm) :
    Addable G H := by simp [Addable, hG.1, hG.2]
@[simp] theorem Addable.of_isFiniteForm_right {G H : AffineForm} (hH : H.IsFiniteForm) :
    Addable G H := by simp [Addable, hH.1, hH.2]
theorem Addable.symm {G H : AffineForm} (h : Addable G H) : Addable H G := by
  simp only [Addable] at h ⊢; tauto
theorem addable_comm {G H : AffineForm} : Addable G H ↔ Addable H G :=
  ⟨Addable.symm, Addable.symm⟩
@[simp] theorem Addable.conj {G H : AffineForm} (h : Addable G H) :
    Addable (conj G) (conj H) := by
  simp only [Addable, conj_eq_posInf_iff, conj_eq_negInf_iff] at h ⊢; tauto
@[simp] theorem addable_conj_iff {G H : AffineForm} :
    Addable (conj G) (conj H) ↔ Addable G H := ⟨fun h => by simpa using h.conj, Addable.conj⟩
@[simp] theorem addable_posInf_left_iff {X : AffineForm} : Addable posInf X ↔ X ≠ negInf := by
  simp [Addable]
@[simp] theorem addable_posInf_right_iff {X : AffineForm} : Addable X posInf ↔ X ≠ negInf := by
  simp [Addable]
@[simp] theorem addable_negInf_left_iff {X : AffineForm} : Addable negInf X ↔ X ≠ posInf := by
  simp [Addable]
@[simp] theorem addable_negInf_right_iff {X : AffineForm} : Addable X negInf ↔ X ≠ posInf := by
  simp [Addable]

/-- Totalized disjunctive sum on `AffineForm`: satisfies Axiom 1.3 and 1.4 on infinities,
standard recursive disjunctive sum on finite forms, and symmetric fallback `moonForm` on the
undefined pairs $(\infty, \overline{\infty})$ and $(\overline{\infty}, \infty)$. -/
def add (G H : AffineForm) : AffineForm :=
  if (G = posInf ∧ H = negInf) ∨ (G = negInf ∧ H = posInf) then moonForm
  else if hp : G = posInf ∨ H = posInf then posInf
  else if hn : G = negInf ∨ H = negInf then negInf
  else
    have hG : G.IsFiniteForm := ⟨fun h => hp (.inl h), fun h => hn (.inl h)⟩
    have hH : H.IsFiniteForm := ⟨fun h => hp (.inr h), fun h => hn (.inr h)⟩
    let L₁ := G.leftOptions.attach.image fun ⟨x, hx⟩ =>
      have : x.rank + H.rank < G.rank + H.rank :=
        Nat.add_lt_add_right (rank_lt_of_mem_leftOptions hx) H.rank
      add x H
    let L₂ := H.leftOptions.attach.image fun ⟨x, hx⟩ =>
      have : G.rank + x.rank < G.rank + H.rank :=
        Nat.add_lt_add_left (rank_lt_of_mem_leftOptions hx) G.rank
      add G x
    let R₁ := G.rightOptions.attach.image fun ⟨y, hy⟩ =>
      have : y.rank + H.rank < G.rank + H.rank :=
        Nat.add_lt_add_right (rank_lt_of_mem_rightOptions hy) H.rank
      add y H
    let R₂ := H.rightOptions.attach.image fun ⟨y, hy⟩ =>
      have : G.rank + y.rank < G.rank + H.rank :=
        Nat.add_lt_add_left (rank_lt_of_mem_rightOptions hy) G.rank
      add G y
    have hL : (L₁ ∪ L₂).Nonempty := by
      obtain ⟨x, hx⟩ := leftOptions_nonempty_iff.mpr hG
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x, hx⟩))⟩
    have hR : (R₁ ∪ R₂).Nonempty := by
      obtain ⟨y, hy⟩ := rightOptions_nonempty_iff.mpr hG
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨y, hy⟩))⟩
    mk (L₁ ∪ L₂) (R₁ ∪ R₂) hL hR
termination_by G.rank + H.rank

instance instAdd : Add AffineForm := ⟨add⟩
theorem add_def (G H : AffineForm) : G + H = add G H := rfl

/-- Partial disjunctive sum formalizing Axiom 1.5: `none` iff `¬ Addable G H`. -/
def add? (G H : AffineForm) : Option AffineForm :=
  if Addable G H then some (G + H) else none

@[simp, grind =] theorem add?_posInf_negInf : add? posInf negInf = none := by simp [add?]
@[simp, grind =] theorem add?_negInf_posInf : add? negInf posInf = none := by simp [add?]
@[simp] theorem add?_isSome_iff {G H : AffineForm} : (add? G H).isSome ↔ Addable G H := by
  by_cases h : Addable G H <;> simp [add?, h]
@[simp] theorem add?_eq_none_iff {G H : AffineForm} : add? G H = none ↔ ¬ Addable G H := by
  by_cases h : Addable G H <;> simp [add?, h]
theorem add?_of_addable {G H : AffineForm} (h : Addable G H) : add? G H = some (G + H) := by
  simp [add?, h]

theorem posInf_add {X : AffineForm} (h : X ≠ negInf) : posInf + X = posInf := by
  change add posInf X = posInf; rw [add]; simp [h]
theorem add_posInf {X : AffineForm} (h : X ≠ negInf) : X + posInf = posInf := by
  change add X posInf = posInf; rw [add]; simp [h]
theorem negInf_add {X : AffineForm} (h : X ≠ posInf) : negInf + X = negInf := by
  change add negInf X = negInf; rw [add]; simp [h]
theorem add_negInf {X : AffineForm} (h : X ≠ posInf) : X + negInf = negInf := by
  change add X negInf = negInf; rw [add]; simp [h]
@[simp, grind =] theorem posInf_add_posInf : posInf + posInf = posInf :=
  posInf_add posInf_ne_negInf
@[simp, grind =] theorem negInf_add_negInf : negInf + negInf = negInf :=
  negInf_add negInf_ne_posInf

theorem add_eq_mk_of_isFiniteForm {G H : AffineForm}
    (hG : G.IsFiniteForm) (hH : H.IsFiniteForm) :
    G + H =
      mk (G.leftOptions.image (· + H) ∪ H.leftOptions.image (G + ·))
        (G.rightOptions.image (· + H) ∪ H.rightOptions.image (G + ·))
        (Finset.Nonempty.mono Finset.subset_union_left
          ((leftOptions_nonempty_iff.mpr hG).image _))
        (Finset.Nonempty.mono Finset.subset_union_left
          ((rightOptions_nonempty_iff.mpr hG).image _)) := by
  change add G H = _; rw [add]; split_ifs with h₁ h₂ h₃
  · rcases h₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact (hG.1 rfl).elim; exact (hG.2 rfl).elim]
  · rcases h₂ with rfl | rfl <;> [exact (hG.1 rfl).elim; exact (hH.1 rfl).elim]
  · rcases h₃ with rfl | rfl <;> [exact (hG.2 rfl).elim; exact (hH.2 rfl).elim]
  · rw [mk_eq_mk]; constructor <;> {
      ext z
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, add_def]
      exact or_congr
        ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
        ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩ }

@[simp, grind =] theorem mk_add_mk (L₁ R₁ L₂ R₂ : Finset AffineForm)
    (hL₁ : L₁.Nonempty) (hR₁ : R₁.Nonempty) (hL₂ : L₂.Nonempty) (hR₂ : R₂.Nonempty) :
    mk L₁ R₁ hL₁ hR₁ + mk L₂ R₂ hL₂ hR₂ =
      mk (L₁.image (· + mk L₂ R₂ hL₂ hR₂) ∪ L₂.image (mk L₁ R₁ hL₁ hR₁ + ·))
        (R₁.image (· + mk L₂ R₂ hL₂ hR₂) ∪ R₂.image (mk L₁ R₁ hL₁ hR₁ + ·))
        (Finset.Nonempty.mono Finset.subset_union_left (hL₁.image _))
        (Finset.Nonempty.mono Finset.subset_union_left (hR₁.image _)) := by
  rw [add_eq_mk_of_isFiniteForm (isFiniteForm_mk L₁ R₁ hL₁ hR₁) (isFiniteForm_mk L₂ R₂ hL₂ hR₂)]
  simp

@[simp] theorem leftOptions_add_of_isFiniteForm {G H : AffineForm}
    (hG : G.IsFiniteForm) (hH : H.IsFiniteForm) :
    (G + H).leftOptions = G.leftOptions.image (· + H) ∪ H.leftOptions.image (G + ·) := by
  rw [add_eq_mk_of_isFiniteForm hG hH, leftOptions_mk]

@[simp] theorem rightOptions_add_of_isFiniteForm {G H : AffineForm}
    (hG : G.IsFiniteForm) (hH : H.IsFiniteForm) :
    (G + H).rightOptions = G.rightOptions.image (· + H) ∪ H.rightOptions.image (G + ·) := by
  rw [add_eq_mk_of_isFiniteForm hG hH, rightOptions_mk]

@[simp] theorem add_eq_posInf_iff {G H : AffineForm} (h : Addable G H) :
    G + H = posInf ↔ G = posInf ∨ H = posInf := by
  refine ⟨fun heq => ?_, ?_⟩
  · by_contra! hne
    by_cases hG₂ : G = negInf
    · subst hG₂; rw [negInf_add hne.2] at heq; exact negInf_ne_posInf heq
    · by_cases hH₂ : H = negInf
      · subst hH₂; rw [add_negInf hne.1] at heq; exact negInf_ne_posInf heq
      · rw [add_eq_mk_of_isFiniteForm ⟨hne.1, hG₂⟩ ⟨hne.2, hH₂⟩] at heq
        exact mk_ne_posInf _ _ _ _ heq
  · rintro (rfl | rfl)
    · exact posInf_add (addable_posInf_left_iff.mp h)
    · exact add_posInf (addable_posInf_right_iff.mp h)

@[simp] theorem add_eq_negInf_iff {G H : AffineForm} (h : Addable G H) :
    G + H = negInf ↔ G = negInf ∨ H = negInf := by
  refine ⟨fun heq => ?_, ?_⟩
  · by_contra! hne
    by_cases hG₁ : G = posInf
    · subst hG₁; rw [posInf_add hne.2] at heq; exact posInf_ne_negInf heq
    · by_cases hH₁ : H = posInf
      · subst hH₁; rw [add_posInf hne.1] at heq; exact posInf_ne_negInf heq
      · rw [add_eq_mk_of_isFiniteForm ⟨hG₁, hne.1⟩ ⟨hH₁, hne.2⟩] at heq
        exact mk_ne_negInf _ _ _ _ heq
  · rintro (rfl | rfl)
    · exact negInf_add (addable_negInf_left_iff.mp h)
    · exact add_negInf (addable_negInf_right_iff.mp h)

theorem isFiniteForm_add_iff {G H : AffineForm} (h : Addable G H) :
    (G + H).IsFiniteForm ↔ G.IsFiniteForm ∧ H.IsFiniteForm := by
  rw [IsFiniteForm, Ne, Ne, add_eq_posInf_iff h, add_eq_negInf_iff h, IsFiniteForm, IsFiniteForm]
  tauto

theorem IsFiniteForm.add {G H : AffineForm} (hG : G.IsFiniteForm) (hH : H.IsFiniteForm) :
    (G + H).IsFiniteForm :=
  (isFiniteForm_add_iff (Addable.of_isFiniteForm_left hG)).mpr ⟨hG, hH⟩

theorem add_comm (G H : AffineForm) : G + H = H + G := by
  by_cases hpn : (G = posInf ∧ H = negInf) ∨ (G = negInf ∧ H = posInf)
  · rcases hpn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> { change add _ _ = add _ _; rw [add, add]; simp }
  · have hadd : Addable G H := hpn
    by_cases hG₁ : G = posInf
    · subst hG₁; have hH := addable_posInf_left_iff.mp hadd; rw [posInf_add hH, add_posInf hH]
    · by_cases hH₁ : H = posInf
      · subst hH₁; have hG := addable_posInf_right_iff.mp hadd; rw [add_posInf hG, posInf_add hG]
      · by_cases hG₂ : G = negInf
        · subst hG₂; rw [negInf_add hH₁, add_negInf hH₁]
        · by_cases hH₂ : H = negInf
          · subst hH₂; rw [add_negInf hG₁, negInf_add hG₁]
          · have hGf : G.IsFiniteForm := ⟨hG₁, hG₂⟩; have hHf : H.IsFiniteForm := ⟨hH₁, hH₂⟩
            have eqL₁ : ∀ x ∈ G.leftOptions, x + H = H + x := fun x hx =>
              have : x.rank + H.rank < G.rank + H.rank :=
                Nat.add_lt_add_right (rank_lt_of_mem_leftOptions hx) H.rank
              add_comm x H
            have eqL₂ : ∀ y ∈ H.leftOptions, G + y = y + G := fun y hy =>
              have : G.rank + y.rank < G.rank + H.rank :=
                Nat.add_lt_add_left (rank_lt_of_mem_leftOptions hy) G.rank
              add_comm G y
            have eqR₁ : ∀ x ∈ G.rightOptions, x + H = H + x := fun x hx =>
              have : x.rank + H.rank < G.rank + H.rank :=
                Nat.add_lt_add_right (rank_lt_of_mem_rightOptions hx) H.rank
              add_comm x H
            have eqR₂ : ∀ y ∈ H.rightOptions, G + y = y + G := fun y hy =>
              have : G.rank + y.rank < G.rank + H.rank :=
                Nat.add_lt_add_left (rank_lt_of_mem_rightOptions hy) G.rank
              add_comm G y
            rw [add_eq_mk_of_isFiniteForm hGf hHf, add_eq_mk_of_isFiniteForm hHf hGf, mk_eq_mk]
            exact ⟨by rw [Finset.image_congr eqL₁, Finset.image_congr eqL₂, Finset.union_comm],
              by rw [Finset.image_congr eqR₁, Finset.image_congr eqR₂, Finset.union_comm]⟩
termination_by G.rank + H.rank

private lemma add_assoc_opt {A B C : AffineForm} (hB : B.IsFiniteForm) (hC : C.IsFiniteForm)
    (ih : A.IsFiniteForm → (A + B) + C = A + (B + C)) : (A + B) + C = A + (B + C) := by
  by_cases h₁ : A = posInf
  · subst h₁; rw [posInf_add hB.2, posInf_add hC.2, posInf_add (hB.add hC).2]
  · by_cases h₂ : A = negInf
    · subst h₂; rw [negInf_add hB.1, negInf_add hC.1, negInf_add (hB.add hC).1]
    · exact ih ⟨h₁, h₂⟩

theorem add_assoc {G H K : AffineForm}
    (hG : G.IsFiniteForm) (hH : H.IsFiniteForm) (hK : K.IsFiniteForm) :
    (G + H) + K = G + (H + K) := by
  have hGH := hG.add hH; have hHK := hH.add hK
  rw [add_eq_mk_of_isFiniteForm hGH hK, add_eq_mk_of_isFiniteForm hG hHK, mk_eq_mk]
  have eqL_G : ∀ x ∈ G.leftOptions, (x + H) + K = x + (H + K) := fun x hx =>
    add_assoc_opt hH hK fun hxF =>
      have : x.rank + H.rank + K.rank < G.rank + H.rank + K.rank :=
        Nat.add_lt_add_right (Nat.add_lt_add_right (rank_lt_of_mem_leftOptions hx) _) _
      add_assoc hxF hH hK
  have eqL_H : ∀ y ∈ H.leftOptions, (G + y) + K = G + (y + K) := fun y hy => by
    by_cases hy₁ : y = posInf
    · subst hy₁; rw [add_posInf hG.2, posInf_add hK.2, add_posInf hG.2]
    · by_cases hy₂ : y = negInf
      · subst hy₂; rw [add_negInf hG.1, negInf_add hK.1, add_negInf hG.1]
      · have : G.rank + y.rank + K.rank < G.rank + H.rank + K.rank :=
          Nat.add_lt_add_right (Nat.add_lt_add_left (rank_lt_of_mem_leftOptions hy) _) _
        exact add_assoc hG ⟨hy₁, hy₂⟩ hK
  have eqL_K : ∀ z ∈ K.leftOptions, (G + H) + z = G + (H + z) := fun z hz => by
    by_cases hz₁ : z = posInf
    · subst hz₁; rw [add_posInf hGH.2, add_posInf hH.2, add_posInf hG.2]
    · by_cases hz₂ : z = negInf
      · subst hz₂; rw [add_negInf hGH.1, add_negInf hH.1, add_negInf hG.1]
      · have : G.rank + H.rank + z.rank < G.rank + H.rank + K.rank :=
          Nat.add_lt_add_left (rank_lt_of_mem_leftOptions hz) _
        exact add_assoc hG hH ⟨hz₁, hz₂⟩
  have eqR_G : ∀ x ∈ G.rightOptions, (x + H) + K = x + (H + K) := fun x hx =>
    add_assoc_opt hH hK fun hxF =>
      have : x.rank + H.rank + K.rank < G.rank + H.rank + K.rank :=
        Nat.add_lt_add_right (Nat.add_lt_add_right (rank_lt_of_mem_rightOptions hx) _) _
      add_assoc hxF hH hK
  have eqR_H : ∀ y ∈ H.rightOptions, (G + y) + K = G + (y + K) := fun y hy => by
    by_cases hy₁ : y = posInf
    · subst hy₁; rw [add_posInf hG.2, posInf_add hK.2, add_posInf hG.2]
    · by_cases hy₂ : y = negInf
      · subst hy₂; rw [add_negInf hG.1, negInf_add hK.1, add_negInf hG.1]
      · have : G.rank + y.rank + K.rank < G.rank + H.rank + K.rank :=
          Nat.add_lt_add_right (Nat.add_lt_add_left (rank_lt_of_mem_rightOptions hy) _) _
        exact add_assoc hG ⟨hy₁, hy₂⟩ hK
  have eqR_K : ∀ z ∈ K.rightOptions, (G + H) + z = G + (H + z) := fun z hz => by
    by_cases hz₁ : z = posInf
    · subst hz₁; rw [add_posInf hGH.2, add_posInf hH.2, add_posInf hG.2]
    · by_cases hz₂ : z = negInf
      · subst hz₂; rw [add_negInf hGH.1, add_negInf hH.1, add_negInf hG.1]
      · have : G.rank + H.rank + z.rank < G.rank + H.rank + K.rank :=
          Nat.add_lt_add_left (rank_lt_of_mem_rightOptions hz) _
        exact add_assoc hG hH ⟨hz₁, hz₂⟩
  constructor
  · rw [leftOptions_add_of_isFiniteForm hG hH, leftOptions_add_of_isFiniteForm hH hK,
      Finset.image_union, Finset.image_union, Finset.image_image, Finset.image_image,
      Finset.image_image, Finset.image_image, Finset.union_assoc]
    exact congrArg₂ (· ∪ ·) (Finset.image_congr eqL_G)
      (congrArg₂ (· ∪ ·) (Finset.image_congr eqL_H) (Finset.image_congr eqL_K))
  · rw [rightOptions_add_of_isFiniteForm hG hH, rightOptions_add_of_isFiniteForm hH hK,
      Finset.image_union, Finset.image_union, Finset.image_image, Finset.image_image,
      Finset.image_image, Finset.image_image, Finset.union_assoc]
    exact congrArg₂ (· ∪ ·) (Finset.image_congr eqR_G)
      (congrArg₂ (· ∪ ·) (Finset.image_congr eqR_H) (Finset.image_congr eqR_K))
termination_by G.rank + H.rank + K.rank

theorem conj_add (G H : AffineForm) : conj (G + H) = conj G + conj H := by
  by_cases hpn : (G = posInf ∧ H = negInf) ∨ (G = negInf ∧ H = posInf)
  · rcases hpn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      { change conj (add _ _) = add _ _; rw [add, add]; simp }
  · have hadd : Addable G H := hpn
    by_cases hG₁ : G = posInf
    · subst hG₁; have hH := addable_posInf_left_iff.mp hadd
      rw [posInf_add hH, conj_posInf, negInf_add (by simp [hH])]
    · by_cases hH₁ : H = posInf
      · subst hH₁; have hG := addable_posInf_right_iff.mp hadd
        rw [add_posInf hG, conj_posInf, add_negInf (by simp [hG])]
      · by_cases hG₂ : G = negInf
        · subst hG₂; rw [negInf_add hH₁, conj_negInf, posInf_add (by simp [hH₁])]
        · by_cases hH₂ : H = negInf
          · subst hH₂; rw [add_negInf hG₁, conj_negInf, add_posInf (by simp [hG₁])]
          · have hGf : G.IsFiniteForm := ⟨hG₁, hG₂⟩; have hHf : H.IsFiniteForm := ⟨hH₁, hH₂⟩
            have eqR₁ : ∀ x ∈ G.rightOptions, conj (x + H) = conj x + conj H := fun x hx =>
              have : x.rank + H.rank < G.rank + H.rank :=
                Nat.add_lt_add_right (rank_lt_of_mem_rightOptions hx) H.rank
              conj_add x H
            have eqR₂ : ∀ y ∈ H.rightOptions, conj (G + y) = conj G + conj y := fun y hy =>
              have : G.rank + y.rank < G.rank + H.rank :=
                Nat.add_lt_add_left (rank_lt_of_mem_rightOptions hy) G.rank
              conj_add G y
            have eqL₁ : ∀ x ∈ G.leftOptions, conj (x + H) = conj x + conj H := fun x hx =>
              have : x.rank + H.rank < G.rank + H.rank :=
                Nat.add_lt_add_right (rank_lt_of_mem_leftOptions hx) H.rank
              conj_add x H
            have eqL₂ : ∀ y ∈ H.leftOptions, conj (G + y) = conj G + conj y := fun y hy =>
              have : G.rank + y.rank < G.rank + H.rank :=
                Nat.add_lt_add_left (rank_lt_of_mem_leftOptions hy) G.rank
              conj_add G y
            rw [add_eq_mk_of_isFiniteForm hGf hHf, conj_mk,
              add_eq_mk_of_isFiniteForm (isFiniteForm_conj.mpr hGf)
                (isFiniteForm_conj.mpr hHf), mk_eq_mk]
            exact ⟨by rw [leftOptions_conj, leftOptions_conj, Finset.image_union,
                        Finset.image_image, Finset.image_image, Finset.image_image,
                        Finset.image_image]
                      exact congrArg₂ (· ∪ ·) (Finset.image_congr eqR₁) (Finset.image_congr eqR₂),
                   by rw [rightOptions_conj, rightOptions_conj, Finset.image_union,
                        Finset.image_image, Finset.image_image, Finset.image_image,
                        Finset.image_image]
                      exact congrArg₂ (· ∪ ·) (Finset.image_congr eqL₁) (Finset.image_congr eqL₂)⟩
termination_by G.rank + H.rank

@[simp, grind =] theorem zeroForm_add_zeroForm : zeroForm + zeroForm = zeroForm := by
  rw [add_eq_mk_of_isFiniteForm isFiniteForm_zeroForm isFiniteForm_zeroForm]
  have hneg : negInf + zeroForm = negInf := negInf_add isFiniteForm_zeroForm.1
  have hneg' : zeroForm + negInf = negInf := add_negInf isFiniteForm_zeroForm.1
  have hpos : posInf + zeroForm = posInf := posInf_add isFiniteForm_zeroForm.2
  have hpos' : zeroForm + posInf = posInf := add_posInf isFiniteForm_zeroForm.2
  have hL : zeroForm.leftOptions = {negInf} := leftOptions_mkPair _ _
  have hR : zeroForm.rightOptions = {posInf} := rightOptions_mkPair _ _
  simp only [hL, hR, Finset.image_singleton, hneg, hneg', hpos, hpos', Finset.union_idempotent]
  rfl

private theorem wins_add_zeroForm (G : AffineForm) :
    (G + zeroForm).leftWinsFirst = G.leftWinsFirst ∧
    (G + zeroForm).leftWinsSecond = G.leftWinsSecond := by
  induction G using AffineForm.inductionOn with
  | posInf => rw [posInf_add isFiniteForm_zeroForm.2]; simp
  | negInf => rw [negInf_add isFiniteForm_zeroForm.1]; simp
  | mk L R hL hR ihL ihR =>
    have hG := isFiniteForm_mk L R hL hR; have hGZ := hG.add isFiniteForm_zeroForm
    constructor
    · cases hlf : (mk L R hL hR).leftWinsFirst
      · refine (leftWinsFirst_eq_false_iff_of_isFiniteForm hGZ).mpr fun z hz => ?_
        rw [leftOptions_add_of_isFiniteForm hG isFiniteForm_zeroForm, leftOptions_mk] at hz
        simp only [Finset.mem_union, Finset.mem_image] at hz
        rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · rw [(ihL x hx).2, leftWinsFirst_mk_eq_false.mp hlf x hx]
        · simp only [zeroForm, leftOptions_mkPair, Finset.mem_singleton] at hy
          subst hy; rw [add_negInf hG.1]; simp
      · obtain ⟨x, hx, hxs⟩ := leftWinsFirst_mk.mp hlf
        refine (leftWinsFirst_eq_true_iff_of_isFiniteForm hGZ).mpr ⟨x + zeroForm, ?_, ?_⟩
        · rw [leftOptions_add_of_isFiniteForm hG isFiniteForm_zeroForm, leftOptions_mk]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
        · rw [(ihL x hx).2, hxs]
    · cases hls : (mk L R hL hR).leftWinsSecond
      · obtain ⟨y, hy, hyf⟩ := leftWinsSecond_mk_eq_false.mp hls
        refine (leftWinsSecond_eq_false_iff_of_isFiniteForm hGZ).mpr ⟨y + zeroForm, ?_, ?_⟩
        · rw [rightOptions_add_of_isFiniteForm hG isFiniteForm_zeroForm, rightOptions_mk]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
        · rw [(ihR y hy).1, hyf]
      · refine (leftWinsSecond_eq_true_iff_of_isFiniteForm hGZ).mpr fun z hz => ?_
        rw [rightOptions_add_of_isFiniteForm hG isFiniteForm_zeroForm, rightOptions_mk] at hz
        simp only [Finset.mem_union, Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩
        · rw [(ihR y hy).1, leftWinsSecond_mk.mp hls y hy]
        · simp only [zeroForm, rightOptions_mkPair, Finset.mem_singleton] at hx
          subst hx; rw [add_posInf hG.2]; simp

@[simp, grind =] theorem leftWinsFirst_add_zeroForm (G : AffineForm) :
    (G + zeroForm).leftWinsFirst = G.leftWinsFirst := (wins_add_zeroForm G).1
@[simp, grind =] theorem leftWinsSecond_add_zeroForm (G : AffineForm) :
    (G + zeroForm).leftWinsSecond = G.leftWinsSecond := (wins_add_zeroForm G).2
@[simp, grind =] theorem leftWinsFirst_zeroForm_add (G : AffineForm) :
    (zeroForm + G).leftWinsFirst = G.leftWinsFirst := by rw [add_comm, leftWinsFirst_add_zeroForm]
@[simp, grind =] theorem leftWinsSecond_zeroForm_add (G : AffineForm) :
    (zeroForm + G).leftWinsSecond = G.leftWinsSecond := by
  rw [add_comm, leftWinsSecond_add_zeroForm]
@[simp, grind =] theorem outcome_add_zeroForm (G : AffineForm) :
    (G + zeroForm).outcome = G.outcome := by rw [outcome_eq_iff]; simp
@[simp, grind =] theorem outcome_zeroForm_add (G : AffineForm) :
    (zeroForm + G).outcome = G.outcome := by rw [add_comm, outcome_add_zeroForm]

theorem add_assoc_any_left (A : AffineForm) {B C : AffineForm}
    (hB : B.IsFiniteForm) (hC : C.IsFiniteForm) : (A + B) + C = A + (B + C) :=
  add_assoc_opt hB hC fun hA => add_assoc hA hB hC

theorem oneForm_def : oneForm = mkPair zeroForm posInf := by rfl
theorem negOneForm_def : negOneForm = mkPair negInf zeroForm := by rfl

@[simp, grind =] theorem leftOptions_zeroForm : zeroForm.leftOptions = {negInf} :=
  leftOptions_mkPair _ _
@[simp, grind =] theorem rightOptions_zeroForm : zeroForm.rightOptions = {posInf} :=
  rightOptions_mkPair _ _
@[simp, grind =] theorem leftOptions_moonForm : moonForm.leftOptions = {posInf} :=
  leftOptions_mkPair _ _
@[simp, grind =] theorem rightOptions_moonForm : moonForm.rightOptions = {negInf} :=
  rightOptions_mkPair _ _
@[simp, grind =] theorem leftOptions_starForm : starForm.leftOptions = {zeroForm} :=
  leftOptions_mkPair _ _
@[simp, grind =] theorem rightOptions_starForm : starForm.rightOptions = {zeroForm} :=
  rightOptions_mkPair _ _
@[simp, grind =] theorem leftOptions_oneForm : oneForm.leftOptions = {zeroForm} :=
  leftOptions_mkPair _ _
@[simp, grind =] theorem rightOptions_oneForm : oneForm.rightOptions = {posInf} :=
  rightOptions_mkPair _ _
@[simp, grind =] theorem leftOptions_negOneForm : negOneForm.leftOptions = {negInf} :=
  leftOptions_mkPair _ _
@[simp, grind =] theorem rightOptions_negOneForm : negOneForm.rightOptions = {zeroForm} :=
  rightOptions_mkPair _ _

theorem follower_mkPair_iff {x a b : AffineForm} :
    Follower x (mkPair a b) ↔ x = mkPair a b ∨ Follower x a ∨ Follower x b := by
  rw [mkPair, follower_mk_iff]
  simp only [Finset.mem_singleton, exists_eq_left]

@[simp] theorem follower_zeroForm_iff {x : AffineForm} :
    Follower x zeroForm ↔ x = zeroForm ∨ x = negInf ∨ x = posInf := by
  rw [zeroForm, follower_mkPair_iff, follower_negInf_iff, follower_posInf_iff]

@[simp] theorem follower_moonForm_iff {x : AffineForm} :
    Follower x moonForm ↔ x = moonForm ∨ x = posInf ∨ x = negInf := by
  rw [moonForm, follower_mkPair_iff, follower_posInf_iff, follower_negInf_iff]

@[simp] theorem follower_starForm_iff {x : AffineForm} :
    Follower x starForm ↔ x = starForm ∨ x = zeroForm ∨ x = negInf ∨ x = posInf := by
  rw [starForm, follower_mkPair_iff, follower_zeroForm_iff, or_self]

end AffineForm

end Papers.arxiv_2101_11699

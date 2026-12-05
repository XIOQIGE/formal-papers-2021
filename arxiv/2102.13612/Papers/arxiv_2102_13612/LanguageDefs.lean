module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aria Beaupré, Anthony Dickson, David Milan,
   Christin Sum, "On the inverse hull of a Markov shift", arXiv:2102.13612,
   https://arxiv.org/abs/2102.13612. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13612.Defs

/-!
# Section 4 Axioms (O1)–(O5), Alphabet $A$, and Language $L$

This module formalizes the foundational definitions of Section 4 (*The Characterization of Inverse
Hulls of Markov Shifts*, lines 285–307, 355, 390) of Beaupré, Dickson, Milan, and Sum,
*On the Inverse Hull of a Markov Shift* (`arXiv:2102.13612v1`):
1. `IsMarkovIdempotentSet`: axioms (O1)–(O5) on a set $\mathcal{O} \subseteq H$ of nonzero
   idempotents in an inverse semigroup with zero.
2. `listProdZero`: product of a list in a semigroup with zero (`[]` mapped to `0`).
3. `hullAlphabet` ($A$), `hullLanguage` ($L$), `GeneratesWithZero`, and `HullLanguageSemigroup`
   ($L \cup \{0\}$).
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup
open scoped Papers.arxiv_2102_13612

/-! ### 1. Axioms (O1)–(O5), Alphabet $A$, and Language $L$ (§4, lines 285–307) -/

section MarkovIdempotentAxioms

variable {H : Type*} [InverseSemigroupWithZero H]

/-- A subset $\mathcal{O} \subseteq H$ of an inverse semigroup with zero satisfies the Section 4
Markov idempotent axioms if $\mathcal{O}$ consists of nonzero idempotents and satisfies:
- **(O1)** elements of $\mathcal{O}$ are mutually orthogonal;
- **(O2)** every idempotent in $H$ is comparable to some element of $\mathcal{O}$;
- **(O3)** both $\mathcal{O}^{\uparrow} \cup \{0\}$ and
  $(\mathcal{O}^{\uparrow} - \mathcal{O}) \cup \{0\}$ are closed under multiplication;
- **(O4)** elements of $\mathcal{O}^{\uparrow} - \mathcal{O}$ are uniquely determined by
  $\mathcal{O} \cap \alpha^{\downarrow}$;
- **(O5)** for each $e \in \mathcal{O}$, the $\mathcal{D}$-class of $e$ contains at most one
  element of $\mathcal{O}^{\uparrow} - \mathcal{O}$. -/
structure IsMarkovIdempotentSet (O : Set H) : Prop where
  subset_idempotents : O ⊆ idempotents H
  ne_zero : ∀ e ∈ O, e ≠ 0
  orthogonal : IsMutuallyOrthogonal O
  comparable : ∀ e ∈ idempotents H, ∃ f ∈ O, NaturalLE e f ∨ NaturalLE f e
  upset_mul_mem : ∀ α ∈ insert (0 : H) (idempotentUpset O),
    ∀ β ∈ insert (0 : H) (idempotentUpset O), α * β ∈ insert (0 : H) (idempotentUpset O)
  upset_sdiff_mul_mem : ∀ α ∈ insert (0 : H) (idempotentUpset O \ O),
    ∀ β ∈ insert (0 : H) (idempotentUpset O \ O),
      α * β ∈ insert (0 : H) (idempotentUpset O \ O)
  eq_of_inter_principalDownset_eq : ∀ α ∈ idempotentUpset O \ O, ∀ β ∈ idempotentUpset O \ O,
    O ∩ principalDownset α = O ∩ principalDownset β → α = β
  eq_of_greenD : ∀ e ∈ O, ∀ α ∈ idempotentUpset O \ O, ∀ β ∈ idempotentUpset O \ O,
    GreenD e α → GreenD e β → α = β

theorem IsMarkovIdempotentSet.nonempty {O : Set H} (hO : IsMarkovIdempotentSet O) :
    O.Nonempty := by
  obtain ⟨f, hf, _⟩ := hO.comparable 0 zero_mem_idempotents; exact ⟨f, hf⟩

end MarkovIdempotentAxioms

section ListProdZero

/-- Product of a list in a type with multiplication and zero, sending `[]` to `0` and a nonempty
list `[a₁, ..., aₙ]` to `a₁ * ... * aₙ`. -/
def listProdZero {S : Type*} [Mul S] [Zero S] : List S → S
  | [] => 0
  | [a] => a
  | a :: b :: t => a * listProdZero (b :: t)

@[simp] theorem listProdZero_nil {S : Type*} [Mul S] [Zero S] :
    listProdZero ([] : List S) = 0 := by rfl

@[simp] theorem listProdZero_singleton {S : Type*} [Mul S] [Zero S] (a : S) :
    listProdZero [a] = a := by rfl

theorem listProdZero_cons_cons {S : Type*} [Mul S] [Zero S] (a b : S) (t : List S) :
    listProdZero (a :: b :: t) = a * listProdZero (b :: t) := by rfl

theorem listProdZero_cons_of_ne_nil {S : Type*} [Mul S] [Zero S] (a : S) {t : List S}
    (ht : t ≠ []) : listProdZero (a :: t) = a * listProdZero t := by
  rcases t with _ | ⟨b, t⟩; · exact (ht rfl).elim
  rfl

theorem listProdZero_append {S : Type*} [Semigroup S] [Zero S] {u v : List S}
    (hu : u ≠ []) (hv : v ≠ []) :
    listProdZero (u ++ v) = listProdZero u * listProdZero v := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simpa using listProdZero_cons_of_ne_nil a hv
    · have ht : b :: t ≠ [] := List.cons_ne_nil b t
      have htv : b :: t ++ v ≠ [] := List.append_ne_nil_of_left_ne_nil ht v
      rw [List.cons_append, listProdZero_cons_of_ne_nil a htv, ih ht,
        listProdZero_cons_cons, mul_assoc]

theorem star_listProdZero {H : Type*} [InverseSemigroupWithZero H] (u : List H) :
    star (listProdZero u) = listProdZero (u.reverse.map star) := by
  induction u with
  | nil => simp
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simp
    · have hrev : (b :: t).reverse.map star ≠ [] := by simp
      calc
        star (listProdZero (a :: b :: t)) =
            listProdZero ((b :: t).reverse.map star) * listProdZero [star a] := by
          rw [listProdZero_cons_cons, star_mul, ih, listProdZero_singleton]
        _ = listProdZero ((b :: t).reverse.map star ++ [star a]) :=
          (listProdZero_append hrev (List.cons_ne_nil _ [])).symm
        _ = listProdZero ((a :: b :: t).reverse.map star) := by
          rw [List.reverse_cons (a := a) (as := b :: t), List.map_append, List.map_singleton]

end ListProdZero

section HullAlphabetAndLanguage

variable {H : Type*} [InverseSemigroupWithZero H]

/-- The alphabet $A = \{a \in H : a^* a \in \mathcal{O}^{\uparrow} - \mathcal{O} \text{ and }
a a^* \in \mathcal{O}\}$ associated with $\mathcal{O}$ (Section 4, line 303). -/
def hullAlphabet (O : Set H) : Set H :=
  {a : H | star a * a ∈ idempotentUpset O \ O ∧ a * star a ∈ O}

lemma hullAlphabet_def (O : Set H) :
    hullAlphabet O = {a : H | star a * a ∈ idempotentUpset O \ O ∧ a * star a ∈ O} := by rfl

@[simp] theorem mem_hullAlphabet_iff {O : Set H} {a : H} :
    a ∈ hullAlphabet O ↔ star a * a ∈ idempotentUpset O \ O ∧ a * star a ∈ O := by rfl

theorem ne_zero_of_mem_hullAlphabet {O : Set H} (hO : IsMarkovIdempotentSet O) {a : H}
    (ha : a ∈ hullAlphabet O) : a ≠ 0 := by
  rw [mem_hullAlphabet_iff] at ha
  intro h0; exact hO.ne_zero (a * star a) ha.2 (by rw [h0, zero_mul])

/-- The language $L = \{a_1 a_2 \cdots a_n \neq 0 : n \ge 1,\, a_i \in A\}$ associated with
$\mathcal{O}$ (Section 4, line 304). -/
def hullLanguage (O : Set H) : Set H :=
  {x : H | x ≠ 0 ∧ ∃ w : List H, w ≠ [] ∧ (∀ a ∈ w, a ∈ hullAlphabet O) ∧ listProdZero w = x}

lemma hullLanguage_def (O : Set H) :
    hullLanguage O = {x : H | x ≠ 0 ∧ ∃ w : List H, w ≠ [] ∧
      (∀ a ∈ w, a ∈ hullAlphabet O) ∧ listProdZero w = x} := by rfl

@[simp] theorem mem_hullLanguage_iff {O : Set H} {x : H} :
    x ∈ hullLanguage O ↔
      x ≠ 0 ∧ ∃ w : List H, w ≠ [] ∧ (∀ a ∈ w, a ∈ hullAlphabet O) ∧ listProdZero w = x := by rfl

theorem ne_zero_of_mem_hullLanguage {O : Set H} {x : H} (hx : x ∈ hullLanguage O) :
    x ≠ 0 := (mem_hullLanguage_iff.mp hx).1

theorem hullAlphabet_subset_hullLanguage {O : Set H} (hO : IsMarkovIdempotentSet O) :
    hullAlphabet O ⊆ hullLanguage O := by
  intro a ha
  rw [mem_hullLanguage_iff]
  refine ⟨ne_zero_of_mem_hullAlphabet hO ha, [a], List.cons_ne_nil a [], ?_, rfl⟩
  intro x hx; simp only [List.mem_singleton] at hx; exact hx ▸ ha

theorem mul_mem_hullLanguage {O : Set H} {u v : H} (hu : u ∈ hullLanguage O)
    (hv : v ∈ hullLanguage O) (huv : u * v ≠ 0) : u * v ∈ hullLanguage O := by
  rcases mem_hullLanguage_iff.mp hu with ⟨_, wu, hwu, hAu, rfl⟩
  rcases mem_hullLanguage_iff.mp hv with ⟨_, wv, hwv, hAv, rfl⟩
  rw [mem_hullLanguage_iff]
  refine ⟨huv, wu ++ wv, List.append_ne_nil_of_left_ne_nil hwu wv, ?_,
    listProdZero_append hwu hwv⟩
  intro a ha; rcases List.mem_append.mp ha with hau | hav; · exact hAu a hau
  exact hAv a hav

/-- A subset $S \subseteq H$ generates $H$ as an inverse semigroup with zero if every nonzero
element of $H$ belongs to `InverseSubsemigroup.closure S` (Section 4, line 355). -/
def GeneratesWithZero (S : Set H) : Prop :=
  ∀ x : H, x ≠ 0 → x ∈ InverseSubsemigroup.closure S

lemma generatesWithZero_def (S : Set H) :
    GeneratesWithZero S = ∀ x : H, x ≠ 0 → x ∈ InverseSubsemigroup.closure S := by rfl

@[simp] theorem generatesWithZero_iff {S : Set H} :
    GeneratesWithZero S ↔ ∀ x : H, x ≠ 0 → x ∈ InverseSubsemigroup.closure S := by rfl

/-- The subsemigroup with zero $L \cup \{0\} \subseteq H$ associated with $\mathcal{O}$
(Section 4.1, line 390). -/
abbrev HullLanguageSemigroup (O : Set H) : Type _ :=
  {x : H // x = 0 ∨ x ∈ hullLanguage O}

/-- Zero element `0` in `HullLanguageSemigroup O`. -/
scoped instance instZeroHullLanguageSemigroup (O : Set H) : Zero (HullLanguageSemigroup O) :=
  ⟨⟨0, Or.inl rfl⟩⟩

@[scoped simp] theorem coe_zero_hullLanguageSemigroup (O : Set H) :
    ((0 : HullLanguageSemigroup O) : H) = 0 := by rfl

/-- Multiplication in `HullLanguageSemigroup O`. -/
scoped instance instMulHullLanguageSemigroup (O : Set H) : Mul (HullLanguageSemigroup O) where
  mul x y :=
    ⟨x.1 * y.1, by
      rcases x.2 with hx0 | hxL; · exact Or.inl (by rw [hx0, zero_mul])
      rcases y.2 with hy0 | hyL; · exact Or.inl (by rw [hy0, mul_zero])
      by_cases hxy : x.1 * y.1 = 0; · exact Or.inl hxy
      exact Or.inr (mul_mem_hullLanguage hxL hyL hxy)⟩

@[scoped simp] theorem coe_mul_hullLanguageSemigroup {O : Set H} (x y : HullLanguageSemigroup O) :
    ((x * y : HullLanguageSemigroup O) : H) = x.1 * y.1 := by rfl

/-- Semigroup with zero structure on `HullLanguageSemigroup O`. -/
scoped instance instSemigroupWithZeroHullLanguageSemigroup (O : Set H) :
    SemigroupWithZero (HullLanguageSemigroup O) where
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  zero_mul _ := Subtype.ext (zero_mul _)
  mul_zero _ := Subtype.ext (mul_zero _)

theorem val_mem_hullLanguage_of_nonzeroElem {O : Set H}
    (x : NonzeroElem (HullLanguageSemigroup O)) :
    x.1.1 ∈ hullLanguage O :=
  x.1.2.resolve_left fun h0 ↦ x.2 (Subtype.ext h0)

/-- Package an element $u \in L$ as a nonzero element of $L \cup \{0\}$. -/
def mkNonzeroHullLanguage {O : Set H} {u : H} (hu : u ∈ hullLanguage O) :
    NonzeroElem (HullLanguageSemigroup O) :=
  ⟨⟨u, Or.inr hu⟩, fun h0 ↦ ne_zero_of_mem_hullLanguage hu (congrArg Subtype.val h0)⟩

@[simp] theorem coe_mkNonzeroHullLanguage {O : Set H} {u : H} (hu : u ∈ hullLanguage O) :
    (mkNonzeroHullLanguage hu : HullLanguageSemigroup O).1 = u := by rfl

end HullAlphabetAndLanguage

end Papers.arxiv_2102_13612

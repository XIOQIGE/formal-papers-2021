module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostia Chardonnet, Louis Lemonnier, Benoît
   Valiron, "Categorical Semantics of Reversible Pattern-Matching", arXiv:2109.05837,
   https://arxiv.org/abs/2109.05837, DOI: https://doi.org/10.4204/EPTCS.351.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05837.Adequacy
public import Papers.arxiv_2109_05837.Kastl
public import Papers.arxiv_2109_05837.SubPIdPlus

import Mathlib.Tactic.FinCases

/-!
# Concrete Examples, Non-Vacuity Witnesses, and Formalization Counterexamples (`arXiv:2109.05837`)

This module formalizes the remaining concrete examples from Chardonnet, Lemonnier, and Valiron
(`arXiv:2109.05837`), provides intended-domain non-vacuity witnesses for the main soundness and
adequacy theorems in both `PInj` and `SubPId⊕_{a,b,c}`, and provides standard-axiom counterexamples
documenting the four minor source-statement discrepancies noted in `README.md`.

## Main definitions

- `swapLeftIso`, `swapRightIso`, `swapIso`: the pattern-matching sum-swap isos (`ex:pattern`).
- `exCompati_f`, `exCompati_g`, `exCompati_h`, `exJoin_h`, `exJoin_k`, `exJoin_l`: concrete `PInj`
  morphisms on `Fin 3` (`ex:compati`, Example 2.15).
- `PInjPow3`: full join-inverse subcategory of `PInj` on sets of cardinality `3 ^ n` (`ex:nocopro`).
- `NwcCat`, `NwcHom`: five-morphism join-inverse subcategory of `PInj` on `Fin 3`
  (`ex:nwc0`, `ex:nwc`).
- `LndNotSndCat`, `LndNotSndHom`: three-morphism join-inverse subcategory of `PInj` on `Fin 2`
  (`ex:lndnsnd`).
- `TrivRigCat`: degenerate one-morphism join inverse rig category (`𝟙 1 = 0`).

## Main results

- `example_pattern_join`: `⟦ω⟧ = ⟦ω₁⟧ ∨ ⟦ω₂⟧` (`ex:pattern`).
- `exCompati_fg_compat`, `exCompati_fh_not_compat`, `exJoin_fg_eq_id`, `exJoin_hk_le_l`
  (`ex:compati`, Example 2.15).
- `pinjPow3_id1_snd`, `pinjPow3_no_binary_coproduct` (`ex:nocopro`).
- `nwc_id_wnd`, `nwc_f_not_wnd`, `nwc_not_weaklyPatternMatching`, `nwc_not_weaklyConsistent`
  (`ex:nwc0`, `ex:nwc`).
- `lndNotSnd_id_lnd`, `lndNotSnd_id_not_snd` (`ex:lndnsnd`).
- `pinj_swap_adequacy_witness`, `subPIdPlus_swap_adequacy_witness`: intended-domain non-vacuity
  witnesses for soundness and adequacy.
- `pinj_resCompat_no_upper_bound`, `pinj_id1_not_snd_literal`, `pinj_total_disjointHom_false`,
  `adequacy_literal_stuck_counterexample`, `adequacy_trivial_cat_counterexample`: counterexamples
  supporting the formalization notes in `README.md`.
-/

public section

namespace Papers.arxiv_2109_05837

open CategoryTheory
open MonoidalCategory

universe u v w uC vC

/-! ### Section 1: Example `ex:pattern` (`main.tex:628-652`) -/

section ExamplePattern

variable {S : EnumSig.{u, v}} {Var : Type w}

/-- First clause iso `ω₁ = { | inl x ↔ inr x }` (`ex:pattern`). -/
@[expose] def swapLeftIso (x : Var) : Iso S Var :=
  ⟨[(.inl (.var x), .inr (.var x))]⟩

/-- Second clause iso `ω₂ = { | inr x ↔ inl x }` (`ex:pattern`). -/
@[expose] def swapRightIso (x : Var) : Iso S Var :=
  ⟨[(.inr (.var x), .inl (.var x))]⟩

/-- Combined sum-swap iso `ω = { | inl x ↔ inr x | inr x ↔ inl x }` (`ex:pattern`). -/
@[expose] def swapIso (x : Var) : Iso S Var :=
  ⟨[(.inl (.var x), .inr (.var x)), (.inr (.var x), .inl (.var x))]⟩

/-- Typing derivation `⊢_ω ω₁ : a ⊕ b ↔ b ⊕ a` (`ex:pattern`). -/
theorem swapLeftIso_typing (x : Var) (a b : ValType S) :
    IsoTyping (swapLeftIso (S := S) x) (.sum a b) (.sum b a) := by
  rw [isoTyping_iff]
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [swapLeftIso, List.mem_singleton] at hc
    subst hc
    exact ⟨[(x, a)], .inl (.var x a), .inr (.var x a)⟩
  · intro i j hi hj hij
    simp only [swapLeftIso, List.length_singleton] at hi hj
    omega

/-- Typing derivation `⊢_ω ω₂ : a ⊕ b ↔ b ⊕ a` (`ex:pattern`). -/
theorem swapRightIso_typing (x : Var) (a b : ValType S) :
    IsoTyping (swapRightIso (S := S) x) (.sum a b) (.sum b a) := by
  rw [isoTyping_iff]
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [swapRightIso, List.mem_singleton] at hc
    subst hc
    exact ⟨[(x, b)], .inr (.var x b), .inl (.var x b)⟩
  · intro i j hi hj hij
    simp only [swapRightIso, List.length_singleton] at hi hj
    omega

/-- Typing derivation `⊢_ω ω : a ⊕ b ↔ b ⊕ a` (`ex:pattern`). -/
theorem swapIso_typing (x : Var) (a b : ValType S) :
    IsoTyping (swapIso (S := S) x) (.sum a b) (.sum b a) := by
  rw [isoTyping_iff]
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [swapIso, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨[(x, a)], .inl (.var x a), .inr (.var x a)⟩
    · exact ⟨[(x, b)], .inr (.var x b), .inl (.var x b)⟩
  · intro i j hi hj hij
    simp only [swapIso, List.length_cons, List.length_nil] at hi hj
    match i, j with
    | 0, 0 => exact False.elim (hij rfl)
    | 0, 1 => exact ⟨.inl_inr _ _, .inr_inl _ _⟩
    | 1, 0 => exact ⟨.inr_inl _ _, .inl_inr _ _⟩
    | 1, 1 => exact False.elim (hij rfl)
    | _ + 2, _ => omega
    | _, _ + 2 => omega

private theorem denoteIso_single_clause {C : Type uC} [Category.{vC} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]
    [MonoidalCategory C] [SymmetricCategory C] [DisjointnessTensor C]
    [JoinInverseRigCategory C]
    (I : EnumInterpretation S C) {Δ : Ctx S Var} {v v' : Val S Var} {a b : ValType S}
    (hv : ValTyping Δ v a) (hv' : ValTyping Δ v' b)
    (hω : IsoTyping ⟨[(v, v')]⟩ a b) :
    denoteIso I hω = denoteClause I hv hv' := by
  rw [denoteIso_eq_sJoin]
  refine sJoin_eq_of_isLUB (isoClauseSet_invCompat I hω) ?_ ?_
  · intro f hf
    rw [mem_isoClauseSet_iff] at hf
    rcases hf with ⟨c, hc, Δ', hvc, hvc', rfl⟩
    simp only [List.mem_singleton] at hc
    subst hc
    rw [denoteClause_eq_any_ctx I hvc hvc' hv hv']
    exact resLE_refl _
  · intro t ht
    exact ht _ ((mem_isoClauseSet_iff I hω _).mpr
      ⟨(v, v'), List.mem_singleton.mpr rfl, Δ, hv, hv', rfl⟩)

/-- Compatibility of `⟦ω₁⟧` and `⟦ω₂⟧` in any join inverse rig category (`ex:pattern`). -/
theorem example_pattern_compat {C : Type uC} [Category.{vC} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]
    [MonoidalCategory C] [SymmetricCategory C] [DisjointnessTensor C]
    [JoinInverseRigCategory C]
    (I : EnumInterpretation S C) (x : Var) (a b : ValType S) :
    InvCompat (denoteIso I (swapLeftIso_typing (S := S) x a b))
      (denoteIso I (swapRightIso_typing (S := S) x a b)) := by
  have h1 : denoteIso I (swapLeftIso_typing (S := S) x a b) =
      denoteClause I (.inl (.var x a)) (.inr (.var x a)) :=
    denoteIso_single_clause I (.inl (.var x a)) (.inr (.var x a))
      (swapLeftIso_typing (S := S) x a b)
  have h2 : denoteIso I (swapRightIso_typing (S := S) x a b) =
      denoteClause I (.inr (.var x b)) (.inl (.var x b)) :=
    denoteIso_single_clause I (.inr (.var x b)) (.inl (.var x b))
      (swapRightIso_typing (S := S) x a b)
  rw [h1, h2]
  exact denoteClause_invCompat I (.inl (.var x a)) (.inr (.var x a))
    (.inr (.var x b)) (.inl (.var x b)) (.inl_inr _ _) (.inr_inl _ _)

/-- Example `ex:pattern` (`main.tex:628-652`): the denotation of the two-clause sum-swap iso
`ω` equals the binary join `⟦ω₁⟧ ∨ ⟦ω₂⟧` of its clause denotations. -/
theorem example_pattern_join {C : Type uC} [Category.{vC} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]
    [MonoidalCategory C] [SymmetricCategory C] [DisjointnessTensor C]
    [JoinInverseRigCategory C]
    (I : EnumInterpretation S C) (x : Var) (a b : ValType S) :
    denoteIso I (swapIso_typing (S := S) x a b) =
      binJoin (denoteIso I (swapLeftIso_typing (S := S) x a b))
        (denoteIso I (swapRightIso_typing (S := S) x a b))
        (example_pattern_compat I x a b) := by
  have h1 : denoteIso I (swapLeftIso_typing (S := S) x a b) =
      denoteClause I (.inl (.var x a)) (.inr (.var x a)) :=
    denoteIso_single_clause I (.inl (.var x a)) (.inr (.var x a))
      (swapLeftIso_typing (S := S) x a b)
  have h2 : denoteIso I (swapRightIso_typing (S := S) x a b) =
      denoteClause I (.inr (.var x b)) (.inl (.var x b)) :=
    denoteIso_single_clause I (.inr (.var x b)) (.inl (.var x b))
      (swapRightIso_typing (S := S) x a b)
  have hc : InvCompat (denoteClause I (.inl (.var x a)) (.inr (.var x a)))
      (denoteClause I (.inr (.var x b)) (.inl (.var x b))) :=
    denoteClause_invCompat I (.inl (.var x a)) (.inr (.var x a))
      (.inr (.var x b)) (.inl (.var x b)) (.inl_inr _ _) (.inr_inl _ _)
  have htwo : denoteIso I (swapIso_typing (S := S) x a b) =
      binJoin (denoteClause I (.inl (.var x a)) (.inr (.var x a)))
        (denoteClause I (.inr (.var x b)) (.inl (.var x b))) hc :=
    denoteIso_two_clauses I (.inl (.var x a)) (.inr (.var x a))
      (.inr (.var x b)) (.inl (.var x b)) (swapIso_typing (S := S) x a b) hc
  rw [htwo]
  refine resLE_antisymm ?_ ?_
  · exact binJoin_le hc (by rw [← h1]; exact le_binJoin_left _)
      (by rw [← h2]; exact le_binJoin_right _)
  · exact binJoin_le (example_pattern_compat I x a b)
      (by rw [h1]; exact le_binJoin_left hc) (by rw [h2]; exact le_binJoin_right hc)

end ExamplePattern

/-! ### Section 2: Examples `ex:compati` (`main.tex:810-819`) and 2.15 (`main.tex:888-903`) -/

/-- Partial identity `f` on `{0, 1} ⊆ Fin 3` (`ex:compati`, `dom(f) = {a, b}`). -/
def exCompati_f : (⟨Fin 3⟩ : PInj.{0}) ⟶ ⟨Fin 3⟩ :=
  ⟨{ toFun := fun i ↦ if i = 2 then none else some i
     invFun := fun i ↦ if i = 2 then none else some i
     inv := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }⟩

/-- Partial identity `g` on `{1, 2} ⊆ Fin 3` (`ex:compati`, `dom(g) = {b, c}`). -/
def exCompati_g : (⟨Fin 3⟩ : PInj.{0}) ⟶ ⟨Fin 3⟩ :=
  ⟨{ toFun := fun i ↦ if i = 0 then none else some i
     invFun := fun i ↦ if i = 0 then none else some i
     inv := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }⟩

/-- Partial bijection `h` on `{1, 2} ⊆ Fin 3` with `h(1) = 0`, `h(2) = 2` (`ex:compati`). -/
def exCompati_h : (⟨Fin 3⟩ : PInj.{0}) ⟶ ⟨Fin 3⟩ :=
  ⟨{ toFun := fun i ↦ match i with | 0 => none | 1 => some 0 | 2 => some 2
     invFun := fun i ↦ match i with | 0 => some 1 | 1 => none | 2 => some 2
     inv := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }⟩

/-- Example `ex:compati` (part 1): `f` and `g` are inverse-compatible (`f ≍ g`). -/
theorem exCompati_fg_compat : InvCompat exCompati_f exCompati_g := by
  rw [invCompat_iff, resCompat_iff, resCompat_iff]
  refine ⟨PInjHom.ext_apply fun a ↦ by fin_cases a <;> rfl,
    PInjHom.ext_apply fun a ↦ by fin_cases a <;> rfl⟩

/-- Example `ex:compati` (part 2): `f` and `h` are not restriction-compatible. -/
theorem exCompati_fh_not_compat : ¬ ResCompat exCompati_f exCompati_h := by
  rw [pinj_resCompat_iff]
  intro hcompat
  have h1 := hcompat 1 1 0 rfl rfl
  exact absurd h1 (by decide)

/-- Example 2.15 (part 1, `main.tex:888-894`): `f ∨ g = 𝟙 {a, b, c}`. -/
theorem exJoin_fg_eq_id :
    binJoin exCompati_f exCompati_g exCompati_fg_compat = 𝟙 (⟨Fin 3⟩ : PInj.{0}) := by
  refine PInjHom.ext_apply fun a ↦ Option.ext fun b ↦ ?_
  rw [pinj_binJoin_eq_some_iff]
  fin_cases a <;> fin_cases b <;> decide

/-- Partial bijection `h` on `Fin 3` sending `0 ↦ 1` (Example 2.15). -/
def exJoin_h : (⟨Fin 3⟩ : PInj.{0}) ⟶ ⟨Fin 3⟩ :=
  ⟨{ toFun := fun i ↦ if i = 0 then some 1 else none
     invFun := fun i ↦ if i = 1 then some 0 else none
     inv := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }⟩

/-- Partial bijection `k` on `Fin 3` sending `1 ↦ 2` (Example 2.15). -/
def exJoin_k : (⟨Fin 3⟩ : PInj.{0}) ⟶ ⟨Fin 3⟩ :=
  ⟨{ toFun := fun i ↦ if i = 1 then some 2 else none
     invFun := fun i ↦ if i = 2 then some 1 else none
     inv := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }⟩

/-- Cyclic bijection `l` on `Fin 3` sending `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0` (Example 2.15). -/
def exJoin_l : (⟨Fin 3⟩ : PInj.{0}) ⟶ ⟨Fin 3⟩ :=
  ⟨{ toFun := fun i ↦ match i with | 0 => some 1 | 1 => some 2 | 2 => some 0
     invFun := fun i ↦ match i with | 0 => some 2 | 1 => some 0 | 2 => some 1
     inv := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }⟩

/-- Example 2.15: `h ≤ l`. -/
theorem exJoin_h_le_l : ResLE exJoin_h exJoin_l := by
  rw [resLE_iff]
  exact PInjHom.ext_apply fun a ↦ by fin_cases a <;> rfl

/-- Example 2.15: `k ≤ l`. -/
theorem exJoin_k_le_l : ResLE exJoin_k exJoin_l := by
  rw [resLE_iff]
  exact PInjHom.ext_apply fun a ↦ by fin_cases a <;> rfl

/-- Example 2.15: `h ≍ k`. -/
theorem exJoin_hk_compat : InvCompat exJoin_h exJoin_k :=
  invCompat_of_has_upper_bound exJoin_h_le_l exJoin_k_le_l

/-- Example 2.15 (`main.tex:895-903`): `h ∨ k ≤ l`. -/
theorem exJoin_hk_le_l : ResLE (binJoin exJoin_h exJoin_k exJoin_hk_compat) exJoin_l :=
  binJoin_le exJoin_hk_compat exJoin_h_le_l exJoin_k_le_l

/-! ### Section 3: Example `ex:nocopro` (`main.tex:1342-1362`) — Full Subcategory of `3^n` Sets -/

/-- Objects of the full subcategory `PInjPow3` of `PInj` on sets of cardinality `3 ^ n`
(`ex:nocopro`, `main.tex:1342-1362`). -/
structure PInjPow3 : Type where
  /-- Exponent `n` giving carrier `Fin (3 ^ n)`. -/
  exp : ℕ

/-- Underlying `PInj.{0}` object `Fin (3 ^ A.exp)` of an object of `PInjPow3`. -/
@[expose] def PInjPow3.toPInj (A : PInjPow3) : PInj.{0} :=
  ⟨Fin (3 ^ A.exp)⟩

instance : Category.{0} PInjPow3 where
  Hom A B := A.toPInj ⟶ B.toPInj
  id A := 𝟙 A.toPInj
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

instance : RestrictionCategory PInjPow3 where
  res f := res (C := PInj.{0}) f
  res_comp_self f := res_comp_self (C := PInj.{0}) f
  res_comm f g := res_comm (C := PInj.{0}) f g
  res_comp_res f g := res_comp_res (C := PInj.{0}) f g
  comp_res f g := comp_res (C := PInj.{0}) f g

instance : InverseCategory PInjPow3 where
  pinv f := pinv (C := PInj.{0}) f
  comp_pinv f := comp_pinv (C := PInj.{0}) f
  pinv_comp f := pinv_comp (C := PInj.{0}) f

/-- Restriction order in `PInjPow3` agrees with `PInj`. -/
theorem pinjPow3_resLE_iff {A B : PInjPow3} (f g : A ⟶ B) :
    ResLE (C := PInjPow3) f g ↔ ResLE (C := PInj.{0}) f g := by
  rw [resLE_iff, resLE_iff]
  rfl

/-- Inverse compatibility of morphism sets in `PInjPow3` agrees with `PInj`. -/
theorem pinjPow3_setInvCompat_iff {A B : PInjPow3} {S : Set (A ⟶ B)} :
    SetInvCompat (C := PInjPow3) S ↔ SetInvCompat (C := PInj.{0}) S := by
  simp only [setInvCompat_iff, invCompat_iff, resCompat_iff]
  rfl

noncomputable instance : JoinInverseCategory PInjPow3 where
  sJoin S hS := sJoin (C := PInj.{0}) S (pinjPow3_setInvCompat_iff.mp hS)
  le_sJoin := fun {_ _} {_} hS _ hs ↦
    (pinjPow3_resLE_iff _ _).mpr (le_sJoin (C := PInj.{0}) (pinjPow3_setInvCompat_iff.mp hS) hs)
  sJoin_le := fun {_ _} {_} hS t ht ↦
    (pinjPow3_resLE_iff _ _).mpr
      (sJoin_le (C := PInj.{0}) (pinjPow3_setInvCompat_iff.mp hS)
        (fun s hs ↦ (pinjPow3_resLE_iff s t).mp (ht s hs)))
  res_sJoin := fun {_ _} {_} hS ↦
    res_sJoin (C := PInj.{0}) (pinjPow3_setInvCompat_iff.mp hS)
  sJoin_comp := fun {_ _ _} {_} hS f ↦
    sJoin_comp (C := PInj.{0}) (pinjPow3_setInvCompat_iff.mp hS) f
  comp_sJoin := fun {_ _ _} g {_} hS ↦
    comp_sJoin (C := PInj.{0}) g (pinjPow3_setInvCompat_iff.mp hS)

private theorem pinjPow3_zeroHom_apply (A B : PInjPow3) (a : Fin (3 ^ A.exp)) :
    (zeroHom A B).toPEquiv a = none := by
  rw [zeroHom_eq_sJoin]
  change (sJoin (C := PInj.{0}) (∅ : Set (A.toPInj ⟶ B.toPInj)) _).toPEquiv a = none
  rw [← zeroHom_eq_sJoin]
  exact pinj_zeroHom_apply A.toPInj B.toPInj a

/-- In `PInjPow3`, `𝟙 ⟨0⟩` (on `Fin 1`) is strongly non-decomposable (`ex:nocopro`). -/
theorem pinjPow3_id1_snd : IsStronglyNonDecomposable (𝟙 (⟨0⟩ : PInjPow3)) := by
  rw [isStronglyNonDecomposable_iff_le_eq_zero_or_eq]
  intro f _
  let z0 : Fin (3 ^ (0 : ℕ)) := ⟨0, by decide⟩
  cases hf : f.toPEquiv z0 with
  | none =>
    left
    refine PInjHom.ext_apply fun x ↦ ?_
    have hx : x = z0 := Fin.ext (Nat.lt_one_iff.mp x.isLt)
    rw [hx, hf]
    exact (pinjPow3_zeroHom_apply ⟨0⟩ ⟨0⟩ z0).symm
  | some y =>
    right
    refine PInjHom.ext_apply fun x ↦ ?_
    have hx : x = z0 := Fin.ext (Nat.lt_one_iff.mp x.isLt)
    have hy : y = z0 := Fin.ext (Nat.lt_one_iff.mp y.isLt)
    rw [hx, hf, hy]
    rfl

private def finSingletonPEquiv {n : ℕ} (x : Fin n) : Fin n ≃. Fin 1 where
  toFun a := if a = x then some ⟨0, by decide⟩ else none
  invFun _ := some x
  inv a b := by
    have hb : b = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hb
    by_cases hax : a = x
    · subst hax; simp
    · simp [hax, Ne.symm hax]

private theorem finSingletonPEquiv_apply {n : ℕ} (x a : Fin n) :
    finSingletonPEquiv x a = if a = x then some ⟨0, by decide⟩ else none := rfl

/-- Example `ex:nocopro` (`main.tex:1352-1354`): `PInjPow3` does not admit a binary coproduct of
`⟨0⟩` (`Fin 1`) with itself. -/
theorem pinjPow3_no_binary_coproduct :
    ∀ (S : PInjPow3) (i₁ i₂ : (⟨0⟩ : PInjPow3) ⟶ S),
      ¬ (∀ (Z : PInjPow3) (f₁ f₂ : (⟨0⟩ : PInjPow3) ⟶ Z),
        ∃! u : S ⟶ Z, i₁ ≫ u = f₁ ∧ i₂ ≫ u = f₂) := by
  rintro ⟨e⟩ i₁ i₂ hcop
  let P0 : PInjPow3 := ⟨0⟩
  let S : PInjPow3 := ⟨e⟩
  let z0 : Fin (3 ^ (0 : ℕ)) := ⟨0, by decide⟩
  cases h1 : i₁.toPEquiv z0 with
  | none =>
    rcases hcop P0 (𝟙 P0) (zeroHom P0 P0) with ⟨u, ⟨hu1, _⟩, _⟩
    have hev := congrArg (fun k : P0 ⟶ P0 ↦ k.toPEquiv z0) hu1
    change (i₁.toPEquiv z0).bind u.toPEquiv = some z0 at hev
    rw [h1] at hev
    cases hev
  | some x₁ =>
    cases h2 : i₂.toPEquiv z0 with
    | none =>
      rcases hcop P0 (zeroHom P0 P0) (𝟙 P0) with ⟨u, ⟨_, hu2⟩, _⟩
      have hev := congrArg (fun k : P0 ⟶ P0 ↦ k.toPEquiv z0) hu2
      change (i₂.toPEquiv z0).bind u.toPEquiv = some z0 at hev
      rw [h2] at hev
      cases hev
    | some x₂ =>
      have hne : x₁ ≠ x₂ := by
        intro heq
        rcases hcop P0 (𝟙 P0) (zeroHom P0 P0) with ⟨u, ⟨hu1, hu2⟩, _⟩
        have hev1 := congrArg (fun k : P0 ⟶ P0 ↦ k.toPEquiv z0) hu1
        have hev2 := congrArg (fun k : P0 ⟶ P0 ↦ k.toPEquiv z0) hu2
        change (i₁.toPEquiv z0).bind u.toPEquiv = some z0 at hev1
        change (i₂.toPEquiv z0).bind u.toPEquiv = (zeroHom P0 P0).toPEquiv z0 at hev2
        rw [h1, Option.bind_some] at hev1
        rw [h2, Option.bind_some, ← heq, hev1, pinjPow3_zeroHom_apply] at hev2
        cases hev2
      have hcard : 3 ≤ 3 ^ e := by
        cases e with
        | zero =>
          exfalso
          apply hne
          exact Fin.ext ((Nat.lt_one_iff.mp x₁.isLt).trans (Nat.lt_one_iff.mp x₂.isLt).symm)
        | succ k =>
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le k))
      have hex3 : ∃ x₃ : Fin (3 ^ e), x₃ ≠ x₁ ∧ x₃ ≠ x₂ := by
        let a0 : Fin (3 ^ e) := ⟨0, by omega⟩
        let a1 : Fin (3 ^ e) := ⟨1, by omega⟩
        let a2 : Fin (3 ^ e) := ⟨2, by omega⟩
        have ha01 : a0 ≠ a1 := fun h ↦ by
          have hv := congrArg Fin.val h; simp [a0, a1] at hv
        have ha02 : a0 ≠ a2 := fun h ↦ by
          have hv := congrArg Fin.val h; simp [a0, a2] at hv
        have ha12 : a1 ≠ a2 := fun h ↦ by
          have hv := congrArg Fin.val h; simp [a1, a2] at hv
        by_cases h0 : a0 ≠ x₁ ∧ a0 ≠ x₂
        · exact ⟨a0, h0⟩
        · by_cases h1' : a1 ≠ x₁ ∧ a1 ≠ x₂
          · exact ⟨a1, h1'⟩
          · have hx0 : a0 = x₁ ∨ a0 = x₂ := by tauto
            have hx1 : a1 = x₁ ∨ a1 = x₂ := by tauto
            refine ⟨a2, ?_, ?_⟩
            · intro ha2
              rcases hx0 with rfl | rfl <;> rcases hx1 with h' | h'
              · exact ha01 h'.symm
              · exact ha02 ha2.symm
              · exact ha12 (h'.trans ha2.symm)
              · exact ha01 h'.symm
            · intro ha2
              rcases hx0 with rfl | rfl <;> rcases hx1 with h' | h'
              · exact ha01 h'.symm
              · exact ha12 (h'.trans ha2.symm)
              · exact ha02 ha2.symm
              · exact ha01 h'.symm
      rcases hex3 with ⟨x₃, hx31, hx32⟩
      let u₁ : S ⟶ P0 := zeroHom S P0
      let u₂ : S ⟶ P0 := ⟨finSingletonPEquiv x₃⟩
      have hu1_spec : i₁ ≫ u₁ = zeroHom P0 P0 ∧ i₂ ≫ u₁ = zeroHom P0 P0 :=
        ⟨comp_zeroHom i₁, comp_zeroHom i₂⟩
      have hu2_spec : i₁ ≫ u₂ = zeroHom P0 P0 ∧ i₂ ≫ u₂ = zeroHom P0 P0 := by
        constructor
        · refine PInjHom.ext_apply fun a ↦ ?_
          have ha : a = z0 := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          rw [ha]
          change (i₁.toPEquiv z0).bind u₂.toPEquiv = (zeroHom P0 P0).toPEquiv z0
          rw [h1, Option.bind_some, pinjPow3_zeroHom_apply]
          let x₁' : Fin (3 ^ e) := x₁
          change (if x₁' = x₃ then some z0 else none) = none
          have hne₁ : x₁' ≠ x₃ := Ne.symm hx31
          simp [hne₁]
        · refine PInjHom.ext_apply fun a ↦ ?_
          have ha : a = z0 := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          rw [ha]
          change (i₂.toPEquiv z0).bind u₂.toPEquiv = (zeroHom P0 P0).toPEquiv z0
          rw [h2, Option.bind_some, pinjPow3_zeroHom_apply]
          let x₂' : Fin (3 ^ e) := x₂
          change (if x₂' = x₃ then some z0 else none) = none
          have hne₂ : x₂' ≠ x₃ := Ne.symm hx32
          simp [hne₂]
      rcases hcop P0 (zeroHom P0 P0) (zeroHom P0 P0) with ⟨u, _, huniq⟩
      have heq : u₁ = u₂ := (huniq u₁ hu1_spec).trans (huniq u₂ hu2_spec).symm
      have hev := congrArg (fun k : S ⟶ P0 ↦ k.toPEquiv x₃) heq
      have hz1 : u₁.toPEquiv x₃ = none := pinjPow3_zeroHom_apply S P0 x₃
      have hz2 : u₂.toPEquiv x₃ = some z0 := by
        change finSingletonPEquiv x₃ x₃ = some z0
        rw [finSingletonPEquiv_apply]
        simp [z0]
      rw [hz1, hz2] at hev
      cases hev

/-! ### Section 4: Examples `ex:nwc0` (`main.tex:1404-1419`) & `ex:nwc` (`main.tex:1503-1509`) -/

/-- The single object of the five-morphism join-inverse subcategory `NwcCat` of `PInj` on
`Fin 3` (`ex:nwc0`, `ex:nwc`). -/
inductive NwcCat : Type
  | obj : NwcCat

/-- The five partial identities on `{a, b, c}` (`Fin 3`) in `NwcCat`:
`zero` (`∅`), `g` (`{a}`), `h` (`{b}`), `f` (`{a, b}`), and `id` (`{a, b, c}`). -/
inductive NwcHom : Type
  | zero : NwcHom
  | g : NwcHom
  | h : NwcHom
  | f : NwcHom
  | id : NwcHom
  deriving DecidableEq

/-- Domain subset of each morphism in `NwcCat` inside `Fin 3`. -/
@[expose] def NwcHom.dom : NwcHom → Set (Fin 3)
  | .zero => ∅
  | .g => {0}
  | .h => {1}
  | .f => {0, 1}
  | .id => Set.univ

/-- Faithfully embed `NwcHom` as partial identities in `PInj.{0}` on `Fin 3`. -/
def NwcHom.toPInj (x : NwcHom) : (⟨Fin 3⟩ : PInj.{0}) ⟶ ⟨Fin 3⟩ :=
  match x with
  | .zero => ⟨{ toFun := fun _ ↦ none, invFun := fun _ ↦ none, inv := fun _ _ ↦ by simp }⟩
  | .g =>
    ⟨{ toFun := fun i ↦ if i = 0 then some 0 else none
       invFun := fun i ↦ if i = 0 then some 0 else none
       inv := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }⟩
  | .h =>
    ⟨{ toFun := fun i ↦ if i = 1 then some 1 else none
       invFun := fun i ↦ if i = 1 then some 1 else none
       inv := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }⟩
  | .f =>
    ⟨{ toFun := fun i ↦ if i = 2 then none else some i
       invFun := fun i ↦ if i = 2 then none else some i
       inv := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }⟩
  | .id => 𝟙 (⟨Fin 3⟩ : PInj.{0})

/-- Composition (meet) of partial identities in `NwcCat`. -/
@[expose] def NwcHom.comp : NwcHom → NwcHom → NwcHom
  | .id, y => y
  | x, .id => x
  | .zero, _ => .zero
  | _, .zero => .zero
  | .f, y => y
  | x, .f => x
  | .g, .g => .g
  | .h, .h => .h
  | .g, .h => .zero
  | .h, .g => .zero

/-- The embedding `NwcHom.toPInj` is injective (faithful subcategory of `PInj`). -/
theorem nwc_toPInj_injective : Function.Injective NwcHom.toPInj := by
  intro x y hxy
  cases x <;> cases y <;> try rfl
  all_goals
    exfalso
    have h0 := congrArg (fun k : (⟨Fin 3⟩ : PInj.{0}) ⟶ ⟨Fin 3⟩ ↦ k.toPEquiv 0) hxy
    have h1 := congrArg (fun k : (⟨Fin 3⟩ : PInj.{0}) ⟶ ⟨Fin 3⟩ ↦ k.toPEquiv 1) hxy
    have h2 := congrArg (fun k : (⟨Fin 3⟩ : PInj.{0}) ⟶ ⟨Fin 3⟩ ↦ k.toPEquiv 2) hxy
    simp [NwcHom.toPInj] at h0 h1 h2

/-- The embedding `NwcHom.toPInj` preserves composition. -/
theorem nwc_toPInj_comp (x y : NwcHom) : (x.comp y).toPInj = x.toPInj ≫ y.toPInj := by
  cases x <;> cases y <;>
    exact PInjHom.ext_apply fun a ↦ by
      rw [pinj_comp_apply]
      fin_cases a <;> simp [NwcHom.comp, NwcHom.toPInj]

instance : Category.{0} NwcCat where
  Hom _ _ := NwcHom
  id _ := .id
  comp := NwcHom.comp
  id_comp x := by cases x <;> rfl
  comp_id x := by cases x <;> rfl
  assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

instance : RestrictionCategory NwcCat where
  res x := x
  res_comp_self x := by cases x <;> rfl
  res_comm x y := by cases x <;> cases y <;> rfl
  res_comp_res _ _ := rfl
  comp_res x y := by cases x <;> cases y <;> rfl

instance : InverseCategory NwcCat where
  pinv x := x
  comp_pinv x := by cases x <;> rfl
  pinv_comp x := by cases x <;> rfl

/-- Join of an arbitrary subset of morphisms in `NwcCat`. -/
noncomputable def nwcSJoin (T : Set NwcHom) : NwcHom := by
  classical
  exact if NwcHom.id ∈ T then .id
    else if NwcHom.f ∈ T ∨ (NwcHom.g ∈ T ∧ NwcHom.h ∈ T) then .f
    else if NwcHom.g ∈ T then .g
    else if NwcHom.h ∈ T then .h
    else .zero

/-- View a `NwcHom` value as an endomorphism of `NwcCat.obj`. -/
def NwcHom.toHom (x : NwcHom) : NwcCat.obj ⟶ NwcCat.obj := x

private theorem nwc_resLE_iff_comp {A B : NwcCat} (x y : A ⟶ B) :
    ResLE x y ↔ NwcHom.comp x y = x := by
  rw [resLE_iff]; rfl

private theorem nwc_le_sJoin (T : Set NwcHom) (x : NwcHom) (hx : x ∈ T) :
    NwcHom.comp x (nwcSJoin T) = x := by
  classical
  unfold nwcSJoin
  cases x with
  | zero => split_ifs <;> rfl
  | g =>
    by_cases h1 : NwcHom.id ∈ T
    · simp only [h1, ↓reduceIte]; rfl
    · by_cases h2 : NwcHom.f ∈ T ∨ (NwcHom.g ∈ T ∧ NwcHom.h ∈ T)
      · simp only [h1, h2, ↓reduceIte]; rfl
      · simp only [h1, h2, ↓reduceIte]
        simp only [hx, ↓reduceIte]
        rfl
  | h =>
    by_cases h1 : NwcHom.id ∈ T
    · simp only [h1, ↓reduceIte]; rfl
    · by_cases h2 : NwcHom.f ∈ T ∨ (NwcHom.g ∈ T ∧ NwcHom.h ∈ T)
      · simp only [h1, h2, ↓reduceIte]; rfl
      · have hg : NwcHom.g ∉ T := fun hg ↦ h2 (Or.inr ⟨hg, hx⟩)
        simp only [h1, h2, ↓reduceIte]
        simp only [hg, hx, ↓reduceIte]
        rfl
  | f =>
    by_cases h1 : NwcHom.id ∈ T
    · simp only [h1, ↓reduceIte]; rfl
    · have h2 : NwcHom.f ∈ T ∨ (NwcHom.g ∈ T ∧ NwcHom.h ∈ T) := Or.inl hx
      simp only [h1, h2, ↓reduceIte]; rfl
  | id => simp only [hx, ↓reduceIte]; rfl

private theorem nwc_sJoin_le (T : Set NwcHom) (t : NwcHom)
    (ht : ∀ s ∈ T, NwcHom.comp s t = s) :
    NwcHom.comp (nwcSJoin T) t = nwcSJoin T := by
  classical
  unfold nwcSJoin
  split_ifs with h1 h2 h3 h4
  · exact ht .id h1
  · rcases h2 with hf | ⟨hg, hh⟩
    · exact ht .f hf
    · have hgt := ht .g hg
      have hht := ht .h hh
      cases t <;> simp [NwcHom.comp] at hgt hht ⊢
  · exact ht .g h3
  · exact ht .h h4
  · cases t <;> rfl

private theorem nwc_sJoin_comp (T : Set NwcHom) (y : NwcHom) :
    NwcHom.comp (nwcSJoin T) y = nwcSJoin ((NwcHom.comp · y) '' T) := by
  classical
  have hanti : ∀ a b : NwcHom, NwcHom.comp a b = a → NwcHom.comp b a = b → a = b := by
    intro a b h1 h2
    cases a <;> cases b <;> simp [NwcHom.comp] at h1 h2 ⊢
  have h1 : ∀ s ∈ T, NwcHom.comp (NwcHom.comp s y) (NwcHom.comp (nwcSJoin T) y) =
      NwcHom.comp s y := by
    intro s hs
    have hle := nwc_le_sJoin T s hs
    cases s <;> cases y <;> cases hq : nwcSJoin T <;> simp [NwcHom.comp, hq] at hle ⊢
  have hle1 : NwcHom.comp (nwcSJoin ((NwcHom.comp · y) '' T)) (NwcHom.comp (nwcSJoin T) y) =
      nwcSJoin ((NwcHom.comp · y) '' T) := by
    apply nwc_sJoin_le
    rintro _ ⟨s, hs, rfl⟩
    exact h1 s hs
  have hle2 : NwcHom.comp (NwcHom.comp (nwcSJoin T) y) (nwcSJoin ((NwcHom.comp · y) '' T)) =
      NwcHom.comp (nwcSJoin T) y := by
    have hmem : ∀ s ∈ T, NwcHom.comp (NwcHom.comp s y) (nwcSJoin ((NwcHom.comp · y) '' T)) =
        NwcHom.comp s y := fun s hs ↦ nwc_le_sJoin _ _ ⟨s, hs, rfl⟩
    generalize nwcSJoin ((NwcHom.comp · y) '' T) = R at hmem ⊢
    unfold nwcSJoin
    split_ifs with hi hf hg hh
    · exact hmem .id hi
    · rcases hf with hf' | ⟨hg', hh'⟩
      · exact hmem .f hf'
      · have hgm := hmem .g hg'
        have hhm := hmem .h hh'
        cases y <;> cases R <;> simp [NwcHom.comp] at hgm hhm ⊢
    · exact hmem .g hg
    · exact hmem .h hh
    · cases y <;> cases R <;> rfl
  exact hanti _ _ hle2 hle1

noncomputable instance : JoinInverseCategory NwcCat where
  sJoin T _ := nwcSJoin T
  le_sJoin := fun {_ _} {T} _ s hs ↦ by
    exact (nwc_resLE_iff_comp _ _).mpr (nwc_le_sJoin T s hs)
  sJoin_le := fun {_ _} {T} _ t ht ↦ by
    exact (nwc_resLE_iff_comp _ _).mpr
      (nwc_sJoin_le T t fun s hs ↦ (nwc_resLE_iff_comp s t).mp (ht s hs))
  res_sJoin := fun {_ _} {T} _ ↦ by
    change nwcSJoin T = nwcSJoin (id '' T)
    rw [Set.image_id]
  sJoin_comp := fun {_ _ _} {T} _ y ↦ by
    exact nwc_sJoin_comp T y
  comp_sJoin := fun {_ _ _} y {T} _ ↦ by
    have hcomm : ∀ a b : NwcHom, NwcHom.comp a b = NwcHom.comp b a := by
      intro a b; cases a <;> cases b <;> rfl
    change NwcHom.comp y (nwcSJoin T) = nwcSJoin ((NwcHom.comp y ·) '' T)
    rw [hcomm, nwc_sJoin_comp]
    congr 1
    ext z
    simp only [Set.mem_image]
    constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, hcomm _ _⟩

private theorem nwc_binJoin_eq (x y : NwcCat.obj ⟶ NwcCat.obj) (hxy : InvCompat x y) :
    binJoin x y hxy = nwcSJoin {x, y} := by
  have heq : binJoin x y hxy = sJoin {x, y} (setInvCompat_pair hxy) := by
    refine (sJoin_eq_of_isLUB (setInvCompat_pair hxy) ?_ ?_).symm
    · intro k hk
      rcases hk with rfl | rfl
      · exact le_binJoin_left hxy
      · exact le_binJoin_right hxy
    · intro t ht
      exact binJoin_le hxy (ht x (Set.mem_insert _ _))
        (ht y (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact heq

/-- Example `ex:nwc0` (`main.tex:1413-1414`): `𝟙` is weakly non-decomposable in `NwcCat`. -/
theorem nwc_id_wnd : IsWeaklyNonDecomposable (𝟙 NwcCat.obj) := by
  rw [isWeaklyNonDecomposable_iff]
  intro x y hxy heq
  rw [nwc_binJoin_eq] at heq
  rw [nwc_resLE_iff_comp, nwc_resLE_iff_comp]
  cases x <;> cases y <;> simp [nwcSJoin, NwcHom.comp] at heq ⊢

/-- Example `ex:nwc0` (`main.tex:1414-1416`): `f = g ∨ h` is NOT weakly non-decomposable in
`NwcCat` (showing `wnd` is not downwards closed). -/
theorem nwc_f_not_wnd : ¬ IsWeaklyNonDecomposable NwcHom.f.toHom := by
  rw [isWeaklyNonDecomposable_iff]
  intro hw
  have hgh : InvCompat NwcHom.g.toHom NwcHom.h.toHom := by
    rw [invCompat_iff]
    exact ⟨by rw [resCompat_iff]; rfl, by rw [resCompat_iff]; rfl⟩
  have hf : NwcHom.f.toHom = binJoin NwcHom.g.toHom NwcHom.h.toHom hgh := by
    rw [nwc_binJoin_eq]
    change NwcHom.f = nwcSJoin {NwcHom.g, NwcHom.h}
    simp [nwcSJoin]
  rcases hw NwcHom.g.toHom NwcHom.h.toHom hgh hf with hle | hle
  · rw [nwc_resLE_iff_comp] at hle; cases hle
  · rw [nwc_resLE_iff_comp] at hle; cases hle

/-- Example `ex:nwc` (`main.tex:1503-1509`): `NwcCat` is NOT weakly consistent. -/
theorem nwc_not_weaklyConsistent : ¬ IsWeaklyConsistent NwcCat := by
  rw [isWeaklyConsistent_iff]
  intro hwc
  have hf_wnd : IsWeaklyNonDecomposable (𝟙 NwcCat.obj ≫ NwcHom.f.toHom) :=
    hwc (𝟙 NwcCat.obj) NwcHom.f.toHom nwc_id_wnd
  rw [Category.id_comp] at hf_wnd
  exact nwc_f_not_wnd hf_wnd

/-- Example `ex:nwc` (`main.tex:1503-1509`): `NwcCat` is NOT weakly pattern-matching. -/
theorem nwc_not_weaklyPatternMatching : ¬ IsWeaklyPatternMatching NwcCat :=
  fun hpm ↦ nwc_not_weaklyConsistent (weaklyConsistent_of_patternMatching hpm)

/-! ### Section 5: Example `ex:lndnsnd` (`main.tex:1562-1571`) -/

/-- The single object of the three-morphism join-inverse subcategory `LndNotSndCat` of `PInj`
on `Fin 2` (`ex:lndnsnd`). -/
inductive LndNotSndCat : Type
  | obj : LndNotSndCat

/-- The three partial identities on `{a, b}` (`Fin 2`): `zero` (`∅`), `f` (`{a}`), and
`id` (`{a, b}`). -/
inductive LndNotSndHom : Type
  | zero : LndNotSndHom
  | f : LndNotSndHom
  | id : LndNotSndHom
  deriving DecidableEq

/-- Faithfully embed `LndNotSndHom` into `PInj.{0}` on `Fin 2`. -/
def LndNotSndHom.toPInj : LndNotSndHom → ((⟨Fin 2⟩ : PInj.{0}) ⟶ ⟨Fin 2⟩)
  | .zero => ⟨{ toFun := fun _ ↦ none, invFun := fun _ ↦ none, inv := fun _ _ ↦ by simp }⟩
  | .f =>
    ⟨{ toFun := fun i ↦ if i = 0 then some 0 else none
       invFun := fun i ↦ if i = 0 then some 0 else none
       inv := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }⟩
  | .id => 𝟙 (⟨Fin 2⟩ : PInj.{0})

/-- Composition (meet) on the 3-element chain `zero < f < id`. -/
@[expose] def LndNotSndHom.comp : LndNotSndHom → LndNotSndHom → LndNotSndHom
  | .id, y => y
  | x, .id => x
  | .zero, _ => .zero
  | _, .zero => .zero
  | .f, .f => .f

/-- Injectivity of `LndNotSndHom.toPInj`. -/
theorem lndNotSnd_toPInj_injective : Function.Injective LndNotSndHom.toPInj := by
  intro x y hxy
  cases x <;> cases y <;> try rfl
  all_goals
    exfalso
    have h0 := congrArg (fun k : (⟨Fin 2⟩ : PInj.{0}) ⟶ ⟨Fin 2⟩ ↦ k.toPEquiv 0) hxy
    have h1 := congrArg (fun k : (⟨Fin 2⟩ : PInj.{0}) ⟶ ⟨Fin 2⟩ ↦ k.toPEquiv 1) hxy
    simp [LndNotSndHom.toPInj] at h0 h1

instance : Category.{0} LndNotSndCat where
  Hom _ _ := LndNotSndHom
  id _ := .id
  comp := LndNotSndHom.comp
  id_comp x := by cases x <;> rfl
  comp_id x := by cases x <;> rfl
  assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

instance : RestrictionCategory LndNotSndCat where
  res x := x
  res_comp_self x := by cases x <;> rfl
  res_comm x y := by cases x <;> cases y <;> rfl
  res_comp_res _ _ := rfl
  comp_res x y := by cases x <;> cases y <;> rfl

instance : InverseCategory LndNotSndCat where
  pinv x := x
  comp_pinv x := by cases x <;> rfl
  pinv_comp x := by cases x <;> rfl

/-- Join on the 3-element chain `LndNotSndHom`. -/
noncomputable def lndNotSndSJoin (T : Set LndNotSndHom) : LndNotSndHom := by
  classical
  exact if LndNotSndHom.id ∈ T then .id
    else if LndNotSndHom.f ∈ T then .f
    else .zero

private theorem lndNotSnd_resLE_iff_comp {A B : LndNotSndCat} (x y : A ⟶ B) :
    ResLE x y ↔ LndNotSndHom.comp x y = x := by
  rw [resLE_iff]; rfl

private theorem lndNotSnd_le_sJoin (T : Set LndNotSndHom) (x : LndNotSndHom) (hx : x ∈ T) :
    LndNotSndHom.comp x (lndNotSndSJoin T) = x := by
  classical
  unfold lndNotSndSJoin
  cases x with
  | zero => split_ifs <;> rfl
  | f =>
    by_cases h1 : LndNotSndHom.id ∈ T
    · simp [h1, LndNotSndHom.comp]
    · simp [h1, hx, LndNotSndHom.comp]
  | id => simp [hx, LndNotSndHom.comp]

private theorem lndNotSnd_sJoin_le (T : Set LndNotSndHom) (t : LndNotSndHom)
    (ht : ∀ s ∈ T, LndNotSndHom.comp s t = s) :
    LndNotSndHom.comp (lndNotSndSJoin T) t = lndNotSndSJoin T := by
  classical
  unfold lndNotSndSJoin
  split_ifs with h1 h2
  · exact ht .id h1
  · exact ht .f h2
  · cases t <;> rfl

private theorem lndNotSnd_sJoin_comp (T : Set LndNotSndHom) (y : LndNotSndHom) :
    LndNotSndHom.comp (lndNotSndSJoin T) y =
      lndNotSndSJoin ((LndNotSndHom.comp · y) '' T) := by
  classical
  have hanti : ∀ a b : LndNotSndHom,
      LndNotSndHom.comp a b = a → LndNotSndHom.comp b a = b → a = b := by
    intro a b h1 h2
    cases a <;> cases b <;> simp [LndNotSndHom.comp] at h1 h2 ⊢
  have hle1 : LndNotSndHom.comp (lndNotSndSJoin ((LndNotSndHom.comp · y) '' T))
      (LndNotSndHom.comp (lndNotSndSJoin T) y) =
      lndNotSndSJoin ((LndNotSndHom.comp · y) '' T) := by
    apply lndNotSnd_sJoin_le
    rintro _ ⟨s, hs, rfl⟩
    have hle := lndNotSnd_le_sJoin T s hs
    cases s <;> cases y <;> cases hq : lndNotSndSJoin T <;>
      simp [LndNotSndHom.comp, hq] at hle ⊢
  have hle2 : LndNotSndHom.comp (LndNotSndHom.comp (lndNotSndSJoin T) y)
      (lndNotSndSJoin ((LndNotSndHom.comp · y) '' T)) =
      LndNotSndHom.comp (lndNotSndSJoin T) y := by
    have hmem : ∀ s ∈ T, LndNotSndHom.comp (LndNotSndHom.comp s y)
        (lndNotSndSJoin ((LndNotSndHom.comp · y) '' T)) =
        LndNotSndHom.comp s y := fun s hs ↦ lndNotSnd_le_sJoin _ _ ⟨s, hs, rfl⟩
    generalize lndNotSndSJoin ((LndNotSndHom.comp · y) '' T) = R at hmem ⊢
    unfold lndNotSndSJoin
    split_ifs with hi hf
    · exact hmem .id hi
    · exact hmem .f hf
    · cases y <;> cases R <;> rfl
  exact hanti _ _ hle2 hle1

noncomputable instance : JoinInverseCategory LndNotSndCat where
  sJoin T _ := lndNotSndSJoin T
  le_sJoin := fun {_ _} {T} _ s hs ↦ by
    exact (lndNotSnd_resLE_iff_comp _ _).mpr (lndNotSnd_le_sJoin T s hs)
  sJoin_le := fun {_ _} {T} _ t ht ↦ by
    exact (lndNotSnd_resLE_iff_comp _ _).mpr
      (lndNotSnd_sJoin_le T t fun s hs ↦ (lndNotSnd_resLE_iff_comp s t).mp (ht s hs))
  res_sJoin := fun {_ _} {T} _ ↦ by
    change lndNotSndSJoin T = lndNotSndSJoin (id '' T)
    rw [Set.image_id]
  sJoin_comp := fun {_ _ _} {T} _ y ↦ by
    exact lndNotSnd_sJoin_comp T y
  comp_sJoin := fun {_ _ _} y {T} _ ↦ by
    have hcomm : ∀ a b : LndNotSndHom, LndNotSndHom.comp a b = LndNotSndHom.comp b a := by
      intro a b; cases a <;> cases b <;> rfl
    change LndNotSndHom.comp y (lndNotSndSJoin T) =
      lndNotSndSJoin ((LndNotSndHom.comp y ·) '' T)
    rw [hcomm, lndNotSnd_sJoin_comp]
    congr 1
    ext z
    simp only [Set.mem_image]
    constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, hcomm _ _⟩

/-- Example `ex:lndnsnd` (`main.tex:1562-1571`): `𝟙` is linearly non-decomposable in
`LndNotSndCat`. -/
theorem lndNotSnd_id_lnd : IsLinearlyNonDecomposable (𝟙 LndNotSndCat.obj) := by
  rw [isLinearlyNonDecomposable_iff]
  intro x y _ _
  rw [lndNotSnd_resLE_iff_comp, lndNotSnd_resLE_iff_comp]
  cases x <;> cases y <;> simp [LndNotSndHom.comp]

/-- Example `ex:lndnsnd` (`main.tex:1562-1571`): `𝟙` is NOT strongly non-decomposable in
`LndNotSndCat`. -/
theorem lndNotSnd_id_not_snd : ¬ IsStronglyNonDecomposable (𝟙 LndNotSndCat.obj) := by
  rw [isStronglyNonDecomposable_iff_le_eq_zero_or_eq]
  push Not
  refine ⟨LndNotSndHom.f, (lndNotSnd_resLE_iff_comp _ _).mpr rfl, ?_, fun h ↦ by cases h⟩
  have hz : zeroHom LndNotSndCat.obj LndNotSndCat.obj = LndNotSndHom.zero := by
    rw [zeroHom_eq_sJoin]
    change lndNotSndSJoin ∅ = .zero
    simp [lndNotSndSJoin]
  rw [hz]
  intro h
  cases h

/-! ### Section 6: Intended-Domain Non-Vacuity Witnesses (`PInj` and `SubPId⊕_{a,b,c}`) -/

/-- The closed unit constant value `()` in the minimal `unit`-only signature. -/
abbrev unitVal : Val minimalEnumSig ℕ :=
  .const PUnit.unit PUnit.unit

/-- The base `unit` type in the minimal `unit`-only signature. -/
abbrev unitTy : ValType minimalEnumSig :=
  .enum PUnit.unit

/-- Typing derivation `⊢_v () : unit` for `unitVal`. -/
theorem unitVal_typing : ValTyping ([] : Ctx minimalEnumSig ℕ) unitVal unitTy :=
  ValTyping.const (S := minimalEnumSig) PUnit.unit PUnit.unit

private theorem swap_redex_step :
    Step (.app (swapIso (S := minimalEnumSig) 0) (.val (.inl unitVal)))
      (.val (.inr unitVal)) := by
  have hm : ValMatch (fun n ↦ if n = 0 then some unitVal else none) (.inl (.var 0))
      (.inl unitVal) :=
    .inl (.var 0 unitVal (by simp) (fun y hy ↦ by simp [hy]))
  simpa [Val.subst_inr, Val.subst_var] using
    Step.redex (ω := swapIso (S := minimalEnumSig) 0) List.mem_cons_self hm

/-- Intended-domain non-vacuity witness in `PInj.{0}`: concrete instantiation of `soundness`,
`adequacy`, `adequacy_of_reduces_to_val`, and `denoteClosedVal_lnd` on the non-degenerate sum-swap
term `ω (inl ()) → inr () : unit ⊕ unit`. -/
theorem pinj_swap_adequacy_witness :
    let I := minimalEnumInterpretation PInj.{0}
    let t₁ : Term minimalEnumSig ℕ := .app (swapIso 0) (.val (.inl unitVal))
    let t₂ : Term minimalEnumSig ℕ := .val (.inr unitVal)
    let ht₁ : TermTyping t₁ (.sum unitTy unitTy) :=
      .app (.val (.inl unitVal_typing)) (swapIso_typing 0 unitTy unitTy)
    let ht₂ : TermTyping t₂ (.sum unitTy unitTy) :=
      .val (.inr unitVal_typing)
    denoteTerm I ht₁ = denoteTerm I ht₂ ∧
    OpEquiv t₁ t₂ ∧
    OpEquivLiteral t₁ t₂ ∧
    IsLinearlyNonDecomposable (denoteVal I (.inr unitVal_typing :
      ValTyping ([] : Ctx minimalEnumSig ℕ) (.inr unitVal) (.sum unitTy unitTy))) := by
  dsimp only
  let I := minimalEnumInterpretation PInj.{0}
  let ht₁ : TermTyping (.app (swapIso 0) (.val (.inl unitVal))) (.sum unitTy unitTy) :=
    .app (.val (.inl unitVal_typing)) (swapIso_typing 0 unitTy unitTy)
  let ht₂ : TermTyping (.val (.inr unitVal)) (.sum unitTy unitTy) :=
    .val (.inr unitVal_typing)
  have hden : denoteTerm I ht₁ = denoteTerm I ht₂ :=
    soundness I ht₁ ht₂ swap_redex_step
  have hop : OpEquiv (.app (swapIso 0) (.val (.inl unitVal))) (.val (.inr unitVal)) :=
    (adequacy I ht₁ ht₂ pinj_id1_ne_zero).mpr hden
  have hlit : OpEquivLiteral (.app (swapIso 0) (.val (.inl unitVal))) (.val (.inr unitVal)) :=
    (adequacy_of_reduces_to_val I ht₁ ht₂ pinj_id1_ne_zero
      (Or.inl ⟨.inr unitVal, Relation.ReflTransGen.single swap_redex_step⟩)).mpr hden
  have hlnd : IsLinearlyNonDecomposable (denoteVal I (.inr unitVal_typing :
      ValTyping ([] : Ctx minimalEnumSig ℕ) (.inr unitVal) (.sum unitTy unitTy))) :=
    denoteClosedVal_lnd I _ pinj_id1_lnd
  exact ⟨hden, hop, hlit, hlnd⟩

/-- Intended-domain non-vacuity witness in `SubPId⊕_{a,b,c}` (an `lnd`, non-`snd` model):
concrete instantiation of `soundness`, `adequacy`, `adequacy_of_reduces_to_val`, and
`denoteClosedVal_lnd` on the non-degenerate sum-swap term `ω (inl ()) → inr () : unit ⊕ unit`. -/
theorem subPIdPlus_swap_adequacy_witness :
    let I := minimalEnumInterpretation SubPIdPlus.{0}
    let t₁ : Term minimalEnumSig ℕ := .app (swapIso 0) (.val (.inl unitVal))
    let t₂ : Term minimalEnumSig ℕ := .val (.inr unitVal)
    let ht₁ : TermTyping t₁ (.sum unitTy unitTy) :=
      .app (.val (.inl unitVal_typing)) (swapIso_typing 0 unitTy unitTy)
    let ht₂ : TermTyping t₂ (.sum unitTy unitTy) :=
      .val (.inr unitVal_typing)
    denoteTerm I ht₁ = denoteTerm I ht₂ ∧
    OpEquiv t₁ t₂ ∧
    OpEquivLiteral t₁ t₂ ∧
    IsLinearlyNonDecomposable (denoteVal I (.inr unitVal_typing :
      ValTyping ([] : Ctx minimalEnumSig ℕ) (.inr unitVal) (.sum unitTy unitTy))) := by
  dsimp only
  let I := minimalEnumInterpretation SubPIdPlus.{0}
  let ht₁ : TermTyping (.app (swapIso 0) (.val (.inl unitVal))) (.sum unitTy unitTy) :=
    .app (.val (.inl unitVal_typing)) (swapIso_typing 0 unitTy unitTy)
  let ht₂ : TermTyping (.val (.inr unitVal)) (.sum unitTy unitTy) :=
    .val (.inr unitVal_typing)
  have hden : denoteTerm I ht₁ = denoteTerm I ht₂ :=
    soundness I ht₁ ht₂ swap_redex_step
  have hop : OpEquiv (.app (swapIso 0) (.val (.inl unitVal))) (.val (.inr unitVal)) :=
    (adequacy I ht₁ ht₂ subPIdPlus_id1_ne_zero).mpr hden
  have hlit : OpEquivLiteral (.app (swapIso 0) (.val (.inl unitVal))) (.val (.inr unitVal)) :=
    (adequacy_of_reduces_to_val I ht₁ ht₂ subPIdPlus_id1_ne_zero
      (Or.inl ⟨.inr unitVal, Relation.ReflTransGen.single swap_redex_step⟩)).mpr hden
  have hlnd : IsLinearlyNonDecomposable (denoteVal I (.inr unitVal_typing :
      ValTyping ([] : Ctx minimalEnumSig ℕ) (.inr unitVal) (.sum unitTy unitTy))) :=
    denoteClosedVal_lnd I _ subPIdPlus_id1_lnd
  exact ⟨hden, hop, hlit, hlnd⟩

/-! ### Section 7: Counterexamples for `## Formalization Notes` (Standard Lean Axioms) -/

/-- Counterexample 1 (`def:join`, `main.tex:864-886`): in `PInj.{0}`, there exist two
restriction-compatible morphisms `f, g : Fin 2 ⟶ PUnit` (disjoint domains, both mapping to
`PUnit.unit`) that admit NO common upper bound under `ResLE` (so joins in an inverse category
require inverse compatibility `InvCompat`, not merely `ResCompat`). -/
theorem pinj_resCompat_no_upper_bound :
    ∃ (f g : (⟨Fin 2⟩ : PInj.{0}) ⟶ ⟨PUnit⟩),
      ResCompat f g ∧ ∀ u : (⟨Fin 2⟩ : PInj.{0}) ⟶ ⟨PUnit⟩, ¬ (ResLE f u ∧ ResLE g u) := by
  let f : (⟨Fin 2⟩ : PInj.{0}) ⟶ ⟨PUnit⟩ :=
    ⟨{ toFun := fun i ↦ if i = 0 then some PUnit.unit else none
       invFun := fun _ ↦ some 0
       inv := fun a b ↦ by cases b; fin_cases a <;> decide }⟩
  let g : (⟨Fin 2⟩ : PInj.{0}) ⟶ ⟨PUnit⟩ :=
    ⟨{ toFun := fun i ↦ if i = 1 then some PUnit.unit else none
       invFun := fun _ ↦ some 1
       inv := fun a b ↦ by cases b; fin_cases a <;> decide }⟩
  refine ⟨f, g, ?_, ?_⟩
  · rw [pinj_resCompat_iff]
    intro a b₁ b₂ hf hg
    fin_cases a <;> simp [f, g] at hf hg
  · rintro u ⟨hfu, hgu⟩
    have hinv : InvCompat f g := invCompat_of_has_upper_bound hfu hgu
    have hsym := (pinj_resCompat_iff (f := pinv f) (g := pinv g)).mp
      ((invCompat_iff f g).mp hinv).2
    have h01 : (0 : Fin 2) = 1 := hsym PUnit.unit 0 1 rfl rfl
    exact absurd h01 (by decide)

/-- Counterexample 2 (`def:snd`, `main.tex:1375-1379`): under the literal definition of `snd`
without `f ≠ g`, even `𝟙 (𝟙_ PInj.{0})` fails `IsStronglyNonDecomposableLiteral`, whereas it
satisfies the repaired `IsStronglyNonDecomposable`. -/
theorem pinj_id1_not_snd_literal :
    ¬ IsStronglyNonDecomposableLiteral (𝟙 (𝟙_ PInj.{0})) ∧
    IsStronglyNonDecomposable (𝟙 (𝟙_ PInj.{0})) :=
  ⟨fun h ↦ pinj_id1_ne_zero ((isStronglyNonDecomposableLiteral_iff_eq_zero _).mp h), pinj_id1_snd⟩

/-- Counterexample 3 (`main.tex:1089-1095`): in `PInj.{0}`, two total morphisms out of `𝟙_ PInj`
can never be domain-disjoint (`DisjointHom f g`), motivating codomain-disjointness
`DisjointHom (pinv f) (pinv g)` for enumeration constants. -/
theorem pinj_total_disjointHom_false {B : PInj.{0}} (f g : 𝟙_ PInj.{0} ⟶ B)
    (hf : IsTotal f) (hg : IsTotal g) : ¬ DisjointHom f g :=
  fun hdisj ↦ pinj_id1_ne_zero (total_disjointHom_forces_id_eq_zero hf hg hdisj)

/-- Counterexample 4a (`def:opeq`, `th:adeq`, `main.tex:1798-1807`): for partial (non-exhaustive)
pattern matching, two closed well-typed stuck terms in `PInj.{0}` have equal denotations (`0`)
and are Kleene-equivalent (`OpEquiv`), yet fail the literal `OpEquivLiteral` (which is not even
reflexive on stuck terms). -/
theorem adequacy_literal_stuck_counterexample :
    let I := minimalEnumInterpretation PInj.{0}
    let ω₁ : Iso minimalEnumSig ℕ := ⟨[(.inl unitVal, unitVal)]⟩
    let ω₂ : Iso minimalEnumSig ℕ := ⟨[(.inr unitVal, unitVal)]⟩
    let t₁ : Term minimalEnumSig ℕ := .app ω₁ (.val (.inr unitVal))
    let t₂ : Term minimalEnumSig ℕ := .app ω₂ (.val (.inl unitVal))
    ∃ (ht₁ : TermTyping t₁ unitTy) (ht₂ : TermTyping t₂ unitTy),
      denoteTerm I ht₁ = denoteTerm I ht₂ ∧
      OpEquiv t₁ t₂ ∧
      ¬ OpEquivLiteral t₁ t₂ ∧
      ¬ OpEquivLiteral t₁ t₁ := by
  dsimp only
  let I := minimalEnumInterpretation PInj.{0}
  let ω₁ : Iso minimalEnumSig ℕ := ⟨[(.inl unitVal, unitVal)]⟩
  let ω₂ : Iso minimalEnumSig ℕ := ⟨[(.inr unitVal, unitVal)]⟩
  let t₁ : Term minimalEnumSig ℕ := .app ω₁ (.val (.inr unitVal))
  let t₂ : Term minimalEnumSig ℕ := .app ω₂ (.val (.inl unitVal))
  have hω₁ : IsoTyping ω₁ (.sum unitTy unitTy) unitTy := by
    rw [isoTyping_iff]
    refine ⟨?_, fun i j hi hj hij ↦ by simp [ω₁] at hi hj; omega⟩
    intro c hc; simp only [ω₁, List.mem_singleton] at hc; subst hc
    exact ⟨[], .inl unitVal_typing, unitVal_typing⟩
  have hω₂ : IsoTyping ω₂ (.sum unitTy unitTy) unitTy := by
    rw [isoTyping_iff]
    refine ⟨?_, fun i j hi hj hij ↦ by simp [ω₂] at hi hj; omega⟩
    intro c hc; simp only [ω₂, List.mem_singleton] at hc; subst hc
    exact ⟨[], .inr unitVal_typing, unitVal_typing⟩
  let ht₁ : TermTyping t₁ unitTy :=
    .app (.val (.inr unitVal_typing)) hω₁
  let ht₂ : TermTyping t₂ unitTy :=
    .app (.val (.inl unitVal_typing)) hω₂
  have hno₁ : ∀ v, ¬ Reduces t₁ (.val v) := by
    intro v hred
    dsimp only [t₁] at hred
    rcases Relation.ReflTransGen.cases_head hred with heq | ⟨_, hstep, _⟩
    · cases heq
    · cases hstep with
      | app hsub => cases hsub
      | redex hc hm =>
        simp only [ω₁, List.mem_singleton] at hc
        rcases Prod.mk.inj hc with ⟨rfl, _⟩
        cases hm
  have hno₂ : ∀ v, ¬ Reduces t₂ (.val v) := by
    intro v hred
    dsimp only [t₂] at hred
    rcases Relation.ReflTransGen.cases_head hred with heq | ⟨_, hstep, _⟩
    · cases heq
    · cases hstep with
      | app hsub => cases hsub
      | redex hc hm =>
        simp only [ω₂, List.mem_singleton] at hc
        rcases Prod.mk.inj hc with ⟨rfl, _⟩
        cases hm
  have hop : OpEquiv t₁ t₂ :=
    opEquiv_iff.mpr fun v ↦ ⟨fun h ↦ False.elim (hno₁ v h), fun h ↦ False.elim (hno₂ v h)⟩
  have hden : denoteTerm I ht₁ = denoteTerm I ht₂ :=
    (adequacy I ht₁ ht₂ pinj_id1_ne_zero).mp hop
  refine ⟨ht₁, ht₂, hden, hop, ?_, ?_⟩
  · rw [opEquivLiteral_iff]; rintro ⟨v, hv, _⟩; exact hno₁ v hv
  · rw [opEquivLiteral_iff]; rintro ⟨v, hv, _⟩; exact hno₁ v hv

/-- The degenerate one-object, one-morphism join inverse rig category (`𝟙 1 = 0`). -/
inductive TrivRigCat : Type
  | star : TrivRigCat

instance : Category.{0} TrivRigCat where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : RestrictionCategory TrivRigCat where
  res _ := PUnit.unit
  res_comp_self _ := rfl
  res_comm _ _ := rfl
  res_comp_res _ _ := rfl
  comp_res _ _ := rfl

instance : InverseCategory TrivRigCat where
  pinv _ := PUnit.unit
  comp_pinv _ := rfl
  pinv_comp _ := rfl

instance : JoinInverseCategory TrivRigCat where
  sJoin _ _ := PUnit.unit
  le_sJoin _ _ _ := (resLE_iff _ _).mpr rfl
  sJoin_le _ _ _ := (resLE_iff _ _).mpr rfl
  res_sJoin := fun {_ _} {_} _ ↦ rfl
  sJoin_comp := fun {_ _ _} {_} _ _ ↦ rfl
  comp_sJoin := fun {_ _ _} _ {_} _ ↦ rfl

instance : MonoidalCategory TrivRigCat where
  tensorObj _ _ := .star
  tensorUnit := .star
  tensorHom _ _ := PUnit.unit
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := Iso.refl (TrivRigCat.star : TrivRigCat)
  leftUnitor _ := Iso.refl (TrivRigCat.star : TrivRigCat)
  rightUnitor _ := Iso.refl (TrivRigCat.star : TrivRigCat)
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : SymmetricCategory TrivRigCat where
  braiding _ _ := Iso.refl (TrivRigCat.star : TrivRigCat)
  braiding_naturality_right := fun _ _ _ _ ↦ rfl
  braiding_naturality_left := fun _ _ ↦ rfl
  hexagon_forward := fun _ _ _ ↦ rfl
  hexagon_reverse := fun _ _ _ ↦ rfl
  symmetry := fun _ _ ↦ rfl

instance : DisjointnessTensor TrivRigCat where
  sumFunctor :=
    { obj := fun _ ↦ .star
      map := fun _ ↦ PUnit.unit
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  zeroObj := .star
  sumLeftUnitor _ := Iso.refl (TrivRigCat.star : TrivRigCat)
  sumRightUnitor _ := Iso.refl (TrivRigCat.star : TrivRigCat)
  inl _ _ := PUnit.unit
  inr _ _ := PUnit.unit
  inl_total _ _ := (isTotal_iff _).mpr rfl
  inr_total _ _ := (isTotal_iff _).mpr rfl
  inl_inr_disjoint _ _ := rfl

instance : JoinInverseRigCategory TrivRigCat where
  tensorHom_sJoin_right := fun {_ _ _ _} _ {_} _ ↦ rfl
  tensorHom_sJoin_left := fun {_ _ _ _} {_} _ _ ↦ rfl
  sumMap_sJoin_right := fun {_ _ _ _} _ {_} _ _ ↦ rfl
  sumMap_sJoin_left := fun {_ _ _ _} {_} _ _ _ ↦ rfl
  sumMap_zero_zero _ _ _ _ := rfl
  distribIso _ _ _ := Iso.refl (TrivRigCat.star : TrivRigCat)

/-- Counterexample 4b (`lem:vadeq`, `th:adeq`, `main.tex:1787-1807`): in the degenerate join
inverse rig category `TrivRigCat`, `𝟙 1` is both `snd` and `lnd` (because `𝟙 1 = 0`), yet the
distinct closed values `inl ()` and `inr ()` of type `unit ⊕ unit` have equal denotations while
failing both `OpEquiv` and `OpEquivLiteral`. This demonstrates the necessity of the non-degeneracy
hypothesis `𝟙 (𝟙_ C) ≠ zeroHom _ _` in `values_adequacy` and `adequacy`. -/
theorem adequacy_trivial_cat_counterexample :
    let I := minimalEnumInterpretation TrivRigCat
    let t₁ : Term minimalEnumSig ℕ := .val (.inl unitVal)
    let t₂ : Term minimalEnumSig ℕ := .val (.inr unitVal)
    let ht₁ : TermTyping t₁ (.sum unitTy unitTy) :=
      .val (.inl unitVal_typing)
    let ht₂ : TermTyping t₂ (.sum unitTy unitTy) :=
      .val (.inr unitVal_typing)
    IsStronglyNonDecomposable (𝟙 (𝟙_ TrivRigCat)) ∧
    IsLinearlyNonDecomposable (𝟙 (𝟙_ TrivRigCat)) ∧
    denoteTerm I ht₁ = denoteTerm I ht₂ ∧
    ¬ OpEquiv t₁ t₂ ∧
    ¬ OpEquivLiteral t₁ t₂ := by
  dsimp only
  have hsnd : IsStronglyNonDecomposable (𝟙 (𝟙_ TrivRigCat)) := by
    rw [isStronglyNonDecomposable_iff_le_eq_zero_or_eq]
    intro f _
    exact Or.inl rfl
  have hlnd : IsLinearlyNonDecomposable (𝟙 (𝟙_ TrivRigCat)) := snd_implies_lnd hsnd
  have hval_red : ∀ (v w : Val minimalEnumSig ℕ), Reduces (.val v) (.val w) → v = w := by
    intro v w hred
    rcases Relation.ReflTransGen.cases_head hred with heq | ⟨_, hstep, _⟩
    · exact Term.val.inj heq
    · cases hstep
  refine ⟨hsnd, hlnd, rfl, ?_, ?_⟩
  · rw [opEquiv_iff]
    intro hop
    have hred := (hop (.inl unitVal)).mp Relation.ReflTransGen.refl
    have heq := hval_red (.inr unitVal) (.inl unitVal) hred
    cases heq
  · rw [opEquivLiteral_iff]
    rintro ⟨v, h₁, h₂⟩
    have heq1 := hval_red (.inl unitVal) v h₁
    have heq2 := hval_red (.inr unitVal) v h₂
    have heq := heq1.trans heq2.symm
    cases heq

end Papers.arxiv_2109_05837

end

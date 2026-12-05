module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "The chromatic number of a
   two families of generalized Kneser graphs related to finite generalized quadrangles and
   finite projective 3-spaces", arXiv:2102.06688, https://arxiv.org/abs/2102.06688. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06688.PGDefs

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incidence and Line-Intersection Bounds for Chambers of `PG(3, q)`

This module establishes the chamber-counting and line-intersection bounds of Section 3 of
Klaus Metsch (arXiv:2102.06688):
- `lemma_3_2_point`, `lemma_3_2_plane`: upper bound `(q + 1)^3 + q^2 (2q + 1)` on the
  intersection of a maximal independent set `X` with any point or plane star distinct from `X`.
- `lemma_3_3_a`, `lemma_3_3_b`, `lemma_3_3_c`: upper bounds on chambers of `X` whose point or
  plane is incident with a fixed line `l`.
- `lemma_3_4`: upper bound `(q + 1)(8q - 6)q` on chambers of `X` meeting `l₀` in a single point
  distinct from their own point and not containing `l₀` in their plane, for `q ≥ 5`.
- `lemma_3_5`: upper bound `11q^3 + 7q^2 - 3q + 1` on chambers of `X` whose line meets `l`.
- `lemma_3_6`: upper bound `9(q + 1)(5q^2 + 1)` on `|X|` whenever `X` contains two chambers
  with skew lines and `q ≥ 5`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_06688

section Helpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma finite_submodule_of_finrank_four [Finite F] (hV : Module.finrank F V = 4) :
    Finite (Submodule F V) := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective

private lemma two_le_natCard_field [Finite F] : 2 ≤ Nat.card F := by
  have _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma natCard_sigma_const' {α : Type*} {β : α → Type*} [Finite α] [∀ a, Finite (β a)]
    {m : ℕ} (h : ∀ a, Nat.card (β a) = m) :
    Nat.card (Σ a : α, β a) = Nat.card α * m := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card, h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma natCard_subtype_and_ne {α : Type*} {p : α → Prop} [Finite {x // p x}]
    {a₀ : α} (ha₀ : p a₀) :
    Nat.card {x : α // p x ∧ x ≠ a₀} = Nat.card {x : α // p x} - 1 := by
  classical
  let _ : Fintype {x // p x} := Fintype.ofFinite _
  let e : {x : α // p x ∧ x ≠ a₀} ≃ {x : {y // p y} // x ≠ ⟨a₀, ha₀⟩} :=
    { toFun := fun ⟨x, hx, hne⟩ ↦ ⟨⟨x, hx⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
      invFun := fun ⟨⟨x, hx⟩, hne⟩ ↦ ⟨x, hx, fun h ↦ hne (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard : Fintype.card {x : {y // p y} // x ≠ ⟨a₀, ha₀⟩} =
      (Finset.univ.erase (⟨a₀, ha₀⟩ : {y // p y})).card := by
    rw [Fintype.card_subtype]; congr 1; ext x; simp [Finset.mem_erase]
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private lemma natCard_subtype_and_ne_two {α : Type*} {p : α → Prop} [Finite {x // p x}]
    {a₁ a₂ : α} (ha₁ : p a₁) (ha₂ : p a₂) (hne : a₁ ≠ a₂) :
    Nat.card {x : α // p x ∧ x ≠ a₁ ∧ x ≠ a₂} = Nat.card {x : α // p x} - 2 := by
  classical
  let _ : Fintype {x // p x} := Fintype.ofFinite _
  let b₁ : {y // p y} := ⟨a₁, ha₁⟩
  let b₂ : {y // p y} := ⟨a₂, ha₂⟩
  have hne' : b₁ ≠ b₂ := fun h ↦ hne (congrArg Subtype.val h)
  let e : {x : α // p x ∧ x ≠ a₁ ∧ x ≠ a₂} ≃ {x : {y // p y} // x ≠ b₁ ∧ x ≠ b₂} :=
    { toFun := fun ⟨x, hx, h1, h2⟩ ↦
        ⟨⟨x, hx⟩, fun h ↦ h1 (congrArg Subtype.val h), fun h ↦ h2 (congrArg Subtype.val h)⟩
      invFun := fun ⟨⟨x, hx⟩, h1, h2⟩ ↦
        ⟨x, hx, fun h ↦ h1 (Subtype.ext h), fun h ↦ h2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard : Fintype.card {x : {y // p y} // x ≠ b₁ ∧ x ≠ b₂} =
      ((Finset.univ.erase b₁).erase b₂).card := by
    rw [Fintype.card_subtype]; congr 1; ext x; simp [Finset.mem_erase, and_comm]
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ b₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ b₁), Finset.card_univ]
  omega

private lemma ncard_le_mul_of_fibers {α β : Type*} [Finite α] [Finite β]
    {S : Set α} {T : Set β} (f : α → β) (hmap : ∀ x ∈ S, f x ∈ T)
    {m : ℕ} (hfib : ∀ b ∈ T, {x ∈ S | f x = b}.ncard ≤ m) :
    S.ncard ≤ T.ncard * m := by
  classical
  have hTfin : T.Finite := Set.toFinite T
  have hsub : S ⊆ ⋃ b ∈ T, {x ∈ S | f x = b} := fun x hx ↦ Set.mem_biUnion (hmap x hx) ⟨hx, rfl⟩
  have h1 : S.ncard ≤ (⋃ b ∈ T, {x ∈ S | f x = b}).ncard :=
    Set.ncard_le_ncard hsub (hTfin.biUnion fun _ _ ↦ Set.toFinite _)
  have h2 : (⋃ b ∈ T, {x ∈ S | f x = b}).ncard ≤
      ∑ b ∈ hTfin.toFinset, {x ∈ S | f x = b}.ncard := by
    have hEq : (⋃ b ∈ T, {x ∈ S | f x = b}) =
        ⋃ b ∈ (hTfin.toFinset : Set β), {x ∈ S | f x = b} := by
      ext x; simp
    rw [hEq]
    induction hTfin.toFinset using Finset.induction with
    | empty => simp
    | @insert b s hb ih =>
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hb]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have h3 : ∑ b ∈ hTfin.toFinset, {x ∈ S | f x = b}.ncard ≤ hTfin.toFinset.card * m := by
    calc ∑ b ∈ hTfin.toFinset, {x ∈ S | f x = b}.ncard
        ≤ ∑ _b ∈ hTfin.toFinset, m :=
          Finset.sum_le_sum fun b hb ↦ hfib b (hTfin.mem_toFinset.mp hb)
      _ = hTfin.toFinset.card * m := by simp
  rw [← Set.ncard_eq_toFinset_card T hTfin] at h3
  exact (h1.trans h2).trans h3

private lemma ncard_le_of_inj_subtype {α β : Type*} [Finite β] {S : Set α}
    (f : S → β) (hf : Function.Injective f) :
    S.ncard ≤ Nat.card β := by
  have _ : Finite S := Finite.of_injective f hf
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

private lemma ncard_le_natCard_subtype {α : Type*} {p : α → Prop} [Finite {a // p a}]
    {S : Set α} (h : ∀ a ∈ S, p a) :
    S.ncard ≤ Nat.card {a : α // p a} :=
  ncard_le_of_inj_subtype (fun x : S ↦ (⟨x.1, h x.1 x.2⟩ : {a // p a}))
    (fun _ _ heq ↦ Subtype.ext (congrArg (fun y : {a // p a} ↦ y.1) heq))

private lemma ncard_le_one_of_subsingleton {α : Type*} {S : Set α} (h : S.Subsingleton) :
    S.ncard ≤ 1 := by
  rcases h.eq_empty_or_singleton with rfl | ⟨_, rfl⟩ <;> simp

private lemma finrank_inf_eq_one_of_lines_ne (hV : Module.finrank F V = 4)
    {l₁ l₂ : Submodule F V} (hl₁ : Module.finrank F l₁ = 2) (hl₂ : Module.finrank F l₂ = 2)
    (hne : l₁ ≠ l₂) (hnd : ¬ Disjoint l₁ l₂) :
    Module.finrank F (l₁ ⊓ l₂ : Submodule F V) = 1 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hpos : 0 < Module.finrank F (l₁ ⊓ l₂ : Submodule F V) :=
    Nat.pos_of_ne_zero fun h0 ↦ hnd (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h0))
  have hle : Module.finrank F (l₁ ⊓ l₂ : Submodule F V) ≤ 2 :=
    (Submodule.finrank_mono inf_le_left).trans hl₁.le
  have hlt : Module.finrank F (l₁ ⊓ l₂ : Submodule F V) < 2 := by
    by_contra hge
    exact hne ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)))
  omega

private lemma finrank_sup_eq_three_of_lines_ne (hV : Module.finrank F V = 4)
    {l₁ l₂ : Submodule F V} (hl₁ : Module.finrank F l₁ = 2) (hl₂ : Module.finrank F l₂ = 2)
    (hne : l₁ ≠ l₂) (hnd : ¬ Disjoint l₁ l₂) :
    Module.finrank F (l₁ ⊔ l₂ : Submodule F V) = 3 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hinf := finrank_inf_eq_one_of_lines_ne hV hl₁ hl₂ hne hnd
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l₁ l₂
  omega

private lemma finrank_sup_eq_two_of_points_ne (hV : Module.finrank F V = 4)
    {P₁ P₂ : Submodule F V} (hP₁ : Module.finrank F P₁ = 1) (hP₂ : Module.finrank F P₂ = 1)
    (hne : P₁ ≠ P₂) :
    Module.finrank F (P₁ ⊔ P₂ : Submodule F V) = 2 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hnot : ¬ P₂ ≤ P₁ := fun hle ↦
    hne (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  rw [Submodule.finrank_sup_of_finrank_eq_one hP₂ hnot, hP₁]

private lemma finrank_inf_eq_two_of_planes_ne (hV : Module.finrank F V = 4)
    {π₁ π₂ : Submodule F V} (hπ₁ : Module.finrank F π₁ = 3) (hπ₂ : Module.finrank F π₂ = 3)
    (hne : π₁ ≠ π₂) :
    Module.finrank F (π₁ ⊓ π₂ : Submodule F V) = 2 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hsup_le : Module.finrank F (π₁ ⊔ π₂ : Submodule F V) ≤ 4 :=
    hV ▸ Submodule.finrank_le (π₁ ⊔ π₂)
  have hinf_lt : Module.finrank F (π₁ ⊓ π₂ : Submodule F V) < 3 := by
    have hle : Module.finrank F (π₁ ⊓ π₂ : Submodule F V) ≤ 3 :=
      (Submodule.finrank_mono inf_le_left).trans hπ₁.le
    by_contra hge
    exact hne ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)))
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq π₁ π₂
  omega

private lemma finrank_inf_line_plane_eq_one (hV : Module.finrank F V = 4)
    {l τ : Submodule F V} (hl : Module.finrank F l = 2) (hτ : Module.finrank F τ = 3)
    (hnot : ¬ l ≤ τ) :
    Module.finrank F (l ⊓ τ : Submodule F V) = 1 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hsup_le : Module.finrank F (l ⊔ τ : Submodule F V) ≤ 4 :=
    hV ▸ Submodule.finrank_le (l ⊔ τ)
  have hlt : l ⊓ τ < l := lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right)
  have hinf_lt : Module.finrank F (l ⊓ τ : Submodule F V) < 2 := by
    rw [← hl]; exact Submodule.finrank_lt_finrank_of_lt hlt
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l τ
  omega

private lemma finrank_sup_line_point_eq_three (hV : Module.finrank F V = 4)
    {l Q : Submodule F V} (hl : Module.finrank F l = 2) (hQ : Module.finrank F Q = 1)
    (hnot : ¬ Q ≤ l) :
    Module.finrank F (l ⊔ Q : Submodule F V) = 3 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  rw [Submodule.finrank_sup_of_finrank_eq_one hQ hnot, hl]

private lemma not_le_plane_of_disjoint_line (hV : Module.finrank F V = 4)
    {l₁ l₂ τ : Submodule F V} (hl₁ : Module.finrank F l₁ = 2) (hl₂ : Module.finrank F l₂ = 2)
    (hτ : Module.finrank F τ = 3) (hdisj : Disjoint l₁ l₂) (hl₂τ : l₂ ≤ τ) :
    ¬ l₁ ≤ τ := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  intro hl₁τ
  have hle : Module.finrank F (l₁ ⊔ l₂ : Submodule F V) ≤ 3 :=
    (Submodule.finrank_mono (sup_le hl₁τ hl₂τ)).trans hτ.le
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l₁ l₂
  rw [hl₁, hl₂, hdisj.eq_bot, finrank_bot] at hgrass
  omega

private lemma not_le_line_of_disjoint_line {l₁ l₂ Q : Submodule F V}
    (hQ : Module.finrank F Q = 1) (hdisj : Disjoint l₁ l₂) (hQl₂ : Q ≤ l₂) :
    ¬ Q ≤ l₁ := by
  intro hQl₁
  have hinf : Q ≤ l₁ ⊓ l₂ := le_inf hQl₁ hQl₂
  rw [hdisj.eq_bot, le_bot_iff] at hinf
  rw [hinf, finrank_bot] at hQ; omega

private lemma not_disjoint_of_le_plane (hV : Module.finrank F V = 4)
    {l₁ l₂ π : Submodule F V} (hl₁ : Module.finrank F l₁ = 2) (hl₂ : Module.finrank F l₂ = 2)
    (hπ : Module.finrank F π = 3) (hl₁π : l₁ ≤ π) (hl₂π : l₂ ≤ π) :
    ¬ Disjoint l₁ l₂ :=
  fun hd ↦ not_le_plane_of_disjoint_line hV hl₁ hl₂ hπ hd hl₂π hl₁π

private lemma eq_inf_of_point_le_plane (hV : Module.finrank F V = 4)
    {P l τ : Submodule F V} (hP : Module.finrank F P = 1) (hl : Module.finrank F l = 2)
    (hτ : Module.finrank F τ = 3) (hnot : ¬ l ≤ τ) (hPl : P ≤ l) (hPτ : P ≤ τ) :
    P = l ⊓ τ := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hdim := finrank_inf_line_plane_eq_one hV hl hτ hnot
  exact Submodule.eq_of_le_of_finrank_eq (le_inf hPl hPτ) (by omega)

private lemma eq_sup_of_point_le_plane (hV : Module.finrank F V = 4)
    {Q l π : Submodule F V} (hQ : Module.finrank F Q = 1) (hl : Module.finrank F l = 2)
    (hπ : Module.finrank F π = 3) (hnot : ¬ Q ≤ l) (hlπ : l ≤ π) (hQπ : Q ≤ π) :
    π = l ⊔ Q := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hdim := finrank_sup_line_point_eq_three hV hl hQ hnot
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le hlπ hQπ) (by omega)).symm

private lemma plane_eq_of_line_eq_of_point_le (hV : Module.finrank F V = 4)
    {c d : PGChamber F V} {h Q : Submodule F V}
    (hh : Module.finrank F h = 2) (hQ : Module.finrank F Q = 1) (hQh : ¬ Q ≤ h)
    (hch : c.line = h) (hdh : d.line = h) (hQc : Q ≤ c.plane) (hQd : Q ≤ d.plane) :
    c.plane = d.plane :=
  (eq_sup_of_point_le_plane hV hQ hh c.finrank_plane hQh (hch ▸ c.line_le_plane) hQc).trans
    (eq_sup_of_point_le_plane hV hQ hh d.finrank_plane hQh (hdh ▸ d.line_le_plane) hQd).symm

private lemma point_eq_of_line_eq_of_plane_le (hV : Module.finrank F V = 4)
    {c d : PGChamber F V} {h τ : Submodule F V}
    (hh : Module.finrank F h = 2) (hτ : Module.finrank F τ = 3) (hhτ : ¬ h ≤ τ)
    (hch : c.line = h) (hdh : d.line = h) (hcτ : c.point ≤ τ) (hdτ : d.point ≤ τ) :
    c.point = d.point :=
  (eq_inf_of_point_le_plane hV c.finrank_point hh hτ hhτ (hch ▸ c.point_le_line) hcτ).trans
    (eq_inf_of_point_le_plane hV d.finrank_point hh hτ hhτ (hdh ▸ d.point_le_line) hdτ).symm

private lemma natCard_points_on_line_ne [Finite F] (hV : Module.finrank F V = 4)
    {l P₀ : Submodule F V} (hl : Module.finrank F l = 2) (hP₀ : Module.finrank F P₀ = 1)
    (hP₀l : P₀ ≤ l) :
    Nat.card {P : Submodule F V // (P ≤ l ∧ Module.finrank F P = 1) ∧ P ≠ P₀} = Nat.card F := by
  have _ := finite_submodule_of_finrank_four (F := F) hV
  rw [natCard_subtype_and_ne (p := fun P ↦ P ≤ l ∧ Module.finrank F P = 1) ⟨hP₀l, hP₀⟩,
    natCard_points_on_line hV hl]
  omega

private lemma natCard_points_on_line_not_le_plane [Finite F] (hV : Module.finrank F V = 4)
    {l τ : Submodule F V} (hl : Module.finrank F l = 2) (hτ : Module.finrank F τ = 3)
    (hnot : ¬ l ≤ τ) :
    Nat.card {P : Submodule F V // P ≤ l ∧ Module.finrank F P = 1 ∧ ¬ P ≤ τ} = Nat.card F := by
  have hdim := finrank_inf_line_plane_eq_one hV hl hτ hnot
  let e : {P : Submodule F V // P ≤ l ∧ Module.finrank F P = 1 ∧ ¬ P ≤ τ} ≃
      {P : Submodule F V // (P ≤ l ∧ Module.finrank F P = 1) ∧ P ≠ l ⊓ τ} :=
    Equiv.subtypeEquivRight fun P ↦
      ⟨fun ⟨hPl, hP, hPτ⟩ ↦ ⟨⟨hPl, hP⟩, fun h ↦ hPτ (h ▸ inf_le_right)⟩,
       fun ⟨⟨hPl, hP⟩, hne⟩ ↦
         ⟨hPl, hP, fun hPτ ↦ hne (eq_inf_of_point_le_plane hV hP hl hτ hnot hPl hPτ)⟩⟩
  rw [Nat.card_congr e, natCard_points_on_line_ne hV hl hdim inf_le_left]

private lemma natCard_planes_on_line_ne [Finite F] (hV : Module.finrank F V = 4)
    {l π₀ : Submodule F V} (hl : Module.finrank F l = 2) (hπ₀ : Module.finrank F π₀ = 3)
    (hlπ₀ : l ≤ π₀) :
    Nat.card {π : Submodule F V // (l ≤ π ∧ Module.finrank F π = 3) ∧ π ≠ π₀} = Nat.card F := by
  have _ := finite_submodule_of_finrank_four (F := F) hV
  rw [natCard_subtype_and_ne (p := fun π ↦ l ≤ π ∧ Module.finrank F π = 3) ⟨hlπ₀, hπ₀⟩,
    natCard_planes_on_line hV hl]
  omega

private lemma natCard_planes_on_line_not_point_le [Finite F] (hV : Module.finrank F V = 4)
    {l Q : Submodule F V} (hl : Module.finrank F l = 2) (hQ : Module.finrank F Q = 1)
    (hnot : ¬ Q ≤ l) :
    Nat.card {π : Submodule F V // l ≤ π ∧ Module.finrank F π = 3 ∧ ¬ Q ≤ π} = Nat.card F := by
  have hdim := finrank_sup_line_point_eq_three hV hl hQ hnot
  let e : {π : Submodule F V // l ≤ π ∧ Module.finrank F π = 3 ∧ ¬ Q ≤ π} ≃
      {π : Submodule F V // (l ≤ π ∧ Module.finrank F π = 3) ∧ π ≠ l ⊔ Q} :=
    Equiv.subtypeEquivRight fun π ↦
      ⟨fun ⟨hlπ, hπ, hQπ⟩ ↦ ⟨⟨hlπ, hπ⟩, fun h ↦ hQπ (h ▸ le_sup_right)⟩,
       fun ⟨⟨hlπ, hπ⟩, hne⟩ ↦
         ⟨hlπ, hπ, fun hQπ ↦ hne (eq_sup_of_point_le_plane hV hQ hl hπ hnot hlπ hQπ)⟩⟩
  rw [Nat.card_congr e, natCard_planes_on_line_ne hV hl hdim le_sup_left]

private lemma natCard_lines_on_point_in_plane_ne [Finite F] (hV : Module.finrank F V = 4)
    {P π l₀ : Submodule F V} (hP : Module.finrank F P = 1) (hπ : Module.finrank F π = 3)
    (hPπ : P ≤ π) (hl₀ : Module.finrank F l₀ = 2) (hPl₀ : P ≤ l₀) (hl₀π : l₀ ≤ π) :
    Nat.card {l : Submodule F V // (P ≤ l ∧ l ≤ π ∧ Module.finrank F l = 2) ∧ l ≠ l₀} =
      Nat.card F := by
  have _ := finite_submodule_of_finrank_four (F := F) hV
  rw [natCard_subtype_and_ne (p := fun l ↦ P ≤ l ∧ l ≤ π ∧ Module.finrank F l = 2)
    ⟨hPl₀, hl₀π, hl₀⟩, natCard_lines_on_point_in_plane hV hP hπ hPπ]
  omega

private lemma isIndepSet_dual_image (hV : Module.finrank F V = 4)
    {X : Set (PGChamber F V)} (hX : (pgOppGraph F V).IsIndepSet X) :
    (pgOppGraph F (Module.Dual F V)).IsIndepSet (pgOppGraphDualIso hV '' X) := by
  let e := pgOppGraphDualIso hV
  rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hne hadj
  exact hX hc₁ hc₂ (fun h ↦ hne (congrArg e h)) (e.map_rel_iff.mp hadj)

private lemma maximal_isIndepSet_dual_image (hV : Module.finrank F V = 4)
    {X : Set (PGChamber F V)} (hX : Maximal (pgOppGraph F V).IsIndepSet X) :
    Maximal (pgOppGraph F (Module.Dual F V)).IsIndepSet (pgOppGraphDualIso hV '' X) := by
  let e := pgOppGraphDualIso hV
  refine ⟨isIndepSet_dual_image hV hX.1, ?_⟩
  intro S hS hsub d hdS
  have hS' : (pgOppGraph F V).IsIndepSet (e.symm '' S) := by
    rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩ hne hadj
    exact hS hd₁ hd₂ (fun h ↦ hne (congrArg e.symm h)) (e.symm.map_rel_iff.mp hadj)
  have hsub' : X ⊆ e.symm '' S := fun c hcX ↦ ⟨e c, hsub ⟨c, hcX, rfl⟩, e.symm_apply_apply c⟩
  exact ⟨e.symm d, hX.2 hS' hsub' ⟨d, hdS, rfl⟩, e.apply_symm_apply d⟩

private lemma planes_sup_skew_lines (hV : Module.finrank F V = 4)
    {l₀ P h₁ h₂ : Submodule F V}
    (hl₀ : Module.finrank F l₀ = 2) (hP : Module.finrank F P = 1) (hPl₀ : P ≤ l₀)
    (hh₁ : Module.finrank F h₁ = 2) (hh₂ : Module.finrank F h₂ = 2)
    (hm₁ : ¬ Disjoint h₁ l₀) (hm₂ : ¬ Disjoint h₂ l₀)
    (hdisj₁₂ : Disjoint h₁ h₂) (hPh₁ : ¬ P ≤ h₁) (hPh₂ : ¬ P ≤ h₂) :
    Module.finrank F (l₀ ⊔ h₁ : Submodule F V) = 3 ∧
    Module.finrank F (l₀ ⊔ h₂ : Submodule F V) = 3 ∧
    l₀ ⊔ h₁ ≠ l₀ ⊔ h₂ ∧
    l₀ = (l₀ ⊔ h₁) ⊓ (l₀ ⊔ h₂) ∧
    P ⊔ h₁ = l₀ ⊔ h₁ ∧
    P ⊔ h₂ = l₀ ⊔ h₂ := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hh₁_ne : h₁ ≠ l₀ := fun h ↦ hPh₁ (h ▸ hPl₀)
  have hh₂_ne : h₂ ≠ l₀ := fun h ↦ hPh₂ (h ▸ hPl₀)
  have hπ₁ : Module.finrank F (l₀ ⊔ h₁ : Submodule F V) = 3 :=
    finrank_sup_eq_three_of_lines_ne hV hl₀ hh₁ hh₁_ne.symm (fun d ↦ hm₁ d.symm)
  have hπ₂ : Module.finrank F (l₀ ⊔ h₂ : Submodule F V) = 3 :=
    finrank_sup_eq_three_of_lines_ne hV hl₀ hh₂ hh₂_ne.symm (fun d ↦ hm₂ d.symm)
  have hne : l₀ ⊔ h₁ ≠ l₀ ⊔ h₂ := fun heq ↦
    not_disjoint_of_le_plane hV hh₁ hh₂ hπ₁ le_sup_right (heq ▸ le_sup_right) hdisj₁₂
  have hinf : l₀ = (l₀ ⊔ h₁) ⊓ (l₀ ⊔ h₂) := by
    have hd := finrank_inf_eq_two_of_planes_ne hV hπ₁ hπ₂ hne
    exact Submodule.eq_of_le_of_finrank_eq (le_inf le_sup_left le_sup_left) (by omega)
  have hPπ₁ : P ⊔ h₁ = l₀ ⊔ h₁ := by
    have hd : Module.finrank F (P ⊔ h₁ : Submodule F V) = 3 := by
      rw [sup_comm]; exact finrank_sup_line_point_eq_three hV hh₁ hP hPh₁
    exact Submodule.eq_of_le_of_finrank_eq (sup_le (hPl₀.trans le_sup_left) le_sup_right) (by omega)
  have hPπ₂ : P ⊔ h₂ = l₀ ⊔ h₂ := by
    have hd : Module.finrank F (P ⊔ h₂ : Submodule F V) = 3 := by
      rw [sup_comm]; exact finrank_sup_line_point_eq_three hV hh₂ hP hPh₂
    exact Submodule.eq_of_le_of_finrank_eq (sup_le (hPl₀.trans le_sup_left) le_sup_right) (by omega)
  exact ⟨hπ₁, hπ₂, hne, hinf, hPπ₁, hPπ₂⟩

end Helpers

section Lemma32

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- Lemma 3.2 (point case): if `X` is a maximal independent set of chambers of `PG(3, q)` distinct
from the point star `pgPointStar R`, then `|X ∩ pgPointStar R| ≤ (q + 1)^3 + q^2 (2q + 1)`. -/
theorem lemma_3_2_point (hV : Module.finrank F V = 4)
    {X : Set (PGChamber F V)} (hX : Maximal (pgOppGraph F V).IsIndepSet X)
    {R : Submodule F V} (hR : Module.finrank F R = 1) (hXR : X ≠ pgPointStar R) :
    (X ∩ pgPointStar R).ncard ≤
      (Nat.card F + 1) ^ 3 + Nat.card F ^ 2 * (2 * Nat.card F + 1) := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ := finite_submodule_of_finrank_four (F := F) hV
  have hnot_sub : ¬ X ⊆ pgPointStar R := fun hsub ↦
    hXR (Set.Subset.antisymm hsub (hX.2 (isIndepSet_pgPointStar hR) hsub))
  rw [Set.not_subset] at hnot_sub
  obtain ⟨c₀, hc₀X, hc₀R⟩ := hnot_sub
  rw [mem_pgPointStar] at hc₀R
  let Opp : Set (PGChamber F V) := {c ∈ pgPointStar R | (pgOppGraph F V).Adj c c₀}
  have hdisj : Disjoint (X ∩ pgPointStar R) Opp := by
    rw [Set.disjoint_left]
    intro c ⟨hcX, _⟩ ⟨_, hadj⟩
    have hne : c ≠ c₀ := fun heq ↦ (pgOppGraph F V).loopless.irrefl c (heq ▸ hadj)
    exact hX.1 hcX hc₀X hne hadj
  have hle_star : (X ∩ pgPointStar R).ncard + Opp.ncard ≤ (pgPointStar R).ncard := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right fun _ hc ↦ hc.1)
      (Set.toFinite _)
  let L := {l : Submodule F V // R ≤ l ∧ Module.finrank F l = 2 ∧ Disjoint l c₀.line}
  let Fib (l : L) :=
    {P : Submodule F V // P ≤ l.1 ∧ Module.finrank F P = 1 ∧ ¬ P ≤ c₀.plane} ×
    {π : Submodule F V // l.1 ≤ π ∧ Module.finrank F π = 3 ∧ ¬ c₀.point ≤ π}
  let e : Opp ≃ Σ l : L, Fib l :=
    { toFun := fun ⟨c, hcR, hadj⟩ ↦
        let hadj' := (pgOppGraph_adj c c₀).mp hadj
        ⟨⟨c.line, (mem_pgPointStar R c).mp hcR, c.finrank_line, hadj'.2.1⟩,
          (⟨c.point, c.point_le_line, c.finrank_point, hadj'.1⟩,
           ⟨c.plane, c.line_le_plane, c.finrank_plane, hadj'.2.2⟩)⟩
      invFun := fun ⟨⟨l, hRl, hl, hdl⟩, ⟨P, hPl, hP, hPτ⟩, ⟨π, hlπ, hπ, hQπ⟩⟩ ↦
        ⟨⟨P, l, π, hP, hl, hπ, hPl, hlπ⟩, (mem_pgPointStar R _).mpr hRl,
          (pgOppGraph_adj _ c₀).mpr ⟨hPτ, hdl, hQπ⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl }
  have hfib : ∀ l : L, Nat.card (Fib l) = Nat.card F * Nat.card F := by
    intro ⟨l, _, hl, hdl⟩
    have hnot_plane : ¬ l ≤ c₀.plane :=
      not_le_plane_of_disjoint_line hV hl c₀.finrank_line c₀.finrank_plane hdl c₀.line_le_plane
    have hnot_pt : ¬ c₀.point ≤ l :=
      not_le_line_of_disjoint_line c₀.finrank_point hdl c₀.point_le_line
    rw [Nat.card_prod, natCard_points_on_line_not_le_plane hV hl c₀.finrank_plane hnot_plane,
      natCard_planes_on_line_not_point_le hV hl c₀.finrank_point hnot_pt]
  have hOpp_card : Opp.ncard = Nat.card F ^ 4 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, natCard_sigma_const' hfib,
      natCard_lines_on_point_disjoint_line hV hR c₀.finrank_line hc₀R]
    ring
  rw [hOpp_card, ncard_pgPointStar hV hR] at hle_star
  have halg : (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 =
      ((Nat.card F + 1) ^ 3 + Nat.card F ^ 2 * (2 * Nat.card F + 1)) + Nat.card F ^ 4 := by ring
  omega

/-- Lemma 3.2 (plane case): if `X` is a maximal independent set of chambers of `PG(3, q)` distinct
from the plane star `pgPlaneStar R`, then `|X ∩ pgPlaneStar R| ≤ (q + 1)^3 + q^2 (2q + 1)`. -/
theorem lemma_3_2_plane (hV : Module.finrank F V = 4)
    {X : Set (PGChamber F V)} (hX : Maximal (pgOppGraph F V).IsIndepSet X)
    {R : Submodule F V} (hR : Module.finrank F R = 3) (hXR : X ≠ pgPlaneStar R) :
    (X ∩ pgPlaneStar R).ncard ≤
      (Nat.card F + 1) ^ 3 + Nat.card F ^ 2 * (2 * Nat.card F + 1) := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hV' : Module.finrank F (Module.Dual F V) = 4 := by rw [Subspace.dual_finrank_eq, hV]
  have hR' : Module.finrank F R.dualAnnihilator = 1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq R; omega
  let e := pgOppGraphDualIso hV
  have hne' : e '' X ≠ pgPointStar R.dualAnnihilator := by
    rw [← pgOppGraphDualIso_image_pgPlaneStar hV R]
    exact fun heq ↦ hXR (e.injective.image_injective heq)
  have hcard : (X ∩ pgPlaneStar R).ncard = ((e '' X) ∩ pgPointStar R.dualAnnihilator).ncard := by
    rw [← pgOppGraphDualIso_image_pgPlaneStar hV R, ← Set.image_inter e.injective,
      Set.ncard_image_of_injective _ e.injective]
  rw [hcard]
  exact lemma_3_2_point hV' (maximal_isIndepSet_dual_image hV hX) hR' hne'

end Lemma32

section Lemma33

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- Lemma 3.3(a): at most `(q + 1)^3` chambers `(Q, h, τ)` of `X` satisfy `Q ≤ l ≤ τ`. -/
theorem lemma_3_3_a (hV : Module.finrank F V = 4)
    (X : Set (PGChamber F V)) {l : Submodule F V} (hl : Module.finrank F l = 2) :
    {c ∈ X | c.point ≤ l ∧ l ≤ c.plane}.ncard ≤ (Nat.card F + 1) ^ 3 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ := finite_submodule_of_finrank_four (F := F) hV
  let All : Set (PGChamber F V) := {c | c.point ≤ l ∧ l ≤ c.plane}
  have hle : {c ∈ X | c.point ≤ l ∧ l ≤ c.plane}.ncard ≤ All.ncard :=
    Set.ncard_le_ncard (fun _ hc ↦ hc.2) (Set.toFinite _)
  let Base :=
    {P : Submodule F V // P ≤ l ∧ Module.finrank F P = 1} ×
    {π : Submodule F V // l ≤ π ∧ Module.finrank F π = 3}
  let Fib (p : Base) :=
    {h : Submodule F V // p.1.1 ≤ h ∧ h ≤ p.2.1 ∧ Module.finrank F h = 2}
  let e : All ≃ Σ p : Base, Fib p :=
    { toFun := fun ⟨c, hQl, hlτ⟩ ↦
        ⟨(⟨c.point, hQl, c.finrank_point⟩, ⟨c.plane, hlτ, c.finrank_plane⟩),
          ⟨c.line, c.point_le_line, c.line_le_plane, c.finrank_line⟩⟩
      invFun := fun ⟨⟨⟨P, hPl, hP⟩, ⟨π, hlπ, hπ⟩⟩, ⟨h, hPh, hhπ, hh⟩⟩ ↦
        ⟨⟨P, h, π, hP, hh, hπ, hPh, hhπ⟩, hPl, hlπ⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩, ⟨_, _, _, _⟩⟩ ↦ rfl }
  have hfib : ∀ p : Base, Nat.card (Fib p) = Nat.card F + 1 := fun ⟨⟨P, hPl, hP⟩, ⟨π, hlπ, hπ⟩⟩ ↦
    natCard_lines_on_point_in_plane hV hP hπ (hPl.trans hlπ)
  have hAll : All.ncard = (Nat.card F + 1) ^ 3 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, natCard_sigma_const' hfib, Nat.card_prod,
      natCard_points_on_line hV hl, natCard_planes_on_line hV hl]
    ring
  exact hAll ▸ hle

/-- Lemma 3.3(b): for an independent set `X`, at most `(q + 1) q^2` chambers `(Q, h, τ) ∈ X`
satisfy `¬ Q ≤ l` and `l ≤ τ`. -/
theorem lemma_3_3_b (hV : Module.finrank F V = 4)
    {X : Set (PGChamber F V)} (hX : (pgOppGraph F V).IsIndepSet X)
    {l : Submodule F V} (hl : Module.finrank F l = 2) :
    {c ∈ X | ¬ c.point ≤ l ∧ l ≤ c.plane}.ncard ≤ (Nat.card F + 1) * Nat.card F ^ 2 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ := finite_submodule_of_finrank_four (F := F) hV
  let S : Set (PGChamber F V) := {c ∈ X | ¬ c.point ≤ l ∧ l ≤ c.plane}
  let L : Set (Submodule F V) := PGChamber.line '' S
  have hL_dim : ∀ h ∈ L, Module.finrank F h = 2 := by
    rintro _ ⟨c, _, rfl⟩; exact c.finrank_line
  have hL_ne : ∀ h ∈ L, h ≠ l := by
    rintro _ ⟨c, ⟨_, hQl, _⟩, rfl⟩ heq; exact hQl (heq ▸ c.point_le_line)
  have hL_meet_l : ∀ h ∈ L, ¬ Disjoint h l := by
    rintro _ ⟨c, ⟨_, _, hlτ⟩, rfl⟩
    exact not_disjoint_of_le_plane hV c.finrank_line hl c.finrank_plane c.line_le_plane hlτ
  have hL_pair : ∀ h₁ ∈ L, ∀ h₂ ∈ L, ¬ Disjoint h₁ h₂ := by
    rintro _ ⟨c₁, ⟨hc₁X, hQ₁l, hlτ₁⟩, rfl⟩ _ ⟨c₂, ⟨hc₂X, hQ₂l, hlτ₂⟩, rfl⟩
    by_cases hpl : c₁.plane = c₂.plane
    · exact not_disjoint_of_le_plane hV c₁.finrank_line c₂.finrank_line c₁.finrank_plane
        c₁.line_le_plane (hpl ▸ c₂.line_le_plane)
    · have hinf_dim := finrank_inf_eq_two_of_planes_ne hV c₁.finrank_plane c₂.finrank_plane hpl
      have hinf_eq : l = c₁.plane ⊓ c₂.plane :=
        Submodule.eq_of_le_of_finrank_eq (le_inf hlτ₁ hlτ₂) (by omega)
      have h12 : ¬ c₁.point ≤ c₂.plane := fun hle ↦ hQ₁l (hinf_eq ▸ le_inf c₁.point_le_plane hle)
      have h21 : ¬ c₂.point ≤ c₁.plane := fun hle ↦ hQ₂l (hinf_eq ▸ le_inf hle c₂.point_le_plane)
      have hne : c₁ ≠ c₂ := fun heq ↦ hpl (congrArg PGChamber.plane heq)
      intro hdisj
      exact hX hc₁X hc₂X hne ((pgOppGraph_adj c₁ c₂).mpr ⟨h12, hdisj, h21⟩)
  have hL_card : L.ncard ≤ Nat.card F ^ 2 + Nat.card F := by
    have hq2 := two_le_natCard_field (F := F)
    rcases exists_point_or_plane_of_pairwise_not_disjoint hV hL_dim hL_pair with
      ⟨P, hP, hPL⟩ | ⟨π, hπ, hπL⟩
    · by_cases hPl : P ≤ l
      · have hle := ncard_le_natCard_subtype (S := L)
          (p := fun h ↦ (P ≤ h ∧ Module.finrank F h = 2) ∧ h ≠ l)
          (fun h hh ↦ ⟨⟨hPL h hh, hL_dim h hh⟩, hL_ne h hh⟩)
        rw [natCard_subtype_and_ne (p := fun h ↦ P ≤ h ∧ Module.finrank F h = 2) ⟨hPl, hl⟩,
          natCard_lines_on_point hV hP] at hle
        omega
      · have hsup_dim : Module.finrank F (P ⊔ l : Submodule F V) = 3 := by
          rw [sup_comm]; exact finrank_sup_line_point_eq_three hV hl hP hPl
        have hle := ncard_le_natCard_subtype (S := L)
          (p := fun h ↦ P ≤ h ∧ h ≤ P ⊔ l ∧ Module.finrank F h = 2)
          (fun h hh ↦ ⟨hPL h hh,
            (not_disjoint_line_iff_le_sup hP hl (hL_dim h hh) hPl (hPL h hh)).mp
              (hL_meet_l h hh), hL_dim h hh⟩)
        rw [natCard_lines_on_point_in_plane hV hP hsup_dim le_sup_left] at hle
        nlinarith
    · by_cases hlπ : l ≤ π
      · have hle := ncard_le_natCard_subtype (S := L)
          (p := fun h ↦ (h ≤ π ∧ Module.finrank F h = 2) ∧ h ≠ l)
          (fun h hh ↦ ⟨⟨hπL h hh, hL_dim h hh⟩, hL_ne h hh⟩)
        rw [natCard_subtype_and_ne (p := fun h ↦ h ≤ π ∧ Module.finrank F h = 2) ⟨hlπ, hl⟩,
          natCard_lines_in_plane hV hπ] at hle
        omega
      · let P : Submodule F V := l ⊓ π
        have hP : Module.finrank F P = 1 := finrank_inf_line_plane_eq_one hV hl hπ hlπ
        have hPL : ∀ h ∈ L, P ≤ h := by
          intro h hh
          have hinf_dim := finrank_inf_eq_one_of_lines_ne hV (hL_dim h hh) hl (hL_ne h hh)
            (hL_meet_l h hh)
          have heq : h ⊓ l = P := Submodule.eq_of_le_of_finrank_eq
            (le_inf inf_le_right (inf_le_left.trans (hπL h hh))) (by omega)
          exact heq ▸ inf_le_left
        have hle := ncard_le_natCard_subtype (S := L)
          (p := fun h ↦ P ≤ h ∧ h ≤ π ∧ Module.finrank F h = 2)
          (fun h hh ↦ ⟨hPL h hh, hπL h hh, hL_dim h hh⟩)
        rw [natCard_lines_on_point_in_plane hV hP hπ inf_le_right] at hle
        nlinarith
  have hfib : ∀ h ∈ L, {c ∈ S | c.line = h}.ncard ≤ Nat.card F := by
    intro h hh
    have hh_dim := hL_dim h hh
    have hh_ne := hL_ne h hh
    have hh_meet := hL_meet_l h hh
    have hP₀_dim := finrank_inf_eq_one_of_lines_ne hV hh_dim hl hh_ne hh_meet
    have hsup_dim := finrank_sup_eq_three_of_lines_ne hV hh_dim hl hh_ne hh_meet
    have hle := ncard_le_of_inj_subtype
      (f := fun c : {c ∈ S | c.line = h} ↦
        (⟨c.1.point, ⟨c.1.point_le_line.trans c.2.2.le, c.1.finrank_point⟩,
          fun heq ↦ c.2.1.2.1 (heq ▸ inf_le_right)⟩ :
          {P : Submodule F V // (P ≤ h ∧ Module.finrank F P = 1) ∧ P ≠ h ⊓ l}))
      (by
        rintro ⟨c₁, ⟨_, _, hlτ₁⟩, hc₁h⟩ ⟨c₂, ⟨_, _, hlτ₂⟩, hc₂h⟩ heq
        have hpt : c₁.point = c₂.point := congrArg Subtype.val heq
        have hle₁ : h ⊔ l ≤ c₁.plane := sup_le (by rw [← hc₁h]; exact c₁.line_le_plane) hlτ₁
        have hle₂ : h ⊔ l ≤ c₂.plane := sup_le (by rw [← hc₂h]; exact c₂.line_le_plane) hlτ₂
        have hpl₁ : h ⊔ l = c₁.plane :=
          Submodule.eq_of_le_of_finrank_eq hle₁ (by rw [hsup_dim, c₁.finrank_plane])
        have hpl₂ : h ⊔ l = c₂.plane :=
          Submodule.eq_of_le_of_finrank_eq hle₂ (by rw [hsup_dim, c₂.finrank_plane])
        exact Subtype.ext (PGChamber.ext hpt (hc₁h.trans hc₂h.symm) (hpl₁.symm.trans hpl₂)))
    rw [natCard_points_on_line_ne hV hh_dim hP₀_dim inf_le_left] at hle
    exact hle
  have hbound := ncard_le_mul_of_fibers PGChamber.line (fun c hc ↦ Set.mem_image_of_mem _ hc) hfib
  calc S.ncard ≤ L.ncard * Nat.card F := hbound
    _ ≤ (Nat.card F ^ 2 + Nat.card F) * Nat.card F := Nat.mul_le_mul_right _ hL_card
    _ = (Nat.card F + 1) * Nat.card F ^ 2 := by ring

/-- Lemma 3.3(c): for an independent set `X`, at most `(q + 1) q^2` chambers `(Q, h, τ) ∈ X`
satisfy `Q ≤ l` and `¬ l ≤ τ`. -/
theorem lemma_3_3_c (hV : Module.finrank F V = 4)
    {X : Set (PGChamber F V)} (hX : (pgOppGraph F V).IsIndepSet X)
    {l : Submodule F V} (hl : Module.finrank F l = 2) :
    {c ∈ X | c.point ≤ l ∧ ¬ l ≤ c.plane}.ncard ≤ (Nat.card F + 1) * Nat.card F ^ 2 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hV' : Module.finrank F (Module.Dual F V) = 4 := by rw [Subspace.dual_finrank_eq, hV]
  have hl' : Module.finrank F l.dualAnnihilator = 2 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq l; omega
  let e := pgOppGraphDualIso hV
  let S : Set (PGChamber F V) := {c ∈ X | c.point ≤ l ∧ ¬ l ≤ c.plane}
  let S' : Set (PGChamber F (Module.Dual F V)) :=
    {d ∈ e '' X | ¬ d.point ≤ l.dualAnnihilator ∧ l.dualAnnihilator ≤ d.plane}
  have himg : e '' S = S' := by
    ext d
    constructor
    · rintro ⟨c, ⟨hcX, hQl, hnot⟩, rfl⟩
      refine ⟨⟨c, hcX, rfl⟩, ?_, ?_⟩
      · rw [pgOppGraphDualIso_apply, PGChamber.dual_point,
          Subspace.dualAnnihilator_le_dualAnnihilator_iff]; exact hnot
      · rw [pgOppGraphDualIso_apply, PGChamber.dual_plane,
          Subspace.dualAnnihilator_le_dualAnnihilator_iff]; exact hQl
    · rintro ⟨⟨c, hcX, rfl⟩, hnot, hle⟩
      refine ⟨c, ⟨hcX, ?_, ?_⟩, rfl⟩
      · rw [pgOppGraphDualIso_apply, PGChamber.dual_plane,
          Subspace.dualAnnihilator_le_dualAnnihilator_iff] at hle; exact hle
      · rw [pgOppGraphDualIso_apply, PGChamber.dual_point,
          Subspace.dualAnnihilator_le_dualAnnihilator_iff] at hnot; exact hnot
  have hcard : S.ncard = S'.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  rw [hcard]
  exact lemma_3_3_b hV' (isIndepSet_dual_image hV hX) hl'

end Lemma33

section Lemma34

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private lemma lemma_3_4_case1_meet (hV : Module.finrank F V = 4)
    {X : Set (PGChamber F V)} (hX : (pgOppGraph F V).IsIndepSet X)
    {l₀ P : Submodule F V} (hl₀ : Module.finrank F l₀ = 2)
    (hP : Module.finrank F P = 1) (hPl₀ : P ≤ l₀)
    {c₁ c₂ : PGChamber F V}
    (hc₁X : c₁ ∈ X) (hc₁m : ¬ Disjoint c₁.line l₀) (hc₁Q : ¬ c₁.point ≤ l₀)
    (hc₂m : ¬ Disjoint c₂.line l₀) (hdisj₁₂ : Disjoint c₁.line c₂.line)
    (hPc₁ : ¬ P ≤ c₁.line) (hPc₂ : ¬ P ≤ c₂.line) :
    {c ∈ X | P ≤ c.line ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane ∧ ¬ Disjoint c.line c₂.line}.ncard ≤
      Nat.card F * (2 * Nat.card F - 1) := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ := finite_submodule_of_finrank_four (F := F) hV
  obtain ⟨_, hπ₂_dim, _, hπ_inf, hPπ₁, hPπ₂⟩ :=
    planes_sup_skew_lines hV hl₀ hP hPl₀ c₁.finrank_line c₂.finrank_line hc₁m hc₂m hdisj₁₂
      hPc₁ hPc₂
  have hQ₁_not_π₂ : ¬ c₁.point ≤ l₀ ⊔ c₂.line := fun hle ↦
    hc₁Q (hπ_inf ▸ le_inf (c₁.point_le_line.trans le_sup_right) hle)
  let A : Set (PGChamber F V) :=
    {c ∈ X | P ≤ c.line ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane ∧ ¬ Disjoint c.line c₂.line}
  let L₂ : Set (Submodule F V) :=
    {h | (P ≤ h ∧ h ≤ l₀ ⊔ c₂.line ∧ Module.finrank F h = 2) ∧ h ≠ l₀}
  have hmap : ∀ c ∈ A, c.line ∈ L₂ := by
    intro c ⟨_, hPc, hQl₀, _, hnd₂⟩
    exact ⟨⟨hPc, hPπ₂ ▸ (not_disjoint_line_iff_le_sup hP c₂.finrank_line c.finrank_line hPc₂
      hPc).mp hnd₂, c.finrank_line⟩, fun h ↦ hQl₀ (h ▸ c.point_le_line)⟩
  have hL₂_card : L₂.ncard = Nat.card F := by
    rw [← Nat.card_coe_set_eq]
    exact natCard_lines_on_point_in_plane_ne hV hP hπ₂_dim (hPl₀.trans le_sup_left) hl₀ hPl₀
      le_sup_left
  have hfib : ∀ h ∈ L₂, {c ∈ A | c.line = h}.ncard ≤ 2 * Nat.card F - 1 := by
    intro h ⟨⟨hPh, hhπ₂, hh_dim⟩, hh_ne⟩
    have hdisj₁ : Disjoint h c₁.line := by
      by_contra hnd₁
      have hhπ₁ : h ≤ l₀ ⊔ c₁.line :=
        hPπ₁ ▸ (not_disjoint_line_iff_le_sup hP c₁.finrank_line hh_dim hPc₁ hPh).mp hnd₁
      exact hh_ne (Submodule.eq_of_le_of_finrank_eq (hπ_inf ▸ le_inf hhπ₁ hhπ₂) (by omega))
    have hQ₁h : ¬ c₁.point ≤ h :=
      not_le_line_of_disjoint_line c₁.finrank_point hdisj₁ c₁.point_le_line
    have hhτ₁ : ¬ h ≤ c₁.plane :=
      not_le_plane_of_disjoint_line hV hh_dim c₁.finrank_line c₁.finrank_plane hdisj₁
        c₁.line_le_plane
    let F₁ : Set (PGChamber F V) := {c ∈ A | c.line = h ∧ c₁.point ≤ c.plane}
    let F₂ : Set (PGChamber F V) := {c ∈ A | c.line = h ∧ ¬ c₁.point ≤ c.plane ∧ c.point ≤ c₁.plane}
    have hcov : {c ∈ A | c.line = h} ⊆ F₁ ∪ F₂ := by
      intro c ⟨hcA, hch⟩
      by_cases hQ₁τ : c₁.point ≤ c.plane
      · exact Or.inl ⟨hcA, hch, hQ₁τ⟩
      · refine Or.inr ⟨hcA, hch, hQ₁τ, ?_⟩
        by_contra hQτ₁
        have hne : c ≠ c₁ := fun heq ↦ hPc₁ (heq ▸ hcA.2.1)
        exact hX hcA.1 hc₁X hne ((pgOppGraph_adj c c₁).mpr ⟨hQτ₁, hch.symm ▸ hdisj₁, hQ₁τ⟩)
    have hF₁ : F₁.ncard ≤ Nat.card F := by
      have hle := ncard_le_of_inj_subtype
        (f := fun c : F₁ ↦
          (⟨c.1.point, ⟨c.2.2.1 ▸ c.1.point_le_line, c.1.finrank_point⟩,
            fun heq ↦ c.2.1.2.2.1 (heq ▸ hPl₀)⟩ :
            {Q : Submodule F V // (Q ≤ h ∧ Module.finrank F Q = 1) ∧ Q ≠ P}))
        (by
          rintro ⟨c, _, hch, hQ₁c⟩ ⟨d, _, hdh, hQ₁d⟩ heq
          exact Subtype.ext (PGChamber.ext (congrArg Subtype.val heq) (hch.trans hdh.symm)
            (plane_eq_of_line_eq_of_point_le hV hh_dim c₁.finrank_point hQ₁h hch hdh hQ₁c hQ₁d)))
      rw [natCard_points_on_line_ne hV hh_dim hP hPh] at hle
      exact hle
    have hF₂ : F₂.ncard ≤ Nat.card F - 1 := by
      have hsupQ₁ : Module.finrank F (h ⊔ c₁.point : Submodule F V) = 3 :=
        finrank_sup_line_point_eq_three hV hh_dim c₁.finrank_point hQ₁h
      have hne_pl : l₀ ⊔ c₂.line ≠ h ⊔ c₁.point := fun heq ↦ hQ₁_not_π₂ (heq ▸ le_sup_right)
      have hle := ncard_le_of_inj_subtype
        (f := fun c : F₂ ↦
          (⟨c.1.plane, ⟨c.2.2.1 ▸ c.1.line_le_plane, c.1.finrank_plane⟩,
            fun heq ↦ c.2.1.2.2.2.1 (heq ▸ le_sup_left),
            fun heq ↦ c.2.2.2.1 (heq ▸ le_sup_right)⟩ :
            {π : Submodule F V // (h ≤ π ∧ Module.finrank F π = 3) ∧
              π ≠ l₀ ⊔ c₂.line ∧ π ≠ h ⊔ c₁.point}))
        (by
          rintro ⟨c, _, hch, _, hQc⟩ ⟨d, _, hdh, _, hQd⟩ heq
          exact Subtype.ext (PGChamber.ext
            (point_eq_of_line_eq_of_plane_le hV hh_dim c₁.finrank_plane hhτ₁ hch hdh hQc hQd)
            (hch.trans hdh.symm) (congrArg Subtype.val heq)))
      rw [natCard_subtype_and_ne_two (p := fun π ↦ h ≤ π ∧ Module.finrank F π = 3)
        ⟨hhπ₂, hπ₂_dim⟩ ⟨le_sup_left, hsupQ₁⟩ hne_pl, natCard_planes_on_line hV hh_dim] at hle
      omega
    have hq2 := two_le_natCard_field (F := F)
    have htot := (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le F₁ F₂)
    omega
  calc A.ncard ≤ L₂.ncard * (2 * Nat.card F - 1) := ncard_le_mul_of_fibers PGChamber.line hmap hfib
    _ = Nat.card F * (2 * Nat.card F - 1) := by rw [hL₂_card]

private lemma lemma_3_4_case1_both_pts (hV : Module.finrank F V = 4)
    {X : Set (PGChamber F V)}
    {l₀ P : Submodule F V} (hl₀ : Module.finrank F l₀ = 2)
    (hP : Module.finrank F P = 1) (hPl₀ : P ≤ l₀)
    {c₁ c₂ : PGChamber F V}
    (hc₁m : ¬ Disjoint c₁.line l₀) (hc₁Q : ¬ c₁.point ≤ l₀)
    (hc₂m : ¬ Disjoint c₂.line l₀) (hc₂Q : ¬ c₂.point ≤ l₀)
    (hdisj₁₂ : Disjoint c₁.line c₂.line) (hPc₁ : ¬ P ≤ c₁.line) (hPc₂ : ¬ P ≤ c₂.line) :
    {c ∈ X | P ≤ c.line ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane ∧
      Disjoint c.line c₁.line ∧ Disjoint c.line c₂.line ∧
      c₁.point ≤ c.plane ∧ c₂.point ≤ c.plane}.ncard ≤ (Nat.card F - 1) * Nat.card F := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ := finite_submodule_of_finrank_four (F := F) hV
  obtain ⟨_, _, _, hπ_inf, _, _⟩ :=
    planes_sup_skew_lines hV hl₀ hP hPl₀ c₁.finrank_line c₂.finrank_line hc₁m hc₂m hdisj₁₂
      hPc₁ hPc₂
  have hQ₂_not_π₁ : ¬ c₂.point ≤ l₀ ⊔ c₁.line := fun hle ↦
    hc₂Q (hπ_inf ▸ le_inf hle (c₂.point_le_line.trans le_sup_right))
  have hQ₁₂_ne : c₁.point ≠ c₂.point := fun heq ↦
    not_le_line_of_disjoint_line c₁.finrank_point hdisj₁₂.symm c₁.point_le_line
      (heq ▸ c₂.point_le_line)
  let g : Submodule F V := c₁.point ⊔ c₂.point
  have hg_dim : Module.finrank F g = 2 :=
    finrank_sup_eq_two_of_points_ne hV c₁.finrank_point c₂.finrank_point hQ₁₂_ne
  have hPQ₁_ne : P ≠ c₁.point := fun heq ↦ hc₁Q (heq ▸ hPl₀)
  have hPQ₂_ne : P ≠ c₂.point := fun heq ↦ hc₂Q (heq ▸ hPl₀)
  have hPg : ¬ P ≤ g := by
    intro hle
    have hPQ₁_dim := finrank_sup_eq_two_of_points_ne hV hP c₁.finrank_point hPQ₁_ne
    have heq : P ⊔ c₁.point = g :=
      Submodule.eq_of_le_of_finrank_eq (sup_le hle le_sup_left) (by omega)
    exact hQ₂_not_π₁ (le_sup_right.trans
      (heq ▸ sup_le (hPl₀.trans le_sup_left) (c₁.point_le_line.trans le_sup_right)))
  let σ : Submodule F V := P ⊔ g
  have hσ_dim : Module.finrank F σ = 3 := by
    rw [show σ = g ⊔ P from sup_comm _ _]
    exact finrank_sup_line_point_eq_three hV hg_dim hP hPg
  let k₁ : Submodule F V := P ⊔ c₁.point
  let k₂ : Submodule F V := P ⊔ c₂.point
  have hk₁_dim : Module.finrank F k₁ = 2 :=
    finrank_sup_eq_two_of_points_ne hV hP c₁.finrank_point hPQ₁_ne
  have hk₂_dim : Module.finrank F k₂ = 2 :=
    finrank_sup_eq_two_of_points_ne hV hP c₂.finrank_point hPQ₂_ne
  have hk₁σ : k₁ ≤ σ := sup_le le_sup_left (le_sup_left.trans le_sup_right)
  have hk₂σ : k₂ ≤ σ := sup_le le_sup_left (le_sup_right.trans le_sup_right)
  have hk₁₂_ne : k₁ ≠ k₂ := by
    intro heq
    have hle : k₁ ≤ l₀ ⊔ c₁.line :=
      sup_le (hPl₀.trans le_sup_left) (c₁.point_le_line.trans le_sup_right)
    exact hQ₂_not_π₁ (le_sup_right.trans (heq ▸ hle))
  let B₁ : Set (PGChamber F V) :=
    {c ∈ X | P ≤ c.line ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane ∧
      Disjoint c.line c₁.line ∧ Disjoint c.line c₂.line ∧
      c₁.point ≤ c.plane ∧ c₂.point ≤ c.plane}
  let L : Set (Submodule F V) :=
    {h | (P ≤ h ∧ h ≤ σ ∧ Module.finrank F h = 2) ∧ h ≠ k₁ ∧ h ≠ k₂}
  have hmap : ∀ c ∈ B₁, c.line ∈ L := by
    intro c ⟨_, hPc, _, _, hd₁, hd₂, hQ₁c, hQ₂c⟩
    have hnd : ¬ Disjoint c.line g :=
      not_disjoint_of_le_plane hV c.finrank_line hg_dim c.finrank_plane c.line_le_plane
        (sup_le hQ₁c hQ₂c)
    exact ⟨⟨hPc, (not_disjoint_line_iff_le_sup hP hg_dim c.finrank_line hPg hPc).mp hnd,
      c.finrank_line⟩,
      fun heq ↦ not_le_line_of_disjoint_line c₁.finrank_point hd₁ c₁.point_le_line
        (heq ▸ le_sup_right),
      fun heq ↦ not_le_line_of_disjoint_line c₂.finrank_point hd₂ c₂.point_le_line
        (heq ▸ le_sup_right)⟩
  have hL_card : L.ncard = Nat.card F - 1 := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card {h : Submodule F V //
      (P ≤ h ∧ h ≤ σ ∧ Module.finrank F h = 2) ∧ h ≠ k₁ ∧ h ≠ k₂} = _
    rw [natCard_subtype_and_ne_two (p := fun h ↦ P ≤ h ∧ h ≤ σ ∧ Module.finrank F h = 2)
        ⟨le_sup_left, hk₁σ, hk₁_dim⟩ ⟨le_sup_left, hk₂σ, hk₂_dim⟩ hk₁₂_ne,
      natCard_lines_on_point_in_plane hV hP hσ_dim le_sup_left]
    omega
  have hfib : ∀ h ∈ L, {c ∈ B₁ | c.line = h}.ncard ≤ Nat.card F := by
    intro h ⟨⟨hPh, _, hh_dim⟩, _, _⟩
    have hle := ncard_le_of_inj_subtype
      (f := fun c : {c ∈ B₁ | c.line = h} ↦
        (⟨c.1.point, ⟨c.1.point_le_line.trans c.2.2.le, c.1.finrank_point⟩,
          fun heq ↦ c.2.1.2.2.1 (heq ▸ hPl₀)⟩ :
          {Q : Submodule F V // (Q ≤ h ∧ Module.finrank F Q = 1) ∧ Q ≠ P}))
      (by
        rintro ⟨c, ⟨_, _, _, _, hd₁c, _, hQ₁c, _⟩, hch⟩
          ⟨d, ⟨_, _, _, _, _, _, hQ₁d, _⟩, hdh⟩ heq
        have hQ₁h : ¬ c₁.point ≤ h :=
          not_le_line_of_disjoint_line c₁.finrank_point (by rw [← hch]; exact hd₁c) c₁.point_le_line
        exact Subtype.ext (PGChamber.ext (congrArg Subtype.val heq) (hch.trans hdh.symm)
          (plane_eq_of_line_eq_of_point_le hV hh_dim c₁.finrank_point hQ₁h hch hdh hQ₁c hQ₁d)))
    rw [natCard_points_on_line_ne hV hh_dim hP hPh] at hle
    exact hle
  calc B₁.ncard ≤ L.ncard * Nat.card F := ncard_le_mul_of_fibers PGChamber.line hmap hfib
    _ = (Nat.card F - 1) * Nat.card F := by rw [hL_card]

private lemma lemma_3_4_case1_both_planes (hV : Module.finrank F V = 4)
    {X : Set (PGChamber F V)}
    {l₀ P : Submodule F V} (hl₀ : Module.finrank F l₀ = 2)
    (hP : Module.finrank F P = 1) (hPl₀ : P ≤ l₀)
    {c₁ c₂ : PGChamber F V} (hdisj₁₂ : Disjoint c₁.line c₂.line) :
    {c ∈ X | P ≤ c.line ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane ∧
      Disjoint c.line c₁.line ∧ Disjoint c.line c₂.line ∧
      c.point ≤ c₁.plane ∧ c.point ≤ c₂.plane}.ncard ≤ (Nat.card F - 1) * Nat.card F := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ := finite_submodule_of_finrank_four (F := F) hV
  have hτ_ne : c₁.plane ≠ c₂.plane := fun heq ↦
    not_disjoint_of_le_plane hV c₁.finrank_line c₂.finrank_line c₁.finrank_plane
      c₁.line_le_plane (heq ▸ c₂.line_le_plane) hdisj₁₂
  let m : Submodule F V := c₁.plane ⊓ c₂.plane
  have hm_dim := finrank_inf_eq_two_of_planes_ne hV c₁.finrank_plane c₂.finrank_plane hτ_ne
  have hm_ne₁ : m ≠ c₁.line := fun heq ↦
    not_disjoint_of_le_plane hV c₁.finrank_line c₂.finrank_line c₂.finrank_plane
      (heq ▸ inf_le_right) c₂.line_le_plane hdisj₁₂
  have hm_ne₂ : m ≠ c₂.line := fun heq ↦
    not_disjoint_of_le_plane hV c₁.finrank_line c₂.finrank_line c₁.finrank_plane
      c₁.line_le_plane (heq ▸ inf_le_left) hdisj₁₂
  have hm_nd₁ : ¬ Disjoint m c₁.line :=
    not_disjoint_of_le_plane hV hm_dim c₁.finrank_line c₁.finrank_plane inf_le_left c₁.line_le_plane
  have hm_nd₂ : ¬ Disjoint m c₂.line :=
    not_disjoint_of_le_plane hV hm_dim c₂.finrank_line c₂.finrank_plane inf_le_right
      c₂.line_le_plane
  let R₁ : Submodule F V := m ⊓ c₁.line
  let R₂ : Submodule F V := m ⊓ c₂.line
  have hR₁_dim : Module.finrank F R₁ = 1 :=
    finrank_inf_eq_one_of_lines_ne hV hm_dim c₁.finrank_line hm_ne₁ hm_nd₁
  have hR₂_dim : Module.finrank F R₂ = 1 :=
    finrank_inf_eq_one_of_lines_ne hV hm_dim c₂.finrank_line hm_ne₂ hm_nd₂
  have hR₁₂_ne : R₁ ≠ R₂ := by
    intro heq
    have hle : R₁ ≤ c₂.line := heq ▸ (inf_le_right : R₂ ≤ c₂.line)
    exact not_le_line_of_disjoint_line hR₁_dim hdisj₁₂.symm inf_le_right hle
  let B₂ : Set (PGChamber F V) :=
    {c ∈ X | P ≤ c.line ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane ∧
      Disjoint c.line c₁.line ∧ Disjoint c.line c₂.line ∧
      c.point ≤ c₁.plane ∧ c.point ≤ c₂.plane}
  let Pts : Set (Submodule F V) :=
    {Q | (Q ≤ m ∧ Module.finrank F Q = 1) ∧ Q ≠ R₁ ∧ Q ≠ R₂}
  have hmap : ∀ c ∈ B₂, c.point ∈ Pts := by
    intro c ⟨_, _, _, _, hd₁, hd₂, hQτ₁, hQτ₂⟩
    exact ⟨⟨le_inf hQτ₁ hQτ₂, c.finrank_point⟩,
      fun heq ↦ not_le_line_of_disjoint_line c.finrank_point hd₁.symm c.point_le_line
        (heq ▸ inf_le_right),
      fun heq ↦ not_le_line_of_disjoint_line c.finrank_point hd₂.symm c.point_le_line
        (heq ▸ inf_le_right)⟩
  have hPts_card : Pts.ncard = Nat.card F - 1 := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card {Q : Submodule F V // (Q ≤ m ∧ Module.finrank F Q = 1) ∧ Q ≠ R₁ ∧ Q ≠ R₂} = _
    rw [natCard_subtype_and_ne_two (p := fun Q ↦ Q ≤ m ∧ Module.finrank F Q = 1)
        ⟨inf_le_left, hR₁_dim⟩ ⟨inf_le_left, hR₂_dim⟩ hR₁₂_ne,
      natCard_points_on_line hV hm_dim]
    omega
  have hfib : ∀ Q ∈ Pts, {c ∈ B₂ | c.point = Q}.ncard ≤ Nat.card F := by
    intro Q ⟨⟨_, hQ_dim⟩, _, _⟩
    by_cases hQ_l₀ : Q ≤ l₀
    · have hemp : {c ∈ B₂ | c.point = Q} = ∅ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hcB hpt; exact hcB.2.2.1 (hpt ▸ hQ_l₀)
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _
    · have hPQ_ne : P ≠ Q := fun heq ↦ hQ_l₀ (heq ▸ hPl₀)
      let h : Submodule F V := P ⊔ Q
      have hh_dim := finrank_sup_eq_two_of_points_ne hV hP hQ_dim hPQ_ne
      have hh_ne : h ≠ l₀ := fun heq ↦ hQ_l₀ (heq ▸ le_sup_right)
      have hh_nd : ¬ Disjoint h l₀ := fun hd ↦ by
        have hbot : P ≤ h ⊓ l₀ := le_inf le_sup_left hPl₀
        rw [hd.eq_bot, le_bot_iff] at hbot; rw [hbot, finrank_bot] at hP; omega
      have hsup_dim := finrank_sup_eq_three_of_lines_ne hV hh_dim hl₀ hh_ne hh_nd
      have hline_eq : ∀ c ∈ B₂, c.point = Q → c.line = h := fun c hcB hpt ↦
        (Submodule.eq_of_le_of_finrank_eq (sup_le hcB.2.1 (hpt ▸ c.point_le_line))
          (by rw [hh_dim, c.finrank_line])).symm
      have hle := ncard_le_of_inj_subtype
        (f := fun c : {c ∈ B₂ | c.point = Q} ↦
          (⟨c.1.plane, ⟨(hline_eq c.1 c.2.1 c.2.2) ▸ c.1.line_le_plane, c.1.finrank_plane⟩,
            fun heq ↦ c.2.1.2.2.2.1 (heq ▸ le_sup_right)⟩ :
            {π : Submodule F V // (h ≤ π ∧ Module.finrank F π = 3) ∧ π ≠ h ⊔ l₀}))
        (by
          rintro ⟨c, hcB, hptc⟩ ⟨d, hdB, hptd⟩ heq
          exact Subtype.ext (PGChamber.ext (hptc.trans hptd.symm)
            ((hline_eq c hcB hptc).trans (hline_eq d hdB hptd).symm) (congrArg Subtype.val heq)))
      rw [natCard_planes_on_line_ne hV hh_dim hsup_dim le_sup_left] at hle
      exact hle
  calc B₂.ncard ≤ Pts.ncard * Nat.card F := ncard_le_mul_of_fibers PGChamber.point hmap hfib
    _ = (Nat.card F - 1) * Nat.card F := by rw [hPts_card]

private lemma natCard_lines_on_point_disjoint_two (hV : Module.finrank F V = 4)
    {l₀ P h₁ h₂ : Submodule F V}
    (hl₀ : Module.finrank F l₀ = 2) (hP : Module.finrank F P = 1) (hPl₀ : P ≤ l₀)
    (hh₁ : Module.finrank F h₁ = 2) (hh₂ : Module.finrank F h₂ = 2)
    (hm₁ : ¬ Disjoint h₁ l₀) (hm₂ : ¬ Disjoint h₂ l₀)
    (hdisj₁₂ : Disjoint h₁ h₂) (hPh₁ : ¬ P ≤ h₁) (hPh₂ : ¬ P ≤ h₂) :
    {h : Submodule F V | P ≤ h ∧ Module.finrank F h = 2 ∧
      Disjoint h h₁ ∧ Disjoint h h₂}.ncard = Nat.card F ^ 2 - Nat.card F := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ := finite_submodule_of_finrank_four (F := F) hV
  obtain ⟨hπ₁_dim, hπ₂_dim, _, hπ_inf, hPπ₁, hPπ₂⟩ :=
    planes_sup_skew_lines hV hl₀ hP hPl₀ hh₁ hh₂ hm₁ hm₂ hdisj₁₂ hPh₁ hPh₂
  let All : Set (Submodule F V) := {h | P ≤ h ∧ Module.finrank F h = 2}
  let L₀ : Set (Submodule F V) :=
    {h | P ≤ h ∧ Module.finrank F h = 2 ∧ Disjoint h h₁ ∧ Disjoint h h₂}
  let M₁ : Set (Submodule F V) := {h | (P ≤ h ∧ h ≤ l₀ ⊔ h₁ ∧ Module.finrank F h = 2) ∧ h ≠ l₀}
  let M₂ : Set (Submodule F V) := {h | (P ≤ h ∧ h ≤ l₀ ⊔ h₂ ∧ Module.finrank F h = 2) ∧ h ≠ l₀}
  have hAll_card : All.ncard = Nat.card F ^ 2 + Nat.card F + 1 := by
    rw [← Nat.card_coe_set_eq]; exact natCard_lines_on_point hV hP
  have hM₁_card : M₁.ncard = Nat.card F := by
    rw [← Nat.card_coe_set_eq]
    exact natCard_lines_on_point_in_plane_ne hV hP hπ₁_dim (hPl₀.trans le_sup_left) hl₀ hPl₀
      le_sup_left
  have hM₂_card : M₂.ncard = Nat.card F := by
    rw [← Nat.card_coe_set_eq]
    exact natCard_lines_on_point_in_plane_ne hV hP hπ₂_dim (hPl₀.trans le_sup_left) hl₀ hPl₀
      le_sup_left
  have hunion : All = L₀ ∪ ({l₀} ∪ (M₁ ∪ M₂)) := by
    ext h
    simp only [All, L₀, M₁, M₂, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hPh, hh⟩
      by_cases hhl₀ : h = l₀
      · exact Or.inr (Or.inl hhl₀)
      · by_cases hd₁ : Disjoint h h₁
        · by_cases hd₂ : Disjoint h h₂
          · exact Or.inl ⟨hPh, hh, hd₁, hd₂⟩
          · exact Or.inr (Or.inr (Or.inr ⟨⟨hPh,
              hPπ₂ ▸ (not_disjoint_line_iff_le_sup hP hh₂ hh hPh₂ hPh).mp hd₂, hh⟩, hhl₀⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨⟨hPh,
            hPπ₁ ▸ (not_disjoint_line_iff_le_sup hP hh₁ hh hPh₁ hPh).mp hd₁, hh⟩, hhl₀⟩))
    · rintro (⟨hPh, hh, _, _⟩ | rfl | ⟨⟨hPh, _, hh⟩, _⟩ | ⟨⟨hPh, _, hh⟩, _⟩)
      · exact ⟨hPh, hh⟩
      · exact ⟨hPl₀, hl₀⟩
      · exact ⟨hPh, hh⟩
      · exact ⟨hPh, hh⟩
  have hd_M₁₂ : Disjoint M₁ M₂ := by
    rw [Set.disjoint_left]
    rintro h ⟨⟨_, h1, hh⟩, hne⟩ ⟨⟨_, h2, _⟩, _⟩
    exact hne (Submodule.eq_of_le_of_finrank_eq (hπ_inf ▸ le_inf h1 h2) (by omega))
  have hd_l₀_M : Disjoint ({l₀} : Set (Submodule F V)) (M₁ ∪ M₂) := by
    rw [Set.disjoint_left]
    rintro h rfl (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne rfl
  have hd_L₀_rest : Disjoint L₀ ({l₀} ∪ (M₁ ∪ M₂)) := by
    rw [Set.disjoint_left]
    rintro h ⟨hPh, hh, hd₁, hd₂⟩ (rfl | ⟨⟨_, h1, _⟩, _⟩ | ⟨⟨_, h2, _⟩, _⟩)
    · exact hm₁ hd₁.symm
    · exact (not_disjoint_line_iff_le_sup hP hh₁ hh hPh₁ hPh).mpr (hPπ₁.symm ▸ h1) hd₁
    · exact (not_disjoint_line_iff_le_sup hP hh₂ hh hPh₂ hPh).mpr (hPπ₂.symm ▸ h2) hd₂
  have hsum : All.ncard = L₀.ncard + (1 + (M₁.ncard + M₂.ncard)) := by
    rw [hunion, Set.ncard_union_eq hd_L₀_rest (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd_l₀_M (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton,
      Set.ncard_union_eq hd_M₁₂ (Set.toFinite _) (Set.toFinite _)]
  rw [hAll_card, hM₁_card, hM₂_card] at hsum
  have hq_le : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith [two_le_natCard_field (F := F)]
  change L₀.ncard = Nat.card F ^ 2 - Nat.card F
  omega

private lemma lemma_3_4_case1_mixed (hV : Module.finrank F V = 4)
    {X : Set (PGChamber F V)}
    {l₀ P : Submodule F V} (hl₀ : Module.finrank F l₀ = 2)
    (hP : Module.finrank F P = 1) (hPl₀ : P ≤ l₀)
    {c₁ c₂ : PGChamber F V}
    (hc₁m : ¬ Disjoint c₁.line l₀) (hc₂m : ¬ Disjoint c₂.line l₀)
    (hdisj₁₂ : Disjoint c₁.line c₂.line) (hPc₁ : ¬ P ≤ c₁.line) (hPc₂ : ¬ P ≤ c₂.line) :
    {c ∈ X | P ≤ c.line ∧ Disjoint c.line c₁.line ∧ Disjoint c.line c₂.line ∧
      c₁.point ≤ c.plane ∧ c.point ≤ c₂.plane}.ncard ≤ Nat.card F ^ 2 - Nat.card F := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ := finite_submodule_of_finrank_four (F := F) hV
  let B₃ : Set (PGChamber F V) :=
    {c ∈ X | P ≤ c.line ∧ Disjoint c.line c₁.line ∧ Disjoint c.line c₂.line ∧
      c₁.point ≤ c.plane ∧ c.point ≤ c₂.plane}
  let L₀ : Set (Submodule F V) :=
    {h | P ≤ h ∧ Module.finrank F h = 2 ∧ Disjoint h c₁.line ∧ Disjoint h c₂.line}
  have hL₀_card : L₀.ncard = Nat.card F ^ 2 - Nat.card F :=
    natCard_lines_on_point_disjoint_two hV hl₀ hP hPl₀ c₁.finrank_line c₂.finrank_line
      hc₁m hc₂m hdisj₁₂ hPc₁ hPc₂
  have hfib : ∀ h ∈ L₀, {c ∈ B₃ | c.line = h}.ncard ≤ 1 := by
    intro h ⟨_, hh_dim, hd₁, hd₂⟩
    refine ncard_le_one_of_subsingleton ?_
    rintro c ⟨⟨_, _, _, _, hQ₁c, hQc₂⟩, hch⟩ d ⟨⟨_, _, _, _, hQ₁d, hQd₂⟩, hdh⟩
    have hQ₁h : ¬ c₁.point ≤ h :=
      not_le_line_of_disjoint_line c₁.finrank_point hd₁ c₁.point_le_line
    have hhτ₂ : ¬ h ≤ c₂.plane :=
      not_le_plane_of_disjoint_line hV hh_dim c₂.finrank_line c₂.finrank_plane hd₂
        c₂.line_le_plane
    exact PGChamber.ext
      (point_eq_of_line_eq_of_plane_le hV hh_dim c₂.finrank_plane hhτ₂ hch hdh hQc₂ hQd₂)
      (hch.trans hdh.symm)
      (plane_eq_of_line_eq_of_point_le hV hh_dim c₁.finrank_point hQ₁h hch hdh hQ₁c hQ₁d)
  calc B₃.ncard ≤ L₀.ncard * 1 :=
        ncard_le_mul_of_fibers (S := B₃) (T := L₀) PGChamber.line
          (fun c hc ↦ ⟨hc.2.1, c.finrank_line, hc.2.2.1, hc.2.2.2.1⟩) hfib
    _ = Nat.card F ^ 2 - Nat.card F := by rw [mul_one, hL₀_card]

/-- Lemma 3.4: for `q ≥ 5`, if `X` is a maximal independent set of chambers of `PG(3, q)` that is
neither a point star nor a plane star, and `l₀` is a line, then at most `(q + 1)(8q - 6)q`
chambers `(Q, h, τ) ∈ X` satisfy `¬ Disjoint h l₀`, `¬ Q ≤ l₀`, and `¬ l₀ ≤ τ`. -/
theorem lemma_3_4 (hV : Module.finrank F V = 4) (hq : 5 ≤ Nat.card F)
    {X : Set (PGChamber F V)} (hX : Maximal (pgOppGraph F V).IsIndepSet X)
    (hNotStar : (∀ P : Submodule F V, Module.finrank F P = 1 → X ≠ pgPointStar P) ∧
      (∀ π : Submodule F V, Module.finrank F π = 3 → X ≠ pgPlaneStar π))
    {l₀ : Submodule F V} (hl₀ : Module.finrank F l₀ = 2) :
    {c ∈ X | ¬ Disjoint c.line l₀ ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane}.ncard ≤
      (Nat.card F + 1) * (8 * Nat.card F - 6) * Nat.card F := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ := finite_submodule_of_finrank_four (F := F) hV
  let T : Set (PGChamber F V) :=
    {c ∈ X | ¬ Disjoint c.line l₀ ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane}
  change T.ncard ≤ _
  let Pts : Set (Submodule F V) := {P | P ≤ l₀ ∧ Module.finrank F P = 1}
  by_cases hcase1 : ∀ P ∈ Pts, ∃ c₁ ∈ T, ∃ c₂ ∈ T,
      Disjoint c₁.line c₂.line ∧ ¬ P ≤ c₁.line ∧ ¬ P ≤ c₂.line
  · have hPts_card : Pts.ncard = Nat.card F + 1 := by
      rw [← Nat.card_coe_set_eq]; exact natCard_points_on_line hV hl₀
    have hmap : ∀ c ∈ T, c.line ⊓ l₀ ∈ Pts := fun c ⟨_, hnd, hQl₀, _⟩ ↦
      ⟨inf_le_right, finrank_inf_eq_one_of_lines_ne hV c.finrank_line hl₀
        (fun h ↦ hQl₀ (h ▸ c.point_le_line)) hnd⟩
    have hfib : ∀ P ∈ Pts, {c ∈ T | c.line ⊓ l₀ = P}.ncard ≤
        (8 * Nat.card F - 6) * Nat.card F := by
      intro P ⟨hPl₀, hP⟩
      obtain ⟨c₁, hc₁T, c₂, hc₂T, hdisj₁₂, hPc₁, hPc₂⟩ := hcase1 P ⟨hPl₀, hP⟩
      let TP : Set (PGChamber F V) :=
        {c ∈ X | P ≤ c.line ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane}
      have hsub_TP : {c ∈ T | c.line ⊓ l₀ = P} ⊆ TP := fun c ⟨hcT, hinf⟩ ↦
        ⟨hcT.1, hinf ▸ inf_le_left, hcT.2.2.1, hcT.2.2.2⟩
      let A₂ := {c ∈ X | P ≤ c.line ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane ∧ ¬ Disjoint c.line c₂.line}
      let A₁ := {c ∈ X | P ≤ c.line ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane ∧ ¬ Disjoint c.line c₁.line}
      let B₁ := {c ∈ X | P ≤ c.line ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane ∧
        Disjoint c.line c₁.line ∧ Disjoint c.line c₂.line ∧
        c₁.point ≤ c.plane ∧ c₂.point ≤ c.plane}
      let B₂ := {c ∈ X | P ≤ c.line ∧ ¬ c.point ≤ l₀ ∧ ¬ l₀ ≤ c.plane ∧
        Disjoint c.line c₁.line ∧ Disjoint c.line c₂.line ∧
        c.point ≤ c₁.plane ∧ c.point ≤ c₂.plane}
      let B₃ := {c ∈ X | P ≤ c.line ∧ Disjoint c.line c₁.line ∧ Disjoint c.line c₂.line ∧
        c₁.point ≤ c.plane ∧ c.point ≤ c₂.plane}
      let B₄ := {c ∈ X | P ≤ c.line ∧ Disjoint c.line c₂.line ∧ Disjoint c.line c₁.line ∧
        c₂.point ≤ c.plane ∧ c.point ≤ c₁.plane}
      have hcov : TP ⊆ ((A₂ ∪ A₁) ∪ (B₁ ∪ B₂)) ∪ (B₃ ∪ B₄) := by
        intro c ⟨hcX, hPc, hQl₀, hl₀τ⟩
        by_cases hd₂ : Disjoint c.line c₂.line
        · by_cases hd₁ : Disjoint c.line c₁.line
          · have hna₁ : ¬ (pgOppGraph F V).Adj c c₁ :=
              hX.1 hcX hc₁T.1 (fun h ↦ hPc₁ (h ▸ hPc))
            have hna₂ : ¬ (pgOppGraph F V).Adj c c₂ :=
              hX.1 hcX hc₂T.1 (fun h ↦ hPc₂ (h ▸ hPc))
            rw [not_pgOppGraph_adj_iff] at hna₁ hna₂
            have h1 : c.point ≤ c₁.plane ∨ c₁.point ≤ c.plane := by tauto
            have h2 : c.point ≤ c₂.plane ∨ c₂.point ≤ c.plane := by tauto
            rcases h1 with hQτ₁ | hQ₁τ <;> rcases h2 with hQτ₂ | hQ₂τ
            · exact Or.inl (Or.inr (Or.inr ⟨hcX, hPc, hQl₀, hl₀τ, hd₁, hd₂, hQτ₁, hQτ₂⟩))
            · exact Or.inr (Or.inr ⟨hcX, hPc, hd₂, hd₁, hQ₂τ, hQτ₁⟩)
            · exact Or.inr (Or.inl ⟨hcX, hPc, hd₁, hd₂, hQ₁τ, hQτ₂⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨hcX, hPc, hQl₀, hl₀τ, hd₁, hd₂, hQ₁τ, hQ₂τ⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hcX, hPc, hQl₀, hl₀τ, hd₁⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨hcX, hPc, hQl₀, hl₀τ, hd₂⟩))
      have hA₂ : A₂.ncard ≤ Nat.card F * (2 * Nat.card F - 1) :=
        lemma_3_4_case1_meet hV hX.1 hl₀ hP hPl₀ hc₁T.1 hc₁T.2.1 hc₁T.2.2.1 hc₂T.2.1
          hdisj₁₂ hPc₁ hPc₂
      have hA₁ : A₁.ncard ≤ Nat.card F * (2 * Nat.card F - 1) :=
        lemma_3_4_case1_meet hV hX.1 hl₀ hP hPl₀ hc₂T.1 hc₂T.2.1 hc₂T.2.2.1 hc₁T.2.1
          hdisj₁₂.symm hPc₂ hPc₁
      have hB₁ : B₁.ncard ≤ (Nat.card F - 1) * Nat.card F :=
        lemma_3_4_case1_both_pts hV hl₀ hP hPl₀ hc₁T.2.1 hc₁T.2.2.1 hc₂T.2.1 hc₂T.2.2.1
          hdisj₁₂ hPc₁ hPc₂
      have hB₂ : B₂.ncard ≤ (Nat.card F - 1) * Nat.card F :=
        lemma_3_4_case1_both_planes hV hl₀ hP hPl₀ hdisj₁₂
      have hB₃ : B₃.ncard ≤ Nat.card F ^ 2 - Nat.card F :=
        lemma_3_4_case1_mixed hV hl₀ hP hPl₀ hc₁T.2.1 hc₂T.2.1 hdisj₁₂ hPc₁ hPc₂
      have hB₄ : B₄.ncard ≤ Nat.card F ^ 2 - Nat.card F :=
        lemma_3_4_case1_mixed hV hl₀ hP hPl₀ hc₂T.2.1 hc₁T.2.1 hdisj₁₂.symm hPc₂ hPc₁
      have hTP : TP.ncard ≤ A₂.ncard + A₁.ncard + (B₁.ncard + B₂.ncard) +
          (B₃.ncard + B₄.ncard) := by
        have h1 := Set.ncard_le_ncard hcov (Set.toFinite _)
        have h2 := Set.ncard_union_le ((A₂ ∪ A₁) ∪ (B₁ ∪ B₂)) (B₃ ∪ B₄)
        have h3 := Set.ncard_union_le (A₂ ∪ A₁) (B₁ ∪ B₂)
        have h4 := Set.ncard_union_le A₂ A₁
        have h5 := Set.ncard_union_le B₁ B₂
        have h6 := Set.ncard_union_le B₃ B₄
        omega
      have hsub_card := Set.ncard_le_ncard hsub_TP (Set.toFinite _)
      have hq_sq : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
      have hsum_eq : Nat.card F * (2 * Nat.card F - 1) + Nat.card F * (2 * Nat.card F - 1) +
          ((Nat.card F - 1) * Nat.card F + (Nat.card F - 1) * Nat.card F) +
          ((Nat.card F ^ 2 - Nat.card F) + (Nat.card F ^ 2 - Nat.card F)) =
          (8 * Nat.card F - 6) * Nat.card F := by
        zify [hq, hq_sq, (show 1 ≤ 2 * Nat.card F by omega), (show 1 ≤ Nat.card F by omega),
          (show 6 ≤ 8 * Nat.card F by omega)]
        ring
      omega
    have hbound := ncard_le_mul_of_fibers (fun c : PGChamber F V ↦ c.line ⊓ l₀) hmap hfib
    calc T.ncard ≤ Pts.ncard * ((8 * Nat.card F - 6) * Nat.card F) := hbound
      _ = (Nat.card F + 1) * (8 * Nat.card F - 6) * Nat.card F := by rw [hPts_card]; ring
  · push Not at hcase1
    obtain ⟨P, ⟨_, hP⟩, hnot⟩ := hcase1
    let TP : Set (PGChamber F V) := {c ∈ T | P ≤ c.line}
    let T' : Set (PGChamber F V) := {c ∈ T | ¬ P ≤ c.line}
    have hcov : T ⊆ TP ∪ T' := fun c hc ↦ by
      by_cases hPc : P ≤ c.line
      · exact Or.inl ⟨hc, hPc⟩
      · exact Or.inr ⟨hc, hPc⟩
    have hTP : TP.ncard ≤ (Nat.card F + 1) ^ 3 + Nat.card F ^ 2 * (2 * Nat.card F + 1) := by
      have hsub : TP ⊆ X ∩ pgPointStar P := fun c ⟨hcT, hPc⟩ ↦
        ⟨hcT.1, (mem_pgPointStar P c).mpr hPc⟩
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (lemma_3_2_point hV hX hP (hNotStar.1 P hP))
    have hT' : T'.ncard ≤ (Nat.card F + 1) ^ 3 + Nat.card F ^ 2 * (2 * Nat.card F + 1) := by
      let L' : Set (Submodule F V) := PGChamber.line '' T'
      have hL'_dim : ∀ h ∈ L', Module.finrank F h = 2 := by
        rintro _ ⟨c, _, rfl⟩; exact c.finrank_line
      have hL'_pair : ∀ h₁ ∈ L', ∀ h₂ ∈ L', ¬ Disjoint h₁ h₂ := by
        rintro _ ⟨c₁, ⟨hc₁T, hPc₁⟩, rfl⟩ _ ⟨c₂, ⟨hc₂T, hPc₂⟩, rfl⟩ hd
        exact hPc₂ (hnot c₁ hc₁T c₂ hc₂T hd hPc₁)
      rcases exists_point_or_plane_of_pairwise_not_disjoint hV hL'_dim hL'_pair with
        ⟨R, hR, hRL⟩ | ⟨π, hπ, hπL⟩
      · have hsub : T' ⊆ X ∩ pgPointStar R := fun c hc ↦
          ⟨hc.1.1, (mem_pgPointStar R c).mpr (hRL c.line ⟨c, hc, rfl⟩)⟩
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (lemma_3_2_point hV hX hR (hNotStar.1 R hR))
      · have hsub : T' ⊆ X ∩ pgPlaneStar π := fun c hc ↦
          ⟨hc.1.1, (mem_pgPlaneStar π c).mpr (hπL c.line ⟨c, hc, rfl⟩)⟩
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (lemma_3_2_plane hV hX hπ (hNotStar.2 π hπ))
    have hT : T.ncard ≤ TP.ncard + T'.ncard :=
      (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le TP T')
    have hq_ineq : 2 * ((Nat.card F + 1) ^ 3 + Nat.card F ^ 2 * (2 * Nat.card F + 1)) ≤
        (Nat.card F + 1) * (8 * Nat.card F - 6) * Nat.card F := by
      zify [(show 6 ≤ 8 * Nat.card F by omega)]
      have hq' : (5 : ℤ) ≤ (Nat.card F : ℤ) := by exact_mod_cast hq
      nlinarith [sq_nonneg ((Nat.card F : ℤ) - 5)]
    omega

end Lemma34

section Lemma35And36

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- Lemma 3.5: for `q ≥ 5`, if `X` is a maximal independent set of chambers of `PG(3, q)` that is
neither a point star nor a plane star, then every line `l` meets the lines of at most
`11 q^3 + 7 q^2 - 3 q + 1` chambers of `X`. -/
theorem lemma_3_5 (hV : Module.finrank F V = 4) (hq : 5 ≤ Nat.card F)
    {X : Set (PGChamber F V)} (hX : Maximal (pgOppGraph F V).IsIndepSet X)
    (hNotStar : (∀ P : Submodule F V, Module.finrank F P = 1 → X ≠ pgPointStar P) ∧
      (∀ π : Submodule F V, Module.finrank F π = 3 → X ≠ pgPlaneStar π))
    {l : Submodule F V} (hl : Module.finrank F l = 2) :
    {c ∈ X | ¬ Disjoint c.line l}.ncard ≤
      11 * Nat.card F ^ 3 + 7 * Nat.card F ^ 2 - 3 * Nat.card F + 1 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  let S₁ := {c ∈ X | c.point ≤ l ∧ l ≤ c.plane}
  let S₂ := {c ∈ X | ¬ c.point ≤ l ∧ l ≤ c.plane}
  let S₃ := {c ∈ X | c.point ≤ l ∧ ¬ l ≤ c.plane}
  let S₄ := {c ∈ X | ¬ Disjoint c.line l ∧ ¬ c.point ≤ l ∧ ¬ l ≤ c.plane}
  have hcov : {c ∈ X | ¬ Disjoint c.line l} ⊆ (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) := by
    intro c ⟨hcX, hnd⟩
    by_cases hQl : c.point ≤ l <;> by_cases hlτ : l ≤ c.plane
    · exact Or.inl (Or.inl ⟨hcX, hQl, hlτ⟩)
    · exact Or.inr (Or.inl ⟨hcX, hQl, hlτ⟩)
    · exact Or.inl (Or.inr ⟨hcX, hQl, hlτ⟩)
    · exact Or.inr (Or.inr ⟨hcX, hnd, hQl, hlτ⟩)
  have h1 : S₁.ncard ≤ (Nat.card F + 1) ^ 3 := lemma_3_3_a hV X hl
  have h2 : S₂.ncard ≤ (Nat.card F + 1) * Nat.card F ^ 2 := lemma_3_3_b hV hX.1 hl
  have h3 : S₃.ncard ≤ (Nat.card F + 1) * Nat.card F ^ 2 := lemma_3_3_c hV hX.1 hl
  have h4 : S₄.ncard ≤ (Nat.card F + 1) * (8 * Nat.card F - 6) * Nat.card F :=
    lemma_3_4 hV hq hX hNotStar hl
  have htot : {c ∈ X | ¬ Disjoint c.line l}.ncard ≤
      S₁.ncard + S₂.ncard + (S₃.ncard + S₄.ncard) := by
    have ha := Set.ncard_le_ncard hcov (Set.toFinite _)
    have hb := Set.ncard_union_le (S₁ ∪ S₂) (S₃ ∪ S₄)
    have hc := Set.ncard_union_le S₁ S₂
    have hd := Set.ncard_union_le S₃ S₄
    omega
  have halg : (Nat.card F + 1) ^ 3 + (Nat.card F + 1) * Nat.card F ^ 2 +
      ((Nat.card F + 1) * Nat.card F ^ 2 +
        (Nat.card F + 1) * (8 * Nat.card F - 6) * Nat.card F) =
      11 * Nat.card F ^ 3 + 7 * Nat.card F ^ 2 - 3 * Nat.card F + 1 := by
    have hsub1 : 6 ≤ 8 * Nat.card F := by omega
    have hsub2 : 3 * Nat.card F ≤ 11 * Nat.card F ^ 3 + 7 * Nat.card F ^ 2 := by nlinarith
    zify [hsub1, hsub2]
    ring
  omega

/-- Lemma 3.6: if `q ≥ 5` and a maximal independent set `X` of chambers of `PG(3, q)` contains two
chambers whose lines are skew, then `|X| ≤ 9(q + 1)(5q^2 + 1)`. -/
theorem lemma_3_6 (hV : Module.finrank F V = 4) (hq : 5 ≤ Nat.card F)
    {X : Set (PGChamber F V)} (hX : Maximal (pgOppGraph F V).IsIndepSet X)
    (hskew : ∃ c₁ ∈ X, ∃ c₂ ∈ X, Disjoint c₁.line c₂.line) :
    X.ncard ≤ 9 * (Nat.card F + 1) * (5 * Nat.card F ^ 2 + 1) := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨c₁, hc₁X, c₂, hc₂X, hd₁₂⟩ := hskew
  have hNotStar : (∀ P : Submodule F V, Module.finrank F P = 1 → X ≠ pgPointStar P) ∧
      (∀ π : Submodule F V, Module.finrank F π = 3 → X ≠ pgPlaneStar π) := by
    refine ⟨fun P hP heq ↦ ?_, fun π hπ heq ↦ ?_⟩
    · have h1 : P ≤ c₁.line := (mem_pgPointStar P c₁).mp (heq ▸ hc₁X)
      have h2 : P ≤ c₂.line := (mem_pgPointStar P c₂).mp (heq ▸ hc₂X)
      have hbot : P ≤ c₁.line ⊓ c₂.line := le_inf h1 h2
      rw [hd₁₂.eq_bot, le_bot_iff] at hbot; rw [hbot, finrank_bot] at hP; omega
    · have h1 : c₁.line ≤ π := (mem_pgPlaneStar π c₁).mp (heq ▸ hc₁X)
      have h2 : c₂.line ≤ π := (mem_pgPlaneStar π c₂).mp (heq ▸ hc₂X)
      exact not_disjoint_of_le_plane hV c₁.finrank_line c₂.finrank_line hπ h1 h2 hd₁₂
  let C : ℕ := 11 * Nat.card F ^ 3 + 7 * Nat.card F ^ 2 - 3 * Nat.card F + 1
  by_cases hsmall : X.ncard ≤ 2 * C
  · have hle : 2 * C ≤ 9 * (Nat.card F + 1) * (5 * Nat.card F ^ 2 + 1) := by
      dsimp only [C]
      have hsub : 3 * Nat.card F ≤ 11 * Nat.card F ^ 3 + 7 * Nat.card F ^ 2 := by nlinarith
      zify [hsub]
      have hq' : (5 : ℤ) ≤ (Nat.card F : ℤ) := by exact_mod_cast hq
      nlinarith
    omega
  · push Not at hsmall
    let M₁ := {x ∈ X | ¬ Disjoint x.line c₁.line}
    let M₂ := {x ∈ X | ¬ Disjoint x.line c₂.line}
    have hM₁ : M₁.ncard ≤ C := lemma_3_5 hV hq hX hNotStar c₁.finrank_line
    have hM₂ : M₂.ncard ≤ C := lemma_3_5 hV hq hX hNotStar c₂.finrank_line
    have hM₁₂ : (M₁ ∪ M₂).ncard < X.ncard := by
      have hu := Set.ncard_union_le M₁ M₂; omega
    have hnot_sub : ¬ X ⊆ M₁ ∪ M₂ := fun hsub ↦
      Nat.not_lt.mpr (Set.ncard_le_ncard hsub (Set.toFinite _)) hM₁₂
    rw [Set.not_subset] at hnot_sub
    obtain ⟨c₃, hc₃X, hc₃not⟩ := hnot_sub
    have hd₃₁ : Disjoint c₃.line c₁.line := by
      by_contra hnd; exact hc₃not (Or.inl ⟨hc₃X, hnd⟩)
    have hd₃₂ : Disjoint c₃.line c₂.line := by
      by_contra hnd; exact hc₃not (Or.inr ⟨hc₃X, hnd⟩)
    let M₃ := {x ∈ X | ¬ Disjoint x.line c₃.line}
    have hM₃ : M₃.ncard ≤ C := lemma_3_5 hV hq hX hNotStar c₃.finrank_line
    let D : ℕ := (Nat.card F + 1) ^ 3 + (Nat.card F + 1) * Nat.card F ^ 2
    have hbound_pts : ∀ {a b : PGChamber F V}, Disjoint a.line b.line →
        {x ∈ X | a.point ≤ x.plane ∧ b.point ≤ x.plane}.ncard ≤ D := by
      intro a b hd
      have hne : a.point ≠ b.point := fun heq ↦
        not_le_line_of_disjoint_line a.finrank_point hd.symm a.point_le_line
          (heq ▸ b.point_le_line)
      let l := a.point ⊔ b.point
      have hl : Module.finrank F l = 2 :=
        finrank_sup_eq_two_of_points_ne hV a.finrank_point b.finrank_point hne
      have hcov : {x ∈ X | a.point ≤ x.plane ∧ b.point ≤ x.plane} ⊆
          {x ∈ X | x.point ≤ l ∧ l ≤ x.plane} ∪ {x ∈ X | ¬ x.point ≤ l ∧ l ≤ x.plane} := by
        intro x ⟨hxX, ha, hb⟩
        have hlx : l ≤ x.plane := sup_le ha hb
        by_cases hxl : x.point ≤ l
        · exact Or.inl ⟨hxX, hxl, hlx⟩
        · exact Or.inr ⟨hxX, hxl, hlx⟩
      have h1 := lemma_3_3_a hV X hl
      have h2 := lemma_3_3_b hV hX.1 hl
      have hu := (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      omega
    have hbound_planes : ∀ {a b : PGChamber F V}, Disjoint a.line b.line →
        {x ∈ X | x.point ≤ a.plane ∧ x.point ≤ b.plane}.ncard ≤ D := by
      intro a b hd
      have hne : a.plane ≠ b.plane := fun heq ↦
        not_disjoint_of_le_plane hV a.finrank_line b.finrank_line a.finrank_plane
          a.line_le_plane (heq ▸ b.line_le_plane) hd
      let m := a.plane ⊓ b.plane
      have hm : Module.finrank F m = 2 :=
        finrank_inf_eq_two_of_planes_ne hV a.finrank_plane b.finrank_plane hne
      have hcov : {x ∈ X | x.point ≤ a.plane ∧ x.point ≤ b.plane} ⊆
          {x ∈ X | x.point ≤ m ∧ m ≤ x.plane} ∪ {x ∈ X | x.point ≤ m ∧ ¬ m ≤ x.plane} := by
        intro x ⟨hxX, ha, hb⟩
        have hxm : x.point ≤ m := le_inf ha hb
        by_cases hmx : m ≤ x.plane
        · exact Or.inl ⟨hxX, hxm, hmx⟩
        · exact Or.inr ⟨hxX, hxm, hmx⟩
      have h1 := lemma_3_3_a hV X hm
      have h2 := lemma_3_3_c hV hX.1 hm
      have hu := (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      omega
    let P₁₂ := {x ∈ X | c₁.point ≤ x.plane ∧ c₂.point ≤ x.plane}
    let P₁₃ := {x ∈ X | c₁.point ≤ x.plane ∧ c₃.point ≤ x.plane}
    let P₂₃ := {x ∈ X | c₂.point ≤ x.plane ∧ c₃.point ≤ x.plane}
    let Q₁₂ := {x ∈ X | x.point ≤ c₁.plane ∧ x.point ≤ c₂.plane}
    let Q₁₃ := {x ∈ X | x.point ≤ c₁.plane ∧ x.point ≤ c₃.plane}
    let Q₂₃ := {x ∈ X | x.point ≤ c₂.plane ∧ x.point ≤ c₃.plane}
    have hP₁₂ : P₁₂.ncard ≤ D := hbound_pts hd₁₂
    have hP₁₃ : P₁₃.ncard ≤ D := hbound_pts hd₃₁.symm
    have hP₂₃ : P₂₃.ncard ≤ D := hbound_pts hd₃₂.symm
    have hQ₁₂ : Q₁₂.ncard ≤ D := hbound_planes hd₁₂
    have hQ₁₃ : Q₁₃.ncard ≤ D := hbound_planes hd₃₁.symm
    have hQ₂₃ : Q₂₃.ncard ≤ D := hbound_planes hd₃₂.symm
    have hcov : X ⊆ ((M₁ ∪ M₂) ∪ M₃) ∪ (((P₁₂ ∪ P₁₃) ∪ P₂₃) ∪ ((Q₁₂ ∪ Q₁₃) ∪ Q₂₃)) := by
      intro x hxX
      by_cases h1 : Disjoint x.line c₁.line
      · by_cases h2 : Disjoint x.line c₂.line
        · by_cases h3 : Disjoint x.line c₃.line
          · have hne_of_disj : ∀ {y : PGChamber F V}, Disjoint x.line y.line → x ≠ y := by
              intro y hxy heq
              subst heq
              have hbot : x.line = ⊥ := disjoint_self.mp hxy
              have := x.finrank_line; rw [hbot, finrank_bot] at this; omega
            have hna₁ : ¬ (pgOppGraph F V).Adj x c₁ := hX.1 hxX hc₁X (hne_of_disj h1)
            have hna₂ : ¬ (pgOppGraph F V).Adj x c₂ := hX.1 hxX hc₂X (hne_of_disj h2)
            have hna₃ : ¬ (pgOppGraph F V).Adj x c₃ := hX.1 hxX hc₃X (hne_of_disj h3)
            rw [not_pgOppGraph_adj_iff] at hna₁ hna₂ hna₃
            have hi₁ : x.point ≤ c₁.plane ∨ c₁.point ≤ x.plane :=
              hna₁.imp id fun h ↦ h.resolve_left (not_not.mpr h1)
            have hi₂ : x.point ≤ c₂.plane ∨ c₂.point ≤ x.plane :=
              hna₂.imp id fun h ↦ h.resolve_left (not_not.mpr h2)
            have hi₃ : x.point ≤ c₃.plane ∨ c₃.point ≤ x.plane :=
              hna₃.imp id fun h ↦ h.resolve_left (not_not.mpr h3)
            rcases hi₁ with a₁ | b₁ <;> rcases hi₂ with a₂ | b₂ <;> rcases hi₃ with a₃ | b₃
            · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hxX, a₁, a₂⟩)))
            · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hxX, a₁, a₂⟩)))
            · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hxX, a₁, a₃⟩)))
            · exact Or.inr (Or.inl (Or.inr ⟨hxX, b₂, b₃⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hxX, a₂, a₃⟩))
            · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨hxX, b₁, b₃⟩)))
            · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨hxX, b₁, b₂⟩)))
            · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨hxX, b₁, b₂⟩)))
          · exact Or.inl (Or.inr ⟨hxX, h3⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hxX, h2⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hxX, h1⟩))
    have htot : X.ncard ≤ M₁.ncard + M₂.ncard + M₃.ncard +
        (P₁₂.ncard + P₁₃.ncard + P₂₃.ncard + (Q₁₂.ncard + Q₁₃.ncard + Q₂₃.ncard)) := by
      have ha := Set.ncard_le_ncard hcov (Set.toFinite _)
      have hb := Set.ncard_union_le ((M₁ ∪ M₂) ∪ M₃) (((P₁₂ ∪ P₁₃) ∪ P₂₃) ∪ ((Q₁₂ ∪ Q₁₃) ∪ Q₂₃))
      have hc := Set.ncard_union_le (M₁ ∪ M₂) M₃
      have hd := Set.ncard_union_le M₁ M₂
      have he := Set.ncard_union_le ((P₁₂ ∪ P₁₃) ∪ P₂₃) ((Q₁₂ ∪ Q₁₃) ∪ Q₂₃)
      have hf := Set.ncard_union_le (P₁₂ ∪ P₁₃) P₂₃
      have hg := Set.ncard_union_le P₁₂ P₁₃
      have hh := Set.ncard_union_le (Q₁₂ ∪ Q₁₃) Q₂₃
      have hi := Set.ncard_union_le Q₁₂ Q₁₃
      omega
    have halg : 3 * C + 6 * D = 9 * (Nat.card F + 1) * (5 * Nat.card F ^ 2 + 1) := by
      dsimp only [C, D]
      have hsub : 3 * Nat.card F ≤ 11 * Nat.card F ^ 3 + 7 * Nat.card F ^ 2 := by nlinarith
      zify [hsub]
      ring
    omega

end Lemma35And36

end Papers.arxiv_2102_06688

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

public import Papers.arxiv_2102_06688.PGStability

import PaperLib.LinearAlgebra.Projectivization.LineMeetingBound
import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chromatic Number of the Chamber Opposition Graph of `PG(3, q)`

This module establishes the upper bound construction, the exact chromatic number determination
for `q ≥ 47`, and the combined main theorem for the chamber opposition graph `pgOppGraph F V` of
a projective 3-space over a finite field `F` of order `q = Nat.card F`:
- `example_4_1_colorable`, `example_4_1_chromaticNumber_le`: explicit covering of all chambers by
  `q^2` point stars and `q` plane stars, yielding `χ(pgOppGraph F V) ≤ q^2 + q`.
- `theorem_4_2_chromaticNumber`: for `q ≥ 47`, `χ(pgOppGraph F V) = q^2 + q`, combining the
  Hilton–Milner-type stability theorem with the primal and dual line-meeting bounds in `PG(3, q)`.
- `theorem_1_1_c`, `theorem_1_1_mainPG`: packaged statement of the independence number, extremal
  classification, stability bound, and chromatic number for `pgOppGraph F V`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_06688

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private lemma finite_submodule_of_finrank_four (hV : Module.finrank F V = 4) :
    Finite (Submodule F V) := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective

private lemma qBinom_three_one_aux (q : ℕ) : qBinom q 3 1 = q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma natCard_points_in_plane_not_on_line (hV : Module.finrank F V = 4)
    {l π : Submodule F V} (hl : Module.finrank F l = 2) (hπ : Module.finrank F π = 3)
    (hlπ : l ≤ π) :
    Nat.card {P : Submodule F V // Module.finrank F P = 1 ∧ P ≤ π ∧ ¬ P ≤ l} =
      Nat.card F ^ 2 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ : Finite (Submodule F V) := finite_submodule_of_finrank_four hV
  classical
  let e : {P : Submodule F V // P ≤ π ∧ Module.finrank F P = 1} ≃
      {P : Submodule F V // P ≤ l ∧ Module.finrank F P = 1} ⊕
      {P : Submodule F V // Module.finrank F P = 1 ∧ P ≤ π ∧ ¬ P ≤ l} :=
    { toFun := fun P ↦
        if hPl : P.1 ≤ l then Sum.inl ⟨P.1, hPl, P.2.2⟩
        else Sum.inr ⟨P.1, P.2.2, P.2.1, hPl⟩
      invFun := Sum.elim
        (fun P ↦ ⟨P.1, P.2.1.trans hlπ, P.2.2⟩)
        (fun P ↦ ⟨P.1, P.2.2.1, P.2.1⟩)
      left_inv := fun P ↦ by by_cases hPl : P.1 ≤ l <;> simp [hPl]
      right_inv := fun x ↦ by
        rcases x with ⟨P, hPl, hP⟩ | ⟨P, hP, hPπ, hPl⟩
        · simp [hPl]
        · simp [hPl] }
  have hsum := Nat.card_congr e
  rw [Nat.card_sum, Submodule.natCard_le_and_finrank_eq π 1, hπ, qBinom_three_one_aux,
    natCard_points_on_line hV hl] at hsum
  omega

private lemma natCard_planes_on_line_ne (hV : Module.finrank F V = 4)
    {l π : Submodule F V} (hl : Module.finrank F l = 2) (hπ : Module.finrank F π = 3)
    (hlπ : l ≤ π) :
    Nat.card {π' : Submodule F V // Module.finrank F π' = 3 ∧ l ≤ π' ∧ π' ≠ π} =
      Nat.card F := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ : Finite (Submodule F V) := finite_submodule_of_finrank_four hV
  classical
  let e : {π' : Submodule F V // l ≤ π' ∧ Module.finrank F π' = 3} ≃
      Unit ⊕ {π' : Submodule F V // Module.finrank F π' = 3 ∧ l ≤ π' ∧ π' ≠ π} :=
    { toFun := fun π' ↦
        if hne : π'.1 = π then Sum.inl ()
        else Sum.inr ⟨π'.1, π'.2.2, π'.2.1, hne⟩
      invFun := Sum.elim
        (fun _ ↦ ⟨π, hlπ, hπ⟩)
        (fun π' ↦ ⟨π'.1, π'.2.2.1, π'.2.1⟩)
      left_inv := fun π' ↦ by
        by_cases hne : π'.1 = π
        · simp only [hne, ↓reduceDIte, Sum.elim_inl]
          exact Subtype.ext hne.symm
        · simp [hne]
      right_inv := fun x ↦ by
        rcases x with ⟨⟩ | ⟨π', hπ', hlπ', hne⟩
        · simp
        · simp [hne] }
  have hsum := Nat.card_congr e
  rw [Nat.card_sum, natCard_planes_on_line hV hl, Nat.card_unique (α := Unit)] at hsum
  omega

omit [Finite F] in
private lemma exists_line_cover_of_line_le_plane (hV : Module.finrank F V = 4)
    {l π h : Submodule F V} (hl : Module.finrank F l = 2) (hπ : Module.finrank F π = 3)
    (hlπ : l ≤ π) (hh : Module.finrank F h = 2) :
    (∃ P : Submodule F V, Module.finrank F P = 1 ∧ P ≤ π ∧ ¬ P ≤ l ∧ P ≤ h) ∨
      (∃ π' : Submodule F V, Module.finrank F π' = 3 ∧ l ≤ π' ∧ π' ≠ π ∧ h ≤ π') := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  by_cases hhπ : h ≤ π
  · by_cases hhl : h = l
    · have hπ_lt : π < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, finrank_top] at hπ; omega
      obtain ⟨v, _, hvπ⟩ := IsConcreteLE.exists_of_lt hπ_lt
      have hv0 : v ≠ 0 := fun h0 ↦ hvπ (h0 ▸ π.zero_mem)
      have hvl : v ∉ l := fun hmem ↦ hvπ (hlπ hmem)
      have hdisj : Disjoint l (F ∙ v) := by
        rw [Submodule.disjoint_span_singleton]
        intro hv
        exact False.elim (hvl hv)
      let π' : Submodule F V := l ⊔ F ∙ v
      have hπ'_dim : Module.finrank F π' = 3 := by
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l (F ∙ v)
        rw [hl, finrank_span_singleton hv0, hdisj.eq_bot, finrank_bot] at hgrass
        change Module.finrank F π' + 0 = 2 + 1 at hgrass
        omega
      have hπ'_ne : π' ≠ π := fun heq ↦
        hvπ (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      exact Or.inr ⟨π', hπ'_dim, le_sup_left, hπ'_ne, hhl ▸ le_sup_left⟩
    · have hnot : ¬ h ≤ l := fun hle ↦
        hhl (Submodule.eq_of_le_of_finrank_eq hle (by omega))
      obtain ⟨v, hvh, hvl⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
      have hv0 : v ≠ 0 := fun h0 ↦ hvl (h0 ▸ l.zero_mem)
      refine Or.inl ⟨F ∙ v, finrank_span_singleton hv0, ?_, ?_, ?_⟩
      · exact (Submodule.span_singleton_le_iff_mem v π).mpr (hhπ hvh)
      · intro hle
        exact hvl (hle (Submodule.mem_span_singleton_self v))
      · exact (Submodule.span_singleton_le_iff_mem v h).mpr hvh
  · let P : Submodule F V := h ⊓ π
    have hsup_gt : 3 < Module.finrank F (h ⊔ π : Submodule F V) := by
      have hlt : π < h ⊔ π := lt_of_le_of_ne le_sup_right fun heq ↦
        hhπ (heq ▸ le_sup_left)
      rw [← hπ]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    have hsup_le : Module.finrank F (h ⊔ π : Submodule F V) ≤ 4 := by
      rw [← hV]
      exact Submodule.finrank_le (h ⊔ π)
    have hP_dim : Module.finrank F P = 1 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq h π
      change Module.finrank F (h ⊔ π : Submodule F V) + Module.finrank F P =
        Module.finrank F h + Module.finrank F π at hgrass
      omega
    by_cases hPl : P ≤ l
    · have hinf_eq : h ⊓ l = P :=
        le_antisymm (inf_le_inf_left h hlπ) (le_inf inf_le_left hPl)
      let π' : Submodule F V := h ⊔ l
      have hπ'_dim : Module.finrank F π' = 3 := by
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq h l
        change Module.finrank F π' + Module.finrank F (h ⊓ l : Submodule F V) =
          Module.finrank F h + Module.finrank F l at hgrass
        rw [hinf_eq, hP_dim, hh, hl] at hgrass
        omega
      have hπ'_ne : π' ≠ π := fun heq ↦ hhπ (heq ▸ le_sup_left)
      exact Or.inr ⟨π', hπ'_dim, le_sup_right, hπ'_ne, le_sup_left⟩
    · exact Or.inl ⟨P, hP_dim, inf_le_right, hPl, inf_le_left⟩

/-- Upper-bound coloring construction for the chamber opposition graph of `PG(3, q)`:
for a fixed incident line-plane pair `l ≤ π`, the `q^2` point stars on points of `π \ l`
together with the `q` plane stars on planes through `l` distinct from `π` cover all chambers,
yielding a proper `(q^2 + q)`-coloring. -/
theorem example_4_1_colorable (hV : Module.finrank F V = 4) :
    (pgOppGraph F V).Colorable (Nat.card F ^ 2 + Nat.card F) := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ : Finite (Submodule F V) := finite_submodule_of_finrank_four hV
  obtain ⟨π, _, hπ⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) (h := 3)
    (by rw [finrank_top, hV]; omega)
  obtain ⟨l, hlπ, hl⟩ := Submodule.exists_le_and_finrank_eq π (h := 2) (by rw [hπ]; omega)
  let Pts := {P : Submodule F V // Module.finrank F P = 1 ∧ P ≤ π ∧ ¬ P ≤ l}
  let Pls := {π' : Submodule F V // Module.finrank F π' = 3 ∧ l ≤ π' ∧ π' ≠ π}
  have _ : Fintype (Pts ⊕ Pls) := Fintype.ofFinite (Pts ⊕ Pls)
  have hcover : ∀ c : PGChamber F V,
      ∃ x : Pts ⊕ Pls,
        Sum.elim (fun P ↦ c ∈ pgPointStar P.1) (fun π' ↦ c ∈ pgPlaneStar π'.1) x := by
    intro c
    rcases exists_line_cover_of_line_le_plane hV hl hπ hlπ c.finrank_line with
      ⟨P, hP, hPπ, hPl, hPc⟩ | ⟨π', hπ', hlπ', hne, hcπ'⟩
    · exact ⟨Sum.inl ⟨P, hP, hPπ, hPl⟩, (mem_pgPointStar P c).mpr hPc⟩
    · exact ⟨Sum.inr ⟨π', hπ', hlπ', hne⟩, (mem_pgPlaneStar π' c).mpr hcπ'⟩
  let col : (pgOppGraph F V).Coloring (Pts ⊕ Pls) :=
    SimpleGraph.Coloring.mk (fun c ↦ (hcover c).choose) fun {c₁ c₂} hadj heq ↦ by
      have hne : c₁ ≠ c₂ := (pgOppGraph F V).ne_of_adj hadj
      have h₁ := (hcover c₁).choose_spec
      have h₂ := (hcover c₂).choose_spec
      rw [← heq] at h₂
      cases hval : (hcover c₁).choose with
      | inl P =>
        rw [hval] at h₁ h₂
        exact isIndepSet_pgPointStar P.2.1 h₁ h₂ hne hadj
      | inr π' =>
        rw [hval] at h₁ h₂
        exact isIndepSet_pgPlaneStar π'.2.1 h₁ h₂ hne hadj
  have hcard : Fintype.card (Pts ⊕ Pls) = Nat.card F ^ 2 + Nat.card F := by
    rw [← Nat.card_eq_fintype_card, Nat.card_sum,
      natCard_points_in_plane_not_on_line hV hl hπ hlπ,
      natCard_planes_on_line_ne hV hl hπ hlπ]
  simpa [hcard] using col.colorable

/-- Upper bound `χ(pgOppGraph F V) ≤ q^2 + q` on the chromatic number of the chamber opposition
graph of `PG(3, q)`. -/
theorem example_4_1_chromaticNumber_le (hV : Module.finrank F V = 4) :
    (pgOppGraph F V).chromaticNumber ≤ ((Nat.card F ^ 2 + Nat.card F : ℕ) : ℕ∞) :=
  (example_4_1_colorable hV).chromaticNumber_le

private lemma natCard_sigma_const_aux {α : Type*} {β : α → Type*} [Finite α]
    [∀ a, Finite (β a)] {m : ℕ} (h : ∀ a, Nat.card (β a) = m) :
    Nat.card (Σ a : α, β a) = Nat.card α * m := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card, h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma ncard_chambers_line_pred (hV : Module.finrank F V = 4)
    (p : Submodule F V → Prop) :
    ({c : PGChamber F V | p c.line}).ncard =
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ p L} * (Nat.card F + 1) ^ 2 := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ : Finite (Submodule F V) := finite_submodule_of_finrank_four hV
  let e : {c : PGChamber F V | p c.line} ≃
      Σ L : {L : Submodule F V // Module.finrank F L = 2 ∧ p L},
        {c : PGChamber F V // c.line = L.1} :=
    { toFun := fun c ↦ ⟨⟨c.1.line, c.1.finrank_line, c.2⟩, ⟨c.1, rfl⟩⟩
      invFun := fun x ↦ ⟨x.2.1, by change p x.2.1.line; rw [x.2.2]; exact x.1.2.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, h⟩⟩ ↦ by cases h; rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e,
    natCard_sigma_const_aux (fun L ↦ natCard_chambers_with_line hV L.2.1)]

private lemma ncard_biUnion_le_mul {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    {m : ℕ} (hf : ∀ i ∈ s, (f i).ncard ≤ m) :
    (⋃ i ∈ (s : Set ι), f i).ncard ≤ s.card * m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), f i) =
        f a ∪ ⋃ i ∈ (s : Set ι), f i := by
      ext x
      simp
    rw [hEq, Finset.card_insert_of_notMem ha, add_mul, one_mul]
    have hstep := Set.ncard_union_le (f a) (⋃ i ∈ (s : Set ι), f i)
    have ha_le : (f a).ncard ≤ m := hf a (Finset.mem_insert_self a s)
    have hs_le := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    omega

private lemma stability_bound_lt_sq_mul_succ_sq {q : ℕ} (hq : 47 ≤ q) :
    9 * (q + 1) * (5 * q ^ 2 + 1) < q ^ 2 * (q + 1) ^ 2 := by
  zify
  have hq' : (47 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hnonneg : (0 : ℤ) ≤ (q : ℤ) ^ 2 * ((q : ℤ) - 47) :=
    mul_nonneg (sq_nonneg _) (by omega)
  have hdiff : (q : ℤ) ^ 2 * (q + 1) ^ 2 - 9 * (q + 1) * (5 * q ^ 2 + 1) =
      (q + 1) * (q ^ 2 * (q - 47) + 3 * q ^ 2 - 9) := by ring
  nlinarith

private lemma color_count_lower_bound {q c : ℕ} (hq : 47 ≤ q)
    (hineq : (q ^ 2 + 1) * (q ^ 2 + q + 1) ≤
      2 * (q ^ 2 + q + 1) + c * q ^ 2 + (q ^ 2 - 2 * q)) :
    q ^ 2 + q ≤ c := by
  have h2q : 2 * q ≤ q ^ 2 := by nlinarith
  have hineqZ : ((q : ℤ) ^ 2 + 1) * (q ^ 2 + q + 1) ≤
      2 * (q ^ 2 + q + 1) + c * q ^ 2 + (q ^ 2 - 2 * q) := by
    have hsub : ((q ^ 2 - 2 * q : ℕ) : ℤ) = (q : ℤ) ^ 2 - 2 * q := by
      exact Nat.cast_sub h2q
    have hcast : (((q ^ 2 + 1) * (q ^ 2 + q + 1) : ℕ) : ℤ) ≤
        ((2 * (q ^ 2 + q + 1) + c * q ^ 2 + (q ^ 2 - 2 * q) : ℕ) : ℤ) := by
      exact_mod_cast hineq
    push_cast at hcast
    rw [hsub] at hcast
    exact hcast
  have hqZ : (47 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hltZ : ((q : ℤ) ^ 2 + q - 1) * q ^ 2 < (c : ℤ) * q ^ 2 := by nlinarith
  have hlt : (q : ℤ) ^ 2 + q - 1 < (c : ℤ) := by nlinarith
  have hle : (q : ℤ) ^ 2 + q ≤ (c : ℤ) := by omega
  exact_mod_cast hle

/-- Exact chromatic number of the chamber opposition graph of `PG(3, q)` for `q ≥ 47`:
`χ(pgOppGraph F V) = q^2 + q`. -/
theorem theorem_4_2_chromaticNumber (hV : Module.finrank F V = 4) (hq : 47 ≤ Nat.card F) :
    (pgOppGraph F V).chromaticNumber = ((Nat.card F ^ 2 + Nat.card F : ℕ) : ℕ∞) := by
  apply le_antisymm (example_4_1_chromaticNumber_le hV)
  rw [SimpleGraph.le_chromaticNumber_iff_coloring]
  intro c φ
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have _ : Finite (Submodule F V) := finite_submodule_of_finrank_four hV
  classical
  let q := Nat.card F
  let θ₂ := q ^ 2 + q + 1
  let e₁ := 9 * (q + 1) * (5 * q ^ 2 + 1)
  have hmax_exists : ∀ i : Fin c,
      ∃ M : Set (PGChamber F V),
        {ch : PGChamber F V | φ ch = i} ⊆ M ∧ Maximal (pgOppGraph F V).IsIndepSet M := by
    intro i
    have hG : (pgOppGraph F V).IsIndepSet {ch : PGChamber F V | φ ch = i} := by
      intro c₁ hc₁ c₂ hc₂ _ hadj
      exact φ.valid hadj (hc₁.trans hc₂.symm)
    exact Finite.exists_le_maximal hG
  let Fset : Fin c → Set (PGChamber F V) := fun i ↦ (hmax_exists i).choose
  have hGF : ∀ i : Fin c, {ch : PGChamber F V | φ ch = i} ⊆ Fset i := fun i ↦
    (hmax_exists i).choose_spec.1
  have hFmax : ∀ i : Fin c, Maximal (pgOppGraph F V).IsIndepSet (Fset i) := fun i ↦
    (hmax_exists i).choose_spec.2
  let isPt : Fin c → Prop := fun i ↦
    ∃ P : Submodule F V, Module.finrank F P = 1 ∧ Fset i = pgPointStar P
  let isPl : Fin c → Prop := fun i ↦
    ∃ π : Submodule F V, Module.finrank F π = 3 ∧ Fset i = pgPlaneStar π
  let IA : Finset (Fin c) := Finset.univ.filter isPt
  let IB : Finset (Fin c) := Finset.univ.filter (fun i ↦ ¬ isPt i ∧ isPl i)
  let IS : Finset (Fin c) := Finset.univ.filter (fun i ↦ ¬ isPt i ∧ ¬ isPl i)
  have hpart_card : IA.card + IB.card + IS.card = c := by
    have hdAB : Disjoint IA IB := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.1 h₁
    have hdAS : Disjoint IA IS := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.1 h₁
    have hdBS : Disjoint IB IS := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.2 h₁.2
    have hunion : IA ∪ IB ∪ IS = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        IA, IB, IS]
      by_cases h1 : isPt i <;> by_cases h2 : isPl i <;> simp [h1, h2]
    have hcard_u : (IA ∪ IB ∪ IS).card = IA.card + IB.card + IS.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdAS, hdBS⟩),
        Finset.card_union_of_disjoint hdAB]
    rw [← hcard_u, hunion, Finset.card_univ, Fintype.card_fin]
  let ptOf : IA → Submodule F V := fun i ↦ (Finset.mem_filter.mp i.2).2.choose
  let plOf : IB → Submodule F V := fun i ↦ (Finset.mem_filter.mp i.2).2.2.choose
  let A : Set (Submodule F V) := Set.range ptOf
  let B : Set (Submodule F V) := Set.range plOf
  have hA_dim : ∀ P ∈ A, Module.finrank F P = 1 := by
    rintro P ⟨i, rfl⟩
    exact (Finset.mem_filter.mp i.2).2.choose_spec.1
  have hB_dim : ∀ H ∈ B, Module.finrank F H = 3 := by
    rintro H ⟨i, rfl⟩
    exact (Finset.mem_filter.mp i.2).2.2.choose_spec.1
  have hA_card : Nat.card A ≤ IA.card := by
    have hsurj : Function.Surjective (fun i : IA ↦ (⟨ptOf i, ⟨i, rfl⟩⟩ : A)) :=
      fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩
    have hle := Nat.card_le_card_of_surjective _ hsurj
    simpa [Nat.card_eq_fintype_card] using hle
  have hB_card : Nat.card B ≤ IB.card := by
    have hsurj : Function.Surjective (fun i : IB ↦ (⟨plOf i, ⟨i, rfl⟩⟩ : B)) :=
      fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩
    have hle := Nat.card_le_card_of_surjective _ hsurj
    simpa [Nat.card_eq_fintype_card] using hle
  let UA : Set (PGChamber F V) := {ch | ∃ P ∈ A, P ≤ ch.line}
  let UB : Set (PGChamber F V) := {ch | ∃ H ∈ B, ch.line ≤ H}
  let US : Set (PGChamber F V) := ⋃ i ∈ (IS : Set (Fin c)), Fset i
  have hcov : (Set.univ : Set (PGChamber F V)) ⊆ UA ∪ UB ∪ US := by
    intro ch _
    let i := φ ch
    have hch : ch ∈ Fset i := hGF i rfl
    by_cases hpt : isPt i
    · have hiA : i ∈ IA := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpt⟩
      have heq := (Finset.mem_filter.mp hiA).2.choose_spec.2
      have hmem : ch ∈ pgPointStar (ptOf ⟨i, hiA⟩) := heq ▸ hch
      exact Or.inl (Or.inl ⟨ptOf ⟨i, hiA⟩, ⟨⟨i, hiA⟩, rfl⟩, (mem_pgPointStar _ ch).mp hmem⟩)
    · by_cases hpl : isPl i
      · have hiB : i ∈ IB := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpt, hpl⟩
        have heq := (Finset.mem_filter.mp hiB).2.2.choose_spec.2
        have hmem : ch ∈ pgPlaneStar (plOf ⟨i, hiB⟩) := heq ▸ hch
        exact Or.inl (Or.inr ⟨plOf ⟨i, hiB⟩, ⟨⟨i, hiB⟩, rfl⟩, (mem_pgPlaneStar _ ch).mp hmem⟩)
      · have hiS : i ∈ IS := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpt, hpl⟩
        exact Or.inr (Set.mem_biUnion hiS hch)
  have htotal_le : Nat.card (PGChamber F V) ≤ UA.ncard + UB.ncard + US.ncard := by
    have h1 : (Set.univ : Set (PGChamber F V)).ncard ≤ (UA ∪ UB ∪ US).ncard :=
      Set.ncard_le_ncard hcov (Set.toFinite _)
    have h2 : (UA ∪ UB ∪ US).ncard ≤ (UA ∪ UB).ncard + US.ncard :=
      Set.ncard_union_le (UA ∪ UB) US
    have h3 : (UA ∪ UB).ncard ≤ UA.ncard + UB.ncard := Set.ncard_union_le UA UB
    rw [Set.ncard_univ] at h1
    omega
  have hUA : UA.ncard =
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L} * (q + 1) ^ 2 :=
    ncard_chambers_line_pred hV (fun L ↦ ∃ P ∈ A, P ≤ L)
  have hUB : UB.ncard =
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ H ∈ B, L ≤ H} * (q + 1) ^ 2 :=
    ncard_chambers_line_pred hV (fun L ↦ ∃ H ∈ B, L ≤ H)
  have hUS : US.ncard ≤ IS.card * e₁ := by
    refine ncard_biUnion_le_mul IS Fset fun i hi ↦ ?_
    have hi' := (Finset.mem_filter.mp hi).2
    rcases theorem_3_1_stabilityA3 hV (by omega) (hFmax i) with
      ⟨P, hP, heq⟩ | ⟨π, hπ, heq⟩ | hbound
    · exact False.elim (hi'.1 ⟨P, hP, heq⟩)
    · exact False.elim (hi'.2 ⟨π, hπ, heq⟩)
    · exact hbound
  let NA := Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L}
  let NB := Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ H ∈ B, L ≤ H}
  have hNA := Submodule.two_mul_natCard_lines_meeting_le hV hA_dim
  have hNB := Submodule.two_mul_natCard_lines_le_planes_le hV hB_dim
  have hNANB : NA + NB ≤ 2 * θ₂ + (Nat.card A + Nat.card B) * q ^ 2 + (q ^ 2 - 2 * q) := by
    change 2 * NA ≤ 2 * θ₂ + 2 * Nat.card A * q ^ 2 + (q ^ 2 - 2 * q) at hNA
    change 2 * NB ≤ 2 * θ₂ + 2 * Nat.card B * q ^ 2 + (q ^ 2 - 2 * q) at hNB
    have hsum : 2 * (NA + NB) ≤
        2 * (2 * θ₂ + (Nat.card A + Nat.card B) * q ^ 2 + (q ^ 2 - 2 * q)) := by
      linarith
    omega
  have hNANB_I : NA + NB ≤ 2 * θ₂ + (IA.card + IB.card) * q ^ 2 + (q ^ 2 - 2 * q) := by
    have hmul : (Nat.card A + Nat.card B) * q ^ 2 ≤ (IA.card + IB.card) * q ^ 2 :=
      Nat.mul_le_mul_right (q ^ 2) (Nat.add_le_add hA_card hB_card)
    omega
  have he1_le : e₁ ≤ q ^ 2 * (q + 1) ^ 2 := (stability_bound_lt_sq_mul_succ_sq hq).le
  have hUS_le : US.ncard ≤ (IS.card * q ^ 2) * (q + 1) ^ 2 := by
    calc US.ncard ≤ IS.card * e₁ := hUS
      _ ≤ IS.card * (q ^ 2 * (q + 1) ^ 2) := Nat.mul_le_mul_left IS.card he1_le
      _ = (IS.card * q ^ 2) * (q + 1) ^ 2 := by ring
  have hch_ineq :
      (q ^ 2 + 1) * θ₂ * (q + 1) ^ 2 ≤
        (2 * θ₂ + c * q ^ 2 + (q ^ 2 - 2 * q)) * (q + 1) ^ 2 := by
    calc (q ^ 2 + 1) * θ₂ * (q + 1) ^ 2
        = Nat.card (PGChamber F V) := (natCard_pgChamber hV).symm
      _ ≤ UA.ncard + UB.ncard + US.ncard := htotal_le
      _ = (NA + NB) * (q + 1) ^ 2 + US.ncard := by
          rw [hUA, hUB]; change NA * (q + 1) ^ 2 + NB * (q + 1) ^ 2 + US.ncard = _; ring
      _ ≤ (2 * θ₂ + (IA.card + IB.card) * q ^ 2 + (q ^ 2 - 2 * q)) * (q + 1) ^ 2 +
            (IS.card * q ^ 2) * (q + 1) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_right ((q + 1) ^ 2) hNANB_I) hUS_le
      _ = (2 * θ₂ + (IA.card + IB.card + IS.card) * q ^ 2 + (q ^ 2 - 2 * q)) * (q + 1) ^ 2 := by
          ring
      _ = (2 * θ₂ + c * q ^ 2 + (q ^ 2 - 2 * q)) * (q + 1) ^ 2 := by rw [hpart_card]
  have hcancel :
      (q ^ 2 + 1) * θ₂ ≤ 2 * θ₂ + c * q ^ 2 + (q ^ 2 - 2 * q) :=
    Nat.le_of_mul_le_mul_right hch_ineq (by positivity)
  exact color_count_lower_bound hq hcancel

/-- Part (c) of the main theorem for chambers of `PG(3, q)`: for `q ≥ 47`, the chromatic number of
`pgOppGraph F V` is `q^2 + q`. -/
theorem theorem_1_1_c (hV : Module.finrank F V = 4) (hq : 47 ≤ Nat.card F) :
    (pgOppGraph F V).chromaticNumber = ((Nat.card F ^ 2 + Nat.card F : ℕ) : ℕ∞) :=
  theorem_4_2_chromaticNumber hV hq

/-- Main theorem for the chamber opposition graph of `PG(3, q)`: for `q ≥ 43`,
(a) the independence number is `(q^2 + q + 1)(q + 1)^2` and the largest independent sets are
precisely the point stars `pgPointStar P` and plane stars `pgPlaneStar π`;
(b) every maximal independent set that is neither a point star nor a plane star has at most
`9(q + 1)(5q^2 + 1)` elements;
(c) if `q ≥ 47`, then the chromatic number is `q^2 + q`. -/
theorem theorem_1_1_mainPG (hV : Module.finrank F V = 4) (hq : 43 ≤ Nat.card F) :
    ((pgOppGraph F V).indepNum =
        (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 ∧
      ∀ X : Set (PGChamber F V),
        ((pgOppGraph F V).IsIndepSet X ∧
          X.ncard = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2) ↔
        (∃ P : Submodule F V, Module.finrank F P = 1 ∧ X = pgPointStar P) ∨
          (∃ π : Submodule F V, Module.finrank F π = 3 ∧ X = pgPlaneStar π)) ∧
    (∀ X : Set (PGChamber F V),
      Maximal (pgOppGraph F V).IsIndepSet X →
      (∀ P : Submodule F V, Module.finrank F P = 1 → X ≠ pgPointStar P) →
      (∀ π : Submodule F V, Module.finrank F π = 3 → X ≠ pgPlaneStar π) →
      X.ncard ≤ 9 * (Nat.card F + 1) * (5 * Nat.card F ^ 2 + 1)) ∧
    (47 ≤ Nat.card F →
      (pgOppGraph F V).chromaticNumber = ((Nat.card F ^ 2 + Nat.card F : ℕ) : ℕ∞)) :=
  ⟨⟨indepNum_pgOppGraph hV hq, theorem_1_1_a hV hq⟩,
   fun _ hX hNoPt hNoPl ↦ theorem_1_1_b hV hq hX hNoPt hNoPl,
   fun hq47 ↦ theorem_4_2_chromaticNumber hV hq47⟩

end Papers.arxiv_2102_06688

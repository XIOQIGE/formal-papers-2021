module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10333.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# FO and MSO Pumping Lemmas and Component-Type Bounds

This module formalizes the core structural lemmas of Section 3 of Lampis and Mitsou,
*Fine-grained Meta-Theorems for Vertex Integrity* (`arXiv:2109.10333`, LMCS 2024):

* Lemma `lem:FOmanyComp` (`fo_many_components`, `fo_many_components_of_pos`,
  `vimeta.tex:492-497`): if a triplet `(G, ℓ, 𝒞)` has `q + 1` pairwise disjoint sets of the same
  type (and `C 0` is unlabeled, which is automatic for `q ≥ 1` by Observation `obs:unlabeled`),
  then deleting `C 0` preserves every FO formula with at most `q` quantifiers.
* `fo_many_components_zero_counterexample`: concrete counterexample for the `q = 0` boundary case
  when `C 0` is labeled (logged in `README.md` `## Formalization Notes`).
* Lemma `lem:MSOmanyComp` (`mso_many_components`, `mso_many_components_of_pos`,
  `vimeta.tex:573-579`): if a triplet `(G, ℓ, 𝒞)` has `2^(k * q₂) * q₁ + 1` pairwise disjoint
  sets of the same type and size at most `k` (with `C 0` unlabeled, automatic for `q₁ ≥ 1`),
  then deleting `C 0` preserves every MSO formula with at most `q₁` FO quantifiers and at most
  `q₂` MSO quantifiers.
* `mso_many_components_q1_zero_counterexample`: concrete counterexample for `q₁ = 0, q₂ = 1`
  when `C 0` is labeled.
* `card_component_types_le`: the number of component neighborhood signatures of components of
  `G - S` (for a vertex-integrity separator `S` of budget `k`) is at most `2 ^ (k ^ 2)`.
-/

public section

namespace Papers.arxiv_2109_10333

open Triplet MSOFormula

universe u

variable {V : Type u}

/-! ### Helper Lemmas for Set Deletion and Type Preservation -/

/-- If `C₀` is unlabeled in `T`, then `T` and `T.deleteSet C₀` agree on every MSO formula with
zero vertex quantifiers (`foQuantifiers = 0`). -/
theorem models_deleteSet_iff_of_foQuantifiers_zero {T : Triplet V} {C₀ : Set V}
    (hunlab : T.IsUnlabeled C₀) {φ : MSOFormula} (hfo : φ.foQuantifiers = 0) :
    Models T φ ↔ Models (T.deleteSet C₀) φ := by
  suffices ∀ (n : ℕ) (φ : MSOFormula), φ.depth ≤ n → φ.foQuantifiers = 0 →
      ∀ (T : Triplet V), T.IsUnlabeled C₀ → (Models T φ ↔ Models (T.deleteSet C₀) φ) from
    this φ.depth φ le_rfl hfo T hunlab
  intro n
  induction n with
  | zero =>
    intro φ hdepth _ T' hunlab'
    cases φ with
    | mem y Y =>
      cases y with
      | var _ => simp only [Models]
      | const i =>
        cases Y with
        | var _ => simp only [Models]
        | const j =>
          simp only [Models, deleteSet, restrictLabel, restrictColoring]
          constructor
          · rintro ⟨v, S, hl, hc, hvS⟩
            have hvC : v ∉ C₀ := fun hv ↦ hunlab' v hv i hl
            refine ⟨⟨v, hvC⟩, {x | x.1 ∈ S}, ?_, ?_, hvS⟩
            · simp [hl, hvC]
            · simp [hc]
          · rintro ⟨⟨v, hvC⟩, S', hl, hc, hvS⟩
            cases hli : T'.label i with
            | none => simp [hli] at hl
            | some v₀ =>
              have hv₀C : v₀ ∉ C₀ := fun hv ↦ hunlab' v₀ hv i hli
              rw [hli] at hl; dsimp only at hl
              rw [dite_eq_left_of_eq_true (eq_true hv₀C)] at hl; injection hl with hl
              cases hcj : T'.color j with
              | none => simp [hcj] at hc
              | some S₀ =>
                simp only [hcj, Option.map_some, Option.some.injEq] at hc
                have hv_eq : v₀ = v := congrArg Subtype.val hl
                subst hv_eq; subst hc
                exact ⟨v₀, S₀, rfl, rfl, hvS⟩
    | eq y₁ y₂ =>
      cases y₁ with
      | var _ => simp only [Models]
      | const i =>
        cases y₂ with
        | var _ => simp only [Models]
        | const j =>
          simp only [Models, deleteSet, restrictLabel]
          constructor
          · rintro ⟨v, w, hi, hj, rfl⟩
            have hvC : v ∉ C₀ := fun hv ↦ hunlab' v hv i hi
            exact ⟨⟨v, hvC⟩, ⟨v, hvC⟩, by simp [hi, hvC], by simp [hj, hvC], rfl⟩
          · rintro ⟨⟨v, hvC⟩, ⟨w, hwC⟩, hi, hj, heq⟩
            cases hli : T'.label i with
            | none => simp [hli] at hi
            | some v₀ =>
              have hv₀C : v₀ ∉ C₀ := fun hv ↦ hunlab' v₀ hv i hli
              rw [hli] at hi; dsimp only at hi
              rw [dite_eq_left_of_eq_true (eq_true hv₀C)] at hi; injection hi with hi
              cases hlj : T'.label j with
              | none => simp [hlj] at hj
              | some w₀ =>
                have hw₀C : w₀ ∉ C₀ := fun hv ↦ hunlab' w₀ hv j hlj
                rw [hlj] at hj; dsimp only at hj
                rw [dite_eq_left_of_eq_true (eq_true hw₀C)] at hj; injection hj with hj
                have hv_eq : v₀ = v := congrArg Subtype.val hi
                have hw_eq : w₀ = w := congrArg Subtype.val hj
                subst hv_eq; subst hw_eq
                exact ⟨v₀, w₀, rfl, rfl, congrArg Subtype.val heq⟩
    | adj y₁ y₂ =>
      cases y₁ with
      | var _ => simp only [Models]
      | const i =>
        cases y₂ with
        | var _ => simp only [Models]
        | const j =>
          simp only [Models, deleteSet, restrictLabel]
          constructor
          · rintro ⟨v, w, hi, hj, hadj⟩
            have hvC : v ∉ C₀ := fun hv ↦ hunlab' v hv i hi
            have hwC : w ∉ C₀ := fun hv ↦ hunlab' w hv j hj
            exact ⟨⟨v, hvC⟩, ⟨w, hwC⟩, by simp [hi, hvC], by simp [hj, hwC], hadj⟩
          · rintro ⟨⟨v, hvC⟩, ⟨w, hwC⟩, hi, hj, hadj⟩
            cases hli : T'.label i with
            | none => simp [hli] at hi
            | some v₀ =>
              have hv₀C : v₀ ∉ C₀ := fun hv ↦ hunlab' v₀ hv i hli
              rw [hli] at hi; dsimp only at hi
              rw [dite_eq_left_of_eq_true (eq_true hv₀C)] at hi; injection hi with hi
              cases hlj : T'.label j with
              | none => simp [hlj] at hj
              | some w₀ =>
                have hw₀C : w₀ ∉ C₀ := fun hv ↦ hunlab' w₀ hv j hlj
                rw [hlj] at hj; dsimp only at hj
                rw [dite_eq_left_of_eq_true (eq_true hw₀C)] at hj; injection hj with hj
                have hv_eq : v₀ = v := congrArg Subtype.val hi
                have hw_eq : w₀ = w := congrArg Subtype.val hj
                subst hv_eq; subst hw_eq
                exact ⟨v₀, w₀, rfl, rfl, hadj⟩
    | or _ _ | neg _ | existsV _ _ | existsS _ _ => simp [depth] at hdepth
  | succ n ih =>
    intro φ hdepth hfo' T' hunlab'
    cases φ with
    | mem _ _ | eq _ _ | adj _ _ =>
      exact ih _ (by simp [depth]) hfo' T' hunlab'
    | or φ ψ =>
      simp only [depth] at hdepth
      simp only [foQuantifiers, Nat.add_eq_zero_iff] at hfo'
      simp only [models_or, ih φ (by omega) hfo'.1 T' hunlab',
        ih ψ (by omega) hfo'.2 T' hunlab']
    | neg φ =>
      simp only [depth] at hdepth
      simp only [models_neg, ih φ (by omega) hfo' T' hunlab']
    | existsV _ _ =>
      simp [foQuantifiers] at hfo'
    | existsS i ψ =>
      simp only [depth] at hdepth
      simp only [foQuantifiers] at hfo'
      simp only [models_existsS]
      constructor
      · rintro ⟨S, hS⟩
        refine ⟨{x | x.1 ∈ S}, ?_⟩
        rw [← deleteSet_updateColor]
        exact (ih (ψ.substS i i) (by simp; omega) (by simpa using hfo')
          (T'.updateColor i S) hunlab').mp hS
      · rintro ⟨S₁, hS₁⟩
        refine ⟨Subtype.val '' S₁, ?_⟩
        have hS₁eq : {x : {v : V // v ∉ C₀} | x.1 ∈ Subtype.val '' S₁} = S₁ := by
          ext ⟨x, hx⟩
          simp only [Set.mem_ofPred_eq, Set.mem_image]
          exact ⟨fun ⟨y, hy, h⟩ ↦ (Subtype.ext h : y = ⟨x, hx⟩) ▸ hy, fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩
        have hdel : (T'.updateColor i (Subtype.val '' S₁)).deleteSet C₀ =
            (T'.deleteSet C₀).updateColor i S₁ := by
          rw [deleteSet_updateColor, hS₁eq]
        exact (ih (ψ.substS i i) (by simp; omega) (by simpa using hfo')
          (T'.updateColor i (Subtype.val '' S₁)) hunlab').mpr (hdel ▸ hS₁)

/-- Adding a vertex label outside `C_j ∪ C_m` preserves `SameType C_j C_m`. -/
private theorem sameType_updateLabel_of_notMem {T : Triplet V} {C₁ C₂ : Set V}
    (ht : T.SameType C₁ C₂) (i : ℕ) {v : V} (hv : v ∉ C₁ ∪ C₂) :
    (T.updateLabel i v).SameType C₁ C₂ := by
  obtain ⟨f, h12, h21, hfix⟩ := ht
  have hfv : f v = v := hfix v hv
  refine ⟨⟨f.toGraphIso, fun j ↦ ?_, f.sameColorings⟩, h12, h21, hfix⟩
  by_cases hji : j = i
  · subst hji
    simp only [Triplet.updateLabel_label, Function.update_self, Option.map_some, Option.some.injEq]
    exact hfv
  · simp only [Triplet.updateLabel_label, Function.update_of_ne hji]
    exact f.sameLabelings j

/-! ### Section 3.1: Lemma `lem:FOmanyComp` (`vimeta.tex:492-497`) -/

/-- Core induction for Lemma `lem:FOmanyComp` (`vimeta.tex:492-497`): if a triplet `T` has `q + 1`
pairwise disjoint vertex sets `C 0, …, C q` that pairwise share the same type, and `C 0` is
unlabeled (which holds automatically whenever `q ≥ 1`), then `T` and `T.deleteSet (C 0)` satisfy
the exact same FO formulas with at most `q` quantifiers. -/
theorem fo_many_components_aux {T : Triplet V} {q : ℕ} {C : Fin (q + 1) → Set V}
    (hdisj : Pairwise fun a b ↦ Disjoint (C a) (C b))
    (htype : ∀ a b, T.SameType (C a) (C b))
    (hunlab : T.IsUnlabeled (C 0))
    {φ : MSOFormula} (hfo : φ.IsFO) (hq : φ.foQuantifiers ≤ q) :
    Models T φ ↔ Models (T.deleteSet (C 0)) φ := by
  suffices ∀ (n : ℕ) (φ : MSOFormula), φ.depth ≤ n → φ.IsFO →
      ∀ {q : ℕ} {T : Triplet V} {C : Fin (q + 1) → Set V},
        φ.foQuantifiers ≤ q →
        (Pairwise fun a b ↦ Disjoint (C a) (C b)) →
        (∀ a b, T.SameType (C a) (C b)) →
        T.IsUnlabeled (C 0) →
        (Models T φ ↔ Models (T.deleteSet (C 0)) φ) from
    this φ.depth φ le_rfl hfo hq hdisj htype hunlab
  intro n
  induction n with
  | zero =>
    intro φ hdepth _ q' T' C' _ _ _ hunlab'
    cases φ with
    | mem _ _ | eq _ _ | adj _ _ =>
      exact models_deleteSet_iff_of_foQuantifiers_zero hunlab' rfl
    | or _ _ | neg _ | existsV _ _ | existsS _ _ => simp [depth] at hdepth
  | succ n ih =>
    intro φ hdepth hfo' q' T' C' hq' hdisj' htype' hunlab'
    cases φ with
    | mem _ _ | eq _ _ | adj _ _ =>
      exact models_deleteSet_iff_of_foQuantifiers_zero hunlab' rfl
    | or φ ψ =>
      simp only [depth] at hdepth
      simp only [foQuantifiers] at hq'
      simp only [models_or,
        ih φ (by omega) hfo'.1 (by omega) hdisj' htype' hunlab',
        ih ψ (by omega) hfo'.2 (by omega) hdisj' htype' hunlab']
    | neg φ =>
      simp only [depth] at hdepth
      simp only [models_neg, ih φ (by omega) hfo' hq' hdisj' htype' hunlab']
    | existsS _ _ => exact hfo'.elim
    | existsV i ψ =>
      simp only [depth] at hdepth
      simp only [foQuantifiers] at hq'
      have hqpos : 1 ≤ q' := by omega
      let qPrev := q' - 1
      have hqEq : qPrev + 1 = q' := by omega
      simp only [models_existsV]
      -- Helper: for any `v ∉ C' 0`, we retain `q'` sets (including `C' 0`) avoiding `v`.
      have hstep_notMem : ∀ v : V, v ∉ C' 0 →
          (Models (T'.updateLabel i v) (ψ.substV i i) ↔
            Models ((T'.updateLabel i v).deleteSet (C' 0)) (ψ.substV i i)) := by
        intro v hv0
        have hex : ∃ idx : Fin (q' + 1), idx ≠ 0 ∧ ∀ a : Fin (q' + 1), a ≠ idx → v ∉ C' a := by
          by_cases hmem : ∃ a : Fin (q' + 1), v ∈ C' a
          · obtain ⟨a, ha⟩ := hmem
            have ha0 : a ≠ 0 := fun h ↦ hv0 (h ▸ ha)
            refine ⟨a, ha0, fun b hba hvb ↦ Set.disjoint_left.mp (hdisj' hba) hvb ha⟩
          · push Not at hmem
            exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff], fun b _ ↦ hmem b⟩
        obtain ⟨idx, hidx0, hidx_not⟩ := hex
        -- Reindex `Fin (qPrev + 1)` into `Fin (q' + 1)` skipping `idx` and fixing `0`.
        let emb : Fin (qPrev + 1) → Fin (q' + 1) := fun a ↦
          if a.1 = 0 then 0
          else if a.1 < idx.1 then ⟨a.1, by omega⟩
          else ⟨a.1 + 1, by omega⟩
        have hemb0 : emb 0 = 0 := by simp [emb]
        have hemb_ne : ∀ a : Fin (qPrev + 1), emb a ≠ idx := by
          intro a
          simp only [emb]
          split_ifs with h1 h2
          · exact hidx0.symm
          · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have hemb_inj : Function.Injective emb := by
          intro a b hab
          have hval := congrArg Fin.val hab
          simp only [emb] at hval
          have hidx0' : idx.1 ≠ 0 := fun h ↦ hidx0 (Fin.ext h)
          split_ifs at hval with h1 h2 h3 h4 h5 <;>
            simp only [Fin.val_zero] at hval
          · exact Fin.ext (by omega)
          · omega
          · omega
          · omega
          · exact Fin.ext (by omega)
          · omega
          · omega
          · omega
          · exact Fin.ext (by omega)
        have hdisj_sub : Pairwise fun a b : Fin (qPrev + 1) ↦
            Disjoint (C' (emb a)) (C' (emb b)) :=
          fun a b hab ↦ hdisj' (fun h ↦ hab (hemb_inj h))
        have htype_sub : ∀ a b : Fin (qPrev + 1),
            (T'.updateLabel i v).SameType (C' (emb a)) (C' (emb b)) := by
          intro a b
          refine sameType_updateLabel_of_notMem (htype' (emb a) (emb b)) i ?_
          intro hvab
          rcases hvab with hva | hvb
          · exact hidx_not (emb a) (hemb_ne a) hva
          · exact hidx_not (emb b) (hemb_ne b) hvb
        have hunlab_sub : (T'.updateLabel i v).IsUnlabeled (C' (emb 0)) := by
          rw [hemb0]
          intro w hw j hj
          by_cases hji : j = i
          · subst hji
            simp only [Triplet.updateLabel_label, Function.update_self, Option.some.injEq] at hj
            exact hv0 (hj ▸ hw)
          · simp only [Triplet.updateLabel_label, Function.update_of_ne hji] at hj
            exact hunlab' w hw j hj
        have hih := ih (ψ.substV i i) (by simp; omega)
          (IsFO.substV (show ψ.IsFO from hfo') i i) (q := qPrev)
          (C := fun a ↦ C' (emb a)) (by simp; omega) hdisj_sub htype_sub hunlab_sub
        rw [hemb0] at hih
        exact hih
      constructor
      · rintro ⟨v, hv⟩
        by_cases hv0 : v ∈ C' 0
        · -- Swap `v ∈ C' 0` into `C' 1` using the same-type automorphism `f`.
          let idx1 : Fin (q' + 1) := ⟨1, by omega⟩
          have h01 : (0 : Fin (q' + 1)) ≠ idx1 := by simp [idx1, Fin.ext_iff]
          obtain ⟨f, hf01, hf10, hffix⟩ := htype' 0 idx1
          have hfv : f v ∈ C' idx1 := hf01 ▸ ⟨v, hv0, rfl⟩
          have hfv_not0 : f v ∉ C' 0 := Set.disjoint_right.mp (hdisj' h01) hfv
          have hmod_fv : Models (T'.updateLabel i (f v)) (ψ.substV i i) :=
            (iso_models_iff (f.updateLabel i v) (ψ.substV i i)).mp hv
          refine ⟨⟨f v, hfv_not0⟩, ?_⟩
          rw [← deleteSet_updateLabel]
          exact (hstep_notMem (f v) hfv_not0).mp hmod_fv
        · refine ⟨⟨v, hv0⟩, ?_⟩
          rw [← deleteSet_updateLabel]
          exact (hstep_notMem v hv0).mp hv
      · rintro ⟨⟨v, hv0⟩, hv⟩
        refine ⟨v, (hstep_notMem v hv0).mpr ?_⟩
        rwa [deleteSet_updateLabel]

/-- Lemma `lem:FOmanyComp` (`vimeta.tex:492-497`) for `q ≥ 1`: `q + 1` disjoint sets of the same
type are automatically unlabeled, so deleting `C 0` preserves every FO formula with at most `q`
quantifiers without any extra unlabeledness hypothesis. -/
theorem fo_many_components {T : Triplet V} {q : ℕ} (hqpos : 1 ≤ q)
    {C : Fin (q + 1) → Set V}
    (hdisj : Pairwise fun a b ↦ Disjoint (C a) (C b))
    (htype : ∀ a b, T.SameType (C a) (C b))
    {φ : MSOFormula} (hfo : φ.IsFO) (hq : φ.foQuantifiers ≤ q) :
    Models T φ ↔ Models (T.deleteSet (C 0)) φ := by
  have h01 : (0 : Fin (q + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hunlab : T.IsUnlabeled (C 0) :=
    (sameType_unlabeled_of_disjoint (hdisj h01) (htype 0 ⟨1, by omega⟩)).1
  exact fo_many_components_aux hdisj htype hunlab hfo hq

/-- Counterexample for the `q = 0` boundary case of Lemma `lem:FOmanyComp`: when `q = 0`,
`q + 1 = 1` gives only a single set `C 0`, so Observation `obs:unlabeled` does not force `C 0`
to be unlabeled; for a labeled `C 0`, `G, ℓ, 𝒞 ⊨ u₀ = u₀` holds whereas `G \ C 0` does not. -/
theorem fo_many_components_zero_counterexample :
    ∃ (T : Triplet Unit) (C : Fin 1 → Set Unit) (φ : MSOFormula),
      (Pairwise fun a b ↦ Disjoint (C a) (C b)) ∧
      (∀ a b, T.SameType (C a) (C b)) ∧
      φ.IsFO ∧ φ.IsPrenex ∧ φ.foQuantifiers = 0 ∧
      Models T φ ∧ ¬ Models (T.deleteSet (C 0)) φ := by
  let T : Triplet Unit := ⟨⊥, fun _ ↦ some (), fun _ ↦ none⟩
  let C : Fin 1 → Set Unit := fun _ ↦ Set.univ
  let φ : MSOFormula := MSOFormula.eq (.const 0) (.const 0)
  have hmod : Models T φ := by
    unfold Models
    exact ⟨(), (), rfl, rfl, rfl⟩
  refine ⟨T, C, φ, fun a b hab ↦ absurd (Subsingleton.elim a b) hab,
    fun a b ↦ by rw [Subsingleton.elim a b]; exact SameType.refl T _,
    trivial, trivial, rfl, hmod, ?_⟩
  intro h; unfold Models at h
  rcases h with ⟨⟨v, hv⟩, _, _, _, _⟩
  exact hv (Set.mem_univ v)

/-! ### Section 3.2: Lemma `lem:MSOmanyComp` (`vimeta.tex:573-579`) -/

/-- Core induction for Lemma `lem:MSOmanyComp` (`vimeta.tex:573-579`): if a triplet `T` has
`2^(k * q₂) * q₁ + 1` pairwise disjoint vertex sets of the same type and size at most `k`, and
`C 0` is unlabeled (automatic whenever `q₁ ≥ 1`), then deleting `C 0` preserves every MSO
formula with at most `q₁` FO quantifiers and at most `q₂` MSO quantifiers. -/
theorem mso_many_components_aux {T : Triplet V} {k q₁ q₂ : ℕ}
    {C : Fin (2 ^ (k * q₂) * q₁ + 1) → Set V}
    (hdisj : Pairwise fun a b ↦ Disjoint (C a) (C b))
    (htype : ∀ a b, T.SameType (C a) (C b))
    (hsize : ∀ a, (C a).Finite ∧ (C a).ncard ≤ k)
    (hunlab : T.IsUnlabeled (C 0))
    {φ : MSOFormula} (hq₁ : φ.foQuantifiers ≤ q₁) (hq₂ : φ.msoQuantifiers ≤ q₂) :
    Models T φ ↔ Models (T.deleteSet (C 0)) φ := by
  suffices ∀ (n : ℕ) (φ : MSOFormula), φ.depth ≤ n →
      ∀ {k q₁ q₂ : ℕ} {T : Triplet V} {C : Fin (2 ^ (k * q₂) * q₁ + 1) → Set V},
        φ.foQuantifiers ≤ q₁ → φ.msoQuantifiers ≤ q₂ →
        (Pairwise fun a b ↦ Disjoint (C a) (C b)) →
        (∀ a b, T.SameType (C a) (C b)) →
        (∀ a, (C a).Finite ∧ (C a).ncard ≤ k) →
        T.IsUnlabeled (C 0) →
        (Models T φ ↔ Models (T.deleteSet (C 0)) φ) from
    this φ.depth φ le_rfl hq₁ hq₂ hdisj htype hsize hunlab
  intro n
  induction n with
  | zero =>
    intro φ hdepth _ _ _ T' _ _ _ _ _ _ hunlab'
    cases φ with
    | mem _ _ | eq _ _ | adj _ _ =>
      exact models_deleteSet_iff_of_foQuantifiers_zero hunlab' rfl
    | or _ _ | neg _ | existsV _ _ | existsS _ _ => simp [depth] at hdepth
  | succ n ih =>
    intro φ hdepth k q₁ q₂ T' C' hq₁' hq₂' hdisj' htype' hsize' hunlab'
    cases φ with
    | mem _ _ | eq _ _ | adj _ _ =>
      exact models_deleteSet_iff_of_foQuantifiers_zero hunlab' rfl
    | or φ ψ =>
      simp only [depth] at hdepth
      simp only [foQuantifiers, msoQuantifiers] at hq₁' hq₂'
      simp only [models_or,
        ih φ (by omega) (by omega) (by omega) hdisj' htype' hsize' hunlab',
        ih ψ (by omega) (by omega) (by omega) hdisj' htype' hsize' hunlab']
    | neg φ =>
      simp only [depth] at hdepth
      simp only [models_neg, ih φ (by omega) hq₁' hq₂' hdisj' htype' hsize' hunlab']
    | existsV i ψ =>
      -- Vertex-quantifier step: identical to Lemma `lem:FOmanyComp` since
      -- `q' - 1 ≥ 2^(k q₂)(q₁ - 1) + 1`.
      simp only [depth] at hdepth
      simp only [foQuantifiers, msoQuantifiers] at hq₁' hq₂'
      have hq1pos : 1 ≤ q₁ := by omega
      let q₁' := q₁ - 1
      let N := 2 ^ (k * q₂) * q₁
      let N' := 2 ^ (k * q₂) * q₁'
      have hN'le : N' + 1 ≤ N := by
        have hpow : 1 ≤ 2 ^ (k * q₂) := Nat.one_le_two_pow
        have hmul : 2 ^ (k * q₂) * q₁' + 2 ^ (k * q₂) = 2 ^ (k * q₂) * q₁ := by
          have : q₁' + 1 = q₁ := by omega
          rw [← this, Nat.mul_add, Nat.mul_one]
        omega
      simp only [models_existsV]
      have hstep_notMem : ∀ v : V, v ∉ C' 0 →
          (Models (T'.updateLabel i v) (ψ.substV i i) ↔
            Models ((T'.updateLabel i v).deleteSet (C' 0)) (ψ.substV i i)) := by
        intro v hv0
        have hex : ∃ idx : Fin (N + 1), idx ≠ 0 ∧ ∀ a : Fin (N + 1), a ≠ idx → v ∉ C' a := by
          by_cases hmem : ∃ a : Fin (N + 1), v ∈ C' a
          · obtain ⟨a, ha⟩ := hmem
            have ha0 : a ≠ 0 := fun h ↦ hv0 (h ▸ ha)
            refine ⟨a, ha0, fun b hba hvb ↦ Set.disjoint_left.mp (hdisj' hba) hvb ha⟩
          · push Not at hmem
            exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff], fun b _ ↦ hmem b⟩
        obtain ⟨idx, hidx0, hidx_not⟩ := hex
        let emb : Fin (N' + 1) → Fin (N + 1) := fun a ↦
          if a.1 = 0 then 0
          else if a.1 < idx.1 then ⟨a.1, by omega⟩
          else ⟨a.1 + 1, by omega⟩
        have hemb0 : emb 0 = 0 := by simp [emb]
        have hemb_ne : ∀ a : Fin (N' + 1), emb a ≠ idx := by
          intro a; simp only [emb]
          split_ifs with h1 h2
          · exact hidx0.symm
          · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
          · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have hemb_inj : Function.Injective emb := by
          intro a b hab
          have hval := congrArg Fin.val hab
          simp only [emb] at hval
          have hidx0' : idx.1 ≠ 0 := fun h ↦ hidx0 (Fin.ext h)
          split_ifs at hval with h1 h2 h3 h4 h5 <;>
            simp only [Fin.val_zero] at hval
          · exact Fin.ext (by omega)
          · omega
          · omega
          · omega
          · exact Fin.ext (by omega)
          · omega
          · omega
          · omega
          · exact Fin.ext (by omega)
        have hdisj_sub : Pairwise fun a b : Fin (N' + 1) ↦ Disjoint (C' (emb a)) (C' (emb b)) :=
          fun a b hab ↦ hdisj' (fun h ↦ hab (hemb_inj h))
        have htype_sub : ∀ a b : Fin (N' + 1),
            (T'.updateLabel i v).SameType (C' (emb a)) (C' (emb b)) := by
          intro a b
          refine sameType_updateLabel_of_notMem (htype' (emb a) (emb b)) i ?_
          intro hvab
          rcases hvab with hva | hvb
          · exact hidx_not (emb a) (hemb_ne a) hva
          · exact hidx_not (emb b) (hemb_ne b) hvb
        have hunlab_sub : (T'.updateLabel i v).IsUnlabeled (C' (emb 0)) := by
          rw [hemb0]
          intro w hw j hj
          by_cases hji : j = i
          · subst hji
            simp only [Triplet.updateLabel_label, Function.update_self, Option.some.injEq] at hj
            exact hv0 (hj ▸ hw)
          · simp only [Triplet.updateLabel_label, Function.update_of_ne hji] at hj
            exact hunlab' w hw j hj
        have hih := ih (ψ.substV i i) (by simp; omega) (q₁ := q₁') (q₂ := q₂)
          (C := fun a ↦ C' (emb a)) (by simp; omega) (by simp; omega)
          hdisj_sub htype_sub (fun a ↦ hsize' (emb a)) hunlab_sub
        rw [hemb0] at hih
        exact hih
      constructor
      · rintro ⟨v, hv⟩
        by_cases hv0 : v ∈ C' 0
        · let idx1 : Fin (N + 1) := ⟨1, by omega⟩
          have h01 : (0 : Fin (N + 1)) ≠ idx1 := by simp [idx1, Fin.ext_iff]
          obtain ⟨f, hf01, hf10, hffix⟩ := htype' 0 idx1
          have hfv : f v ∈ C' idx1 := hf01 ▸ ⟨v, hv0, rfl⟩
          have hfv_not0 : f v ∉ C' 0 := Set.disjoint_right.mp (hdisj' h01) hfv
          have hmod_fv : Models (T'.updateLabel i (f v)) (ψ.substV i i) :=
            (iso_models_iff (f.updateLabel i v) (ψ.substV i i)).mp hv
          refine ⟨⟨f v, hfv_not0⟩, ?_⟩
          rw [← deleteSet_updateLabel]
          exact (hstep_notMem (f v) hfv_not0).mp hmod_fv
        · refine ⟨⟨v, hv0⟩, ?_⟩
          rw [← deleteSet_updateLabel]
          exact (hstep_notMem v hv0).mp hv
      · rintro ⟨⟨v, hv0⟩, hv⟩
        refine ⟨v, (hstep_notMem v hv0).mpr ?_⟩
        rwa [deleteSet_updateLabel]
    | existsS i ψ =>
      -- Set-quantifier step (`vimeta.tex:588-633`).
      simp only [depth] at hdepth
      simp only [foQuantifiers, msoQuantifiers] at hq₁' hq₂'
      -- Degenerate subcases: `q₁ = 0` or `k = 0`.
      by_cases hq10 : q₁ = 0
      · subst hq10
        exact models_deleteSet_iff_of_foQuantifiers_zero hunlab' (by simp [foQuantifiers]; omega)
      by_cases hk0 : k = 0
      · subst hk0
        have hC0empty : C' 0 = ∅ := (Set.ncard_eq_zero (hsize' 0).1).mp
          (Nat.eq_zero_of_le_zero (hsize' 0).2)
        -- `T'.deleteSet ∅` is isomorphic to `T'`.
        let e : T'.graph ≃g (T'.deleteSet (C' 0)).graph :=
          { toFun := fun v ↦ ⟨v, by simp [hC0empty]⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl
            map_rel_iff' := Iff.rfl }
        let isoEmpty : Triplet.Iso T' (T'.deleteSet (C' 0)) :=
          { toGraphIso := e
            sameLabelings := fun j ↦ by
              cases hlj : T'.label j with
              | none => simp [deleteSet, restrictLabel, hlj]
              | some v =>
                simp only [deleteSet, restrictLabel, hlj, Option.map_some, hC0empty,
                  Set.mem_empty_iff_false, not_false_eq_true, dite_true]
                rfl
            sameColorings := fun j ↦ by
              cases hcj : T'.color j with
              | none => simp [deleteSet, restrictColoring, hcj]
              | some S =>
                simp only [deleteSet, restrictColoring, hcj, Option.map_some, Option.some.injEq]
                ext ⟨x, hx⟩
                simp only [Set.mem_image, Set.mem_ofPred_eq]
                exact ⟨fun ⟨y, hy, h⟩ ↦ by
                  have h' : y = x := congrArg Subtype.val h
                  exact h' ▸ hy, fun hx' ↦ ⟨x, hx', rfl⟩⟩ }
        exact iso_models_iff isoEmpty (existsS i ψ)
      -- Main case: `q₁ ≥ 1`, `q₂ ≥ 1`, `k ≥ 1`, so `N + 1 ≥ 3`.
      have hq1pos : 1 ≤ q₁ := by omega
      have hq2pos : 1 ≤ q₂ := by omega
      have hkpos : 1 ≤ k := by omega
      let q₂' := q₂ - 1
      let N := 2 ^ (k * q₂) * q₁
      let Msize := 2 ^ (k * q₂') * q₁
      have hN_eq : N = 2 ^ k * Msize := by
        have hkq : k * q₂ = k + k * q₂' := by
          have : q₂ = 1 + q₂' := by omega
          rw [this, Nat.mul_add, Nat.mul_one]
        simp only [N, Msize, hkq, pow_add, Nat.mul_assoc]
      have hNge2 : 2 ≤ N := by
        have h1 : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hkpos
        have h2 : 1 ≤ Msize := Nat.mul_pos Nat.one_le_two_pow hq1pos
        rw [hN_eq]
        nlinarith
      -- Obtain an involution automorphism `g j` swapping `C' 0` and `C' j` for every `j`,
      -- with `g 0 = Iso.refl T'`.
      have hg_ex : ∀ j : Fin (N + 1), ∃ g : Triplet.Iso T' T',
          (j = 0 → g = Triplet.Iso.refl T') ∧
          (∀ v, g (g v) = v) ∧ g '' C' 0 = C' j ∧ g '' C' j = C' 0 ∧
          ∀ v, v ∉ C' 0 ∪ C' j → g v = v := by
        intro j
        by_cases hj0 : j = 0
        · subst hj0
          exact ⟨Triplet.Iso.refl T', fun _ ↦ rfl, fun _ ↦ rfl, Set.image_id _, Set.image_id _,
            fun _ _ ↦ rfl⟩
        · -- Pick a third index `m ∉ {0, j}`.
          have hex3 : ∃ m : Fin (N + 1), m ≠ 0 ∧ m ≠ j := by
            by_cases hj1 : j.1 = 1
            · refine ⟨⟨2, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this,
                fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega⟩
            · refine ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this,
                fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega⟩
          obtain ⟨m, hm0, hmj⟩ := hex3
          obtain ⟨f, hinv, h0j, hj0', hfix⟩ :=
            sameType_exists_involution_of_three (hdisj' (Ne.symm hj0)) (hdisj' (Ne.symm hm0))
              (hdisj' (Ne.symm hmj)) (htype' 0 j) (htype' j m)
          exact ⟨f, fun h ↦ absurd h hj0, hinv, h0j, hj0', hfix⟩
      classical
      choose g hg_zero hg_inv hg_0j hg_j0 hg_fix using hg_ex
      have hg0 : ∀ v, g 0 v = v := fun v ↦ by rw [hg_zero 0 rfl]; rfl
      -- Finite type for subsets of `C' 0`, of cardinality `≤ 2 ^ k`.
      let : Fintype (C' 0) := (hsize' 0).1.fintype
      have hcard_C0 : Fintype.card (C' 0) ≤ k := by
        have := (hsize' 0).2
        rwa [Set.ncard_eq_toFinset_card _ (hsize' 0).1, Set.Finite.card_toFinset] at this
      have hcard_SetC0 : Fintype.card (Set (C' 0)) ≤ 2 ^ k := by
        rw [Fintype.card_set]
        exact Nat.pow_le_pow_right (by norm_num) hcard_C0
      -- Helper: build same-type automorphism of `T'.updateColor i S` between `j` and `m` when
      -- `S` has equal signatures on `j` and `m`.
      have hsame_of_sig : ∀ (S : Set V) (j m : Fin (N + 1)),
          ({x : C' 0 | g j x.1 ∈ S} : Set (C' 0)) = {x : C' 0 | g m x.1 ∈ S} →
          (T'.updateColor i S).SameType (C' j) (C' m) := by
        intro S j m hsig
        have hsig_iff : ∀ x ∈ C' 0, g j x ∈ S ↔ g m x ∈ S := fun x hx ↦ by
          have := Set.ext_iff.mp hsig ⟨x, hx⟩
          simpa using this
        have hgj_mem : ∀ x ∈ C' 0, g j x ∈ C' j := fun x hx ↦ hg_0j j ▸ ⟨x, hx, rfl⟩
        have hgj_mem' : ∀ y ∈ C' j, g j y ∈ C' 0 := fun y hy ↦ hg_j0 j ▸ ⟨y, hy, rfl⟩
        have hgm_mem : ∀ x ∈ C' 0, g m x ∈ C' m := fun x hx ↦ hg_0j m ▸ ⟨x, hx, rfl⟩
        have hgm_mem' : ∀ y ∈ C' m, g m y ∈ C' 0 := fun y hy ↦ hg_j0 m ▸ ⟨y, hy, rfl⟩
        by_cases hjm : j = m
        · subst hjm; exact SameType.refl _ _
        by_cases hj0 : j = 0
        · subst hj0
          refine ⟨⟨(g m).toGraphIso, (g m).sameLabelings, fun r ↦ ?_⟩, hg_0j m, hg_j0 m, hg_fix m⟩
          by_cases hri : r = i
          · subst hri
            simp only [Triplet.updateColor_color, Function.update_self, Option.map_some,
              Option.some.injEq]
            ext w
            constructor
            · rintro ⟨v, hvS, rfl⟩
              change g m v ∈ S
              by_cases hv0 : v ∈ C' 0
              · exact (hsig_iff v hv0).mp (by simpa [hg0 v] using hvS)
              · by_cases hvm : v ∈ C' m
                · have hgm_v : g m v ∈ C' 0 := hgm_mem' v hvm
                  have h1 := (hsig_iff (g m v) hgm_v).mpr (by simpa [hg_inv m v] using hvS)
                  simpa [hg0] using h1
                · rw [hg_fix m v (fun h ↦ h.elim hv0 hvm)]
                  exact hvS
            · intro hwS
              refine ⟨g m w, ?_, hg_inv m w⟩
              by_cases hw0 : w ∈ C' 0
              · exact (hsig_iff w hw0).mp (by simpa [hg0 w] using hwS)
              · by_cases hwm : w ∈ C' m
                · have hgm_w : g m w ∈ C' 0 := hgm_mem' w hwm
                  have := (hsig_iff (g m w) hgm_w).mpr (by simpa [hg_inv m w] using hwS)
                  simpa [hg0] using this
                · rw [hg_fix m w (fun h ↦ h.elim hw0 hwm)]
                  exact hwS
          · simp only [Triplet.updateColor_color, Function.update_of_ne hri]
            exact (g m).sameColorings r
        by_cases hm0 : m = 0
        · subst hm0
          -- Symmetric to `j = 0`: `g j` swaps `C' j` and `C' 0` and preserves `S`.
          refine ⟨⟨(g j).toGraphIso, (g j).sameLabelings, fun r ↦ ?_⟩, hg_j0 j, hg_0j j,
            fun v hv ↦ hg_fix j v (by simpa [Set.union_comm] using hv)⟩
          by_cases hri : r = i
          · subst hri
            simp only [Triplet.updateColor_color, Function.update_self, Option.map_some,
              Option.some.injEq]
            ext w
            constructor
            · rintro ⟨v, hvS, rfl⟩
              change g j v ∈ S
              by_cases hv0 : v ∈ C' 0
              · exact (hsig_iff v hv0).mpr (by simpa [hg0 v] using hvS)
              · by_cases hvj : v ∈ C' j
                · have hgj_v : g j v ∈ C' 0 := hgj_mem' v hvj
                  have := (hsig_iff (g j v) hgj_v).mp (by simpa [hg_inv j v] using hvS)
                  simpa [hg0] using this
                · rw [hg_fix j v (fun h ↦ h.elim hv0 hvj)]
                  exact hvS
            · intro hwS
              refine ⟨g j w, ?_, hg_inv j w⟩
              by_cases hw0 : w ∈ C' 0
              · exact (hsig_iff w hw0).mpr (by simpa [hg0 w] using hwS)
              · by_cases hwj : w ∈ C' j
                · have hgj_w : g j w ∈ C' 0 := hgj_mem' w hwj
                  have := (hsig_iff (g j w) hgj_w).mp (by simpa [hg_inv j w] using hwS)
                  simpa [hg0] using this
                · rw [hg_fix j w (fun h ↦ h.elim hw0 hwj)]
                  exact hwS
          · simp only [Triplet.updateColor_color, Function.update_of_ne hri]
            exact (g j).sameColorings r
        -- General case: `j ≠ 0`, `m ≠ 0`, `j ≠ m`. Use `τ := g j ∘ g m ∘ g j`.
        let τ : Triplet.Iso T' T' := (g j).trans ((g m).trans (g j))
        have hτ_apply : ∀ v, τ v = g j (g m (g j v)) := fun _ ↦ rfl
        have hτ_inv : ∀ v, τ (τ v) = v := fun v ↦ by
          simp only [hτ_apply, hg_inv j, hg_inv m]
        have hτ_fix : ∀ v, v ∉ C' j ∪ C' m → τ v = v := by
          intro v hv
          simp only [Set.mem_union, not_or] at hv
          rw [hτ_apply]
          by_cases hv0 : v ∈ C' 0
          · have h1 : g j v ∈ C' j := hgj_mem v hv0
            have h2 : g j v ∉ C' 0 ∪ C' m := fun h ↦
              h.elim (Set.disjoint_left.mp (hdisj' hj0) h1)
                (Set.disjoint_left.mp (hdisj' hjm) h1)
            rw [hg_fix m _ h2, hg_inv j]
          · rw [hg_fix j v (fun h ↦ h.elim hv0 hv.1),
              hg_fix m v (fun h ↦ h.elim hv0 hv.2),
              hg_fix j v (fun h ↦ h.elim hv0 hv.1)]
        have hτ_jm : τ '' C' j = C' m := by
          ext w
          constructor
          · rintro ⟨v, hvj, rfl⟩
            rw [hτ_apply]
            have h1 : g j v ∈ C' 0 := hgj_mem' v hvj
            have h2 : g m (g j v) ∈ C' m := hgm_mem _ h1
            have h3 : g m (g j v) ∉ C' 0 ∪ C' j := fun h ↦
              h.elim (Set.disjoint_left.mp (hdisj' hm0) h2)
                (Set.disjoint_right.mp (hdisj' hjm) h2)
            rw [hg_fix j _ h3]
            exact h2
          · intro hwm
            refine ⟨τ w, ?_, hτ_inv w⟩
            rw [hτ_apply]
            have h1 : w ∉ C' 0 ∪ C' j := fun h ↦
              h.elim (Set.disjoint_left.mp (hdisj' hm0) hwm)
                (Set.disjoint_right.mp (hdisj' hjm) hwm)
            rw [hg_fix j w h1]
            exact hgj_mem _ (hgm_mem' w hwm)
        have hτ_mj : τ '' C' m = C' j := by
          rw [← hτ_jm]
          ext w
          simp only [Set.mem_image]
          constructor
          · rintro ⟨y, ⟨x, hxj, rfl⟩, rfl⟩
            simpa [hτ_inv] using hxj
          · intro hwj
            exact ⟨τ w, ⟨w, hwj, rfl⟩, hτ_inv w⟩
        have hτ_S : ∀ v, v ∈ S ↔ τ v ∈ S := by
          intro v
          by_cases hvj : v ∈ C' j
          · have h1 : g j v ∈ C' 0 := hgj_mem' v hvj
            have h2 : g m (g j v) ∈ C' m := hgm_mem _ h1
            have h3 : g m (g j v) ∉ C' 0 ∪ C' j := fun h ↦
              h.elim (Set.disjoint_left.mp (hdisj' hm0) h2)
                (Set.disjoint_right.mp (hdisj' hjm) h2)
            rw [hτ_apply, hg_fix j _ h3]
            have := hsig_iff (g j v) h1
            simpa [hg_inv j v] using this
          · by_cases hvm : v ∈ C' m
            · have h1 : v ∉ C' 0 ∪ C' j := fun h ↦
                h.elim (Set.disjoint_left.mp (hdisj' hm0) hvm)
                  (Set.disjoint_right.mp (hdisj' hjm) hvm)
              rw [hτ_apply, hg_fix j v h1]
              have h2 : g m v ∈ C' 0 := hgm_mem' v hvm
              have := (hsig_iff (g m v) h2).symm
              simpa [hg_inv m v] using this
            · rw [hτ_fix v (fun h ↦ h.elim hvj hvm)]
        refine ⟨⟨τ.toGraphIso, τ.sameLabelings, fun r ↦ ?_⟩, hτ_jm, hτ_mj, hτ_fix⟩
        by_cases hri : r = i
        · subst hri
          simp only [Triplet.updateColor_color, Function.update_self, Option.map_some,
            Option.some.injEq]
          ext w
          constructor
          · rintro ⟨v, hvS, rfl⟩; exact (hτ_S v).mp hvS
          · intro hwS; exact ⟨τ w, (hτ_S (τ w)).mpr (by simpa [hτ_inv] using hwS), hτ_inv w⟩
        · simp only [Triplet.updateColor_color, Function.update_of_ne hri]
          exact τ.sameColorings r
      -- Now prove both directions of `models_existsS`.
      simp only [models_existsS]
      constructor
      · -- Forward direction (`vimeta.tex:588-616`).
        rintro ⟨S, hS⟩
        let sig : Fin (N + 1) → Set (C' 0) := fun j ↦ {x : C' 0 | g j x.1 ∈ S}
        have hlt : Fintype.card (Set (C' 0)) * Msize < Fintype.card (Fin (N + 1)) := by
          rw [Fintype.card_fin]
          have := Nat.mul_le_mul_right Msize hcard_SetC0
          omega
        obtain ⟨A, hA⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card sig hlt
        let M : Finset (Fin (N + 1)) := Finset.univ.filter (fun j ↦ sig j = A)
        have hMcard : Msize + 1 ≤ M.card := hA
        -- Ensure WLOG `0 ∈ M` by swapping with some `j₀ ∈ M` if needed.
        have hWlog : ∃ (S' : Set V) (M' : Finset (Fin (N + 1))),
            Models (T'.updateColor i S') (ψ.substS i i) ∧
            (0 : Fin (N + 1)) ∈ M' ∧ Msize + 1 ≤ M'.card ∧
            ∀ j ∈ M', ({x : C' 0 | g j x.1 ∈ S'} : Set (C' 0)) = A := by
          by_cases h0M : (0 : Fin (N + 1)) ∈ M
          · exact ⟨S, M, hS, h0M, hMcard, fun j hj ↦ (Finset.mem_filter.mp hj).2⟩
          · have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨j₀, hj₀⟩ := hMne
            have hj₀_ne : j₀ ≠ 0 := fun h ↦ h0M (h ▸ hj₀)
            have hj₀_sig : sig j₀ = A := (Finset.mem_filter.mp hj₀).2
            let S' : Set V := g j₀ '' S
            have hS' : Models (T'.updateColor i S') (ψ.substS i i) :=
              (iso_models_iff ((g j₀).updateColor i S) (ψ.substS i i)).mp hS
            let M' : Finset (Fin (N + 1)) := insert 0 (M.erase j₀)
            have hM'card : M'.card = M.card := by
              rw [Finset.card_insert_of_notMem (by simp [h0M]),
                Finset.card_erase_of_mem hj₀]
              have := Finset.card_pos.mpr ⟨j₀, hj₀⟩
              omega
            refine ⟨S', M', hS', Finset.mem_insert_self 0 _, by omega, fun j hj ↦ ?_⟩
            rcases Finset.mem_insert.mp hj with rfl | hj
            · -- `j = 0`: `g 0 x = x ∈ g j₀ '' S ↔ g j₀ x ∈ S` (since `g j₀` is an involution!).
              ext ⟨x, hx0⟩
              simp only [Set.mem_ofPred_eq, S', Set.mem_image, hg0]
              rw [← hj₀_sig]
              simp only [sig, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨y, hyS, hgy⟩
                have hgj0 : g j₀ x = y := by
                  have := congrArg (g j₀) hgy.symm
                  rwa [hg_inv j₀] at this
                exact hgj0 ▸ hyS
              · intro hgxS
                exact ⟨g j₀ x, hgxS, hg_inv j₀ x⟩
            · -- `j ∈ M.erase j₀`: `j ≠ j₀` and `j ≠ 0`, so `g j₀` fixes `C' j` pointwise!
              have hjj₀ : j ≠ j₀ := (Finset.mem_erase.mp hj).1
              have hjM : j ∈ M := (Finset.mem_erase.mp hj).2
              have hj0 : j ≠ 0 := fun h ↦ h0M (h ▸ hjM)
              have hj_sig : sig j = A := (Finset.mem_filter.mp hjM).2
              rw [← hj_sig]
              ext ⟨x, hx0⟩
              simp only [sig, Set.mem_ofPred_eq, S', Set.mem_image]
              have hgjx : g j x ∈ C' j := hg_0j j ▸ ⟨x, hx0, rfl⟩
              have hnot : g j x ∉ C' 0 ∪ C' j₀ := fun h ↦
                h.elim (Set.disjoint_left.mp (hdisj' hj0) hgjx)
                  (Set.disjoint_left.mp (hdisj' hjj₀) hgjx)
              constructor
              · rintro ⟨y, hyS, hgy⟩
                have : y = g j x := by
                  have h := congrArg (g j₀) hgy
                  rw [hg_inv j₀, hg_fix j₀ _ hnot] at h
                  exact h
                exact this ▸ hyS
              · intro hgxS
                exact ⟨g j x, hgxS, hg_fix j₀ _ hnot⟩
        obtain ⟨S', M', hS', h0M', hM'card, hM'sig⟩ := hWlog
        -- Reindex `M'` (size `≥ Msize + 1`) into `Fin (Msize + 1)` with `0 ↦ 0`.
        let M'rest : Finset (Fin (N + 1)) := M'.erase 0
        have hM'rest_card : Msize ≤ M'rest.card := by
          dsimp only [M'rest]
          rw [Finset.card_erase_of_mem h0M']
          omega
        obtain ⟨sub, hsub_sub, hsub_card⟩ := Finset.exists_subset_card_eq hM'rest_card
        let eRest : Fin Msize ≃ sub := (Fintype.equivFinOfCardEq (by simp [hsub_card])).symm
        let emb : Fin (Msize + 1) → Fin (N + 1) := fun a ↦
          if h : a.1 = 0 then 0 else (eRest ⟨a.1 - 1, by omega⟩).1
        have hemb0 : emb 0 = 0 := by simp [emb]
        have hemb_mem : ∀ a : Fin (Msize + 1), emb a ∈ M' := by
          intro a
          by_cases ha : a.1 = 0
          · simp only [emb, ha, dite_true]; exact h0M'
          · simp only [emb, ha, dite_false]
            exact (Finset.mem_erase.mp (hsub_sub (eRest ⟨a.1 - 1, by omega⟩).2)).2
        have hemb_inj : Function.Injective emb := by
          intro a b hab
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (ha.trans hb.symm)
          · exfalso
            simp only [emb, ha, hb, dite_true, dite_false] at hab
            exact (Finset.mem_erase.mp (hsub_sub (eRest ⟨b.1 - 1, by omega⟩).2)).1 hab.symm
          · exfalso
            simp only [emb, ha, hb, dite_true, dite_false] at hab
            exact (Finset.mem_erase.mp (hsub_sub (eRest ⟨a.1 - 1, by omega⟩).2)).1 hab
          · simp only [emb, ha, hb, dite_false] at hab
            have := eRest.injective (Subtype.ext hab)
            have hval := congrArg Fin.val this
            simp only at hval
            exact Fin.ext (by omega)
        have hih := ih (ψ.substS i i) (by simp; omega) (k := k) (q₁ := q₁) (q₂ := q₂')
          (T := T'.updateColor i S') (C := fun a ↦ C' (emb a))
          (by simp; omega) (by simp; omega)
          (fun a b hab ↦ hdisj' (fun h ↦ hab (hemb_inj h)))
          (fun a b ↦ hsame_of_sig S' (emb a) (emb b)
            ((hM'sig _ (hemb_mem a)).trans (hM'sig _ (hemb_mem b)).symm))
          (fun a ↦ hsize' (emb a))
          (by rw [hemb0]; exact hunlab')
        rw [hemb0, deleteSet_updateColor] at hih
        exact ⟨{x | x.1 ∈ S'}, hih.mp hS'⟩
      · -- Reverse direction (`vimeta.tex:618-632`).
        rintro ⟨S₁, hS₁⟩
        let S₀ : Set V := Subtype.val '' S₁
        let sig : Fin (N + 1) → Set (C' 0) := fun j ↦ {x : C' 0 | g j x.1 ∈ S₀}
        let rest : Finset (Fin (N + 1)) := Finset.univ.erase 0
        have hrest_card : rest.card = N := by simp [rest]
        have hle_pigeon : Fintype.card (Set (C' 0)) * Msize ≤ rest.card := by
          rw [hrest_card, hN_eq]
          exact Nat.mul_le_mul_right Msize hcard_SetC0
        -- Pigeonhole over `rest` (`N` elements into `≤ 2^k` classes, so some class has `≥ Msize`).
        have hfiber_ex : ∃ A : Set (C' 0), Msize ≤ (rest.filter fun j ↦ sig j = A).card := by
          by_contra hnone
          push Not at hnone
          have hsum : (∑ A : Set (C' 0), (rest.filter fun j ↦ sig j = A).card) <
              Fintype.card (Set (C' 0)) * Msize := by
            have hle_sum :
                (∑ A : Set (C' 0), ((rest.filter fun j ↦ sig j = A).card + 1)) ≤
                  ∑ _A : Set (C' 0), Msize :=
              Finset.sum_le_sum (fun A _ ↦ hnone A)
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_const,
              smul_eq_mul, mul_one, Finset.card_univ] at hle_sum
            have hcard_pos : 1 ≤ Fintype.card (Set (C' 0)) := Fintype.card_pos
            omega
          have hpart : (∑ A : Set (C' 0), (rest.filter fun j ↦ sig j = A).card) = rest.card := by
            rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr
              (fun _ _ h1 h2 ↦ hab (h1.symm.trans h2)))]
            congr 1
            ext j
            simp
          omega
        obtain ⟨A, hA⟩ := hfiber_ex
        let M' : Finset (Fin (N + 1)) := rest.filter fun j ↦ sig j = A
        have hM'ne : M'.Nonempty := Finset.card_pos.mp (by
          have : 1 ≤ Msize := Nat.mul_pos Nat.one_le_two_pow hq1pos
          dsimp only [M', Msize] at hA ⊢
          omega)
        obtain ⟨j₀, hj₀⟩ := hM'ne
        have hj₀_ne : j₀ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hj₀).1).1
        have hj₀_sig : sig j₀ = A := (Finset.mem_filter.mp hj₀).2
        -- Define `S* := S₀ ∪ g j₀ '' (S₀ ∩ C' j₀)`.
        let Sstar : Set V := S₀ ∪ (g j₀ '' (S₀ ∩ C' j₀))
        have hSstar_compl : {x : {v : V // v ∉ C' 0} | x.1 ∈ Sstar} = S₁ := by
          ext ⟨x, hx0⟩
          simp only [Set.mem_ofPred_eq, Sstar, Set.mem_union, Set.mem_image, Set.mem_inter_iff, S₀]
          constructor
          · rintro (⟨y, hyS₁, hyx⟩ | ⟨y, ⟨_, hyj₀⟩, hyx⟩)
            · have : y = ⟨x, hx0⟩ := Subtype.ext hyx
              exact this ▸ hyS₁
            · exfalso
              have : x ∈ C' 0 := hyx ▸ (hg_j0 j₀ ▸ ⟨y, hyj₀, rfl⟩)
              exact hx0 this
          · intro hxS₁
            exact Or.inl ⟨⟨x, hx0⟩, hxS₁, rfl⟩
        have hSstar_sig : ∀ j ∈ insert (0 : Fin (N + 1)) M',
            ({x : C' 0 | g j x.1 ∈ Sstar} : Set (C' 0)) = A := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjM'
          · rw [← hj₀_sig]
            ext ⟨x, hx0⟩
            simp only [sig, Set.mem_ofPred_eq, Sstar, Set.mem_union, Set.mem_image,
              Set.mem_inter_iff, hg0]
            constructor
            · rintro (hS0 | ⟨y, ⟨hyS0, hyj₀⟩, hgy⟩)
              · exfalso
                obtain ⟨⟨z, hz0⟩, _, hzx⟩ := hS0
                change z = x at hzx
                exact hz0 (hzx ▸ hx0)
              · have hyeq : y = g j₀ x := by
                  have := congrArg (g j₀) hgy.symm
                  rw [hg_inv j₀] at this
                  exact this.symm
                exact hyeq ▸ hyS0
            · intro hgx
              exact Or.inr ⟨g j₀ x, ⟨hgx, hg_0j j₀ ▸ ⟨x, hx0, rfl⟩⟩, hg_inv j₀ x⟩
          · -- `j ∈ M'`, so `j ≠ 0`.
            have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hjM').1).1
            have hj_sig : sig j = A := (Finset.mem_filter.mp hjM').2
            rw [← hj_sig]
            ext ⟨x, hx0⟩
            simp only [sig, Set.mem_ofPred_eq, Sstar, Set.mem_union, Set.mem_image,
              Set.mem_inter_iff]
            have hgjx : g j x ∈ C' j := hg_0j j ▸ ⟨x, hx0, rfl⟩
            constructor
            · rintro (hS0 | ⟨y, ⟨_, hyj₀⟩, hgy⟩)
              · exact hS0
              · exfalso
                have : g j x ∈ C' 0 := hgy ▸ (hg_j0 j₀ ▸ ⟨y, hyj₀, rfl⟩)
                exact Set.disjoint_left.mp (hdisj' hj0) hgjx this
            · intro h; exact Or.inl h
        -- Reindex `insert 0 M'` into `Fin (Msize + 1)` with `0 ↦ 0`.
        obtain ⟨sub, hsub_sub, hsub_card⟩ := Finset.exists_subset_card_eq hA
        let eRest : Fin Msize ≃ sub := (Fintype.equivFinOfCardEq (by simp [hsub_card])).symm
        let emb : Fin (Msize + 1) → Fin (N + 1) := fun a ↦
          if h : a.1 = 0 then 0 else (eRest ⟨a.1 - 1, by omega⟩).1
        have hemb0 : emb 0 = 0 := by simp [emb]
        have hemb_mem : ∀ a : Fin (Msize + 1), emb a ∈ insert (0 : Fin (N + 1)) M' := by
          intro a
          by_cases ha : a.1 = 0
          · simp only [emb, ha, dite_true]; exact Finset.mem_insert_self 0 M'
          · simp only [emb, ha, dite_false]
            exact Finset.mem_insert_of_mem (hsub_sub (eRest ⟨a.1 - 1, by omega⟩).2)
        have hemb_inj : Function.Injective emb := by
          intro a b hab
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (ha.trans hb.symm)
          · exfalso
            simp only [emb, ha, hb, dite_true, dite_false] at hab
            exact (Finset.mem_erase.mp
              (Finset.mem_filter.mp (hsub_sub (eRest ⟨b.1 - 1, by omega⟩).2)).1).1 hab.symm
          · exfalso
            simp only [emb, ha, hb, dite_true, dite_false] at hab
            exact (Finset.mem_erase.mp
              (Finset.mem_filter.mp (hsub_sub (eRest ⟨a.1 - 1, by omega⟩).2)).1).1 hab
          · simp only [emb, ha, hb, dite_false] at hab
            have := eRest.injective (Subtype.ext hab)
            have hval := congrArg Fin.val this
            simp only at hval
            exact Fin.ext (by omega)
        have hih := ih (ψ.substS i i) (by simp; omega) (k := k) (q₁ := q₁) (q₂ := q₂')
          (T := T'.updateColor i Sstar) (C := fun a ↦ C' (emb a))
          (by simp; omega) (by simp; omega)
          (fun a b hab ↦ hdisj' (fun h ↦ hab (hemb_inj h)))
          (fun a b ↦ hsame_of_sig Sstar (emb a) (emb b)
            ((hSstar_sig _ (hemb_mem a)).trans (hSstar_sig _ (hemb_mem b)).symm))
          (fun a ↦ hsize' (emb a))
          (by rw [hemb0]; exact hunlab')
        rw [hemb0, deleteSet_updateColor, hSstar_compl] at hih
        exact ⟨Sstar, hih.mpr hS₁⟩

/-- Lemma `lem:MSOmanyComp` (`vimeta.tex:573-579`) for `q₁ ≥ 1`: the `2^(k * q₂) * q₁ + 1 ≥ 2`
disjoint sets of the same type are automatically unlabeled, so deleting `C 0` preserves every
MSO formula with at most `q₁` FO quantifiers and at most `q₂` MSO quantifiers. -/
theorem mso_many_components {T : Triplet V} {k q₁ q₂ : ℕ} (hq1pos : 1 ≤ q₁)
    {C : Fin (2 ^ (k * q₂) * q₁ + 1) → Set V}
    (hdisj : Pairwise fun a b ↦ Disjoint (C a) (C b))
    (htype : ∀ a b, T.SameType (C a) (C b))
    (hsize : ∀ a, (C a).Finite ∧ (C a).ncard ≤ k)
    {φ : MSOFormula} (hq₁ : φ.foQuantifiers ≤ q₁) (hq₂ : φ.msoQuantifiers ≤ q₂) :
    Models T φ ↔ Models (T.deleteSet (C 0)) φ := by
  have hNpos : 1 ≤ 2 ^ (k * q₂) * q₁ := Nat.mul_pos Nat.one_le_two_pow hq1pos
  have h01 : (0 : Fin (2 ^ (k * q₂) * q₁ + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hunlab : T.IsUnlabeled (C 0) :=
    (sameType_unlabeled_of_disjoint (hdisj h01) (htype 0 ⟨1, by omega⟩)).1
  exact mso_many_components_aux hdisj htype hsize hunlab hq₁ hq₂

/-- Counterexample for the `q₁ = 0, q₂ = 1` boundary case of Lemma `lem:MSOmanyComp`: when
`q₁ = 0`, `q' = 2^(k * q₂) * 0 + 1 = 1` gives only a single set `C 0`, which can be labeled. -/
theorem mso_many_components_q1_zero_counterexample :
    ∃ (T : Triplet Unit) (k : ℕ) (C : Fin (2 ^ (k * 1) * 0 + 1) → Set Unit) (φ : MSOFormula),
      (Pairwise fun a b ↦ Disjoint (C a) (C b)) ∧
      (∀ a b, T.SameType (C a) (C b)) ∧
      (∀ a, (C a).Finite ∧ (C a).ncard ≤ k) ∧
      φ.IsPrenex ∧ φ.foQuantifiers = 0 ∧ φ.msoQuantifiers = 1 ∧
      Models T φ ∧ ¬ Models (T.deleteSet (C 0)) φ := by
  let T : Triplet Unit := ⟨⊥, fun _ ↦ some (), fun _ ↦ none⟩
  let C : Fin (2 ^ (1 * 1) * 0 + 1) → Set Unit := fun _ ↦ Set.univ
  let φ : MSOFormula := MSOFormula.existsS 0 (MSOFormula.mem (.const 0) (.var 0))
  have hsub : ∀ a b : Fin (2 ^ (1 * 1) * 0 + 1), a = b := fun a b ↦
    Fin.ext (by have := a.2; have := b.2; omega)
  have hmod : Models T φ := by
    unfold Models
    refine ⟨Set.univ, ?_⟩
    simp only [substS, ite_true]
    unfold Models
    exact ⟨(), Set.univ, rfl, by simp, Set.mem_univ _⟩
  refine ⟨T, 1, C, φ, fun a b hab ↦ absurd (hsub a b) hab,
    fun a b ↦ by rw [hsub a b]; exact SameType.refl T _,
    fun _ ↦ ⟨Set.finite_univ, by simp [C]⟩,
    trivial, rfl, rfl, hmod, ?_⟩
  intro h; unfold Models at h
  rcases h with ⟨S, h⟩
  simp only [substS, ite_true] at h
  unfold Models at h
  rcases h with ⟨⟨v, hv⟩, _, _, _, _⟩
  exact hv (Set.mem_univ v)

/-! ### Section 3.3: Component Neighborhood Signatures and Type-Count Bound
(`vimeta.tex:547-564`) -/

/-- The neighborhood signature of an ordered component vertex list `cList` relative to an ordered
separator list `sList`: for each `u ∈ cList`, the Boolean adjacency vector to `sList` paired with
the Boolean adjacency vector to `cList`. -/
@[expose] def componentSig (G : SimpleGraph V) [DecidableRel G.Adj] (sList cList : List V) :
    List (List Bool × List Bool) :=
  cList.map fun u ↦
    (sList.map (fun s ↦ decide (G.Adj u s)), cList.map (fun v ↦ decide (G.Adj u v)))

theorem componentSig_eq_map (G : SimpleGraph V) [DecidableRel G.Adj] (sList cList : List V) :
    componentSig G sList cList =
      cList.map fun u ↦
        (sList.map (fun s ↦ decide (G.Adj u s)), cList.map (fun v ↦ decide (G.Adj u v))) := rfl

/-- Two disjoint vertex sets `C₁, C₂` that have no edges to each other or to any vertex outside
`S ∪ C₁ ∪ C₂`, and whose ordered enumerations share the same `componentSig`, have the same type
in the unlabeled triplet `Triplet.ofGraph G`. -/
theorem sameType_of_componentSig_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {sList c₁ c₂ : List V} (hnd₁ : c₁.Nodup) (hnd₂ : c₂.Nodup)
    (hdisj : ∀ x ∈ c₁, x ∉ c₂)
    (hclosed₁ : ∀ x ∈ c₁, ∀ y : V, G.Adj x y → y ∈ sList ∨ y ∈ c₁)
    (hclosed₂ : ∀ x ∈ c₂, ∀ y : V, G.Adj x y → y ∈ sList ∨ y ∈ c₂)
    (hdisjS₁ : ∀ x ∈ c₁, x ∉ sList) (hdisjS₂ : ∀ x ∈ c₂, x ∉ sList)
    (hsig : componentSig G sList c₁ = componentSig G sList c₂) :
    (Triplet.ofGraph G).SameType {x | x ∈ c₁} {x | x ∈ c₂} := by
  classical
  have hlen : c₁.length = c₂.length := by
    have := congrArg List.length hsig
    simpa [componentSig] using this
  have hrow : ∀ (i : ℕ) (hi₁ : i < c₁.length) (hi₂ : i < c₂.length),
      (sList.map (fun s ↦ decide (G.Adj c₁[i] s)),
        c₁.map (fun v ↦ decide (G.Adj c₁[i] v))) =
      (sList.map (fun s ↦ decide (G.Adj c₂[i] s)),
        c₂.map (fun v ↦ decide (G.Adj c₂[i] v))) := by
    intro i hi₁ hi₂
    have := congrArg (fun l ↦ l[i]?) hsig
    simp only [componentSig, List.getElem?_map, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem hi₂, Option.map_some, Option.some.injEq] at this
    exact this
  have hadjS : ∀ (i : ℕ) (hi₁ : i < c₁.length) (hi₂ : i < c₂.length) (s : V),
      s ∈ sList → (G.Adj c₁[i] s ↔ G.Adj c₂[i] s) := by
    intro i hi₁ hi₂ s hs
    have h1 := congrArg Prod.fst (hrow i hi₁ hi₂)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have h2 := congrArg (fun l ↦ l[j]?) h1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      Option.some.injEq, decide_eq_decide] at h2
    exact h2
  have hadjC : ∀ (i j : ℕ) (hi₁ : i < c₁.length) (hj₁ : j < c₁.length)
      (hi₂ : i < c₂.length) (hj₂ : j < c₂.length),
      (G.Adj c₁[i] c₁[j] ↔ G.Adj c₂[i] c₂[j]) := by
    intro i j hi₁ hj₁ hi₂ hj₂
    have h1 := congrArg Prod.snd (hrow i hi₁ hi₂)
    have h2 := congrArg (fun l ↦ l[j]?) h1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj₁,
      List.getElem?_eq_getElem hj₂, Option.map_some, Option.some.injEq, decide_eq_decide] at h2
    exact h2
  -- Define the involution swapping `c₁[i] ↔ c₂[i]`.
  let fFun : V → V := fun x ↦
    if h1 : x ∈ c₁ then c₂[c₁.idxOf x]'(hlen ▸ List.idxOf_lt_length_iff.mpr h1)
    else if h2 : x ∈ c₂ then c₁[c₂.idxOf x]'(hlen.symm ▸ List.idxOf_lt_length_iff.mpr h2)
    else x
  have hf_c1 : ∀ (i : ℕ) (hi : i < c₁.length), fFun c₁[i] = c₂[i]'(hlen ▸ hi) := by
    intro i hi
    have hm : c₁[i] ∈ c₁ := List.getElem_mem hi
    simp only [fFun, hm, dite_true, hnd₁.idxOf_getElem]
  have hf_c2 : ∀ (i : ℕ) (hi : i < c₂.length), fFun c₂[i] = c₁[i]'(hlen.symm ▸ hi) := by
    intro i hi
    have hm : c₂[i] ∈ c₂ := List.getElem_mem hi
    have hnot1 : c₂[i] ∉ c₁ := fun h ↦ hdisj _ h hm
    simp only [fFun, hnot1, hm, dite_false, dite_true, hnd₂.idxOf_getElem]
  have hf_inv : ∀ x, fFun (fFun x) = x := by
    intro x
    by_cases h1 : x ∈ c₁
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
      rw [hf_c1 i hi, hf_c2 i (hlen ▸ hi)]
    · by_cases h2 : x ∈ c₂
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h2
        rw [hf_c2 i hi, hf_c1 i (hlen.symm ▸ hi)]
      · simp [fFun, h1, h2]
  have hf_fix : ∀ x, x ∉ ({y | y ∈ c₁} : Set V) ∪ {y | y ∈ c₂} → fFun x = x := by
    intro x hx
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hx
    simp [fFun, hx.1, hx.2]
  have hf_adj : ∀ {x y : V}, G.Adj x y → G.Adj (fFun x) (fFun y) := by
    intro x y hadj
    by_cases hx1 : x ∈ c₁
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx1
      rw [hf_c1 i hi]
      rcases hclosed₁ _ (List.getElem_mem hi) y hadj with hyS | hy1
      · have hy1' : y ∉ c₁ := fun h ↦ hdisjS₁ y h hyS
        have hy2' : y ∉ c₂ := fun h ↦ hdisjS₂ y h hyS
        rw [hf_fix y (by simp [hy1', hy2'])]
        exact (hadjS i hi (hlen ▸ hi) y hyS).mp hadj
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy1
        rw [hf_c1 j hj]
        exact (hadjC i j hi hj (hlen ▸ hi) (hlen ▸ hj)).mp hadj
    · by_cases hx2 : x ∈ c₂
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx2
        rw [hf_c2 i hi]
        rcases hclosed₂ _ (List.getElem_mem hi) y hadj with hyS | hy2
        · have hy1' : y ∉ c₁ := fun h ↦ hdisjS₁ y h hyS
          have hy2' : y ∉ c₂ := fun h ↦ hdisjS₂ y h hyS
          rw [hf_fix y (by simp [hy1', hy2'])]
          exact (hadjS i (hlen.symm ▸ hi) hi y hyS).mpr hadj
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy2
          rw [hf_c2 j hj]
          exact (hadjC i j (hlen.symm ▸ hi) (hlen.symm ▸ hj) hi hj).mpr hadj
      · by_cases hy1 : y ∈ c₁
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy1
          rw [hf_c1 j hj]
          rcases hclosed₁ _ (List.getElem_mem hj) x hadj.symm with hxS | hx1'
          · rw [hf_fix x (by simp [hx1, hx2])]
            exact ((hadjS j hj (hlen ▸ hj) x hxS).mp hadj.symm).symm
          · exact absurd hx1' hx1
        · by_cases hy2 : y ∈ c₂
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy2
            rw [hf_c2 j hj]
            rcases hclosed₂ _ (List.getElem_mem hj) x hadj.symm with hxS | hx2'
            · rw [hf_fix x (by simp [hx1, hx2])]
              exact ((hadjS j (hlen.symm ▸ hj) hj x hxS).mpr hadj.symm).symm
            · exact absurd hx2' hx2
          · rw [hf_fix x (by simp [hx1, hx2]), hf_fix y (by simp [hy1, hy2])]
            exact hadj
  let gIso : G ≃g G :=
    { toFun := fFun
      invFun := fFun
      left_inv := hf_inv
      right_inv := hf_inv
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by simpa [hf_inv] using hf_adj h, fun h ↦ hf_adj h⟩ }
  refine ⟨⟨gIso, fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_, ?_, hf_fix⟩
  · ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx1, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx1
      change fFun c₁[i] ∈ c₂
      rw [hf_c1 i hi]
      exact List.getElem_mem _
    · intro hy2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy2
      exact ⟨c₁[i]'(hlen.symm ▸ hi), List.getElem_mem _, hf_c1 i (hlen.symm ▸ hi)⟩
  · ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy2, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy2
      change fFun c₂[i] ∈ c₁
      rw [hf_c2 i hi]
      exact List.getElem_mem _
    · intro hx1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx1
      exact ⟨c₂[i]'(hlen ▸ hi), List.getElem_mem _, hf_c2 i (hlen ▸ hi)⟩

/-- Upper bound on the number of distinct component neighborhood signatures (`vimeta.tex:555-557`):
for any separator list `sList` of length `s` and any finite set `ℬ` of nonempty component vertex
lists `cList` each having `s + cList.length ≤ k`, at most `2 ^ (k ^ 2)` distinct `componentSig`
values occur. -/
theorem card_componentSig_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (sList : List V) (k : ℕ) (ℬ : Finset (List V))
    (hℬ : ∀ c ∈ ℬ, 1 ≤ c.length ∧ sList.length + c.length ≤ k) :
    (ℬ.image (componentSig G sList)).card ≤ 2 ^ (k ^ 2) := by
  classical
  -- Map each valid signature to a pair `(c : Fin (k + 1), bits : Fin (k * (k - 1)) → Bool)`
  -- (when `k ≥ 1`; for `k = 0`, `ℬ` is empty).
  by_cases hk0 : k = 0
  · subst hk0
    have hℬe : ℬ = ∅ := by
      ext c
      simp only [Finset.notMem_empty, iff_false]
      intro hc
      have := hℬ c hc
      omega
    simp [hℬe]
  have hkpos : 1 ≤ k := by omega
  -- Pack each component `c ∈ ℬ` into `Σ cLen : Fin k, Fin (cLen.1 + 1) → Fin k → Bool`
  -- Wait: even simpler, pad to a single `Fin k × (Fin k → Fin (k - 1) → Bool)`!
  -- Actually `Fin k × (Fin k → (Fin s × (Fin c \ diag)))`: just map each `c ∈ ℬ` to
  -- `(⟨c.length - 1, _⟩, fun i : Fin k => fun j : Fin (k - 1) => ...)` using `k - 1` slots per row!
  -- Each row `i < c.length` needs `s` bits for `sList` and `c.length - 1` bits for off-diagonal
  -- entries in `c`, totaling `s + (c.length - 1) ≤ k - 1` bits!
  let pack (sig : List (List Bool × List Bool)) :
      Fin k × (Fin k → Fin (k - 1) → Bool) :=
    let cLen := sig.length
    (if h : cLen - 1 < k then ⟨cLen - 1, h⟩ else ⟨0, hkpos⟩, fun i j ↦
      if hi : i.1 < cLen then
        let row := sig[i.1]'hi
        if j.1 < sList.length then
          row.1.getD j.1 false
        else
          let idx := j.1 - sList.length
          let pos := if idx < i.1 then idx else idx + 1
          row.2.getD pos false
      else false)
  have hpack_inj : Set.InjOn pack (ℬ.image (componentSig G sList) : Set _) := by
    intro sig₁ hsig₁ sig₂ hsig₂ hpeq
    simp only [Finset.mem_coe, Finset.mem_image] at hsig₁ hsig₂
    obtain ⟨c₁, hc₁, rfl⟩ := hsig₁
    obtain ⟨c₂, hc₂, rfl⟩ := hsig₂
    obtain ⟨hc₁pos, hc₁le⟩ := hℬ c₁ hc₁
    obtain ⟨hc₂pos, hc₂le⟩ := hℬ c₂ hc₂
    have hlen : (componentSig G sList c₁).length = (componentSig G sList c₂).length := by
      have hfst := congrArg (fun p ↦ p.1.1) hpeq
      have h1 : (componentSig G sList c₁).length - 1 < k := by simp [componentSig]; omega
      have h2 : (componentSig G sList c₂).length - 1 < k := by simp [componentSig]; omega
      simp only [pack, h1, h2, dite_true] at hfst
      simp only [componentSig, List.length_map] at hfst ⊢
      omega
    have hclen : c₁.length = c₂.length := by
      simpa [componentSig] using hlen
    have hsnd := congrArg Prod.snd hpeq
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    have hic₁ : i < c₁.length := by simpa [componentSig] using hi₁
    have hic₂ : i < c₂.length := by simpa [componentSig] using hi₂
    simp only [componentSig, List.getElem_map]
    refine Prod.ext ?_ ?_
    · refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      have hjs : j < sList.length := by simpa using hj₁
      have hjk : j < k - 1 := by omega
      have hbit := congrFun (congrFun hsnd ⟨i, by omega⟩) ⟨j, hjk⟩
      simp only [pack, componentSig, List.length_map, hic₁, hic₂, hjs, dite_true,
        List.getElem_map, List.getD_eq_getElem?_getD] at hbit
      simpa [hjs] using hbit
    · refine List.ext_getElem (by simp [hclen]) fun j hj₁ hj₂ ↦ ?_
      have hjc₁ : j < c₁.length := by simpa using hj₁
      have hjc₂ : j < c₂.length := by simpa using hj₂
      by_cases hji : j = i
      · subst hji
        simp
      · have hidx_lt : (if j < i then j else j - 1) < c₁.length - 1 := by
          split_ifs <;> omega
        have hpos_lt : sList.length + (if j < i then j else j - 1) < k - 1 := by omega
        have hbit := congrFun (congrFun hsnd ⟨i, by omega⟩)
          ⟨sList.length + (if j < i then j else j - 1), hpos_lt⟩
        have hnotjs : ¬ (sList.length + (if j < i then j else j - 1) < sList.length) := by omega
        have hpos_eq :
            (if sList.length + (if j < i then j else j - 1) - sList.length < i then
              sList.length + (if j < i then j else j - 1) - sList.length
            else sList.length + (if j < i then j else j - 1) - sList.length + 1) = j := by
          split_ifs <;> omega
        simp only [pack, componentSig, List.length_map, hic₁, hic₂, hnotjs, dite_true,
          hpos_eq, List.getElem_map, List.getD_eq_getElem?_getD] at hbit
        simpa [hjc₁, hjc₂] using hbit
  have hcard_le : (ℬ.image (componentSig G sList)).card ≤
      Fintype.card (Fin k × (Fin k → Fin (k - 1) → Bool)) := by
    have := Finset.card_le_card_of_injOn pack
      (fun x _ ↦ Finset.mem_univ (pack x)) hpack_inj
    simpa using this
  have htarget : Fintype.card (Fin k × (Fin k → Fin (k - 1) → Bool)) ≤ 2 ^ (k ^ 2) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ]
    have hk2 : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
    calc k * (2 ^ (k - 1)) ^ k
        = k * 2 ^ ((k - 1) * k) := by rw [← pow_mul]
      _ ≤ 2 ^ k * 2 ^ ((k - 1) * k) := Nat.mul_le_mul_right _ hk2
      _ = 2 ^ (k + (k - 1) * k) := by rw [← pow_add]
      _ = 2 ^ (k ^ 2) := by
          congr 1
          have : k + (k - 1) * k = k * k := by
            calc k + (k - 1) * k = 1 * k + (k - 1) * k := by rw [one_mul]
              _ = (1 + (k - 1)) * k := by rw [Nat.add_mul]
              _ = k * k := by rw [Nat.add_sub_cancel' hkpos]
          rw [this, sq]
  exact hcard_le.trans htarget

end Papers.arxiv_2109_10333

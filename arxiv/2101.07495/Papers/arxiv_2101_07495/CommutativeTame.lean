module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.JNotTame

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Finite Commutative Monoids (`Com`) Are Tame But Not an `sp`-Variety (`arXiv:2101.07495`, §3.4)

Under standard Lean axioms, this module formalizes Section 3.4 of `arXiv:2101.07495`:

* `not_isSpVariety_comm`: `Com` (`MonoidVariety.comm`) is not an `sp`-variety of finite monoids.
* **Lemma 3.13 (`isEssentially_comm_of_idempotent_swap`)**: every stable stamp `φ` satisfying
  `φ(e x y f) = φ(e y x f)` for idempotents `φ(e), φ(f)` is essentially-`Com`.
* **Lemma 3.14 (`\label{lemma-ECOM}`, `lemma_ecom`)**: every stable stamp `φ` with
  `W(φ) ⊆ P(Com)` satisfies `φ(e x y f) = φ(e y x f)` for idempotents `φ(e), φ(f)`.
* `isTame_comm`: `Com` (`MonoidVariety.comm`) is tame.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib Cslib.BranchingPrograms

/-- `Com` (`MonoidVariety.comm`) is **not** an `sp`-variety of finite monoids
(Section 3.4, p. 12). -/
theorem not_isSpVariety_comm : ¬IsSpVariety MonoidVariety.comm := by
  intro hsp
  have hne : MonoidVariety.comm ≠ MonoidVariety.trivial := by
    intro hEq
    have hU : MonoidVariety.comm.Contains BoolAnd :=
      (MonoidVariety.contains_comm_iff BoolAnd).mpr fun a b ↦
        BoolAnd.ext (Bool.and_comm a.val b.val)
    rw [hEq, MonoidVariety.contains_trivial_iff] at hU
    have hbad : (⟨true⟩ : BoolAnd) = ⟨false⟩ := Subsingleton.elim _ _
    exact Bool.noConfusion (congrArg BoolAnd.val hbad)
  have hLZ := (contains_leftZeroBool_and_boolAnd_of_isSpVariety hsp hne).1
  have hcomm := (MonoidVariety.contains_comm_iff _).mp hLZ
  have hEq := hcomm (SemigroupWithOne.coeHom LeftZeroBool ⟨true⟩)
    (SemigroupWithOne.coeHom LeftZeroBool ⟨false⟩)
  rw [← map_mul, ← map_mul] at hEq
  have htf := SemigroupWithOne.coeHom_injective hEq
  exact Bool.noConfusion (congrArg LeftZeroBool.val htf)

/-- **Lemma 3.13** (Section 3.4, p. 12): every stable stamp `φ : α* → M` over a finite alphabet `α`
satisfying `φ(e x y f) = φ(e y x f)` whenever `φ(e)` and `φ(f)` are idempotent is
essentially-`Com` (`φ.IsEssentially MonoidVariety.comm`). -/
theorem isEssentially_comm_of_idempotent_swap {α M : Type} [Monoid M] [Finite M]
    (φ : Stamp α M) (hstab : φ.IsStable)
    (hswap : ∀ x y e f : α,
      IsIdempotentElem (φ.evalList [e]) → IsIdempotentElem (φ.evalList [f]) →
        φ.evalList [e, x, y, f] = φ.evalList [e, y, x, f]) :
    φ.IsEssentially MonoidVariety.comm := by
  classical
  by_cases hα : Nonempty α
  · have _ : Nonempty α := hα
    have hs1 : φ.stabilityIndex = 1 := (φ.isStable_iff_stabilityIndex_eq_one).mp hstab
    have hrep_ne : ∀ {w : List α}, w ≠ [] → ∃ a : α, φ.evalList w = φ.evalList [a] := by
      intro w hw
      have hpos : 0 < w.length := List.length_pos_iff_ne_nil.mpr hw
      have hmem : φ.evalList w ∈ φ.imageLength w.length := ⟨w, rfl, rfl⟩
      rw [hstab.imageLength_eq hpos] at hmem
      rcases hmem with ⟨z, hz1, hEq⟩
      rcases List.length_eq_one_iff.mp hz1 with ⟨a, rfl⟩
      exact ⟨a, hEq.symm⟩
    have hswap_words : ∀ (u v : List α) (e f : α),
        IsIdempotentElem (φ.evalList [e]) → IsIdempotentElem (φ.evalList [f]) →
          φ.evalList [e] * φ.evalList u * φ.evalList v * φ.evalList [f] =
            φ.evalList [e] * φ.evalList v * φ.evalList u * φ.evalList [f] := by
      intro u v e f he hf
      by_cases hu : u = []
      · subst hu; simp
      · by_cases hv : v = []
        · subst hv; simp
        · obtain ⟨a, ha⟩ := hrep_ne hu
          obtain ⟨b, hb⟩ := hrep_ne hv
          have h4 := hswap a b e f he hf
          have h4' : φ.evalList [e] * φ.evalList [a] * φ.evalList [b] * φ.evalList [f] =
              φ.evalList [e] * φ.evalList [b] * φ.evalList [a] * φ.evalList [f] := by
            have hl : ([e, a, b, f] : List α) = [e] ++ [a] ++ [b] ++ [f] := rfl
            have hr : ([e, b, a, f] : List α) = [e] ++ [b] ++ [a] ++ [f] := rfl
            simpa only [hl, hr, Stamp.evalList_append] using h4
          rw [ha, hb, h4']
    have hex_split : ∀ z : α, ∃ a b : α, φ.evalList [z] = φ.evalList [a] * φ.evalList [b] := by
      intro z
      have hmem : φ.evalList [z] ∈ φ.imageLength 1 := ⟨[z], rfl, rfl⟩
      rw [← hstab] at hmem
      rcases hmem with ⟨w, hw2, hEq⟩
      rcases List.length_eq_two.mp hw2 with ⟨a, b, rfl⟩
      refine ⟨a, b, ?_⟩
      rw [← hEq, show ([a, b] : List α) = [a] ++ [b] from rfl, Stamp.evalList_append]
    let L_fn : α → α := fun z ↦ Classical.choose (hex_split z)
    let R_fn : α → α := fun z ↦ Classical.choose (Classical.choose_spec (hex_split z))
    have hLR : ∀ z : α, φ.evalList [z] = φ.evalList [L_fn z] * φ.evalList [R_fn z] := fun z ↦
      Classical.choose_spec (Classical.choose_spec (hex_split z))
    have hex_idem : ∀ x : α, ∃ x₁ e x₂ : α,
        IsIdempotentElem (φ.evalList [e]) ∧
          φ.evalList [x] = φ.evalList [x₁] * φ.evalList [e] * φ.evalList [x₂] := by
      intro x
      let a₀ := L_fn x
      let c₀ := L_fn (R_fn x)
      let d₀ := R_fn (R_fn x)
      have hx_eq : φ.evalList [x] = φ.evalList [a₀] * φ.evalList [c₀] * φ.evalList [d₀] := by
        rw [hLR x, hLR (R_fn x), mul_assoc]
      let pSeq : ℕ → α := fun k ↦ Nat.rec c₀ (fun _ acc ↦ L_fn acc) k
      let rSeq : ℕ → List α := fun k ↦ Nat.rec [] (fun m acc ↦ R_fn (pSeq m) :: acc) k
      have hp_inv : ∀ k : ℕ, φ.evalList [pSeq k] * φ.evalList (rSeq k) = φ.evalList [c₀] := by
        intro k
        induction k with
        | zero => simp [pSeq, rSeq]
        | succ k ih =>
          change φ.evalList [L_fn (pSeq k)] * φ.evalList ([R_fn (pSeq k)] ++ rSeq k) = _
          rw [Stamp.evalList_append, ← mul_assoc, ← hLR (pSeq k), ih]
      have hp_seg : ∀ (i d : ℕ), ∃ seg : List α, seg.length = d ∧
          φ.evalList [pSeq i] = φ.evalList [pSeq (i + d)] * φ.evalList seg := by
        intro i d
        induction d with
        | zero => exact ⟨[], rfl, by simp⟩
        | succ d ih =>
          rcases ih with ⟨seg, hlen, hEq⟩
          refine ⟨[R_fn (pSeq (i + d))] ++ seg, by simp [hlen], ?_⟩
          rw [Stamp.evalList_append, ← mul_assoc]
          change φ.evalList [pSeq i] =
            (φ.evalList [L_fn (pSeq (i + d))] * φ.evalList [R_fn (pSeq (i + d))]) *
              φ.evalList seg
          rw [← hLR (pSeq (i + d)), hEq]
      let _ : Fintype M := Fintype.ofFinite M
      have hcard_lt : Fintype.card M < Fintype.card (Fin (Fintype.card M + 1)) := by simp
      obtain ⟨k₁, k₂, hk_ne, hk_eq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt
          (fun k : Fin (Fintype.card M + 1) ↦ φ.evalList [pSeq k.val]) hcard_lt
      have hval_ne : k₁.val ≠ k₂.val := fun h ↦ hk_ne (Fin.ext h)
      obtain ⟨i, j, hij, hij_eq⟩ :
          ∃ i j : ℕ, i < j ∧ φ.evalList [pSeq i] = φ.evalList [pSeq j] := by
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact ⟨k₁.val, k₂.val, hlt, hk_eq⟩
        · exact ⟨k₂.val, k₁.val, hgt, hk_eq.symm⟩
      obtain ⟨seg, hseg_len, hseg_eq⟩ := hp_seg i (j - i)
      rw [Nat.add_sub_of_le (Nat.le_of_lt hij), ← hij_eq] at hseg_eq
      have hseg_ne : seg ≠ [] := by intro h; simp [h] at hseg_len; omega
      let m := φ.evalList seg
      have hpow_absorb : ∀ k : ℕ, φ.evalList [pSeq i] = φ.evalList [pSeq i] * m ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          conv_rhs => rw [pow_succ', ← mul_assoc, ← hseg_eq]
          exact ih
      let ω := Semigroup.idempotentPower M
      have hω : 0 < ω := Semigroup.idempotentPower_pos M
      obtain ⟨u₁, hu₁⟩ := hrep_ne hseg_ne
      have hm_pow : m ^ ω = φ.evalList (List.replicate ω u₁) := by
        have hpow_rep : ∀ k : ℕ, m ^ k = φ.evalList (List.replicate k u₁) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [List.replicate_succ, ← List.singleton_append, Stamp.evalList_append,
              ← hu₁, ← ih, pow_succ']
        exact hpow_rep ω
      obtain ⟨e, he_eq⟩ := hrep_ne (show List.replicate ω u₁ ≠ [] by
        intro h; have := congrArg List.length h; simp at this; omega)
      have he_idem : IsIdempotentElem (φ.evalList [e]) := by
        rw [← he_eq, ← hm_pow]
        exact Monoid.isIdempotentElem_pow_idempotentPower m
      obtain ⟨x₁, hx₁⟩ := hrep_ne (List.cons_ne_nil a₀ [pSeq i])
      obtain ⟨x₂, hx₂⟩ := hrep_ne (List.append_ne_nil_of_right_ne_nil (rSeq i)
        (List.cons_ne_nil d₀ []))
      refine ⟨x₁, e, x₂, he_idem, ?_⟩
      have hx₁' : φ.evalList [x₁] = φ.evalList [a₀] * φ.evalList [pSeq i] := by
        rw [← hx₁, show ([a₀, pSeq i] : List α) = [a₀] ++ [pSeq i] from rfl, Stamp.evalList_append]
      have hx₂' : φ.evalList [x₂] = φ.evalList (rSeq i) * φ.evalList [d₀] := by
        rw [← hx₂, Stamp.evalList_append]
      calc
        φ.evalList [x] = φ.evalList [a₀] * φ.evalList [c₀] * φ.evalList [d₀] := hx_eq
        _ = φ.evalList [a₀] * (φ.evalList [pSeq i] * φ.evalList (rSeq i)) * φ.evalList [d₀] := by
          rw [hp_inv i]
        _ = φ.evalList [a₀] * ((φ.evalList [pSeq i] * m ^ ω) * φ.evalList (rSeq i)) *
            φ.evalList [d₀] := by
          rw [← hpow_absorb ω]
        _ = (φ.evalList [a₀] * φ.evalList [pSeq i]) * φ.evalList [e] *
            (φ.evalList (rSeq i) * φ.evalList [d₀]) := by
          rw [hm_pow, he_eq]
          simp [mul_assoc]
        _ = φ.evalList [x₁] * φ.evalList [e] * φ.evalList [x₂] := by
          rw [hx₁', hx₂']
    have hcomm_xy : ∀ (u v : List α) (x y : α),
        φ.evalList [x] * (φ.evalList u * φ.evalList v) * φ.evalList [y] =
          φ.evalList [x] * (φ.evalList v * φ.evalList u) * φ.evalList [y] := by
      intro u v x y
      obtain ⟨x₁, e, x₂, he, hx⟩ := hex_idem x
      obtain ⟨y₁, f, y₂, hf, hy⟩ := hex_idem y
      have hf_eq : φ.evalList [f] * φ.evalList [f] = φ.evalList [f] := hf
      have haux : ∀ w₁ w₂ : List α,
          φ.evalList [x] * (φ.evalList w₁ * φ.evalList w₂) * φ.evalList [y] =
            φ.evalList [x₁] * (φ.evalList [e] * φ.evalList [y₁] * φ.evalList [x₂] *
              (φ.evalList [f] * φ.evalList w₁ * φ.evalList w₂ * φ.evalList [f])) *
              φ.evalList [y₂] := fun w₁ w₂ ↦ by
        have hs₁ := hswap_words [x₂] (w₁ ++ w₂ ++ [y₁]) e f he hf
        have hs₂ := hswap_words (w₁ ++ w₂) [y₁, x₂, f] e f he hf
        have hflat1 : φ.evalList (w₁ ++ w₂ ++ [y₁]) =
            φ.evalList w₁ * φ.evalList w₂ * φ.evalList [y₁] := by
          rw [Stamp.evalList_append, Stamp.evalList_append]
        have hflat2 : φ.evalList (w₁ ++ w₂) = φ.evalList w₁ * φ.evalList w₂ :=
          Stamp.evalList_append φ w₁ w₂
        have hflat3 : φ.evalList [y₁, x₂, f] =
            φ.evalList [y₁] * φ.evalList [x₂] * φ.evalList [f] := by
          have h3 : ([y₁, x₂, f] : List α) = [y₁] ++ [x₂] ++ [f] := rfl
          rw [h3, Stamp.evalList_append, Stamp.evalList_append]
        rw [hflat1] at hs₁
        rw [hflat2, hflat3] at hs₂
        calc
          φ.evalList [x] * (φ.evalList w₁ * φ.evalList w₂) * φ.evalList [y]
              = φ.evalList [x₁] * (φ.evalList [e] * φ.evalList [x₂] *
                  (φ.evalList w₁ * φ.evalList w₂ * φ.evalList [y₁]) * φ.evalList [f]) *
                  φ.evalList [y₂] := by
            rw [hx, hy]
            simp [mul_assoc]
          _ = φ.evalList [x₁] * (φ.evalList [e] *
                (φ.evalList w₁ * φ.evalList w₂ * φ.evalList [y₁]) * φ.evalList [x₂] *
                φ.evalList [f]) * φ.evalList [y₂] := by
            rw [hs₁]
          _ = φ.evalList [x₁] * (φ.evalList [e] *
                (φ.evalList w₁ * φ.evalList w₂) *
                (φ.evalList [y₁] * φ.evalList [x₂] * φ.evalList [f]) *
                φ.evalList [f]) * φ.evalList [y₂] := by
            nth_rw 1 [← hf_eq]
            simp [mul_assoc]
          _ = φ.evalList [x₁] * (φ.evalList [e] *
                (φ.evalList [y₁] * φ.evalList [x₂] * φ.evalList [f]) *
                (φ.evalList w₁ * φ.evalList w₂) *
                φ.evalList [f]) * φ.evalList [y₂] := by
            rw [hs₂]
          _ = φ.evalList [x₁] * (φ.evalList [e] * φ.evalList [y₁] * φ.evalList [x₂] *
                (φ.evalList [f] * φ.evalList w₁ * φ.evalList w₂ * φ.evalList [f])) *
                φ.evalList [y₂] := by
            simp [mul_assoc]
      rw [haux u v, hswap_words u v f f hf hf, ← haux v u]
    have habs_left : ∀ (x : α) (m : M), ∃ x' : α, φ.evalList [x] * m = φ.evalList [x'] := by
      intro x m
      obtain ⟨w, rfl⟩ := φ.surjective m
      have hw : [x] ++ w.toList ≠ [] := List.cons_ne_nil x w.toList
      obtain ⟨x', hx'⟩ := hrep_ne hw
      refine ⟨x', ?_⟩
      rw [← hx', Stamp.evalList_append]
      congr 1
    have habs_right : ∀ (m : M) (y : α), ∃ y' : α, m * φ.evalList [y] = φ.evalList [y'] := by
      intro m y
      obtain ⟨w, rfl⟩ := φ.surjective m
      have hw : w.toList ++ [y] ≠ [] :=
        List.append_ne_nil_of_right_ne_nil w.toList (List.cons_ne_nil y [])
      obtain ⟨y', hy'⟩ := hrep_ne hw
      refine ⟨y', ?_⟩
      rw [← hy', Stamp.evalList_append]
      congr 1
    let c : Con M :=
      { r := fun m₁ m₂ ↦
          ∀ x y : α, φ.evalList [x] * m₁ * φ.evalList [y] = φ.evalList [x] * m₂ * φ.evalList [y]
        iseqv :=
          { refl := fun _ _ _ ↦ rfl
            symm := fun h x y ↦ (h x y).symm
            trans := fun h₁ h₂ x y ↦ (h₁ x y).trans (h₂ x y) }
        mul' := fun {m₁ m₂ n₁ n₂} hm hn x y ↦ by
          obtain ⟨x', hx'⟩ := habs_left x m₁
          obtain ⟨y', hy'⟩ := habs_right n₂ y
          calc
            φ.evalList [x] * (m₁ * n₁) * φ.evalList [y]
                = (φ.evalList [x] * m₁) * n₁ * φ.evalList [y] := by simp [mul_assoc]
            _ = φ.evalList [x'] * n₁ * φ.evalList [y] := by rw [hx']
            _ = φ.evalList [x'] * n₂ * φ.evalList [y] := hn x' y
            _ = φ.evalList [x] * m₁ * (n₂ * φ.evalList [y]) := by
              rw [← hx']
              simp [mul_assoc]
            _ = φ.evalList [x] * m₁ * φ.evalList [y'] := by rw [hy']
            _ = φ.evalList [x] * m₂ * φ.evalList [y'] := hm x y'
            _ = φ.evalList [x] * (m₂ * n₂) * φ.evalList [y] := by
              rw [← hy']
              simp [mul_assoc] }
    have _ : Finite c.Quotient := Finite.of_surjective c.mk' Con.mk'_surjective
    have hcommQ : MonoidVariety.comm.Contains c.Quotient := by
      rw [MonoidVariety.contains_comm_iff]
      intro q₁ q₂
      obtain ⟨m₁, rfl⟩ := Con.mk'_surjective q₁
      obtain ⟨m₂, rfl⟩ := Con.mk'_surjective q₂
      obtain ⟨w₁, rfl⟩ := φ.surjective m₁
      obtain ⟨w₂, rfl⟩ := φ.surjective m₂
      rw [← map_mul c.mk', ← map_mul c.mk']
      exact (Con.eq c).mpr fun x y ↦ hcomm_xy w₁.toList w₂.toList x y
    let μ : Stamp α c.Quotient :=
      { hom := c.mk'.comp φ.hom
        surjective := Con.mk'_surjective.comp φ.surjective }
    refine ⟨c.Quotient, inferInstance, inferInstance, hcommQ, μ, fun u v huv x y hx hy ↦ ?_⟩
    rw [hs1] at hx hy
    rcases List.length_eq_one_iff.mp hx with ⟨ax, rfl⟩
    rcases List.length_eq_one_iff.mp hy with ⟨ay, rfl⟩
    have hc_uv : c (φ.evalList u) (φ.evalList v) := (Con.eq c).mp huv
    simpa only [Stamp.evalList_append] using hc_uv ax ay
  · have hEmpty : IsEmpty α := not_nonempty_iff.mp hα
    let μ_triv : Stamp α Unit := { hom := 1, surjective := fun () ↦ ⟨1, rfl⟩ }
    refine ⟨Unit, inferInstance, inferInstance,
      MonoidVariety.comm.contains_of_subsingleton Unit, μ_triv, fun u v _ x y _ _ ↦ ?_⟩
    have hu : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ hEmpty.false a
    have hv : v = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ hEmpty.false a
    rw [hu, hv]

private lemma single_scan_comm {N : Type*} [CommMonoid N] {n : ℕ} {α : Type*}
    (P : MonoidProgram (Fin n) α N) :
    ∃ h : Fin n → α → N, ∀ w : Fin n → α, P.eval w = ∏ i : Fin n, h i (w i) := by
  classical
  have hlist : ∀ L : List (Instruction (Fin n) α N),
      ∃ h : Fin n → α → N, ∀ w : Fin n → α,
        (L.map (fun I ↦ I.eval w)).prod = ∏ i : Fin n, h i (w i) := by
    intro L
    induction L with
    | nil => exact ⟨fun _ _ ↦ 1, fun _ ↦ by simp⟩
    | cons I L ih =>
      rcases ih with ⟨h', hh'⟩
      refine ⟨fun i a ↦ (if i = I.var then I.select a else 1) * h' i a, fun w ↦ ?_⟩
      rw [List.map_cons, List.prod_cons, hh' w, Finset.prod_mul_distrib]
      congr 1
      simp [Instruction.eval]
  obtain ⟨h, hh⟩ := hlist P.toList
  exact ⟨h, fun w ↦ (MonoidProgram.eval_eq_prod P w).trans (hh w)⟩

private lemma evalList_replicate_idem {α M : Type*} [Monoid M] (φ : Stamp α M) {e : α}
    (he : IsIdempotentElem (φ.evalList [e])) {k : ℕ} (hk : 0 < k) :
    φ.evalList (List.replicate k e) = φ.evalList [e] := by
  induction k with
  | zero => exact absurd rfl (Nat.ne_of_gt hk)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · rfl
    · rw [List.replicate_succ, ← List.singleton_append, Stamp.evalList_append, ih hk']
      exact he

/-- **Lemma 3.14 (`\label{lemma-ECOM}`)**: for every stable stamp `φ : α* → M` whose recognized
languages lie in `P(Com)` (`ProgVariety α MonoidVariety.comm`), and for all `x, y, e, f : α`
with `φ(e)` and `φ(f)` idempotent, `φ(e x y f) = φ(e y x f)` (Section 3.4, p. 13). -/
theorem lemma_ecom {α M : Type} [Monoid M] (φ : Stamp α M) (hstab : φ.IsStable)
    (hW : recognizedLanguages φ.hom ⊆ ProgVariety α MonoidVariety.comm)
    (x y e f : α) (he : IsIdempotentElem (φ.evalList [e]))
    (hf : IsIdempotentElem (φ.evalList [f])) :
    φ.evalList [e, x, y, f] = φ.evalList [e, y, x, f] := by
  classical
  have hcom1 : ∀ (a b e₁ f₁ g₁ : α),
      IsIdempotentElem (φ.evalList [e₁]) →
      IsIdempotentElem (φ.evalList [f₁]) →
      IsIdempotentElem (φ.evalList [g₁]) →
        φ.evalList [e₁, a, f₁, b, g₁] = φ.evalList [e₁, b, f₁, a, g₁] := by
    intro a b e₁ f₁ g₁ he₁ hf₁ hg₁
    let target := φ.evalList [e₁, a, f₁, b, g₁]
    let L_t : _root_.Language α := (φ.hom ∘ FreeMonoid.ofList) ⁻¹' {target}
    have hL : L_t ∈ ProgVariety α MonoidVariety.comm := hW ⟨{target}, rfl⟩
    rcases hL with ⟨N, instMN, instFN, hVN, _, _, hP⟩
    let _ : CommMonoid N :=
      { instMN with mul_comm := (MonoidVariety.contains_comm_iff N).mp hVN }
    let _ : Fintype N := Fintype.ofFinite N
    let K := Fintype.card N * Fintype.card N + 1
    let n := 2 * K + 1
    obtain ⟨P, S, hPS, _⟩ := hP n
    obtain ⟨h, hh⟩ := single_scan_comm P
    have hcard : Fintype.card (N × N) < Fintype.card (Fin K) := by
      simp [K]
    obtain ⟨j₁', j₂', hj_ne, hj_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt
        (fun j : Fin K ↦ (h ⟨2 * j.val + 1, by omega⟩ a, h ⟨2 * j.val + 1, by omega⟩ b)) hcard
    have hval_ne : j₁'.val ≠ j₂'.val := fun hEq ↦ hj_ne (Fin.ext hEq)
    obtain ⟨j₁, j₂, hjlt, hjK, hha, hhb⟩ :
        ∃ (j₁ j₂ : ℕ) (hjlt : j₁ < j₂) (hjK : j₂ < K),
          h ⟨2 * j₁ + 1, by omega⟩ a = h ⟨2 * j₂ + 1, by omega⟩ a ∧
          h ⟨2 * j₁ + 1, by omega⟩ b = h ⟨2 * j₂ + 1, by omega⟩ b := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact ⟨j₁'.val, j₂'.val, hlt, j₂'.isLt, congrArg Prod.fst hj_eq,
          congrArg Prod.snd hj_eq⟩
      · exact ⟨j₂'.val, j₁'.val, hgt, j₁'.isLt, (congrArg Prod.fst hj_eq).symm,
          (congrArg Prod.snd hj_eq).symm⟩
    let p₁ : Fin n := ⟨2 * j₁ + 1, by omega⟩
    let p₂ : Fin n := ⟨2 * j₂ + 1, by omega⟩
    let mkWord : α → α → (Fin n → α) := fun c₁ c₂ i ↦
      if i.val < 2 * j₁ + 1 then e₁
      else if i.val = 2 * j₁ + 1 then c₁
      else if i.val < 2 * j₂ + 1 then f₁
      else if i.val = 2 * j₂ + 1 then c₂
      else g₁
    have hofFn_mk : ∀ c₁ c₂ : α, List.ofFn (mkWord c₁ c₂) =
        List.replicate (2 * j₁ + 1) e₁ ++ [c₁] ++
          List.replicate (2 * j₂ - 2 * j₁ - 1) f₁ ++ [c₂] ++
          List.replicate (n - (2 * j₂ + 2)) g₁ := fun c₁ c₂ ↦ by
      apply List.ext_getElem
      · simp; omega
      · intro i hi₁ hi₂
        rw [List.getElem_ofFn]
        dsimp [mkWord]
        split_ifs with h1 h2 h3 h4
        · rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_replicate]
              omega), List.getElem_replicate]
        · subst h2
          rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_right (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega), List.getElem_replicate]
        · subst h4
          rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_right (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega)]
          simp
        · rw [List.getElem_append_right (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega), List.getElem_replicate]
    have hφ_mk : ∀ c₁ c₂ : α,
        φ.evalList (List.ofFn (mkWord c₁ c₂)) = φ.evalList [e₁, c₁, f₁, c₂, g₁] :=
      fun c₁ c₂ ↦ by
        rw [hofFn_mk c₁ c₂]
        simp only [Stamp.evalList_append]
        rw [evalList_replicate_idem φ he₁ (by omega),
          evalList_replicate_idem φ hf₁ (by omega),
          evalList_replicate_idem φ hg₁ (by omega)]
        have h5 : ([e₁, c₁, f₁, c₂, g₁] : List α) = [e₁] ++ [c₁] ++ [f₁] ++ [c₂] ++ [g₁] := rfl
        rw [h5]
        simp only [Stamp.evalList_append]
    have hprod_eq : (∏ i : Fin n, h i (mkWord b a i)) = ∏ i : Fin n, h i (mkWord a b i) := by
      let σ : Fin n ≃ Fin n := Equiv.swap p₁ p₂
      rw [← Equiv.prod_comp σ (fun i ↦ h i (mkWord a b i))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi1 : i = p₁
      · subst hi1
        rw [Equiv.swap_apply_left]
        have hm1 : mkWord b a p₁ = b := by dsimp [mkWord, p₁]; split_ifs <;> first | rfl | omega
        have hm2 : mkWord a b p₂ = b := by dsimp [mkWord, p₂]; split_ifs <;> first | rfl | omega
        rw [hm1, hm2]
        exact hhb
      · by_cases hi2 : i = p₂
        · subst hi2
          rw [Equiv.swap_apply_right]
          have hm1 : mkWord b a p₂ = a := by dsimp [mkWord, p₂]; split_ifs <;> first | rfl | omega
          have hm2 : mkWord a b p₁ = a := by dsimp [mkWord, p₁]; split_ifs <;> first | rfl | omega
          rw [hm1, hm2]
          exact hha.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          have hval1 : i.val ≠ 2 * j₁ + 1 := fun hEq ↦ hi1 (Fin.ext hEq)
          have hval2 : i.val ≠ 2 * j₂ + 1 := fun hEq ↦ hi2 (Fin.ext hEq)
          have hm : mkWord b a i = mkWord a b i := by
            dsimp [mkWord]
            simp [hval1, hval2]
          rw [hm]
    have hw1_mem : List.ofFn (mkWord a b) ∈ L_t := by
      change φ.evalList (List.ofFn (mkWord a b)) = target
      rw [hφ_mk a b]
    have hS1 : P.eval (mkWord a b) ∈ S := by
      rw [← hPS (mkWord a b), Language.slice_eq_true_iff]
      exact hw1_mem
    have hS2 : P.eval (mkWord b a) ∈ S := by
      rw [hh (mkWord b a), hprod_eq, ← hh (mkWord a b)]
      exact hS1
    have hw2_mem : φ.evalList (List.ofFn (mkWord b a)) = target := by
      have hm := (hPS (mkWord b a)).mpr hS2
      rw [Language.slice_eq_true_iff] at hm
      exact hm
    rw [hφ_mk b a] at hw2_mem
    exact hw2_mem.symm
  have hcom2 : ∀ (e₁ f₁ : α),
      IsIdempotentElem (φ.evalList [e₁]) →
      IsIdempotentElem (φ.evalList [f₁]) →
        φ.evalList [e₁] * φ.evalList [f₁] * φ.evalList [e₁] * φ.evalList [f₁] =
          φ.evalList [e₁] * φ.evalList [f₁] := by
    intro e₁ f₁ he₁ hf₁
    have h1 := hcom1 f₁ e₁ e₁ f₁ f₁ he₁ hf₁ hf₁
    have hl : ([e₁, f₁, f₁, e₁, f₁] : List α) = [e₁] ++ [f₁] ++ [f₁] ++ [e₁] ++ [f₁] := rfl
    have hr : ([e₁, e₁, f₁, f₁, f₁] : List α) = [e₁] ++ [e₁] ++ [f₁] ++ [f₁] ++ [f₁] := rfl
    rw [hl, hr] at h1
    simp only [Stamp.evalList_append] at h1
    have he₁' : φ.evalList [e₁] * φ.evalList [e₁] = φ.evalList [e₁] := he₁
    have hf₁' : φ.evalList [f₁] * φ.evalList [f₁] = φ.evalList [f₁] := hf₁
    calc
      φ.evalList [e₁] * φ.evalList [f₁] * φ.evalList [e₁] * φ.evalList [f₁]
          = φ.evalList [e₁] * (φ.evalList [f₁] * φ.evalList [f₁]) *
              φ.evalList [e₁] * φ.evalList [f₁] := by rw [hf₁']
      _ = φ.evalList [e₁] * φ.evalList [f₁] * φ.evalList [f₁] *
            φ.evalList [e₁] * φ.evalList [f₁] := by simp [mul_assoc]
      _ = φ.evalList [e₁] * φ.evalList [e₁] * φ.evalList [f₁] *
            φ.evalList [f₁] * φ.evalList [f₁] := h1
      _ = φ.evalList [e₁] * φ.evalList [f₁] := by
        rw [he₁', mul_assoc (φ.evalList [e₁]), hf₁', mul_assoc (φ.evalList [e₁]), hf₁']
  have hcom3 : ∀ (a b e₁ f₁ : α),
      IsIdempotentElem (φ.evalList [e₁]) →
      IsIdempotentElem (φ.evalList [f₁]) →
        φ.evalList [e₁, a, b, f₁] = φ.evalList [e₁, b, e₁, f₁, a, f₁] := by
    intro a b e₁ f₁ he₁ hf₁
    let target := φ.evalList [e₁, a, b, f₁]
    let L_t : _root_.Language α := (φ.hom ∘ FreeMonoid.ofList) ⁻¹' {target}
    have hL : L_t ∈ ProgVariety α MonoidVariety.comm := hW ⟨{target}, rfl⟩
    rcases hL with ⟨N, instMN, instFN, hVN, _, _, hP⟩
    let _ : CommMonoid N :=
      { instMN with mul_comm := (MonoidVariety.contains_comm_iff N).mp hVN }
    let _ : Fintype N := Fintype.ofFinite N
    let Q := (N × N) × (N × N)
    let K := Fintype.card Q * 2 + 1
    let n := 4 * K
    obtain ⟨P, S, hPS, _⟩ := hP n
    obtain ⟨h, hh⟩ := single_scan_comm P
    let Δ : Fin K → Q := fun j ↦
      ((h ⟨4 * j.val + 1, by omega⟩ a, h ⟨4 * j.val + 1, by omega⟩ f₁),
       (h ⟨4 * j.val + 2, by omega⟩ b, h ⟨4 * j.val + 2, by omega⟩ e₁))
    let g₂ : Fin K → Q × Bool :=
      fun j ↦ (Δ j, decide (∃ i : Fin K, i < j ∧ Δ i = Δ j))
    have hcard_mul : Fintype.card (Q × Bool) < Fintype.card (Fin K) := by
      simp [K]
    obtain ⟨u_a, u_b, hu_ne, hu_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g₂ hcard_mul
    obtain ⟨u₂, u₃, hu₂₃_fin, hg₂₃⟩ :
        ∃ u₂ u₃ : Fin K, u₂ < u₃ ∧ g₂ u₂ = g₂ u₃ := by
      rcases lt_or_gt_of_ne hu_ne with hlt | hgt
      · exact ⟨u_a, u_b, hlt, hu_eq⟩
      · exact ⟨u_b, u_a, hgt, hu_eq.symm⟩
    have hΔ₂₃ : Δ u₂ = Δ u₃ := congrArg Prod.fst hg₂₃
    have hbool₃ : decide (∃ i : Fin K, i < u₃ ∧ Δ i = Δ u₃) = true :=
      decide_eq_true ⟨u₂, hu₂₃_fin, hΔ₂₃⟩
    have hbool₂ : decide (∃ i : Fin K, i < u₂ ∧ Δ i = Δ u₂) = true :=
      (congrArg Prod.snd hg₂₃).trans hbool₃
    obtain ⟨u₁, hu₁₂_fin, hΔ₁₂⟩ := of_decide_eq_true hbool₂
    have hu₁₂ : u₁.val < u₂.val := Fin.lt_def.mp hu₁₂_fin
    have hu₂₃ : u₂.val < u₃.val := Fin.lt_def.mp hu₂₃_fin
    let j₁ := u₁.val
    let j₂ := u₂.val
    let j₃ := u₃.val
    have hj₃K : j₃ < K := u₃.isLt
    let b₁_idx : Fin n := ⟨4 * j₁ + 2, by omega⟩
    let a₂_idx : Fin n := ⟨4 * j₂ + 1, by omega⟩
    let b₂_idx : Fin n := ⟨4 * j₂ + 2, by omega⟩
    let a₃_idx : Fin n := ⟨4 * j₃ + 1, by omega⟩
    have ha₂₃_a : h a₂_idx a = h a₃_idx a := congrArg (fun p ↦ p.1.1) hΔ₂₃
    have ha₂₃_f : h a₂_idx f₁ = h a₃_idx f₁ := congrArg (fun p ↦ p.1.2) hΔ₂₃
    have hb₁₂_b : h b₁_idx b = h b₂_idx b := congrArg (fun p ↦ p.2.1) hΔ₁₂
    have hb₁₂_e : h b₁_idx e₁ = h b₂_idx e₁ := congrArg (fun p ↦ p.2.2) hΔ₁₂
    let w₁ : Fin n → α := fun i ↦
      if i.val < 4 * j₂ + 1 then e₁
      else if i.val = 4 * j₂ + 1 then a
      else if i.val = 4 * j₂ + 2 then b
      else f₁
    let w₂ : Fin n → α := fun i ↦
      if i.val = 4 * j₁ + 2 then b
      else if i.val < 4 * j₂ + 1 then e₁
      else if i.val = 4 * j₂ + 1 then f₁
      else if i.val = 4 * j₂ + 2 then e₁
      else if i.val = 4 * j₃ + 1 then a
      else f₁
    have hw₁_list : List.ofFn w₁ =
        List.replicate (4 * j₂ + 1) e₁ ++ [a] ++ [b] ++
          List.replicate (n - (4 * j₂ + 3)) f₁ := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi₁ hi₂
        rw [List.getElem_ofFn]
        dsimp [w₁]
        split_ifs with h1 h2 h3
        · rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_replicate]
              omega), List.getElem_replicate]
        · subst h2
          rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_right (by simp)]
          simp
        · subst h3
          rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_right (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega)]
          simp
        · rw [List.getElem_append_right (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega), List.getElem_replicate]
    have hw₂_list : List.ofFn w₂ =
        List.replicate (4 * j₁ + 2) e₁ ++ [b] ++
          List.replicate (4 * j₂ - 4 * j₁ - 2) e₁ ++ [f₁] ++ [e₁] ++
          List.replicate (4 * j₃ - 4 * j₂ - 2) f₁ ++ [a] ++
          List.replicate (n - (4 * j₃ + 2)) f₁ := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi₁ hi₂
        rw [List.getElem_ofFn]
        dsimp [w₂]
        by_cases hc1 : i < 4 * j₁ + 2
        · have : i ≠ 4 * j₁ + 2 := by omega
          have : i < 4 * j₂ + 1 := by omega
          simp only [*, ↓reduceIte]
          rw [List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate, List.length_singleton]
                omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, List.length_singleton]
              omega),
            List.getElem_append_left (by
              simp only [List.length_replicate]
              omega), List.getElem_replicate]
        · by_cases hc2 : i = 4 * j₁ + 2
          · subst hc2
            simp only [↓reduceIte]
            rw [List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate, List.length_singleton]
                omega),
              List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate, List.length_singleton]
                omega),
              List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate, List.length_singleton]
                omega),
              List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate, List.length_singleton]
                omega),
              List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate, List.length_singleton]
                omega),
              List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate, List.length_singleton]
                omega),
              List.getElem_append_right (by simp)]
            simp
          · by_cases hc3 : i < 4 * j₂ + 1
            · simp only [hc2, hc3, ↓reduceIte]
              rw [List.getElem_append_left (by
                  simp only [List.length_append, List.length_replicate, List.length_singleton]
                  omega),
                List.getElem_append_left (by
                  simp only [List.length_append, List.length_replicate, List.length_singleton]
                  omega),
                List.getElem_append_left (by
                  simp only [List.length_append, List.length_replicate, List.length_singleton]
                  omega),
                List.getElem_append_left (by
                  simp only [List.length_append, List.length_replicate, List.length_singleton]
                  omega),
                List.getElem_append_left (by
                  simp only [List.length_append, List.length_replicate, List.length_singleton]
                  omega),
                List.getElem_append_right (by
                  simp only [List.length_append, List.length_replicate, List.length_singleton]
                  omega), List.getElem_replicate]
            · by_cases hc4 : i = 4 * j₂ + 1
              · subst hc4
                split_ifs <;> try omega
                rw [List.getElem_append_left (by
                    simp only [List.length_append, List.length_replicate, List.length_singleton]
                    omega),
                  List.getElem_append_left (by
                    simp only [List.length_append, List.length_replicate, List.length_singleton]
                    omega),
                  List.getElem_append_left (by
                    simp only [List.length_append, List.length_replicate, List.length_singleton]
                    omega),
                  List.getElem_append_left (by
                    simp only [List.length_append, List.length_replicate, List.length_singleton]
                    omega),
                  List.getElem_append_right (by
                    simp only [List.length_append, List.length_replicate, List.length_singleton]
                    omega)]
                simp
              · by_cases hc5 : i = 4 * j₂ + 2
                · subst hc5
                  split_ifs <;> try omega
                  rw [List.getElem_append_left (by
                      simp only [List.length_append, List.length_replicate, List.length_singleton]
                      omega),
                    List.getElem_append_left (by
                      simp only [List.length_append, List.length_replicate, List.length_singleton]
                      omega),
                    List.getElem_append_left (by
                      simp only [List.length_append, List.length_replicate, List.length_singleton]
                      omega),
                    List.getElem_append_right (by
                      simp only [List.length_append, List.length_replicate, List.length_singleton]
                      omega)]
                  simp
                · by_cases hc6 : i < 4 * j₃ + 1
                  · split_ifs <;> try omega
                    rw [List.getElem_append_left (by
                        simp only [List.length_append, List.length_replicate, List.length_singleton]
                        omega),
                      List.getElem_append_left (by
                        simp only [List.length_append, List.length_replicate, List.length_singleton]
                        omega),
                      List.getElem_append_right (by
                        simp only [List.length_append, List.length_replicate, List.length_singleton]
                        omega),
                      List.getElem_replicate]
                  · by_cases hc7 : i = 4 * j₃ + 1
                    · subst hc7
                      split_ifs <;> try omega
                      rw [List.getElem_append_left (by
                          simp only [List.length_append, List.length_replicate,
                            List.length_singleton]
                          omega),
                        List.getElem_append_right (by
                          simp only [List.length_append, List.length_replicate,
                            List.length_singleton]
                          omega)]
                      simp
                    · split_ifs
                      rw [List.getElem_append_right (by
                          simp only [List.length_append, List.length_replicate,
                            List.length_singleton]
                          omega),
                        List.getElem_replicate]
    have hprod_eq : (∏ i : Fin n, h i (w₂ i)) = ∏ i : Fin n, h i (w₁ i) := by
      let σ : Fin n ≃ Fin n := (Equiv.swap b₁_idx b₂_idx).trans (Equiv.swap a₂_idx a₃_idx)
      have hb₁_ne_a₂ : b₁_idx ≠ a₂_idx := fun hEq ↦ by
        have := congrArg Fin.val hEq; dsimp [b₁_idx, a₂_idx] at this; omega
      have hb₁_ne_a₃ : b₁_idx ≠ a₃_idx := fun hEq ↦ by
        have := congrArg Fin.val hEq; dsimp [b₁_idx, a₃_idx] at this; omega
      have hb₂_ne_a₂ : b₂_idx ≠ a₂_idx := fun hEq ↦ by
        have := congrArg Fin.val hEq; dsimp [b₂_idx, a₂_idx] at this; omega
      have hb₂_ne_a₃ : b₂_idx ≠ a₃_idx := fun hEq ↦ by
        have := congrArg Fin.val hEq; dsimp [b₂_idx, a₃_idx] at this; omega
      rw [← Equiv.prod_comp σ (fun i ↦ h i (w₁ i))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi_b₁ : i = b₁_idx
      · subst hi_b₁
        have hσ : σ b₁_idx = b₂_idx := by
          dsimp [σ]
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb₂_ne_a₂ hb₂_ne_a₃]
        rw [hσ]
        have hw₂_v : w₂ b₁_idx = b := by dsimp [w₂, b₁_idx]; split_ifs <;> first | rfl | omega
        have hw₁_v : w₁ b₂_idx = b := by dsimp [w₁, b₂_idx]; split_ifs <;> first | rfl | omega
        rw [hw₂_v, hw₁_v, hb₁₂_b]
      · by_cases hi_b₂ : i = b₂_idx
        · subst hi_b₂
          have hσ : σ b₂_idx = b₁_idx := by
            dsimp [σ]
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb₁_ne_a₂ hb₁_ne_a₃]
          rw [hσ]
          have hw₂_v : w₂ b₂_idx = e₁ := by dsimp [w₂, b₂_idx]; split_ifs <;> first | rfl | omega
          have hw₁_v : w₁ b₁_idx = e₁ := by dsimp [w₁, b₁_idx]; split_ifs <;> first | rfl | omega
          rw [hw₂_v, hw₁_v, hb₁₂_e.symm]
        · by_cases hi_a₂ : i = a₂_idx
          · subst hi_a₂
            have hσ : σ a₂_idx = a₃_idx := by
              dsimp [σ]
              rw [Equiv.swap_apply_of_ne_of_ne hb₁_ne_a₂.symm hb₂_ne_a₂.symm,
                Equiv.swap_apply_left]
            rw [hσ]
            have hw₂_v : w₂ a₂_idx = f₁ := by dsimp [w₂, a₂_idx]; split_ifs <;> first | rfl | omega
            have hw₁_v : w₁ a₃_idx = f₁ := by dsimp [w₁, a₃_idx]; split_ifs <;> first | rfl | omega
            rw [hw₂_v, hw₁_v, ha₂₃_f]
          · by_cases hi_a₃ : i = a₃_idx
            · subst hi_a₃
              have hσ : σ a₃_idx = a₂_idx := by
                dsimp [σ]
                rw [Equiv.swap_apply_of_ne_of_ne hb₁_ne_a₃.symm hb₂_ne_a₃.symm,
                  Equiv.swap_apply_right]
              rw [hσ]
              have hw₂_v : w₂ a₃_idx = a := by dsimp [w₂, a₃_idx]; split_ifs <;> first | rfl | omega
              have hw₁_v : w₁ a₂_idx = a := by dsimp [w₁, a₂_idx]; split_ifs <;> first | rfl | omega
              rw [hw₂_v, hw₁_v, ha₂₃_a.symm]
            · have hσ : σ i = i := by
                dsimp [σ]
                rw [Equiv.swap_apply_of_ne_of_ne hi_b₁ hi_b₂,
                  Equiv.swap_apply_of_ne_of_ne hi_a₂ hi_a₃]
              rw [hσ]
              have hvb₁ : i.val ≠ 4 * j₁ + 2 := fun hEq ↦ hi_b₁ (Fin.ext hEq)
              have hva₂ : i.val ≠ 4 * j₂ + 1 := fun hEq ↦ hi_a₂ (Fin.ext hEq)
              have hvb₂ : i.val ≠ 4 * j₂ + 2 := fun hEq ↦ hi_b₂ (Fin.ext hEq)
              have hva₃ : i.val ≠ 4 * j₃ + 1 := fun hEq ↦ hi_a₃ (Fin.ext hEq)
              have hw_eq : w₂ i = w₁ i := by
                dsimp [w₁, w₂]
                simp [hvb₁, hva₂, hvb₂, hva₃]
              rw [hw_eq]
    have hw₁_eval : φ.evalList (List.ofFn w₁) = target := by
      rw [hw₁_list]
      simp only [Stamp.evalList_append]
      rw [evalList_replicate_idem φ he₁ (by omega),
        evalList_replicate_idem φ hf₁ (by omega)]
      have h4 : ([e₁, a, b, f₁] : List α) = [e₁] ++ [a] ++ [b] ++ [f₁] := rfl
      dsimp [target]
      rw [h4]
      simp only [Stamp.evalList_append]
    have hw₁_mem : List.ofFn w₁ ∈ L_t := hw₁_eval
    have hS1 : P.eval w₁ ∈ S := by
      rw [← hPS w₁, Language.slice_eq_true_iff]
      exact hw₁_mem
    have hS2 : P.eval w₂ ∈ S := by
      rw [hh w₂, hprod_eq, ← hh w₁]
      exact hS1
    have hw₂_eval : φ.evalList (List.ofFn w₂) = target := by
      have hm := (hPS w₂).mpr hS2
      rw [Language.slice_eq_true_iff] at hm
      exact hm
    rw [hw₂_list] at hw₂_eval
    simp only [Stamp.evalList_append] at hw₂_eval
    rw [evalList_replicate_idem φ he₁ (by omega),
      evalList_replicate_idem φ he₁ (by omega),
      evalList_replicate_idem φ hf₁ (by omega),
      evalList_replicate_idem φ hf₁ (by omega)] at hw₂_eval
    have h6 : ([e₁, b, e₁, f₁, a, f₁] : List α) =
        [e₁] ++ [b] ++ [e₁] ++ [f₁] ++ [a] ++ [f₁] := rfl
    change target = φ.evalList [e₁, b, e₁, f₁, a, f₁]
    rw [← hw₂_eval, h6]
    simp only [Stamp.evalList_append]
    have hc2 := hcom2 e₁ f₁ he₁ hf₁
    calc
      φ.evalList [e₁] * φ.evalList [b] * φ.evalList [e₁] * φ.evalList [f₁] *
          φ.evalList [e₁] * φ.evalList [f₁] * φ.evalList [a] * φ.evalList [f₁]
          = φ.evalList [e₁] * φ.evalList [b] *
              (φ.evalList [e₁] * φ.evalList [f₁] * φ.evalList [e₁] * φ.evalList [f₁]) *
              φ.evalList [a] * φ.evalList [f₁] := by simp [mul_assoc]
      _ = φ.evalList [e₁] * φ.evalList [b] * (φ.evalList [e₁] * φ.evalList [f₁]) *
            φ.evalList [a] * φ.evalList [f₁] := by rw [hc2]
      _ = φ.evalList [e₁] * φ.evalList [b] * φ.evalList [e₁] * φ.evalList [f₁] *
            φ.evalList [a] * φ.evalList [f₁] := by simp [mul_assoc]
  have hef_idem : IsIdempotentElem (φ.evalList [e, f]) := by
    change φ.evalList [e, f] * φ.evalList [e, f] = φ.evalList [e, f]
    have h2 : ([e, f] : List α) = [e] ++ [f] := rfl
    rw [h2, Stamp.evalList_append]
    simpa [mul_assoc] using hcom2 e f he hf
  have hmem_ef : φ.evalList [e, f] ∈ φ.imageLength 2 := ⟨[e, f], rfl, rfl⟩
  rw [hstab] at hmem_ef
  rcases hmem_ef with ⟨wg, hwg1, hg_eq⟩
  rcases List.length_eq_one_iff.mp hwg1 with ⟨g, rfl⟩
  have hg_idem : IsIdempotentElem (φ.evalList [g]) := by
    rw [hg_eq]
    exact hef_idem
  have h_ef : φ.evalList [e] * φ.evalList [f] = φ.evalList [g] := by
    rw [hg_eq, show ([e, f] : List α) = [e] ++ [f] from rfl, Stamp.evalList_append]
  have h6a : ∀ c₁ c₂ : α,
      φ.evalList [e, c₁, e, f, c₂, f] = φ.evalList [e, c₁, g, c₂, f] := fun c₁ c₂ ↦ by
    have hl : ([e, c₁, e, f, c₂, f] : List α) = [e] ++ [c₁] ++ [e] ++ [f] ++ [c₂] ++ [f] := rfl
    have hr : ([e, c₁, g, c₂, f] : List α) = [e] ++ [c₁] ++ [g] ++ [c₂] ++ [f] := rfl
    rw [hl, hr]
    simp only [Stamp.evalList_append]
    calc
      φ.evalList [e] * φ.evalList [c₁] * φ.evalList [e] * φ.evalList [f] *
          φ.evalList [c₂] * φ.evalList [f]
          = φ.evalList [e] * φ.evalList [c₁] * (φ.evalList [e] * φ.evalList [f]) *
              φ.evalList [c₂] * φ.evalList [f] := by simp [mul_assoc]
      _ = φ.evalList [e] * φ.evalList [c₁] * φ.evalList [g] *
            φ.evalList [c₂] * φ.evalList [f] := by rw [h_ef]
  calc
    φ.evalList [e, x, y, f] = φ.evalList [e, y, e, f, x, f] := hcom3 x y e f he hf
    _ = φ.evalList [e, y, g, x, f] := h6a y x
    _ = φ.evalList [e, x, g, y, f] := (hcom1 x y e g f he hg_idem hf).symm
    _ = φ.evalList [e, x, e, f, y, f] := (h6a x y).symm
    _ = φ.evalList [e, y, x, f] := (hcom3 y x e f he hf).symm

/-- The variety `Com` (`MonoidVariety.comm`) of finite commutative monoids is **tame**
(Section 3.4, p. 12, combining Lemmas 3.13 and 3.14). -/
theorem isTame_comm : IsTame MonoidVariety.comm := fun _ _ _ _ _ _ φ hstab hW ↦
  isEssentially_comm_of_idempotent_swap φ hstab fun x y e f he hf ↦
    lemma_ecom φ hstab hW x y e f he hf

end Papers.arxiv_2101_07495

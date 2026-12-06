module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12879.RingBlowupLayout

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Properties of the Chimney Grid Layout (Lemma 9)

This module proves the structural invariants of the direction-free chimney grid layout from
`RingBlowupLayout.lean`: even internal path lengths, global waypoint uniqueness
(`rbAllInternals_nodup`), lookup correctness (`rbFindVert_eq_of_getElem`), and the canonical
subdivision bijection `rbVertEquiv` identifying `rbSubEdges` with the odd-path subdivision graph
`rbSubdivGraph`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph

/-! ### 3. Structural Properties: Even Lengths, Uniqueness (`Nodup`), and Subdivision Bijection -/

section LayoutStructure

theorem rbLegChimneyBlock_length (m c xPrev f : ℕ) :
    (rbLegChimneyBlock m c xPrev f).length = 6 + 4 * (m - 1 - f) := by
  simp only [rbLegChimneyBlock_eq]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  omega

theorem rbLegChimneyBlock_length_even (m c xPrev f : ℕ) :
    Even (rbLegChimneyBlock m c xPrev f).length := by
  rw [rbLegChimneyBlock_length]
  exact ⟨3 + 2 * (m - 1 - f), by omega⟩

theorem rbLegUpPts_length_even (E : List (ℕ × ℕ)) (c r' : ℕ) :
    Even (rbLegUpPts E c r').length := by
  simp only [rbLegUpPts_eq]
  have hflat : Even (((List.range (rbLegChimneys E c r').length).flatMap fun i ↦
      let f := (rbLegChimneys E c r').getD i 0
      let xPrev :=
        if i == 0 then rbXStart E.length c
        else rbXBase E.length c ((rbLegChimneys E c r').getD (i - 1) 0) + 64
      rbLegChimneyBlock E.length c xPrev f).length) := by
    rw [List.length_flatMap]
    have hsum : ∀ (l : List ℕ) (g : ℕ → ℕ), (∀ x ∈ l, Even (g x)) → Even (l.map g).sum := by
      intro l g hg
      induction l with
      | nil => exact ⟨0, rfl⟩
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (hg a (List.mem_cons_self ..)).add
          (ih fun x hx ↦ hg x (List.mem_cons_of_mem a hx))
    exact hsum _ _ fun _ _ ↦ rbLegChimneyBlock_length_even ..
  obtain ⟨k, hk⟩ := hflat
  refine ⟨k + 1, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hk]
  omega

theorem rbBarCrossBlock_length (m c f g : ℕ) :
    (rbBarCrossBlock m c f g).length = 8 := rfl

theorem rbBarDetourBlock_length (m c g : ℕ) :
    (rbBarDetourBlock m c g).length = 4 + 4 * (m - 1 - g) := by
  simp only [rbBarDetourBlock_eq]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  omega

theorem rbBarMidPts_length_even (n : ℕ) (E : List (ℕ × ℕ)) (g : ℕ) :
    Even (rbBarMidPts n E g).length := by
  simp only [rbBarMidPts_eq]
  rw [List.length_flatMap]
  have hsum : ∀ (l : List ℕ) (h : ℕ → ℕ), (∀ x ∈ l, Even (h x)) → Even (l.map h).sum := by
    intro l h hh
    induction l with
    | nil => exact ⟨0, rfl⟩
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hh a (List.mem_cons_self ..)).add (ih fun x hx ↦ hh x (List.mem_cons_of_mem a hx))
  refine hsum _ _ fun c _ ↦ ?_
  rw [List.length_append]
  refine Even.add ?_ ?_
  · rw [List.length_flatMap]
    exact hsum _ _ fun f _ ↦ ⟨4, rfl⟩
  · split_ifs
    · rw [rbBarDetourBlock_length]; exact ⟨2 + 2 * (E.length - 1 - g), by omega⟩
    · exact ⟨0, rfl⟩

theorem rbEdgeInternals_length_even (n : ℕ) (E : List (ℕ × ℕ)) (r : ℕ) :
    Even (rbEdgeInternals n E r).length := by
  simp only [rbEdgeInternals_eq]
  simp only [List.length_append, List.length_reverse]
  exact ((rbLegUpPts_length_even ..).add (rbBarMidPts_length_even ..)).add
    (rbLegUpPts_length_even ..)

theorem rbEdgeInternals_two_mul_half (n : ℕ) (E : List (ℕ × ℕ)) (r : ℕ) :
    2 * ((rbEdgeInternals n E r).length / 2) = (rbEdgeInternals n E r).length := by
  obtain ⟨k, hk⟩ := rbEdgeInternals_length_even n E r
  omega

theorem rbColL_lt_rbColR (A : UnweightedGraph) {r : ℕ} (hr : r < (edgeListRaw A).length) :
    rbColL (edgeListRaw A) r < rbColR (edgeListRaw A) r := by
  simp only [rbColL_eq, rbColR_eq]
  have hmem : (edgeListRaw A)[r]'hr ∈ edgeListRaw A := List.getElem_mem hr
  have hlt := ((mem_edgeListRaw_iff A _).mp hmem).2.2.1
  rw [List.getD_eq_getElem _ _ hr]
  have hm : 0 < (edgeListRaw A).length := by omega
  nlinarith

theorem rbColL_lt_bound (A : UnweightedGraph) {r : ℕ} (hr : r < (edgeListRaw A).length) :
    rbColL (edgeListRaw A) r < 2 * (edgeListRaw A).length * A.length := by
  simp only [rbColL_eq]
  have hmem : (edgeListRaw A)[r]'hr ∈ edgeListRaw A := List.getElem_mem hr
  have hu := ((mem_edgeListRaw_iff A _).mp hmem).1
  rw [List.getD_eq_getElem _ _ hr]
  nlinarith

theorem rbColR_lt_bound (A : UnweightedGraph) {r : ℕ} (hr : r < (edgeListRaw A).length) :
    rbColR (edgeListRaw A) r < 2 * (edgeListRaw A).length * A.length := by
  simp only [rbColR_eq]
  have hmem : (edgeListRaw A)[r]'hr ∈ edgeListRaw A := List.getElem_mem hr
  have hv := ((mem_edgeListRaw_iff A _).mp hmem).2.1
  rw [List.getD_eq_getElem _ _ hr]
  nlinarith

theorem rbColL_mod (E : List (ℕ × ℕ)) {r : ℕ} (hr : r < E.length) :
    rbColL E r % E.length = r := by
  simp only [rbColL_eq]
  have h1 : 2 * E.length * (E.getD r (0, 0)).1 + E.length + r =
      E.length * (2 * (E.getD r (0, 0)).1 + 1) + r := by ring
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem rbColR_mod (E : List (ℕ × ℕ)) {r : ℕ} (hr : r < E.length) :
    rbColR E r % E.length = r := by
  simp only [rbColR_eq]
  have h1 : 2 * E.length * (E.getD r (0, 0)).2 + r =
      E.length * (2 * (E.getD r (0, 0)).2) + r := by ring
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem rbIsActiveLeg_iff (A : UnweightedGraph) (c : ℕ) :
    rbIsActiveLeg (edgeListRaw A) c = true ↔
      ∃ r, ∃ _ : r < (edgeListRaw A).length,
        c = rbColL (edgeListRaw A) r ∨ c = rbColR (edgeListRaw A) r := by
  simp only [rbIsActiveLeg_eq]
  set E := edgeListRaw A
  set m := E.length
  by_cases hm : m = 0
  · simp [hm]
  · simp only [beq_iff_eq, hm, ↓reduceIte, Bool.or_eq_true]
    constructor
    · intro h
      exact ⟨c % m, Nat.mod_lt c (by omega), h⟩
    · rintro ⟨r, hr, rfl | rfl⟩
      · left; rw [rbColL_mod E hr]
      · right; rw [rbColR_mod E hr]

theorem rbColL_ne_rbColR (E : List (ℕ × ℕ)) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < E.length) (hr₂ : r₂ < E.length) :
    rbColL E r₁ ≠ rbColR E r₂ := by
  intro heq
  have hmod : r₁ = r₂ := by
    have := congrArg (· % E.length) heq
    rwa [rbColL_mod E hr₁, rbColR_mod E hr₂] at this
  subst hmod
  simp only [rbColL_eq, rbColR_eq] at heq
  have hm : 0 < E.length := by omega
  have hdiv : (2 * E.length * (E.getD r₁ (0, 0)).1 + E.length + r₁) / E.length =
      (2 * E.length * (E.getD r₁ (0, 0)).2 + r₁) / E.length := congrArg (· / E.length) heq
  have hL : 2 * E.length * (E.getD r₁ (0, 0)).1 + E.length + r₁ =
      E.length * (2 * (E.getD r₁ (0, 0)).1 + 1) + r₁ := by ring
  have hR : 2 * E.length * (E.getD r₁ (0, 0)).2 + r₁ =
      E.length * (2 * (E.getD r₁ (0, 0)).2) + r₁ := by ring
  rw [hL, hR, Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr₁] at hdiv
  omega

/-- Every active chimney `(c, f)` in `rbLegChimneys E c r'` satisfies `f < r'` and
`rbColL E f < c < rbColR E f`. -/
theorem mem_rbLegChimneys_iff (E : List (ℕ × ℕ)) (c r' f : ℕ) :
    f ∈ rbLegChimneys E c r' ↔ f < r' ∧ rbColL E f < c ∧ c < rbColR E f := by
  simp only [rbLegChimneys_eq]
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]

theorem rbLegChimneys_nodup (E : List (ℕ × ℕ)) (c r' : ℕ) :
    (rbLegChimneys E c r').Nodup :=
  List.nodup_range.filter _

theorem rbLegChimneys_pairwise_lt (E : List (ℕ × ℕ)) (c r' : ℕ) :
    (rbLegChimneys E c r').Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

/-- Coordinate decoder: recovers strip `c = x / rbWidth m` for every point `x` in strip `c`. -/
theorem rbStrip_div {m c off : ℕ} (hoff : off < rbWidth m) :
    (c * rbWidth m + off) / rbWidth m = c := by
  have hW : 0 < rbWidth m := by simp only [rbWidth_eq]; omega
  rw [Nat.mul_comm c (rbWidth m), Nat.mul_add_div hW, Nat.div_eq_of_lt hoff, add_zero]

theorem rbStrip_mod {m c off : ℕ} (hoff : off < rbWidth m) :
    (c * rbWidth m + off) % rbWidth m = off := by
  rw [Nat.mul_comm c (rbWidth m), Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]

/-- Helper for showing `List.Nodup` of a `flatMap` via a discriminating tag function. -/
private theorem nodup_flatMap_of_key {α β κ : Type*} {l : List α} {f : α → List β}
    (key : β → κ) {key_of : α → κ} (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hkey : ∀ a ∈ l, ∀ b ∈ f a, key b = key_of a)
    (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, key_of a₁ = key_of a₂ → a₁ = a₂) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  refine hl.imp_of_mem fun {a₁ a₂} h1 h2 hne ↦ ?_
  change List.Disjoint (f a₁) (f a₂)
  rw [List.disjoint_left]
  intro b hb1 hb2
  have hk1 := hkey a₁ h1 b hb1
  have hk2 := hkey a₂ h2 b hb2
  exact hne (hinj a₁ h1 a₂ h2 (hk1.symm.trans hk2))

/-- Canonical strip & remainder invariants for `rbLegChimneyBlock`. -/
theorem mem_rbLegChimneyBlock_spec {m c xPrev f : ℕ} (hf : f < m)
    (hxPrev : xPrev = rbXStart m c ∨ ∃ f' < f, xPrev = rbXBase m c f' + 64)
    {t : RBTag} (ht : t ∈ rbLegChimneyBlock m c xPrev f) :
    t.1.1 / rbWidth m = c ∧
    ((t.1.1 % rbWidth m + 4) % 100 ∈ ({14, 20, 52, 68} : Set ℕ) ∧ t.2 = false ∨
     (t.1.1 % rbWidth m + 4) % 100 ∈ ({12, 44} : Set ℕ) ∧ t.1.2 = 0 ∧ t.2 = true) ∧
    (t.1.2 = 0 ∨ 80 ≤ t.1.2) := by
  simp only [rbLegChimneyBlock_eq] at ht
  have hW : rbWidth m = 100 * (m + 1) := rfl
  have hxb_off : ∀ dx, dx ≤ 64 → 100 * (f + 1) + dx < rbWidth m := fun dx hdx ↦ by omega
  have hdiv_xb : ∀ dx, dx ≤ 64 → (rbXBase m c f + dx) / rbWidth m = c := fun dx hdx ↦ by
    simp only [rbXBase_eq]; rw [Nat.add_assoc]; exact rbStrip_div (hxb_off dx hdx)
  have hmod_xb : ∀ dx, dx ≤ 64 → (rbXBase m c f + dx) % rbWidth m = 100 * (f + 1) + dx :=
    fun dx hdx ↦ by simp only [rbXBase_eq]; rw [Nat.add_assoc]; exact rbStrip_mod (hxb_off dx hdx)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at ht
  rcases ht with (((((rfl | rfl) | ⟨t', ht', rfl | rfl⟩) | (rfl | rfl)) |
    ⟨t', ht', rfl | rfl⟩) | (rfl | rfl))
  · rcases hxPrev with rfl | ⟨f', hf', rfl⟩
    · refine ⟨rbStrip_div (by simp only [rbWidth_eq]; omega), Or.inl ⟨?_, rfl⟩, Or.inr ?_⟩
      · rw [rbXStart_eq, rbStrip_mod (by simp only [rbWidth_eq]; omega)]; simp
      · dsimp only; simp only [rbDBar_eq]; omega
    · refine ⟨by simp only [rbXBase_eq]; rw [Nat.add_assoc]; exact rbStrip_div (by omega),
        Or.inl ⟨?_, rfl⟩, Or.inr ?_⟩
      · simp only [rbXBase_eq]; rw [Nat.add_assoc, rbStrip_mod (by omega)]
        simp [show (100 * (f' + 1) + 64 + 4) % 100 = 68 by omega]
      · dsimp only; simp only [rbDBar_eq]; omega
  · refine ⟨hdiv_xb 16 (by omega), Or.inl ⟨?_, rfl⟩,
    Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    rw [hmod_xb 16 (by omega)]; simp [show (100 * (f + 1) + 16 + 4) % 100 = 20 by omega]
  · refine ⟨hdiv_xb 16 (by omega), Or.inl ⟨?_, rfl⟩,
    Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    rw [hmod_xb 16 (by omega)]; simp [show (100 * (f + 1) + 16 + 4) % 100 = 20 by omega]
  · refine ⟨hdiv_xb 16 (by omega), Or.inl ⟨?_, rfl⟩,
    Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    rw [hmod_xb 16 (by omega)]; simp [show (100 * (f + 1) + 16 + 4) % 100 = 20 by omega]
  · refine ⟨hdiv_xb 8 (by omega), Or.inr ⟨?_, rfl, rfl⟩, Or.inl rfl⟩
    rw [hmod_xb 8 (by omega)]; simp [show (100 * (f + 1) + 8 + 4) % 100 = 12 by omega]
  · refine ⟨hdiv_xb 40 (by omega), Or.inr ⟨?_, rfl, rfl⟩, Or.inl rfl⟩
    rw [hmod_xb 40 (by omega)]; simp [show (100 * (f + 1) + 40 + 4) % 100 = 44 by omega]
  · refine ⟨hdiv_xb 48 (by omega), Or.inl ⟨?_, rfl⟩,
    Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    rw [hmod_xb 48 (by omega)]; simp [show (100 * (f + 1) + 48 + 4) % 100 = 52 by omega]
  · refine ⟨hdiv_xb 48 (by omega), Or.inl ⟨?_, rfl⟩,
    Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    rw [hmod_xb 48 (by omega)]; simp [show (100 * (f + 1) + 48 + 4) % 100 = 52 by omega]
  · refine ⟨hdiv_xb 48 (by omega), Or.inl ⟨?_, rfl⟩,
    Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    rw [hmod_xb 48 (by omega)]; simp [show (100 * (f + 1) + 48 + 4) % 100 = 52 by omega]
  · refine ⟨hdiv_xb 64 (by omega), Or.inl ⟨?_, rfl⟩,
    Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    rw [hmod_xb 64 (by omega)]; simp [show (100 * (f + 1) + 64 + 4) % 100 = 68 by omega]

/-- Every tag in `rbLegUpPts E c r'` lies in strip `c` and has leg-type remainder. -/
theorem mem_rbLegUpPts_spec {E : List (ℕ × ℕ)} {c r' : ℕ} (hr' : r' < E.length)
    {t : RBTag} (ht : t ∈ rbLegUpPts E c r') :
    t.1.1 / rbWidth E.length = c ∧
    ((t.1.1 % rbWidth E.length + 4) % 100 ∈ ({14, 20, 52, 68} : Set ℕ) ∧ t.2 = false ∨
     (t.1.1 % rbWidth E.length + 4) % 100 ∈ ({12, 44} : Set ℕ) ∧ t.1.2 = 0 ∧ t.2 = true) := by
  simp only [rbLegUpPts_eq] at ht
  set m := E.length
  set cs := rbLegChimneys E c r'
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at ht
  rcases ht with (rfl | ⟨i, hi, hmem⟩) | rfl
  · refine ⟨rbStrip_div (by simp only [rbWidth_eq]; omega), Or.inl ⟨?_, rfl⟩⟩
    rw [rbXStart_eq, rbStrip_mod (by simp only [rbWidth_eq]; omega)]; simp
  · have hf_mem : cs.getD i 0 ∈ cs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hf_lt : cs.getD i 0 < m := by
      have := (mem_rbLegChimneys_iff E c r' _).mp hf_mem; omega
    have hxPrev : (if i == 0 then rbXStart m c else rbXBase m c (cs.getD (i - 1) 0) + 64) =
        rbXStart m c ∨
        ∃ f' < cs.getD i 0,
          (if i == 0 then rbXStart m c else rbXBase m c (cs.getD (i - 1) 0) + 64) =
            rbXBase m c f' + 64 := by
      by_cases hi0 : i = 0
      · left; simp [hi0]
      · right
        have him : i - 1 < cs.length := by omega
        refine ⟨cs.getD (i - 1) 0, ?_, by simp [hi0]⟩
        rw [List.getD_eq_getElem _ _ him, List.getD_eq_getElem _ _ hi]
        exact (List.pairwise_iff_getElem.mp (rbLegChimneys_pairwise_lt E c r')) (i - 1) i him hi
          (by omega)
    have hspec := mem_rbLegChimneyBlock_spec hf_lt hxPrev hmem
    exact ⟨hspec.1, hspec.2.1⟩
  · dsimp only
    simp only [rbXEnd_eq]
    by_cases hem : (rbLegChimneys E c r').isEmpty
    · simp only [hem, ↓reduceIte]
      refine ⟨rbStrip_div (by simp only [rbWidth_eq]; omega), Or.inl ⟨?_, trivial⟩⟩
      rw [rbXStart_eq, rbStrip_mod (by simp only [rbWidth_eq]; omega)]; simp
    · simp only [Bool.not_eq_true] at hem
      simp only [hem, Bool.false_eq_true, ↓reduceIte]
      have hne : (rbLegChimneys E c r').length ≠ 0 := fun h ↦ by
        rw [List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero h)] at hem; cases hem
      have hlt : (rbLegChimneys E c r').length - 1 < (rbLegChimneys E c r').length := by omega
      have hflast : (rbLegChimneys E c r').getD ((rbLegChimneys E c r').length - 1) 0 < m := by
        have hmem : (rbLegChimneys E c r').getD ((rbLegChimneys E c r').length - 1) 0 ∈
            rbLegChimneys E c r' := by
          rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
        have := (mem_rbLegChimneys_iff E c r' _).mp hmem; omega
      refine ⟨by
        simp only [rbXBase_eq]
        rw [Nat.add_assoc]; exact rbStrip_div (by simp only [rbWidth_eq]; omega),
        Or.inl ⟨?_, trivial⟩⟩
      simp only [rbXBase_eq]
      rw [Nat.add_assoc, rbStrip_mod (by simp only [rbWidth_eq]; dsimp only [m] at hflast; omega)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      right; right; right; omega

/-- Every tag in `rbBarCrossBlock m c f g` has strip `c`, depth `rbDBar m g`, and crossing-port
remainder in `{0, 8, 16, 24, 32, 40, 48, 56}`. -/
theorem mem_rbBarCrossBlock_spec {m c f g : ℕ} (hf : f < m)
    {t : RBTag} (ht : t ∈ rbBarCrossBlock m c f g) :
    t.1.1 / rbWidth m = c ∧
    (t.1.1 % rbWidth m + 4) / 100 = f + 1 ∧
    (t.1.1 % rbWidth m + 4) % 100 ∈ ({0, 8, 16, 24, 32, 40, 48, 56} : Set ℕ) ∧
    t.1.2 = rbDBar m g ∧ t.2 = false := by
  simp only [rbBarCrossBlock_eq, rbXBase_eq] at ht
  have hW : rbWidth m = 100 * (m + 1) := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hsub : c * rbWidth m + 100 * (f + 1) - 4 = c * rbWidth m + (100 * (f + 1) - 4) := by omega
    rw [hsub, rbStrip_div (by omega), rbStrip_mod (by omega)]
    refine ⟨rfl, by omega, by simp [show (100 * (f + 1) - 4 + 4) % 100 = 0 by omega], rfl, rfl⟩
  all_goals
    rw [Nat.add_assoc, rbStrip_div (by omega), rbStrip_mod (by omega)]
    refine ⟨rfl, by omega, ?_, rfl, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- Every tag in `rbBarDetourBlock m c g` has strip `c`, chimney `g`, and bar-detour remainder
in `{4, 36}` (with `d > 0`) or `{12, 44}` (with `d = 0, isLegTop = false`). -/
theorem mem_rbBarDetourBlock_spec {m c g : ℕ} (hg : g < m)
    {t : RBTag} (ht : t ∈ rbBarDetourBlock m c g) :
    t.1.1 / rbWidth m = c ∧
    (t.1.1 % rbWidth m + 4) / 100 = g + 1 ∧
    ((t.1.1 % rbWidth m + 4) % 100 ∈ ({4, 36} : Set ℕ) ∨
     (t.1.1 % rbWidth m + 4) % 100 ∈ ({12, 44} : Set ℕ) ∧ t.1.2 = 0) ∧
    t.2 = false := by
  simp only [rbBarDetourBlock_eq, rbXBase_eq] at ht
  have hW : rbWidth m = 100 * (m + 1) := rfl
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at ht
  rcases ht with ((((rfl | ⟨t', ht', rfl | rfl⟩) | (rfl | rfl)) |
    ⟨t', ht', rfl | rfl⟩) | rfl)
  · rw [rbStrip_div (by omega), rbStrip_mod (by omega)]
    exact ⟨rfl, by omega, Or.inl (by simp [show (100 * (g + 1) + 4) % 100 = 4 by omega]), rfl⟩
  · rw [rbStrip_div (by omega), rbStrip_mod (by omega)]
    exact ⟨rfl, by omega, Or.inl (by simp [show (100 * (g + 1) + 4) % 100 = 4 by omega]), rfl⟩
  · rw [rbStrip_div (by omega), rbStrip_mod (by omega)]
    exact ⟨rfl, by omega, Or.inl (by simp [show (100 * (g + 1) + 4) % 100 = 4 by omega]), rfl⟩
  · rw [Nat.add_assoc, rbStrip_div (by omega), rbStrip_mod (by omega)]
    exact ⟨rfl, by omega, Or.inr ⟨by simp [show (100 * (g + 1) + 8 + 4) % 100 = 12 by omega], rfl⟩,
      rfl⟩
  · rw [Nat.add_assoc, rbStrip_div (by omega), rbStrip_mod (by omega)]
    exact ⟨rfl, by omega, Or.inr ⟨by simp [show (100 * (g + 1) + 40 + 4) % 100 = 44 by omega], rfl⟩,
      rfl⟩
  · rw [Nat.add_assoc, rbStrip_div (by omega), rbStrip_mod (by omega)]
    exact ⟨rfl, by omega, Or.inl (by simp [show (100 * (g + 1) + 32 + 4) % 100 = 36 by omega]), rfl⟩
  · rw [Nat.add_assoc, rbStrip_div (by omega), rbStrip_mod (by omega)]
    exact ⟨rfl, by omega, Or.inl (by simp [show (100 * (g + 1) + 32 + 4) % 100 = 36 by omega]), rfl⟩
  · rw [Nat.add_assoc, rbStrip_div (by omega), rbStrip_mod (by omega)]
    exact ⟨rfl, by omega, Or.inl (by simp [show (100 * (g + 1) + 32 + 4) % 100 = 36 by omega]), rfl⟩

/-- Canonical edge-owner decoder: recovers the unique edge index `r` that owns any tag `t` in
`rbAllInternals A.length (edgeListRaw A)`. -/
def rbTagOwner (m : ℕ) (t : RBTag) : ℕ :=
  let c := t.1.1 / rbWidth m
  let rem := (t.1.1 % rbWidth m + 4) % 100
  let f := (t.1.1 % rbWidth m + 4) / 100 - 1
  if rem == 0 || rem == 8 || rem == 16 || rem == 24 ||
     rem == 32 || rem == 40 || rem == 48 || rem == 56 then
    m - t.1.2 / 100
  else if rem == 4 || rem == 36 || ((rem == 12 || rem == 44) && !t.2) then
    f
  else
    c % m

theorem rbTagOwner_of_mem_legUpPts {E : List (ℕ × ℕ)} {c r : ℕ}
    (hr : r < E.length) (hcmod : c % E.length = r) {t : RBTag} (ht : t ∈ rbLegUpPts E c r) :
    rbTagOwner E.length t = r := by
  have hspec := mem_rbLegUpPts_spec hr ht
  unfold rbTagOwner
  dsimp only
  rw [hspec.1, hcmod]
  rcases hspec.2 with ⟨hrem, hb⟩ | ⟨hrem, _, hb⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem
    rcases hrem with h | h | h | h <;> simp [h, hb]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem
    rcases hrem with h | h <;> simp [h, hb]

theorem rbTagOwner_of_mem_barMidPts {n : ℕ} {E : List (ℕ × ℕ)} {g : ℕ}
    (hg : g < E.length) {t : RBTag} (ht : t ∈ rbBarMidPts n E g) :
    rbTagOwner E.length t = g := by
  simp only [rbBarMidPts_eq] at ht
  simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨c, _, ⟨f, ⟨hf_mem, hfg⟩, hcb⟩ | hdet⟩ := ht
  · have hf_lt : f < E.length := by omega
    have hspec := mem_rbBarCrossBlock_spec hf_lt hcb
    unfold rbTagOwner
    rcases hspec with ⟨_, _, hrem, hd, _⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem
    have hdiv : rbDBar E.length g / 100 = E.length - g := by simp only [rbDBar_eq]; omega
    rcases hrem with h | h | h | h | h | h | h | h <;> simp [h, hd, hdiv] <;> omega
  · split_ifs at hdet with hcond
    · have hspec := mem_rbBarDetourBlock_spec hg hdet
      unfold rbTagOwner
      rcases hspec with ⟨_, hf1, hrem | ⟨hrem, _⟩, hb⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem
        rcases hrem with h | h <;> simp [h, hf1]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem
        rcases hrem with h | h <;> simp [h, hb, hf1]
    · simp at hdet

theorem rbTagOwner_of_mem_edgeInternals {A : UnweightedGraph} {r : ℕ}
    (hr : r < (edgeListRaw A).length) {t : RBTag}
    (ht : t ∈ rbEdgeInternals A.length (edgeListRaw A) r) :
    rbTagOwner (edgeListRaw A).length t = r := by
  simp only [rbEdgeInternals_eq] at ht
  simp only [List.mem_append, List.mem_reverse] at ht
  rcases ht with (hL | hB) | hR
  · exact rbTagOwner_of_mem_legUpPts hr (rbColL_mod _ hr) hL
  · exact rbTagOwner_of_mem_barMidPts hr hB
  · exact rbTagOwner_of_mem_legUpPts hr (rbColR_mod _ hr) hR

theorem rbLegChimneyBlock_nodup {m c xPrev f : ℕ} (hf : f < m)
    (hxPrev : xPrev < rbXBase m c f + 16) :
    (rbLegChimneyBlock m c xPrev f).Nodup := by
  simp only [rbLegChimneyBlock_eq]
  set xb := rbXBase m c f
  set df := rbDBar m f
  have h1 : ([((xPrev, df + 20), false), ((xb + 16, df + 20), false)] : List RBTag).Nodup := by
    simp [show xPrev ≠ xb + 16 by omega]
  have h2 : (((List.range (m - 1 - f)).flatMap fun t ↦
      let dh := rbDBar m (f + 1 + t)
      [((xb + 16, dh + 4), false), ((xb + 16, dh - 4), false)]) : List RBTag).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ ↦ by simp [rbDBar_eq]; omega, ?_⟩
    refine List.nodup_range.imp_of_mem fun {t₁ t₂} ht1 ht2 hne ↦ ?_
    simp only [List.mem_range] at ht1 ht2
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
      simp only [Prod.mk.injEq, rbDBar_eq] at h <;> omega
  have h3 : ([((xb + 8, 0), true), ((xb + 40, 0), true)] : List RBTag).Nodup := by simp
  have h4 : (((List.range (m - 1 - f)).flatMap fun t ↦
      let dh := rbDBar m (m - 1 - t)
      [((xb + 48, dh - 4), false), ((xb + 48, dh + 4), false)]) : List RBTag).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ ↦ by simp [rbDBar_eq]; omega, ?_⟩
    refine List.nodup_range.imp_of_mem fun {t₁ t₂} ht1 ht2 hne ↦ ?_
    simp only [List.mem_range] at ht1 ht2
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
      simp only [Prod.mk.injEq, rbDBar_eq] at h <;> omega
  have h5 : ([((xb + 48, df - 20), false), ((xb + 64, df - 20), false)] : List RBTag).Nodup := by
    simp
  rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩, h5, ?_⟩
  · intro a ha b hb heq; subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at ha hb
    rcases hb with ⟨t, ht, rfl | rfl⟩ <;> rcases ha with h | h <;>
      simp only [Prod.mk.injEq, rbDBar_eq, df] at h <;> omega
  · intro a ha b hb heq; subst heq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at ha hb
    rcases hb with rfl | rfl <;> rcases ha with (h | h) | ⟨t, _, h | h⟩ <;> simp at h
  · intro a ha b hb heq; subst heq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at ha hb
    rcases hb with ⟨t, ht, rfl | rfl⟩ <;> rcases ha with ((h | h) | ⟨_, _, h | h⟩) | (h | h) <;>
      simp only [Prod.mk.injEq] at h <;> omega
  · intro a ha b hb heq; subst heq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at ha hb
    rcases hb with rfl | rfl <;>
      rcases ha with (((h | h) | ⟨_, _, h | h⟩) | (h | h)) | ⟨t, ht, h | h⟩ <;>
      simp only [Prod.mk.injEq, rbDBar_eq, df] at h <;> omega

theorem rbLegUpPts_nodup {E : List (ℕ × ℕ)} {c r' : ℕ} (hr' : r' < E.length) :
    (rbLegUpPts E c r').Nodup := by
  simp only [rbLegUpPts_eq]
  set m := E.length
  set cs := rbLegChimneys E c r'
  have hcs_lt : ∀ i < cs.length, cs.getD i 0 < r' := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ hi]
    exact ((mem_rbLegChimneys_iff E c r' _).mp (List.getElem_mem hi)).1
  have hcs_mono : ∀ i j, i < j → j < cs.length → cs.getD i 0 < cs.getD j 0 := fun i j hij hj ↦ by
    have hi : i < cs.length := by omega
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact (List.pairwise_iff_getElem.mp (rbLegChimneys_pairwise_lt E c r')) i j hi hj hij
  have hxPrev_lt : ∀ i < cs.length,
      (if i == 0 then rbXStart m c else rbXBase m c (cs.getD (i - 1) 0) + 64) <
      rbXBase m c (cs.getD i 0) + 16 := fun i hi ↦ by
    by_cases hi0 : i = 0
    · simp only [hi0, beq_self_eq_true, ↓reduceIte, rbXStart_eq, rbXBase_eq]; omega
    · simp only [beq_iff_eq, hi0, ↓reduceIte, rbXBase_eq]
      have := hcs_mono (i - 1) i (by omega) hi; omega
  have hblock_range : ∀ i (hi : i < cs.length) (t : RBTag),
      let f := cs.getD i 0
      let xPrev := if i == 0 then rbXStart m c else rbXBase m c (cs.getD (i - 1) 0) + 64
      t ∈ rbLegChimneyBlock m c xPrev f →
        (t.1.1 = xPrev ∧ t.1.2 = rbDBar m f + 20) ∨
        (rbXBase m c f ≤ t.1.1 ∧ t.1.1 ≤ rbXBase m c f + 64 ∧
         (t.1.2 = 0 ∨ t.1.2 ≤ rbDBar m f + 20)) := by
    intro i hi t f xPrev ht
    have hf_lt : f < m := by have := hcs_lt i hi; omega
    simp only [rbLegChimneyBlock_eq] at ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at ht
    rcases ht with (((((rfl | rfl) | ⟨t', ht', rfl | rfl⟩) | (rfl | rfl)) |
      ⟨t', ht', rfl | rfl⟩) | (rfl | rfl))
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
    · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
        Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
        Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega, Or.inl rfl⟩
    · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega, Or.inl rfl⟩
    · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
        Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
        Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
        Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
    · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
        Or.inr (by dsimp only; simp only [rbDBar_eq]; omega)⟩
  have hmid_nodup : ((List.range cs.length).flatMap fun i ↦
      let f := cs.getD i 0
      let xPrev := if i == 0 then rbXStart m c else rbXBase m c (cs.getD (i - 1) 0) + 64
      rbLegChimneyBlock m c xPrev f).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [List.mem_range] at hi
      exact rbLegChimneyBlock_nodup (by have := hcs_lt i hi; omega) (hxPrev_lt i hi)
    · refine List.nodup_range.imp_of_mem fun {i j} hi hj hij ↦ ?_
      simp only [List.mem_range] at hi hj
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro t ht1 ht2
      have hmain : ∀ {a b : ℕ} (ha : a < cs.length) (hb : b < cs.length), a < b →
          t ∈ rbLegChimneyBlock m c
            (if a == 0 then rbXStart m c else rbXBase m c (cs.getD (a - 1) 0) + 64) (cs.getD a 0) →
          t ∈ rbLegChimneyBlock m c
            (if b == 0 then rbXStart m c else rbXBase m c (cs.getD (b - 1) 0) + 64) (cs.getD b 0) →
          False := by
        intro a b ha hb hlt hta htb
        have h1 := hblock_range a ha t hta
        have h2 := hblock_range b hb t htb
        have hfij : cs.getD a 0 < cs.getD b 0 := hcs_mono a b hlt hb
        have hb0 : b ≠ 0 := by omega
        have hxp_b : (if b == 0 then rbXStart m c else rbXBase m c (cs.getD (b - 1) 0) + 64) =
            rbXBase m c (cs.getD (b - 1) 0) + 64 := by simp [hb0]
        have hle_b : cs.getD a 0 ≤ cs.getD (b - 1) 0 := by
          by_cases heq : a = b - 1
          · rw [heq]
          · exact (hcs_mono a (b - 1) (by omega) (by omega)).le
        have hxp_a_le : (if a == 0 then rbXStart m c else rbXBase m c (cs.getD (a - 1) 0) + 64) <
            rbXBase m c (cs.getD a 0) := by
          by_cases ha0 : a = 0
          · simp only [ha0, beq_self_eq_true, ↓reduceIte, rbXStart_eq, rbXBase_eq]; omega
          · simp only [beq_iff_eq, ha0, ↓reduceIte, rbXBase_eq]
            have := hcs_mono (a - 1) a (by omega) ha; omega
        rw [hxp_b] at h2
        rcases h1 with ⟨hx1, hd1⟩ | ⟨hx1l, hx1r, _⟩ <;> rcases h2 with ⟨hx2, hd2⟩ | ⟨hx2l, hx2r, _⟩
        · simp only [rbXBase_eq] at hx1 hx2 hxp_a_le; omega
        · simp only [rbXBase_eq] at hx1 hx2l hxp_a_le; omega
        · by_cases heq : a = b - 1
          · subst heq
            simp only [rbLegChimneyBlock_eq] at hta
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
              List.mem_range] at hta
            rcases hta with (((((hta | hta) | ⟨_, _, hta | hta⟩) | (hta | hta)) |
              ⟨_, _, hta | hta⟩) | (hta | hta)) <;>
              rw [hta] at hx2 hd2
                <;> simp only [rbDBar_eq, rbXBase_eq] at hx2 hd2 hxp_a_le <;> omega
          · have hlt2 : cs.getD a 0 < cs.getD (b - 1) 0 := hcs_mono a (b - 1) (by omega) (by omega)
            simp only [rbXBase_eq] at hx1r hx2; omega
        · simp only [rbXBase_eq] at hx1r hx2l; omega
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hmain hi hj hlt ht1 ht2
      · exact hmain hj hi hlt ht2 ht1
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨List.nodup_singleton _, hmid_nodup, ?_⟩, List.nodup_singleton _, ?_⟩
  · intro a ha b hb heq; subst heq
    simp only [List.mem_singleton] at ha; subst ha
    simp only [List.mem_flatMap, List.mem_range] at hb
    obtain ⟨i, hi, hmem⟩ := hb
    rcases hblock_range i hi _ hmem with ⟨_, hd⟩ | ⟨hx, _, _⟩
    · dsimp only at hd; simp only [rbDTrack_eq, rbDBar_eq] at hd; have := hcs_lt i hi; omega
    · dsimp only at hx; simp only [rbXStart_eq, rbXBase_eq] at hx; omega
  · intro a ha b hb heq; subst heq
    simp only [List.mem_singleton] at hb; subst hb
    simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at ha
    rcases ha with h1 | ⟨i, hi, hmem⟩
    · have hd := congrArg (fun x : RBTag ↦ x.1.2) h1
      simp only [rbDTrack_eq, rbDBar_eq] at hd; omega
    · simp only [rbXEnd_eq] at hmem
      have hne : cs.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]; exact ⟨cs[i]'hi, List.getElem_mem hi⟩
      dsimp only [cs] at hne
      rw [hne] at hmem
      simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      have hlast : cs.getD i 0 ≤ cs.getD (cs.length - 1) 0 := by
        by_cases heq : i = cs.length - 1
        · rw [heq]
        · exact (hcs_mono i (cs.length - 1) (by omega) (by omega)).le
      have hlast_lt : cs.getD (cs.length - 1) 0 < r' := hcs_lt (cs.length - 1) (by omega)
      simp only [rbLegChimneyBlock_eq] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range] at hmem
      have hx_eq := hxPrev_lt i hi
      rcases hmem with (((((h | h) | ⟨_, _, h | h⟩) | (h | h)) |
        ⟨_, _, h | h⟩) | (h | h)) <;>
        simp only [Prod.mk.injEq, rbXBase_eq, rbDBar_eq] at h hx_eq <;> omega

theorem rbBarCrossBlock_nodup (m c f g : ℕ) : (rbBarCrossBlock m c f g).Nodup := by
  simp only [rbBarCrossBlock_eq, rbXBase_eq]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    Prod.mk.injEq, and_true, not_false_eq_true, not_or]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

theorem rbBarDetourBlock_nodup {m c g : ℕ} (hg : g < m) : (rbBarDetourBlock m c g).Nodup := by
  simp only [rbBarDetourBlock_eq]
  set xb := rbXBase m c g
  set dg := rbDBar m g
  have h1 : ([((xb, dg), false)] : List RBTag).Nodup := List.nodup_singleton _
  have h2 : (((List.range (m - 1 - g)).flatMap fun t ↦
      let dh := rbDBar m (g + 1 + t)
      [((xb, dh + 4), false), ((xb, dh - 4), false)]) : List RBTag).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ ↦ by simp [rbDBar_eq]; omega, ?_⟩
    refine List.nodup_range.imp_of_mem fun {t₁ t₂} ht1 ht2 hne ↦ ?_
    simp only [List.mem_range] at ht1 ht2
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
      simp only [Prod.mk.injEq, rbDBar_eq] at h <;> omega
  have h3 : ([((xb + 8, 0), false), ((xb + 40, 0), false)] : List RBTag).Nodup := by simp
  have h4 : (((List.range (m - 1 - g)).flatMap fun t ↦
      let dh := rbDBar m (m - 1 - t)
      [((xb + 32, dh - 4), false), ((xb + 32, dh + 4), false)]) : List RBTag).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ ↦ by simp [rbDBar_eq]; omega, ?_⟩
    refine List.nodup_range.imp_of_mem fun {t₁ t₂} ht1 ht2 hne ↦ ?_
    simp only [List.mem_range] at ht1 ht2
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
      simp only [Prod.mk.injEq, rbDBar_eq] at h <;> omega
  have h5 : ([((xb + 32, dg), false)] : List RBTag).Nodup := List.nodup_singleton _
  rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩, h5, ?_⟩
  · intro a ha b hb heq; subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at ha hb
    rcases hb with ⟨t, ht, rfl | rfl⟩ <;> simp only [Prod.mk.injEq, rbDBar_eq, dg] at ha <;> omega
  · intro a ha b hb heq; subst heq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at ha hb
    rcases hb with rfl | rfl <;> rcases ha with h | ⟨t, _, h | h⟩ <;>
      simp only [Prod.mk.injEq] at h <;> omega
  · intro a ha b hb heq; subst heq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at ha hb
    rcases hb with ⟨t, ht, rfl | rfl⟩ <;> rcases ha with (h | ⟨_, _, h | h⟩) | (h | h) <;>
      simp only [Prod.mk.injEq] at h <;> omega
  · intro a ha b hb heq; subst heq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at ha hb
    subst hb
    rcases ha with ((h | ⟨_, _, h | h⟩) | (h | h)) | ⟨t, ht, h | h⟩ <;>
      simp only [Prod.mk.injEq, rbDBar_eq, dg] at h <;> omega

theorem rbBarMidPts_nodup {n : ℕ} {E : List (ℕ × ℕ)} {g : ℕ} (hg : g < E.length) :
    (rbBarMidPts n E g).Nodup := by
  simp only [rbBarMidPts_eq]
  set m := E.length
  refine nodup_flatMap_of_key (fun t : RBTag ↦ t.1.1 / rbWidth m) (List.nodup_range.filter _)
    (fun c _ ↦ ?_) (fun c _ t ht ↦ ?_) (fun _ _ _ _ h ↦ h)
  · rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · refine nodup_flatMap_of_key (fun t : RBTag ↦ (t.1.1 % rbWidth m + 4) / 100 - 1)
        ((rbLegChimneys_nodup E c (c % m)).filter _)
        (fun f _ ↦ rbBarCrossBlock_nodup m c f g)
        (fun f hf t ht ↦ ?_)
        (fun f₁ _ f₂ _ h ↦ by omega)
      simp only [List.mem_filter, decide_eq_true_eq] at hf
      have h1 := (mem_rbBarCrossBlock_spec (by omega) ht).2.1
      omega
    · split_ifs
      · exact rbBarDetourBlock_nodup hg
      · exact List.nodup_nil
    · intro a ha b hb heq; subst heq
      simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at ha
      obtain ⟨f, ⟨_, hfg⟩, hcb⟩ := ha
      split_ifs at hb with hcond
      · have h1 := (mem_rbBarCrossBlock_spec (by omega) hcb).2.1
        have h2 := (mem_rbBarDetourBlock_spec hg hb).2.1
        omega
      · simp at hb
  · simp only [List.mem_append, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at ht
    rcases ht with ⟨f, ⟨_, hfg⟩, hcb⟩ | hdet
    · exact (mem_rbBarCrossBlock_spec (by omega) hcb).1
    · split_ifs at hdet with hcond
      · exact (mem_rbBarDetourBlock_spec hg hdet).1
      · simp at hdet

theorem rbEdgeInternals_nodup {A : UnweightedGraph} {r : ℕ} (hr : r < (edgeListRaw A).length) :
    (rbEdgeInternals A.length (edgeListRaw A) r).Nodup := by
  simp only [rbEdgeInternals_eq]
  set E := edgeListRaw A
  set m := E.length
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨rbLegUpPts_nodup hr, rbBarMidPts_nodup hr, ?_⟩,
    List.nodup_reverse.mpr (rbLegUpPts_nodup hr), ?_⟩
  · intro a ha b hb heq; subst heq
    have hL := (mem_rbLegUpPts_spec hr ha).1
    simp only [rbBarMidPts_eq] at hb
    simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨c, ⟨_, ⟨hLlt, _⟩, _⟩, ⟨f, ⟨_, hfg⟩, hcb⟩ | hdet⟩ := hb
    · have h1 := (mem_rbBarCrossBlock_spec (by omega) hcb).1
      change a.1.1 / rbWidth E.length = c at h1
      omega
    · split_ifs at hdet with hcond
      · have h1 := (mem_rbBarDetourBlock_spec hr hdet).1
        change a.1.1 / rbWidth E.length = c at h1
        omega
      · simp at hdet
  · intro a ha b hb heq; subst heq
    rw [List.mem_reverse] at hb
    have hR := mem_rbLegUpPts_spec hr hb
    simp only [List.mem_append] at ha
    rcases ha with hL | hB
    · have hLs := mem_rbLegUpPts_spec hr hL
      exact rbColL_ne_rbColR E hr hr (hLs.1.symm.trans hR.1)
    · simp only [rbBarMidPts_eq] at hB
      simp only [List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at hB
      obtain ⟨c, _, ⟨f, ⟨_, hfg⟩, hcb⟩ | hdet⟩ := hB
      · have hcbs := mem_rbBarCrossBlock_spec (by omega) hcb
        rcases hR.2 with ⟨hrem, _⟩ | ⟨hrem, _, hb2⟩
        · have hrem2 := hcbs.2.2.1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem hrem2
          rcases hrem with h | h | h | h <;> rw [h] at hrem2 <;> norm_num at hrem2
        · rw [hcbs.2.2.2.2] at hb2; cases hb2
      · split_ifs at hdet with hcond
        · have hdets := mem_rbBarDetourBlock_spec hr hdet
          rcases hR.2 with ⟨hrem, _⟩ | ⟨_, _, hb2⟩
          · rcases hdets.2.2.1 with hrem2 | ⟨hrem2, _⟩ <;>
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrem hrem2 <;>
              (rcases hrem with h | h | h | h <;> rw [h] at hrem2 <;> norm_num at hrem2)
          · rw [hdets.2.2.2] at hb2; cases hb2
        · simp at hdet

/-- **Global Uniqueness**: every internal subdivision waypoint in `rbAllInternals` is distinct. -/
theorem rbAllInternals_nodup (A : UnweightedGraph) :
    (rbAllInternals A.length (edgeListRaw A)).Nodup := by
  simp only [rbAllInternals_eq]
  refine nodup_flatMap_of_key (rbTagOwner (edgeListRaw A).length) List.nodup_range
    (fun r hr ↦ rbEdgeInternals_nodup (List.mem_range.mp hr))
    (fun r hr t ht ↦ rbTagOwner_of_mem_edgeInternals (List.mem_range.mp hr) ht)
    (fun _ _ _ _ h ↦ h)

/-- If `allInt.Nodup` and `allInt[k] = ((x, d), false)`, then `rbFindVert n allInt x d = n + k`. -/
theorem rbFindVert_eq_of_getElem {n : ℕ} {allInt : List RBTag} (hnd : allInt.Nodup)
    {k : ℕ} (hk : k < allInt.length) {x d : ℕ} (heq : allInt[k]'hk = ((x, d), false)) :
    rbFindVert n allInt x d = n + k := by
  simp only [rbFindVert_eq]
  congr 1
  have hfilt : ((List.range allInt.length).filter fun i ↦
      allInt.getD i ((0, 0), false) == ((x, d), false)) = [k] := by
    have hmem : k ∈ (List.range allInt.length).filter fun i ↦
        allInt.getD i ((0, 0), false) == ((x, d), false) := by
      simp only [List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨hk, by rw [List.getD_eq_getElem _ _ hk, heq]⟩
    have hsub : ∀ i ∈ (List.range allInt.length).filter (fun i ↦
        allInt.getD i ((0, 0), false) == ((x, d), false)), i = k := by
      intro i hi
      simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hi
      rw [List.getD_eq_getElem _ _ hi.1] at hi
      exact (List.Nodup.getElem_inj_iff hnd).mp (hi.2.trans heq.symm)
    have hndf : ((List.range allInt.length).filter fun i ↦
        allInt.getD i ((0, 0), false) == ((x, d), false)).Nodup := List.nodup_range.filter _
    cases hl : (List.range allInt.length).filter
        (fun i ↦ allInt.getD i ((0, 0), false) == ((x, d), false)) with
    | nil => rw [hl] at hmem; simp at hmem
    | cons a tl =>
      have ha : a = k := hsub a (by rw [hl]; exact List.mem_cons_self ..)
      subst ha
      cases tl with
      | nil => rfl
      | cons b tl' =>
        have hb : b = a := hsub b (by rw [hl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        subst hb
        rw [hl, List.nodup_cons] at hndf
        exact (hndf.1 (List.mem_cons_self ..)).elim
  rw [hfilt]; rfl

/-- Half-length function `L r` for the odd-path subdivision `subdivGraph`. -/
@[expose]
def rbHalfLen (A : UnweightedGraph) (r : Fin (edgeListFin A).length) : ℕ :=
  (rbEdgeInternals A.length (edgeListRaw A) r.1).length / 2

theorem two_mul_rbHalfLen (A : UnweightedGraph) (r : Fin (edgeListFin A).length) :
    2 * rbHalfLen A r = (rbEdgeInternals A.length (edgeListRaw A) r.1).length :=
  rbEdgeInternals_two_mul_half A.length (edgeListRaw A) r.1

/-- Total vertex count `V_sub = n + (rbAllInternals n E).length` of the subdivided graph. -/
@[expose]
def rbVertCount (A : UnweightedGraph) : ℕ :=
  A.length + (rbAllInternals A.length (edgeListRaw A)).length

theorem rbVertCount_eq (A : UnweightedGraph) :
    rbVertCount A = A.length + (rbAllInternals A.length (edgeListRaw A)).length := rfl

/-- Flat index inside `rbAllInternals n E` of the `j`-th internal vertex of edge `r`. -/
theorem rbAllInternals_getElem_of_edge (n : ℕ) (E : List (ℕ × ℕ)) {r j : ℕ}
    (hr : r < E.length) (hj : j < (rbEdgeInternals n E r).length) :
    ∃ hlt : rbEdgeOffset n E r - n + j < (rbAllInternals n E).length,
      (rbAllInternals n E)[rbEdgeOffset n E r - n + j]'hlt = (rbEdgeInternals n E r)[j]'hj := by
  have hsplit : List.range E.length =
      List.range r ++ [r] ++ ((List.range (E.length - r - 1)).map (· + (r + 1))) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      by_cases hir : i < r
      · simp [hir]
      · by_cases hi0 : i = r
        · subst hi0; simp [List.getElem_append_right]
        · simp only [List.getElem_range]
          rw [List.getElem_append_right (by simp; omega)]
          simp [show r + 1 ≤ i by omega]
  have hflat : rbAllInternals n E =
      ((List.range r).flatMap (rbEdgeInternals n E)) ++
      rbEdgeInternals n E r ++
      (((List.range (E.length - r - 1)).map (· + (r + 1))).flatMap (rbEdgeInternals n E)) := by
    simp only [rbAllInternals_eq]
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append]
  have hoff : rbEdgeOffset n E r - n = ((List.range r).flatMap (rbEdgeInternals n E)).length := by
    simp only [rbEdgeOffset_eq]; omega
  have hlt : rbEdgeOffset n E r - n + j < (rbAllInternals n E).length := by
    rw [hflat, hoff]; simp only [List.length_append]; omega
  refine ⟨hlt, ?_⟩
  have hidx : (rbAllInternals n E)[rbEdgeOffset n E r - n + j]'hlt =
      (((List.range r).flatMap (rbEdgeInternals n E)) ++ rbEdgeInternals n E r ++
        (((List.range (E.length - r - 1)).map (· + (r + 1))).flatMap (rbEdgeInternals n E)))[
        ((List.range r).flatMap (rbEdgeInternals n E)).length + j]'(by
          simp only [List.length_append]; omega) := by
    simp only [hflat, hoff]
  rw [hidx, List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp

theorem rbEdgeOffset_add_lt (A : UnweightedGraph) (r : Fin (edgeListFin A).length)
    (j : Fin (2 * rbHalfLen A r)) :
    rbEdgeOffset A.length (edgeListRaw A) r.1 + j.1 < rbVertCount A := by
  have hr : r.1 < (edgeListRaw A).length := by simpa using r.2
  have hj : j.1 < (rbEdgeInternals A.length (edgeListRaw A) r.1).length := by
    rw [← two_mul_rbHalfLen A r]; exact j.2
  obtain ⟨hlt, _⟩ := rbAllInternals_getElem_of_edge A.length (edgeListRaw A) hr hj
  unfold rbVertCount
  simp only [rbEdgeOffset_eq] at hlt ⊢
  omega

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Canonical bijection between `SubdivVert (Fin A.length) (edgeListFin A).length (rbHalfLen A)`
and `Fin (rbVertCount A)`. -/
noncomputable def rbVertEquiv (A : UnweightedGraph) :
    SubdivVert (Fin A.length) (edgeListFin A).length (rbHalfLen A) ≃ Fin (rbVertCount A) := by
  let toF : SubdivVert (Fin A.length) (edgeListFin A).length (rbHalfLen A) → Fin (rbVertCount A)
    | Sum.inl v => ⟨v.1, by unfold rbVertCount; have := v.2; omega⟩
    | Sum.inr ⟨r, j⟩ => ⟨rbEdgeOffset A.length (edgeListRaw A) r.1 + j.1, rbEdgeOffset_add_lt A r j⟩
  have hinj : Function.Injective toF := by
    rintro (v₁ | ⟨r₁, j₁⟩) (v₂ | ⟨r₂, j₂⟩) h
    · have hval := congrArg Fin.val h
      dsimp only [toF] at hval
      exact congrArg Sum.inl (Fin.ext hval)
    · exfalso
      have hval := congrArg Fin.val h
      dsimp only [toF, rbEdgeOffset_eq] at hval
      have := v₁.2; omega
    · exfalso
      have hval := congrArg Fin.val h
      dsimp only [toF, rbEdgeOffset_eq] at hval
      have := v₂.2; omega
    · have hval := congrArg Fin.val h
      dsimp only [toF] at hval
      have hr1 : r₁.1 < (edgeListRaw A).length := by simpa using r₁.2
      have hr2 : r₂.1 < (edgeListRaw A).length := by simpa using r₂.2
      have hj1 : j₁.1 < (rbEdgeInternals A.length (edgeListRaw A) r₁.1).length := by
        rw [← two_mul_rbHalfLen A r₁]; exact j₁.2
      have hj2 : j₂.1 < (rbEdgeInternals A.length (edgeListRaw A) r₂.1).length := by
        rw [← two_mul_rbHalfLen A r₂]; exact j₂.2
      obtain ⟨hlt1, hget1⟩ := rbAllInternals_getElem_of_edge A.length (edgeListRaw A) hr1 hj1
      obtain ⟨hlt2, hget2⟩ := rbAllInternals_getElem_of_edge A.length (edgeListRaw A) hr2 hj2
      have hsub_eq : rbEdgeOffset A.length (edgeListRaw A) r₁.1 - A.length + j₁.1 =
          rbEdgeOffset A.length (edgeListRaw A) r₂.1 - A.length + j₂.1 := by
        simp only [rbEdgeOffset_eq] at hval ⊢; omega
      have htag_eq : (rbEdgeInternals A.length (edgeListRaw A) r₁.1)[j₁.1]'hj1 =
          (rbEdgeInternals A.length (edgeListRaw A) r₂.1)[j₂.1]'hj2 := by
        rw [← hget1, ← hget2]; congr 1
      have hown1 := rbTagOwner_of_mem_edgeInternals hr1 (List.getElem_mem hj1)
      have hown2 := rbTagOwner_of_mem_edgeInternals hr2 (List.getElem_mem hj2)
      rw [htag_eq] at hown1
      have hr_eq : r₁ = r₂ := Fin.ext (hown1.symm.trans hown2)
      subst hr_eq
      have hj_eq : j₁ = j₂ := Fin.ext (by omega)
      subst hj_eq
      rfl
  have hcard : Fintype.card (SubdivVert (Fin A.length) (edgeListFin A).length (rbHalfLen A)) =
      Fintype.card (Fin (rbVertCount A)) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
      rbVertCount, rbAllInternals_eq,
      List.length_flatMap]
    congr 1
    rw [list_sum_map_range,
      ← Fin.sum_univ_eq_sum_range (fun r ↦ (rbEdgeInternals A.length (edgeListRaw A) r).length)]
    refine Fintype.sum_equiv (finCongr (edgeListFin_length A)) _ _ fun r ↦ ?_
    exact two_mul_rbHalfLen A r
  exact Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcard⟩)

theorem rbVertEquiv_inl (A : UnweightedGraph) (v : Fin A.length) :
    (rbVertEquiv A (Sum.inl v)).1 = v.1 := by
  unfold rbVertEquiv; rfl

theorem rbVertEquiv_inr (A : UnweightedGraph) (r : Fin (edgeListFin A).length)
    (j : Fin (2 * rbHalfLen A r)) :
    (rbVertEquiv A (Sum.inr ⟨r, j⟩)).1 =
      rbEdgeOffset A.length (edgeListRaw A) r.1 + j.1 := by
  unfold rbVertEquiv; rfl

theorem rbVertEquiv_pathVert (A : UnweightedGraph) (r : Fin (edgeListFin A).length)
    (k : Fin (2 * rbHalfLen A r + 2)) :
    (rbVertEquiv A (pathVert (edgeListFin A) (rbHalfLen A) r k)).1 =
      rbPathVertId A.length (edgeListRaw A) r.1 k.1 := by
  simp only [pathVert_eq, rbPathVertId_eq]
  have hlen : (rbEdgeInternals A.length (edgeListRaw A) r.1).length = 2 * rbHalfLen A r :=
    (two_mul_rbHalfLen A r).symm
  rw [hlen]
  by_cases h0 : k.1 = 0
  · simp only [h0, ↓reduceDIte, beq_self_eq_true, ↓reduceIte, rbVertEquiv_inl,
      edgeListFin_getElem_fst]
    rw [List.getD_eq_getElem _ _ (by simpa using r.2)]
  · by_cases hlast : k.1 = 2 * rbHalfLen A r + 1
    · have hne0 : 2 * rbHalfLen A r + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [hlast, hne0, ↓reduceDIte, beq_iff_eq, ↓reduceIte, rbVertEquiv_inl,
        edgeListFin_getElem_snd]
      rw [List.getD_eq_getElem _ _ (by simpa using r.2)]
    · simp only [h0, hlast, ↓reduceDIte, beq_iff_eq, ↓reduceIte, rbVertEquiv_inr]

/-- Transported subdivided graph on `Fin (rbVertCount A)`. -/
noncomputable def rbSubdivGraph (A : UnweightedGraph) : SimpleGraph (Fin (rbVertCount A)) :=
  (subdivGraph (edgeListFin A) (edgeListFin_ne A) (rbHalfLen A)).map (rbVertEquiv A).toEmbedding

/-- Graph isomorphism transporting `subdivGraph` onto `rbSubdivGraph A`. -/
noncomputable def rbSubdivGraph_iso (A : UnweightedGraph) :
    subdivGraph (edgeListFin A) (edgeListFin_ne A) (rbHalfLen A) ≃g rbSubdivGraph A :=
  SimpleGraph.Iso.map (rbVertEquiv A) _

theorem rbSubdivGraph_iso_apply (A : UnweightedGraph) (x : _) :
    rbSubdivGraph_iso A x = rbVertEquiv A x := by
  unfold rbSubdivGraph_iso
  rfl

theorem rbSubdivGraph_adj_iff (A : UnweightedGraph) (a b : Fin (rbVertCount A)) :
    (rbSubdivGraph A).Adj a b ↔
      a ≠ b ∧ hasSubEdge (rbSubEdges A.length (edgeListRaw A)) a.1 b.1 = true := by
  have hloopless : ∀ x y, (rbSubdivGraph A).Adj x y → x ≠ y := fun _ _ h ↦ h.ne
  rw [hasSubEdge_eq_true_iff]
  constructor
  · intro hadj
    refine ⟨hloopless a b hadj, ?_⟩
    rcases hadj with ⟨_, x, y, ⟨r, k, hxy⟩, rfl, rfl⟩
    have hr : r.1 < (edgeListRaw A).length := by simpa using r.2
    have hlen := (two_mul_rbHalfLen A r).symm
    refine ⟨(rbPathVertId A.length (edgeListRaw A) r.1 k.1,
      rbPathVertId A.length (edgeListRaw A) r.1 (k.1 + 1)), ?_, ?_⟩
    · simp only [rbSubEdges_eq]
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨r.1, hr, k.1, by rw [hlen]; exact k.2, rfl⟩
    · have h1 := rbVertEquiv_pathVert A r k.castSucc
      have h2 := rbVertEquiv_pathVert A r k.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      rw [← h1, ← h2]
      refine (pairUnorderedEq_iff_sym2 _ _ _ _).mpr ?_
      have hmap := congrArg (Sym2.map (rbVertEquiv A)) hxy
      simpa [pathEdge_eq] using hmap
  · rintro ⟨hne, e, he, hpue⟩
    simp only [rbSubEdges_eq] at he
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
    obtain ⟨r_nat, hr_nat, k_nat, hk_nat, rfl⟩ := he
    let r : Fin (edgeListFin A).length := ⟨r_nat, by simpa using hr_nat⟩
    have hlen : 2 * rbHalfLen A r = (rbEdgeInternals A.length (edgeListRaw A) r_nat).length :=
      two_mul_rbHalfLen A r
    let k : Fin (2 * rbHalfLen A r + 1) := ⟨k_nat, by omega⟩
    have h1 := rbVertEquiv_pathVert A r k.castSucc
    have h2 := rbVertEquiv_pathVert A r k.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    change pairUnorderedEq a.1 b.1 _ _ = true at hpue
    rw [← h1, ← h2, pairUnorderedEq_iff_sym2] at hpue
    rcases Sym2.eq_iff.mp hpue with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb] at hne ⊢
      exact ⟨hne, pathVert (edgeListFin A) (rbHalfLen A) r k.castSucc,
        pathVert (edgeListFin A) (rbHalfLen A) r k.succ, ⟨r, k, rfl⟩, rfl, rfl⟩
    · rw [ha, hb] at hne ⊢
      exact ⟨hne, pathVert (edgeListFin A) (rbHalfLen A) r k.succ,
        pathVert (edgeListFin A) (rbHalfLen A) r k.castSucc, ⟨r, k, Sym2.eq_swap⟩, rfl, rfl⟩

end LayoutStructure

end Papers.arxiv_2108_12879

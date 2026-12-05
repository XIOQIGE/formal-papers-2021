module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thong Le, Dan Gusfield, "Matrix Chain
   Multiplication and Polygon Triangulation Revisited and Generalized", arXiv:2104.01777,
   https://arxiv.org/abs/2104.01777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01777.PolygonDecomposition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Ear Removal, Cyclic Rotation, and the Additive Degree Identity

Ear removal and gluing surgery, optimal substructure under ear removal and cyclic rotation,
apex weight decomposition, and the additive degree-weight identity for `arXiv:2104.01777`
(Section 1 and Section 1.1).

## Main definitions

- `Triangulation.removeEar`, `Triangulation.glueEar`: removing and gluing external ear nodes
  (`main.tex:258-264`).
- `Triangulation.earTriple`: the canonical sorted vertex triple of an ear triangle.

## Main results

- `Triangulation.triangulationWeight_eq_removeEar_add`, `Triangulation.IsOptimal.removeEar`:
  weight decomposition and optimal substructure under ear removal (`main.tex:261-264`).
- `Triangulation.triangulationWeight_eq_apex_decomp`: weight decomposition at the unique apex
  on base edge `(0, n - 1)`.
- `Triangulation.triangulationWeight_rotate`, `Triangulation.IsOptimal.rotate`: invariance of
  weights and optimality under cyclic rotation.
- `Triangulation.triangleCount_eq_degree_sub_one`,
  `Triangulation.additiveWeight_eq_sum_triangleCount`,
  `Triangulation.additiveWeight_eq_sum_degree_sub_one`: the additive weight equals
  `∑ v, triangleCount v * w v = ∑ v, (degree v - 1) * w v` (`main.tex:166-171`).
-/

public section

namespace Papers.arxiv_2104_01777

namespace Triangulation

/-! ### Section 1: Ear Removal and Ear Gluing -/

/-- The predecessor of `u` inside `Fin n` under `u.succAbove : Fin n ↪o Fin (n + 1)`. -/
private def prevInSub {n : ℕ} (hn : 3 ≤ n) (u : Fin (n + 1)) : Fin n :=
  if h : u.val = 0 then ⟨n - 1, by omega⟩ else ⟨u.val - 1, by omega⟩

/-- The successor of `u` inside `Fin n` under `u.succAbove : Fin n ↪o Fin (n + 1)`. -/
private def nextInSub {n : ℕ} (hn : 3 ≤ n) (u : Fin (n + 1)) : Fin n :=
  if h : u.val = n then ⟨0, by omega⟩ else ⟨u.val, by omega⟩

private theorem succAbove_prevInSub {n : ℕ} (hn : 3 ≤ n) (u : Fin (n + 1)) :
    u.succAbove (prevInSub hn u) = cwPrev u := by
  ext
  unfold prevInSub
  rw [cwPrev_val]
  by_cases h : u.val = 0
  · simp only [h, ↓reduceDIte, Fin.succAbove, Fin.castSucc_mk, Fin.succ_mk]
    split_ifs with hlt
    · exfalso; have : n - 1 < u.val := hlt; omega
    · simp only [Nat.zero_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [h, ↓reduceDIte, Fin.succAbove, Fin.castSucc_mk, Fin.succ_mk]
    split_ifs with hlt
    · have : u.val + (n + 1) - 1 = (u.val - 1) + (n + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exfalso; have : ¬ (u.val - 1 < u.val) := hlt; omega

private theorem succAbove_nextInSub {n : ℕ} (hn : 3 ≤ n) (u : Fin (n + 1)) :
    u.succAbove (nextInSub hn u) = cwNext u := by
  ext
  unfold nextInSub
  rw [cwNext_val]
  by_cases h : u.val = n
  · simp only [h, ↓reduceDIte, Fin.succAbove, Fin.castSucc_mk, Fin.succ_mk]
    split_ifs with hlt
    · simp [Nat.mod_self]
    · exfalso; have : ¬ (0 < u.val) := hlt; omega
  · simp only [h, ↓reduceDIte, Fin.succAbove, Fin.castSucc_mk, Fin.succ_mk]
    split_ifs with hlt
    · exfalso; have : u.val < u.val := hlt; omega
    · rw [Nat.mod_eq_of_lt (by have := u.isLt; omega)]

private theorem crosses_succAbove {n : ℕ} (u : Fin (n + 1)) (a b c d : Fin n) :
    Crosses s(u.succAbove a, u.succAbove b) s(u.succAbove c, u.succAbove d) ↔
      Crosses s(a, b) s(c, d) := by
  rw [crosses_mk, crosses_mk]
  exact crosses_orderEmb (Fin.succAboveOrderEmb u)

private theorem isInternalEdge_succAbove_iff {n : ℕ} (hn : 3 ≤ n) (u : Fin (n + 1))
    (a b : Fin n) :
    IsInternalEdge s(a, b) ↔
      IsInternalEdge s(u.succAbove a, u.succAbove b) ∧
      s(u.succAbove a, u.succAbove b) ≠ s(cwPrev u, cwNext u) := by
  wlog hab : a < b generalizing a b
  · rcases eq_or_lt_of_le (le_of_not_gt hab) with rfl | hba
    · simp [isInternalEdge_mk_iff]
    · rw [Sym2.eq_swap, show s(u.succAbove a, u.succAbove b) = s(u.succAbove b, u.succAbove a)
        from Sym2.eq_swap]
      exact this b a hba
  · have hab' : u.succAbove a < u.succAbove b := Fin.succAbove_lt_succAbove_iff.mpr hab
    rw [isInternalEdge_mk_iff, isInternalEdge_mk_iff,
      cwDist_of_le hab.le, cwDist_of_lt_symm hab,
      cwDist_of_le hab'.le, cwDist_of_lt_symm hab']
    have ha_val : (u.succAbove a).val = if a.val < u.val then a.val else a.val + 1 := by
      unfold Fin.succAbove; by_cases h : a.val < u.val <;> simp [Fin.lt_def, h]
    have hb_val : (u.succAbove b).val = if b.val < u.val then b.val else b.val + 1 := by
      unfold Fin.succAbove; by_cases h : b.val < u.val <;> simp [Fin.lt_def, h]
    have hprev_val : (prevInSub hn u).val = if u.val = 0 then n - 1 else u.val - 1 := by
      unfold prevInSub; split_ifs <;> rfl
    have hnext_val : (nextInSub hn u).val = if u.val = n then 0 else u.val := by
      unfold nextInSub; split_ifs <;> rfl
    have hne_pair : s(u.succAbove a, u.succAbove b) = s(cwPrev u, cwNext u) ↔
        (a = prevInSub hn u ∧ b = nextInSub hn u) ∨
        (a = nextInSub hn u ∧ b = prevInSub hn u) := by
      rw [← succAbove_prevInSub hn u, ← succAbove_nextInSub hn u, Sym2.eq_iff]
      simp [Fin.succAbove_right_injective.eq_iff]
    simp only [ne_eq, hne_pair, ne_of_lt hab, ne_of_lt hab', not_false_eq_true, true_and,
      ha_val, hb_val, Fin.ext_iff, hprev_val, hnext_val]
    have ha_lt : a.val < n := a.isLt
    have hb_lt : b.val < n := b.isLt
    have hu_lt : u.val ≤ n := Nat.le_of_lt_succ u.isLt
    have hab_v : a.val < b.val := hab
    split_ifs <;> omega

private theorem not_crosses_prev_next_succAbove {n : ℕ} (hn : 3 ≤ n) (u : Fin (n + 1))
    (a b : Fin n) :
    ¬ Crosses s(cwPrev u, cwNext u) s(u.succAbove a, u.succAbove b) := by
  intro hc
  have hd2 := cwDist_prev_next (by omega : 3 ≤ n + 1) u
  have hpn_ne : cwPrev u ≠ cwNext u := by intro h; rw [h, cwDist_self] at hd2; omega
  rw [crosses_mk, crossesPair_iff_strictArc hpn_ne] at hc
  rcases hc with ⟨ha, _⟩ | ⟨hb, _⟩
  · exact Fin.succAbove_ne u a (eq_of_inStrictArc_prev_next (by omega) ha)
  · exact Fin.succAbove_ne u b (eq_of_inStrictArc_prev_next (by omega) hb)

/-- Remove an external node `u` from `T : Triangulation (n + 1)` to obtain the induced
triangulation `T - u : Triangulation n` of `P - u` (`main.tex:258-260`). -/
def removeEar {n : ℕ} (T : Triangulation (n + 1)) (u : Fin (n + 1)) (hu : T.IsExternal u)
    (hn : 3 ≤ n) : Triangulation n where
  diags := Finset.univ.filter (fun e : Sym2 (Fin n) ↦
    IsInternalEdge e ∧ Sym2.map u.succAbove e ∈ T.diags)
  isInternal := fun _ he ↦ (Finset.mem_filter.mp he).2.1
  nonCrossing := by
    intro e₁ he₁ e₂ he₂ hc
    have h1 := (Finset.mem_filter.mp he₁).2.2
    have h2 := (Finset.mem_filter.mp he₂).2.2
    apply T.nonCrossing _ h1 _ h2
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_mk, Sym2.map_mk, crosses_succAbove]
        exact hc
  maximal := by
    intro e hint hnc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hint, ?_⟩
    have hint' : IsInternalEdge (Sym2.map u.succAbove e) := by
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk]
        exact ((isInternalEdge_succAbove_iff hn u a b).mp hint).1
    apply T.maximal _ hint'
    intro d hd hcross
    induction d using Sym2.ind with
    | _ x y =>
      have hxu : x ≠ u := fun h ↦ (isExternal_iff.mp hu) y (h ▸ hd)
      have hyu : y ≠ u := fun h ↦ (isExternal_iff.mp hu) x (by rw [← h, Sym2.eq_swap]; exact hd)
      obtain ⟨x', rfl⟩ := Fin.exists_succAbove_eq hxu
      obtain ⟨y', rfl⟩ := Fin.exists_succAbove_eq hyu
      have hne_pn : s(u.succAbove x', u.succAbove y') ≠ s(cwPrev u, cwNext u) := by
        intro heq
        rw [heq] at hcross
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk] at hcross
          exact not_crosses_prev_next_succAbove hn u a b (crosses_symm.mp hcross)
      have hint_xy : IsInternalEdge s(x', y') :=
        (isInternalEdge_succAbove_iff hn u x' y').mpr ⟨T.isInternal _ hd, hne_pn⟩
      apply hnc s(x', y') (by simp [hint_xy, Sym2.map_mk, hd])
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, crosses_succAbove] at hcross
        exact hcross

theorem isEdge_removeEar_iff {n : ℕ} (T : Triangulation (n + 1)) (u : Fin (n + 1))
    (hu : T.IsExternal u) (hn : 3 ≤ n) (a b : Fin n) :
    (T.removeEar u hu hn).isEdge a b ↔ T.isEdge (u.succAbove a) (u.succAbove b) := by
  constructor
  · intro h
    rcases isEdge_iff.mp h with hb | hd
    · by_cases hpn : s(u.succAbove a, u.succAbove b) = s(cwPrev u, cwNext u)
      · rw [isEdge_iff]; right; rw [hpn]; exact isExternal_neighbors_diag (by omega) hu
      · rw [isEdge_iff]; left
        have hne : a ≠ b := isBoundaryAdj_ne hb
        by_contra hnot
        have hint' : IsInternalEdge s(u.succAbove a, u.succAbove b) :=
          ⟨mt Sym2.mk_isDiag_iff.mp (Fin.succAbove_right_injective.ne hne),
            by rwa [isBoundaryEdge_mk]⟩
        have hint : IsInternalEdge s(a, b) :=
          (isInternalEdge_succAbove_iff hn u a b).mpr ⟨hint', hpn⟩
        exact hint.2 ((isBoundaryEdge_mk a b).mpr hb)
    · simp only [removeEar, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk] at hd
      exact isEdge_iff.mpr (Or.inr hd.2)
  · intro he
    rw [isEdge_iff]
    by_cases hbd : IsBoundaryAdj a b
    · exact Or.inl hbd
    · right
      simp only [removeEar, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk]
      have hne : a ≠ b := fun h ↦ by subst h; exact isEdge_ne he rfl
      have hint : IsInternalEdge s(a, b) :=
        ⟨mt Sym2.mk_isDiag_iff.mp hne, by rwa [isBoundaryEdge_mk]⟩
      refine ⟨hint, ?_⟩
      rcases isEdge_iff.mp he with hbd' | hd'
      · exact absurd ((isBoundaryEdge_mk _ _).mpr hbd')
          ((isInternalEdge_succAbove_iff hn u a b).mp hint).1.2
      · exact hd'

/-- Glue an ear vertex `u` onto a triangulation `T' : Triangulation n` of `P - u` to obtain a
triangulation of `P(n + 1)` in which `u` is external (`main.tex:262-264`). -/
def glueEar {n : ℕ} (T' : Triangulation n) (u : Fin (n + 1)) (hn : 3 ≤ n) :
    Triangulation (n + 1) where
  diags := insert s(cwPrev u, cwNext u) (T'.diags.image (Sym2.map u.succAbove))
  isInternal := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_image] at he
    rcases he with rfl | ⟨d, hd, rfl⟩
    · have hd2 := cwDist_prev_next (by omega : 3 ≤ n + 1) u
      have hne : cwPrev u ≠ cwNext u := by intro h; rw [h, cwDist_self] at hd2; omega
      have hd_rev : cwDist (cwNext u) (cwPrev u) = n + 1 - 2 := by
        have := cwDist_add_symm hne; omega
      exact isInternalEdge_mk_iff.mpr ⟨hne, by omega, by omega⟩
    · induction d using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk]
        exact ((isInternalEdge_succAbove_iff hn u a b).mp (T'.isInternal _ hd)).1
  nonCrossing := by
    intro e₁ he₁ e₂ he₂
    simp only [Finset.mem_insert, Finset.mem_image] at he₁ he₂
    rcases he₁ with rfl | ⟨d₁, hd₁, rfl⟩ <;> rcases he₂ with rfl | ⟨d₂, hd₂, rfl⟩
    · exact crosses_irrefl _
    · induction d₂ using Sym2.ind with
      | _ a b => rw [Sym2.map_mk]; exact not_crosses_prev_next_succAbove hn u a b
    · induction d₁ using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk]
        exact fun hc ↦ not_crosses_prev_next_succAbove hn u a b (crosses_symm.mp hc)
    · induction d₁ using Sym2.ind with
      | _ a b =>
        induction d₂ using Sym2.ind with
        | _ c d =>
          rw [Sym2.map_mk, Sym2.map_mk, crosses_succAbove]
          exact T'.nonCrossing _ hd₁ _ hd₂
  maximal := by
    have hcross_u : ∀ z : Fin (n + 1), IsInternalEdge s(u, z) →
        Crosses s(u, z) s(cwPrev u, cwNext u) := by
      intro z hz
      have hd2 := cwDist_prev_next (by omega : 3 ≤ n + 1) u
      have hpn_ne : cwPrev u ≠ cwNext u := by intro h; rw [h, cwDist_self] at hd2; omega
      rw [crosses_mk, crossesPair_symm, crossesPair_iff_strictArc hpn_ne]
      left
      refine ⟨inStrictArc_iff.mpr ⟨by rw [cwDist_cwPrev_self (by omega)]; omega,
        by rw [cwDist_cwPrev_self (by omega), hd2]; omega⟩, ?_⟩
      have hzu : z ≠ u := (isInternalEdge_ne hz).symm
      have hzp : z ≠ cwPrev u := fun h ↦
        hz.2 ((isBoundaryEdge_mk u z).mpr
          ((isBoundaryAdj_iff_next_or_prev (by omega)).mpr (Or.inr h)))
      have hzn : z ≠ cwNext u := fun h ↦
        hz.2 ((isBoundaryEdge_mk u z).mpr
          ((isBoundaryAdj_iff_next_or_prev (by omega)).mpr (Or.inl h)))
      have hnot : z ∉ cwArc (cwPrev u) (cwNext u) := by
        rw [mem_cwArc, hd2]
        intro hle
        rcases Nat.le_succ_iff.mp hle with hle1 | heq2
        · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
          · exact hzp (cwDist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)).symm
          · have hzu' := (cwDist_eq_one_iff (by omega)).mp h1
            rw [cwNext_cwPrev] at hzu'; exact hzu hzu'
        · have hsh := cwShift_cwDist (cwPrev u) z
          rw [heq2] at hsh
          have h2 : cwShift 2 (cwPrev u) = cwNext u := by
            rw [← hd2]; exact cwShift_cwDist (cwPrev u) (cwNext u)
          rw [h2] at hsh; exact hzn hsh.symm
      exact (mem_cwArc_or_inStrictArc hpn_ne z).resolve_left hnot
    intro e hint hnc
    simp only [Finset.mem_insert, Finset.mem_image]
    by_cases hpn : e = s(cwPrev u, cwNext u)
    · exact Or.inl hpn
    · right
      induction e using Sym2.ind with
      | _ x y =>
        have hxu : x ≠ u := fun h ↦
          hnc _ (Finset.mem_insert_self _ _) (h ▸ hcross_u y (h ▸ hint))
        have hyu : y ≠ u := fun h ↦
          hnc _ (Finset.mem_insert_self _ _) (by
            rw [Sym2.eq_swap (a := x) (b := y), h]
            exact hcross_u x (by rwa [Sym2.eq_swap, h] at hint))
        obtain ⟨x', rfl⟩ := Fin.exists_succAbove_eq hxu
        obtain ⟨y', rfl⟩ := Fin.exists_succAbove_eq hyu
        have hint' : IsInternalEdge s(x', y') :=
          (isInternalEdge_succAbove_iff hn u x' y').mpr ⟨hint, hpn⟩
        refine ⟨s(x', y'), T'.maximal _ hint' fun d hd hc ↦ ?_, Sym2.map_mk _ _ _⟩
        apply hnc (Sym2.map u.succAbove d) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd))
        induction d using Sym2.ind with
        | _ c d =>
          rw [Sym2.map_mk, crosses_succAbove]
          exact hc

theorem diags_glueEar {n : ℕ} (T' : Triangulation n) (u : Fin (n + 1)) (hn : 3 ≤ n) :
    (glueEar T' u hn).diags =
      insert s(cwPrev u, cwNext u) (T'.diags.image (Sym2.map u.succAbove)) := by rfl

theorem isExternal_glueEar {n : ℕ} (T' : Triangulation n) (u : Fin (n + 1)) (hn : 3 ≤ n) :
    (glueEar T' u hn).IsExternal u := by
  rw [isExternal_iff]
  intro v hd
  simp only [glueEar, Finset.mem_insert, Finset.mem_image] at hd
  rcases hd with heq | ⟨d, _, heq⟩
  · rw [Sym2.eq_iff] at heq
    have h1 := cwDist_cwNext (by omega : 2 ≤ n + 1) u
    have h2 := cwDist_cwPrev_self (by omega : 2 ≤ n + 1) u
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h.symm, cwDist_self] at h2; omega
    · rw [← h, cwDist_self] at h1; omega
  · induction d using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact Fin.succAbove_ne u a h
      · exact Fin.succAbove_ne u b h

theorem removeEar_glueEar {n : ℕ} (T' : Triangulation n) (u : Fin (n + 1)) (hn : 3 ≤ n) :
    (glueEar T' u hn).removeEar u (isExternal_glueEar T' u hn) hn = T' := by
  ext e
  simp only [removeEar, glueEar, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hint, heq | ⟨d, hd, hmap⟩⟩
    · exfalso
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk] at heq
        exact ((isInternalEdge_succAbove_iff hn u a b).mp hint).2 heq
    · have := Sym2.map.injective (Fin.succAbove_right_injective (p := u)) hmap
      rwa [← this]
  · intro h
    exact ⟨T'.isInternal e h, Or.inr ⟨e, h, rfl⟩⟩

theorem glueEar_removeEar {n : ℕ} (T : Triangulation (n + 1)) (u : Fin (n + 1))
    (hu : T.IsExternal u) (hn : 3 ≤ n) :
    glueEar (T.removeEar u hu hn) u hn = T := by
  ext e
  simp only [glueEar, removeEar, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨d, ⟨_, hd⟩, rfl⟩)
    · exact isExternal_neighbors_diag (by omega) hu
    · exact hd
  · intro he
    by_cases hpn : e = s(cwPrev u, cwNext u)
    · exact Or.inl hpn
    · right
      induction e using Sym2.ind with
      | _ x y =>
        have hxu : x ≠ u := fun h ↦ (isExternal_iff.mp hu) y (h ▸ he)
        have hyu : y ≠ u := fun h ↦ (isExternal_iff.mp hu) x (by rw [← h, Sym2.eq_swap]; exact he)
        obtain ⟨x', rfl⟩ := Fin.exists_succAbove_eq hxu
        obtain ⟨y', rfl⟩ := Fin.exists_succAbove_eq hyu
        refine ⟨s(x', y'), ⟨(isInternalEdge_succAbove_iff hn u x' y').mpr
          ⟨T.isInternal _ he, hpn⟩, by rwa [Sym2.map_mk]⟩, Sym2.map_mk _ _ _⟩

/-- The canonical sorted triple of the ear triangle `{cwPrev u, u, cwNext u}`. -/
@[expose] def earTriple {n : ℕ} (u : Fin (n + 1)) : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
  if u.val = 0 then (u, cwNext u, cwPrev u)
  else if u.val = n then (cwNext u, cwPrev u, u)
  else (cwPrev u, u, cwNext u)

private theorem eq_sorted_triple_of_finset_eq {α : Type*} [LinearOrder α]
    {a b c p q r : α} (hab : a < b) (hbc : b < c) (hpq : p < q) (hqr : q < r)
    (hsame : ({a, b, c} : Finset α) = {p, q, r}) : (a, b, c) = (p, q, r) := by
  have ha_mem : a ∈ ({p, q, r} : Finset α) := hsame ▸ by simp
  have hb_mem : b ∈ ({p, q, r} : Finset α) := hsame ▸ by simp
  have hc_mem : c ∈ ({p, q, r} : Finset α) := hsame ▸ by simp
  have hp_mem : p ∈ ({a, b, c} : Finset α) := hsame.symm ▸ by simp
  have hr_mem : r ∈ ({a, b, c} : Finset α) := hsame.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem hc_mem hp_mem hr_mem
  have hap : a = p := le_antisymm
    (by
      rcases hp_mem with rfl | rfl | rfl
      · exact le_rfl
      · exact hab.le
      · exact (lt_trans hab hbc).le)
    (by
      rcases ha_mem with rfl | rfl | rfl
      · exact le_rfl
      · exact hpq.le
      · exact (lt_trans hpq hqr).le)
  have hcr : c = r := le_antisymm
    (by
      rcases hc_mem with rfl | rfl | rfl
      · exact (lt_trans hpq hqr).le
      · exact hqr.le
      · exact le_rfl)
    (by
      rcases hr_mem with rfl | rfl | rfl
      · exact (lt_trans hab hbc).le
      · exact hbc.le
      · exact le_rfl)
  have hbq : b = q := by
    rcases hb_mem with rfl | rfl | rfl
    · exfalso; rw [hap] at hab; exact lt_irrefl _ hab
    · rfl
    · exfalso; rw [hcr] at hbc; exact lt_irrefl _ hbc
  exact Prod.ext hap (Prod.ext hbq hcr)

/-- Exact triangle decomposition under ear removal: `T.triangles` is the ear triangle at `u`
disjointly united with the image of `(T - u).triangles` under `u.succAbove`. -/
theorem triangles_eq_removeEar {n : ℕ} (T : Triangulation (n + 1)) (u : Fin (n + 1))
    (hu : T.IsExternal u) (hn : 3 ≤ n) :
    T.triangles = insert (earTriple u)
      ((T.removeEar u hu hn).triangles.image
        (fun t ↦ (u.succAbove t.1, u.succAbove t.2.1, u.succAbove t.2.2))) := by
  have hear_mem : earTriple u ∈ T.triangles := by
    have hpn : T.isEdge (cwPrev u) (cwNext u) :=
      isEdge_iff.mpr (Or.inr (isExternal_neighbors_diag (by omega) hu))
    have hup : T.isEdge u (cwPrev u) :=
      isEdge_iff.mpr (Or.inl (isBoundaryAdj_iff.mpr (Or.inr (cwDist_cwPrev_self (by omega) u))))
    have hun : T.isEdge u (cwNext u) :=
      isEdge_iff.mpr (Or.inl (isBoundaryAdj_iff.mpr (Or.inl (cwDist_cwNext (by omega) u))))
    unfold earTriple
    split_ifs with h0 hn'
    · rw [mem_triangles_iff]
      refine ⟨?_, ?_, hun, isEdge_symm hpn, hup⟩
      · simp [Fin.lt_def, cwNext_val, h0, Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
      · simp [Fin.lt_def, cwNext_val, cwPrev_val, h0, Nat.mod_eq_of_lt (by omega : 1 < n + 1),
          Nat.mod_eq_of_lt (by omega : n < n + 1)]; omega
    · rw [mem_triangles_iff]
      have hmod : (n + n) % (n + 1) = n - 1 := by
        rw [show n + n = (n - 1) + (n + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨?_, ?_, isEdge_symm hpn, isEdge_symm hup, isEdge_symm hun⟩
      · simp [Fin.lt_def, cwNext_val, cwPrev_val, hn', Nat.mod_self, hmod]; omega
      · simp [Fin.lt_def, cwPrev_val, hn', hmod]; omega
    · rw [mem_triangles_iff]
      have hu_lt : u.val < n := by have := u.isLt; omega
      have hu_pos : 0 < u.val := Nat.pos_of_ne_zero h0
      have hp_val : (cwPrev u).val = u.val - 1 := by
        rw [cwPrev_val]
        have : u.val + (n + 1) - 1 = (u.val - 1) + (n + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hn_val : (cwNext u).val = u.val + 1 := by
        rw [cwNext_val, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by change (cwPrev u).val < u.val; omega,
        by change u.val < (cwNext u).val; omega,
        isEdge_symm hup, hun, hpn⟩
  ext ⟨a, b, c⟩
  simp only [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro ht
    by_cases hu_in : u = a ∨ u = b ∨ u = c
    · left
      rw [mem_triangles_iff] at ht
      rcases ht with ⟨hab, hbc, he1, he2, he3⟩
      have hadj : ∀ x, T.isEdge u x → x = cwNext u ∨ x = cwPrev u := fun x hx ↦
        (isBoundaryAdj_iff_next_or_prev (by omega)).mp
          (isExternal_iff_edge_imp_boundary.mp hu x hx)
      have hset : ({a, b, c} : Finset (Fin (n + 1))) = {u, cwPrev u, cwNext u} := by
        rcases hu_in with rfl | rfl | rfl
        · have hb := hadj b he1; have hc := hadj c he3; have hbc_ne : b ≠ c := ne_of_lt hbc
          rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
          · exact absurd rfl hbc_ne
          · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · rfl
          · exact absurd rfl hbc_ne
        · have ha := hadj a (isEdge_symm he1); have hc := hadj c he2
          have hac_ne : a ≠ c := ne_of_lt (lt_trans hab hbc)
          rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
          · exact absurd rfl hac_ne
          · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · exact absurd rfl hac_ne
        · have ha := hadj a (isEdge_symm he3); have hb := hadj b (isEdge_symm he2)
          have hab_ne : a ≠ b := ne_of_lt hab
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab_ne
          · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · exact absurd rfl hab_ne
      have hear_tri := isTriangle_iff.mp (mem_triangles.mp hear_mem)
      have hear_set : ({(earTriple u).1, (earTriple u).2.1, (earTriple u).2.2} :
          Finset (Fin (n + 1))) = {u, cwPrev u, cwNext u} := by
        unfold earTriple
        split_ifs <;> (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      exact eq_sorted_triple_of_finset_eq hab hbc hear_tri.1 hear_tri.2.1
        (hset.trans hear_set.symm)
    · right
      push Not at hu_in
      obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hu_in.1.symm
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hu_in.2.1.symm
      obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hu_in.2.2.symm
      rw [mem_triangles_iff] at ht
      rcases ht with ⟨hab, hbc, he1, he2, he3⟩
      refine ⟨(a', b', c'), ?_, rfl⟩
      rw [mem_triangles_iff]
      exact ⟨Fin.succAbove_lt_succAbove_iff.mp hab, Fin.succAbove_lt_succAbove_iff.mp hbc,
        (isEdge_removeEar_iff T u hu hn a' b').mpr he1,
        (isEdge_removeEar_iff T u hu hn b' c').mpr he2,
        (isEdge_removeEar_iff T u hu hn a' c').mpr he3⟩
  · rintro (heq | ⟨⟨a', b', c'⟩, ht', heq⟩)
    · rw [heq]; exact hear_mem
    · rw [Prod.mk.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      rw [mem_triangles_iff] at ht' ⊢
      rcases ht' with ⟨hab, hbc, he1, he2, he3⟩
      exact ⟨Fin.succAbove_lt_succAbove_iff.mpr hab, Fin.succAbove_lt_succAbove_iff.mpr hbc,
        (isEdge_removeEar_iff T u hu hn a' b').mp he1,
        (isEdge_removeEar_iff T u hu hn b' c').mp he2,
        (isEdge_removeEar_iff T u hu hn a' c').mp he3⟩

theorem earTriple_notMem_removeEar_image {n : ℕ} (T : Triangulation (n + 1)) (u : Fin (n + 1))
    (hu : T.IsExternal u) (hn : 3 ≤ n) :
    earTriple u ∉ (T.removeEar u hu hn).triangles.image
      (fun t ↦ (u.succAbove t.1, u.succAbove t.2.1, u.succAbove t.2.2)) := by
  intro h
  rcases Finset.mem_image.mp h with ⟨t, _, heq⟩
  unfold earTriple at heq
  split_ifs at heq with h0 hn'
  · exact Fin.succAbove_ne u t.1 (congrArg Prod.fst heq)
  · exact Fin.succAbove_ne u t.2.2 (congrArg (fun p ↦ p.2.2) heq)
  · exact Fin.succAbove_ne u t.2.1 (congrArg (fun p ↦ p.2.1) heq)

theorem earTriple_weight {n : ℕ} (f : TriangleWeightFn) (w : Fin (n + 1) → ℝ)
    (u : Fin (n + 1)) :
    f.val (w (earTriple u).1) (w (earTriple u).2.1) (w (earTriple u).2.2) =
      f.val (w (cwPrev u)) (w u) (w (cwNext u)) := by
  unfold earTriple
  split_ifs
  · dsimp; rw [f.symm_cyc, f.symm_cyc]
  · dsimp; rw [f.symm_cyc]
  · rfl

/-- Weight decomposition under ear removal (`main.tex:258-264`). -/
theorem triangulationWeight_eq_removeEar_add {n : ℕ} (f : TriangleWeightFn) (w : Fin (n + 1) → ℝ)
    (T : Triangulation (n + 1)) (u : Fin (n + 1)) (hu : T.IsExternal u) (hn : 3 ≤ n) :
    triangulationWeight f w T =
      triangulationWeight f (w ∘ u.succAbove) (T.removeEar u hu hn) +
        f.val (w (cwPrev u)) (w u) (w (cwNext u)) := by
  rw [triangulationWeight_eq_sum, triangulationWeight_eq_sum,
    triangles_eq_removeEar T u hu hn,
    Finset.sum_insert (earTriple_notMem_removeEar_image T u hu hn),
    Finset.sum_image, earTriple_weight, add_comm]
  · rfl
  · intro x _ y _ h
    rw [Prod.mk.injEq, Prod.mk.injEq] at h
    rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
    dsimp at h
    have hi := Fin.succAbove_right_injective (p := u)
    rw [hi h.1, hi h.2.1, hi h.2.2]

theorem triangulationWeight_glueEar {n : ℕ} (f : TriangleWeightFn) (w : Fin (n + 1) → ℝ)
    (T' : Triangulation n) (u : Fin (n + 1)) (hn : 3 ≤ n) :
    triangulationWeight f w (glueEar T' u hn) =
      triangulationWeight f (w ∘ u.succAbove) T' +
        f.val (w (cwPrev u)) (w u) (w (cwNext u)) := by
  rw [triangulationWeight_eq_removeEar_add f w (glueEar T' u hn) u
    (isExternal_glueEar T' u hn) hn, removeEar_glueEar]

/-- Optimal substructure under ear removal (`main.tex:261-262`): if `T` is optimal for `P(n + 1)`
and `u` is external in `T`, then `T - u` is optimal for `P - u`. -/
theorem IsOptimal.removeEar {n : ℕ} {f : TriangleWeightFn} {w : Fin (n + 1) → ℝ}
    {T : Triangulation (n + 1)} (hopt : IsOptimal f w T) {u : Fin (n + 1)}
    (hu : T.IsExternal u) (hn : 3 ≤ n) :
    IsOptimal f (w ∘ u.succAbove) (T.removeEar u hu hn) := by
  rw [isOptimal_iff] at hopt ⊢
  intro T'
  have hle := hopt (glueEar T' u hn)
  rw [triangulationWeight_eq_removeEar_add f w T u hu hn,
    triangulationWeight_glueEar f w T' u hn] at hle
  linarith

/-! ### Section 2: Apex Weight Decomposition and Cyclic Rotation -/

/-- Weight decomposition at the unique apex `m` on the base edge `(0, n - 1)`. -/
theorem triangulationWeight_eq_apex_decomp {n : ℕ} (hn : 3 ≤ n) (f : TriangleWeightFn)
    (w : Fin n → ℝ) (T : Triangulation n) (m : Fin n)
    (hm1 : 0 < m.val) (hm2 : m.val + 1 < n)
    (h0m : T.isEdge ⟨0, by omega⟩ m) (hmn : T.isEdge m ⟨n - 1, by omega⟩) :
    triangulationWeight f w T =
      f.val (w ⟨0, by omega⟩) (w m) (w ⟨n - 1, by omega⟩) +
      (if hL : 2 ≤ m.val then
        triangulationWeight f (w ∘ leftEmb m.val m.isLt) (T.splitLeft m.val hL m.isLt h0m)
      else 0) +
      (if hR : m.val + 2 < n then
        triangulationWeight f (w ∘ tailEmb m.val m.isLt) (T.splitTail m.val hR hmn)
      else 0) := by
  rw [triangulationWeight_eq_sum, triangles_eq_apex_decomp hn T m hm1 hm2 h0m hmn]
  set Lset := if hL : 2 ≤ m.val then
    (T.splitLeft m.val hL m.isLt h0m).triangles.image
      (fun t ↦ (leftEmb m.val m.isLt t.1, leftEmb m.val m.isLt t.2.1,
        leftEmb m.val m.isLt t.2.2)) else ∅
  set Rset := if hR : m.val + 2 < n then
    (T.splitTail m.val hR hmn).triangles.image
      (fun t ↦ (tailEmb m.val m.isLt t.1, tailEmb m.val m.isLt t.2.1,
        tailEmb m.val m.isLt t.2.2)) else ∅
  have hnotMem : (⟨0, by omega⟩, m, ⟨n - 1, by omega⟩) ∉ Lset ∪ Rset := by
    simp only [Finset.mem_union, not_or]
    constructor
    · intro h; dsimp [Lset] at h; split_ifs at h with hL
      · rcases Finset.mem_image.mp h with ⟨t, _, heq⟩
        have hc := congrArg (fun p ↦ p.2.2.val) heq
        simp only [leftEmb_val] at hc; have := t.2.2.isLt; omega
      · simp at h
    · intro h; dsimp [Rset] at h; split_ifs at h with hR
      · rcases Finset.mem_image.mp h with ⟨t, _, heq⟩
        have ha := congrArg (fun p ↦ p.1.val) heq
        simp only [tailEmb_val] at ha; omega
      · simp at h
  have hdisj : Disjoint Lset Rset := by
    rw [Finset.disjoint_left]
    intro t htL htR
    dsimp [Lset] at htL; dsimp [Rset] at htR
    split_ifs at htL with hL <;> split_ifs at htR with hR
    · rcases Finset.mem_image.mp htL with ⟨⟨t1, t2, t3⟩, htL', rfl⟩
      rcases Finset.mem_image.mp htR with ⟨tR, _, heq⟩
      rw [mem_triangles_iff] at htL'
      have ha := congrArg (fun p ↦ p.1.val) heq
      simp only [leftEmb_val, tailEmb_val] at ha
      have : t1.val < t2.val := htL'.1; have : t2.val < t3.val := htL'.2.1
      have := t3.isLt; omega
    · simp at htR
    · simp at htL
    · simp at htL
  rw [Finset.sum_insert hnotMem, Finset.sum_union hdisj, add_assoc]
  congr 1
  congr 1
  · dsimp [Lset]; split_ifs with hL
    · rw [triangulationWeight_eq_sum, Finset.sum_image]
      · rfl
      · intro x _ y _ h
        rw [Prod.mk.injEq, Prod.mk.injEq] at h
        rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
        dsimp at h
        have hi := (leftEmb m.val m.isLt).injective
        rw [hi h.1, hi h.2.1, hi h.2.2]
    · simp
  · dsimp [Rset]; split_ifs with hR
    · rw [triangulationWeight_eq_sum, Finset.sum_image]
      · rfl
      · intro x _ y _ h
        rw [Prod.mk.injEq, Prod.mk.injEq] at h
        rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
        dsimp at h
        have hi := (tailEmb m.val m.isLt).injective
        rw [hi h.1, hi h.2.1, hi h.2.2]
    · simp

/-- Rotation preserves triangulation weights. -/
theorem triangulationWeight_rotate {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (k : ℕ) (T : Triangulation n) :
    triangulationWeight f w (T.rotate k) = triangulationWeight f (w ∘ cwShift k) T := by
  rw [triangulationWeight_eq_sum, triangulationWeight_eq_sum]
  let sortTriple : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t ↦
    let a := cwShift k t.1; let b := cwShift k t.2.1; let c := cwShift k t.2.2
    if a < b then
      if b < c then (a, b, c)
      else if a < c then (a, c, b)
      else (c, a, b)
    else
      if a < c then (b, a, c)
      else if b < c then (b, c, a)
      else (c, b, a)
  have hval : ∀ t : Fin n × Fin n × Fin n,
      f.val (w (sortTriple t).1) (w (sortTriple t).2.1) (w (sortTriple t).2.2) =
        f.val (w (cwShift k t.1)) (w (cwShift k t.2.1)) (w (cwShift k t.2.2)) := by
    intro ⟨a, b, c⟩
    dsimp [sortTriple]
    split_ifs
    · rfl
    · exact f.symm₂₃ _ _ _
    · rw [f.symm_cyc]
    · exact f.symm₁₂ _ _ _
    · rw [f.symm_cyc, f.symm_cyc]
    · exact f.symm₁₃ _ _ _
  have hsort_set : ∀ t : Fin n × Fin n × Fin n,
      ({(sortTriple t).1, (sortTriple t).2.1, (sortTriple t).2.2} : Finset (Fin n)) =
        {cwShift k t.1, cwShift k t.2.1, cwShift k t.2.2} := by
    intro ⟨a, b, c⟩
    dsimp [sortTriple]
    split_ifs
    · rfl
    · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hinj_shift := cwShift_injective (n := n) k
  have hmem : ∀ t ∈ T.triangles, sortTriple t ∈ (T.rotate k).triangles := by
    intro ⟨a, b, c⟩ ht
    rw [mem_triangles_iff] at ht
    rcases ht with ⟨hab, hbc, he1, he2, he3⟩
    have h1 := (isEdge_rotate k T a b).mpr he1
    have h2 := (isEdge_rotate k T b c).mpr he2
    have h3 := (isEdge_rotate k T a c).mpr he3
    have hne1 : cwShift k a ≠ cwShift k b := hinj_shift.ne (ne_of_lt hab)
    have hne2 : cwShift k b ≠ cwShift k c := hinj_shift.ne (ne_of_lt hbc)
    have hne3 : cwShift k a ≠ cwShift k c := hinj_shift.ne (ne_of_lt (lt_trans hab hbc))
    dsimp [sortTriple]
    split_ifs with c1 c2 c3 c4 c5 <;> rw [mem_triangles_iff]
    · exact ⟨c1, c2, h1, h2, h3⟩
    · exact ⟨c3, lt_of_le_of_ne (le_of_not_gt c2) hne2.symm, h3, isEdge_symm h2, h1⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt c3) hne3.symm, c1, isEdge_symm h3, h1, isEdge_symm h2⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt c1) hne1.symm, c4, isEdge_symm h1, h3, h2⟩
    · exact ⟨c5, lt_of_le_of_ne (le_of_not_gt c4) hne3.symm, h2, isEdge_symm h3, isEdge_symm h1⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt c5) hne2.symm,
        lt_of_le_of_ne (le_of_not_gt c1) hne1.symm, isEdge_symm h2, isEdge_symm h1, isEdge_symm h3⟩
  have hset_eq : (T.rotate k).triangles = T.triangles.image sortTriple := by
    refine Finset.eq_of_subset_of_card_le ?_
      (Finset.card_le_card (Finset.image_subset_iff.mpr hmem))
    intro ⟨x, y, z⟩ hxyz
    by_cases hn0 : n = 0
    · subst hn0; exact Fin.elim0 x
    · let k' := n - k % n
      have hk_inv : ∀ u : Fin n, cwShift k (cwShift k' u) = u := by
        intro u; rw [cwShift_add]
        have hklt : k % n < n := Nat.mod_lt k (Nat.pos_of_ne_zero hn0)
        have h1 : k' + k = (k / n + 1) * n := by
          have hdm := Nat.div_add_mod k n
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / n) n]; dsimp [k']; omega
        ext; rw [cwShift_val, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
      let x' := cwShift k' x; let y' := cwShift k' y; let z' := cwShift k' z
      rw [mem_triangles_iff] at hxyz
      rcases hxyz with ⟨hxy, hyz, he1, he2, he3⟩
      have h1' : T.isEdge x' y' := by rw [← isEdge_rotate k T, hk_inv, hk_inv]; exact he1
      have h2' : T.isEdge y' z' := by rw [← isEdge_rotate k T, hk_inv, hk_inv]; exact he2
      have h3' : T.isEdge x' z' := by rw [← isEdge_rotate k T, hk_inv, hk_inv]; exact he3
      have hne1 : x' ≠ y' := fun h ↦
        ne_of_lt hxy (by rw [← hk_inv x, ← hk_inv y]; exact congrArg (cwShift k) h)
      have hne2 : y' ≠ z' := fun h ↦
        ne_of_lt hyz (by rw [← hk_inv y, ← hk_inv z]; exact congrArg (cwShift k) h)
      have hne3 : x' ≠ z' := fun h ↦
        ne_of_lt (lt_trans hxy hyz) (by rw [← hk_inv x, ← hk_inv z]; exact congrArg (cwShift k) h)
      let pre : Fin n × Fin n × Fin n :=
        if x' < y' then
          if y' < z' then (x', y', z')
          else if x' < z' then (x', z', y')
          else (z', x', y')
        else
          if x' < z' then (y', x', z')
          else if y' < z' then (y', z', x')
          else (z', y', x')
      have hpre_mem : pre ∈ T.triangles := by
        dsimp [pre]; split_ifs with c1 c2 c3 c4 c5 <;> rw [mem_triangles_iff]
        · exact ⟨c1, c2, h1', h2', h3'⟩
        · exact ⟨c3, lt_of_le_of_ne (le_of_not_gt c2) hne2.symm, h3', isEdge_symm h2', h1'⟩
        · exact ⟨lt_of_le_of_ne (le_of_not_gt c3) hne3.symm, c1,
            isEdge_symm h3', h1', isEdge_symm h2'⟩
        · exact ⟨lt_of_le_of_ne (le_of_not_gt c1) hne1.symm, c4, isEdge_symm h1', h3', h2'⟩
        · exact ⟨c5, lt_of_le_of_ne (le_of_not_gt c4) hne3.symm,
            h2', isEdge_symm h3', isEdge_symm h1'⟩
        · exact ⟨lt_of_le_of_ne (le_of_not_gt c5) hne2.symm,
            lt_of_le_of_ne (le_of_not_gt c1) hne1.symm,
            isEdge_symm h2', isEdge_symm h1', isEdge_symm h3'⟩
      have hpre_set : ({pre.1, pre.2.1, pre.2.2} : Finset (Fin n)) = {x', y', z'} := by
        dsimp [pre]
        split_ifs
        · rfl
        · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [Finset.mem_image]
      refine ⟨pre, hpre_mem, ?_⟩
      have hst_tri := isTriangle_iff.mp (mem_triangles.mp (hmem pre hpre_mem))
      have hset1 : ({(sortTriple pre).1, (sortTriple pre).2.1, (sortTriple pre).2.2} :
          Finset (Fin n)) = {x, y, z} := by
        rw [hsort_set pre]
        have himg := congrArg (Finset.image (cwShift k)) hpre_set
        simpa [Finset.image_insert, Finset.image_singleton, x', y', z', hk_inv] using himg
      exact eq_sorted_triple_of_finset_eq hst_tri.1 hst_tri.2.1 hxy hyz hset1
  have hinj_on : Set.InjOn sortTriple (T.triangles : Set (Fin n × Fin n × Fin n)) := by
    intro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
    rw [Finset.mem_coe, mem_triangles_iff] at h₁ h₂
    have hset : ({cwShift k a₁, cwShift k b₁, cwShift k c₁} : Finset (Fin n)) =
        {cwShift k a₂, cwShift k b₂, cwShift k c₂} := by
      rw [← hsort_set (a₁, b₁, c₁), heq, hsort_set (a₂, b₂, c₂)]
    have hset' : ({a₁, b₁, c₁} : Finset (Fin n)) = {a₂, b₂, c₂} := by
      ext u
      have hu : cwShift k u ∈ ({cwShift k a₁, cwShift k b₁, cwShift k c₁} : Finset (Fin n)) ↔
          cwShift k u ∈ ({cwShift k a₂, cwShift k b₂, cwShift k c₂} : Finset (Fin n)) := by
        rw [hset]
      simpa [hinj_shift.eq_iff] using hu
    exact eq_sorted_triple_of_finset_eq h₁.1 h₁.2.1 h₂.1 h₂.2.1 hset'
  rw [hset_eq, Finset.sum_image hinj_on]
  exact Finset.sum_congr rfl (fun t _ ↦ hval t)

theorem IsOptimal.rotate {n : ℕ} {f : TriangleWeightFn} {w : Fin n → ℝ}
    {T : Triangulation n} (hopt : IsOptimal f w T) (k : ℕ) :
    IsOptimal f (w ∘ cwShift k) (T.rotate (n - k % n)) := by
  rw [isOptimal_iff] at hopt ⊢
  by_cases hn0 : n = 0
  · subst hn0
    intro T'
    exact le_of_eq (by
      congr 1; ext e; induction e using Sym2.ind with | _ u _ => exact Fin.elim0 u)
  · intro T'
    have hk_inv : ∀ u : Fin n, cwShift k (cwShift (n - k % n) u) = u := by
      intro u; rw [cwShift_add]
      have hklt : k % n < n := Nat.mod_lt k (Nat.pos_of_ne_zero hn0)
      have h1 : n - k % n + k = (k / n + 1) * n := by
        have hdm := Nat.div_add_mod k n
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / n) n]; omega
      ext; rw [cwShift_val, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    have hrot_inv : (T.rotate (n - k % n)).rotate k = T := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        have h1 := mem_diags_rotate k (T.rotate (n - k % n)) (cwShift (n - k % n) u)
          (cwShift (n - k % n) v)
        rw [hk_inv, hk_inv, mem_diags_rotate] at h1
        exact h1
    have hle := hopt (T'.rotate k)
    rw [triangulationWeight_rotate f w k T'] at hle
    have hT : triangulationWeight f (w ∘ cwShift k) (T.rotate (n - k % n)) =
        triangulationWeight f w T := by
      rw [← triangulationWeight_rotate f w k (T.rotate (n - k % n)), hrot_inv]
    linarith

/-! ### Section 3: Additive Weight Degree Identity (`main.tex:166-171`) -/

/-- For every vertex `u` in a triangulation `T` of `P(n)` (`n ≥ 3`), the number of triangles
containing `u` equals `internalDegree u + 1 = degree u - 1`. -/
theorem triangleCount_eq_internalDegree_add_one {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n)
    (u : Fin n) : T.triangleCount u = T.internalDegree u + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst hn3
      have hd0 : T.internalDegree u = 0 := by
        rw [internalDegree_eq_card, diags_eq_empty_three]; simp
      have ht1 : T.triangles = {((0 : Fin 3), (1 : Fin 3), (2 : Fin 3))} := by
        ext ⟨a, b, c⟩
        simp only [mem_triangles_iff, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, hbc, _⟩
          have := a.isLt; have := b.isLt; have := c.isLt
          have : a.val < b.val := hab; have : b.val < c.val := hbc
          exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
        · rintro ⟨rfl, rfl, rfl⟩
          refine ⟨by decide, by decide, ?_, ?_, ?_⟩
          · apply isEdge_iff.mpr; left; rw [isBoundaryAdj_iff]; left
            rw [cwDist_of_le (by decide)]; decide
          · apply isEdge_iff.mpr; left; rw [isBoundaryAdj_iff]; left
            rw [cwDist_of_le (by decide)]; decide
          · apply isEdge_iff.mpr; left; rw [isBoundaryAdj_iff]; right
            rw [cwDist_of_lt_symm (by decide)]; decide
      rw [hd0, triangleCount_eq_card, ht1]
      have hu : u = (0 : Fin 3) ∨ u = (1 : Fin 3) ∨ u = (2 : Fin 3) := by
        have := u.isLt
        have h : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
        rcases h with h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
      simp only [Finset.filter_singleton, hu, ↓reduceIte, Finset.card_singleton]
    · obtain ⟨e₁, e₂, hne, he₁, he₂⟩ := exists_two_external (by omega) T
      have hex : ∃ v : Fin n, v ≠ u ∧ T.IsExternal v := by
        by_cases h1 : e₁ = u
        · exact ⟨e₂, h1 ▸ hne.symm, he₂⟩
        · exact ⟨e₁, h1, he₁⟩
      obtain ⟨v, hvu, hv⟩ := hex
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hvu.symm
      let T' := T.removeEar v hv (by omega)
      have htc : T.triangleCount (v.succAbove u') =
          T'.triangleCount u' +
          if v.succAbove u' = cwPrev v ∨ v.succAbove u' = cwNext v then 1 else 0 := by
        rw [triangleCount_eq_card, triangleCount_eq_card,
          triangles_eq_removeEar T v hv (by omega), Finset.filter_insert]
        have hpred : (v.succAbove u' = (earTriple v).1 ∨ v.succAbove u' = (earTriple v).2.1 ∨
            v.succAbove u' = (earTriple v).2.2) ↔
            (v.succAbove u' = cwPrev v ∨ v.succAbove u' = cwNext v) := by
          unfold earTriple
          have hne_v : v.succAbove u' ≠ v := Fin.succAbove_ne v u'
          split_ifs <;> simp [hne_v] <;> tauto
        have hfilt_img : ((T'.triangles.image
              (fun t ↦ (v.succAbove t.1, v.succAbove t.2.1, v.succAbove t.2.2))).filter
              (fun t ↦ v.succAbove u' = t.1 ∨ v.succAbove u' = t.2.1 ∨
                v.succAbove u' = t.2.2)).card =
            (T'.triangles.filter (fun t ↦ u' = t.1 ∨ u' = t.2.1 ∨ u' = t.2.2)).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective]
          · congr 1; ext t; simp [Fin.succAbove_right_injective.eq_iff]
          · intro x y h
            rw [Prod.mk.injEq, Prod.mk.injEq] at h
            rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
            dsimp at h
            have hi := Fin.succAbove_right_injective (p := v)
            rw [hi h.1, hi h.2.1, hi h.2.2]
        by_cases hpn : v.succAbove u' = cwPrev v ∨ v.succAbove u' = cwNext v
        · have hpred' : v.succAbove u' = (earTriple v).1 ∨ v.succAbove u' = (earTriple v).2.1 ∨
              v.succAbove u' = (earTriple v).2.2 := hpred.mpr hpn
          simp only [hpred', hpn, ↓reduceIte]
          rw [Finset.card_insert_of_notMem, hfilt_img]
          intro hm
          exact earTriple_notMem_removeEar_image T v hv (by omega) (Finset.mem_filter.mp hm).1
        · have hpred' : ¬ (v.succAbove u' = (earTriple v).1 ∨ v.succAbove u' = (earTriple v).2.1 ∨
              v.succAbove u' = (earTriple v).2.2) := mt hpred.mp hpn
          simp only [hpred', hpn, ↓reduceIte, Nat.add_zero]
          exact hfilt_img
      have hid : T.internalDegree (v.succAbove u') =
          T'.internalDegree u' +
          if v.succAbove u' = cwPrev v ∨ v.succAbove u' = cwNext v then 1 else 0 := by
        rw [internalDegree_eq_card, internalDegree_eq_card]
        have hnp_ne : cwPrev v ≠ cwNext v :=
          isInternalEdge_ne (T.isInternal _ (isExternal_neighbors_diag (by omega) hv))
        have hset : Finset.univ.filter (fun y : Fin (n' + 1) ↦ s(v.succAbove u', y) ∈ T.diags) =
            (Finset.univ.filter (fun y' : Fin n' ↦ s(u', y') ∈ T'.diags)).image v.succAbove ∪
            (if v.succAbove u' = cwPrev v then {cwNext v}
             else if v.succAbove u' = cwNext v then {cwPrev v} else ∅) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image]
          constructor
          · intro hy
            have hyv : y ≠ v := by
              intro h; rw [h, Sym2.eq_swap] at hy
              exact (isExternal_iff.mp hv) (v.succAbove u') hy
            obtain ⟨y', rfl⟩ := Fin.exists_succAbove_eq hyv
            by_cases hpn : s(v.succAbove u', v.succAbove y') = s(cwPrev v, cwNext v)
            · right
              rw [Sym2.eq_iff] at hpn
              rcases hpn with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp [h1, h2]
              · simp [h1, h2, hnp_ne.symm]
            · left
              refine ⟨y', ?_, rfl⟩
              simp only [T', removeEar, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk]
              exact ⟨(isInternalEdge_succAbove_iff (by omega) v u' y').mpr
                ⟨T.isInternal _ hy, hpn⟩, hy⟩
          · rintro (⟨y', hy', rfl⟩ | hspecial)
            · simp only [T', removeEar, Finset.mem_filter, Finset.mem_univ, true_and,
                Sym2.map_mk] at hy'
              exact hy'.2
            · split_ifs at hspecial with h1 h2
              · simp only [Finset.mem_singleton] at hspecial
                rw [h1, hspecial]; exact isExternal_neighbors_diag (by omega) hv
              · simp only [Finset.mem_singleton] at hspecial
                rw [h2, hspecial, Sym2.eq_swap]; exact isExternal_neighbors_diag (by omega) hv
              · simp at hspecial
        have hdisj : Disjoint
            ((Finset.univ.filter (fun y' : Fin n' ↦ s(u', y') ∈ T'.diags)).image v.succAbove)
            (if v.succAbove u' = cwPrev v then {cwNext v}
             else if v.succAbove u' = cwNext v then {cwPrev v} else ∅) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rcases Finset.mem_image.mp hy1 with ⟨y', hy', rfl⟩
          simp only [T', removeEar, Finset.mem_filter, Finset.mem_univ, true_and,
            Sym2.map_mk] at hy'
          have hne := ((isInternalEdge_succAbove_iff (by omega) v u' y').mp hy'.1).2
          split_ifs at hy2 with h1 h2
          · simp only [Finset.mem_singleton] at hy2
            exact hne (by rw [h1, hy2])
          · simp only [Finset.mem_singleton] at hy2
            exact hne (by rw [h2, hy2, Sym2.eq_swap])
          · simp at hy2
        rw [hset, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (Fin.succAbove_right_injective (p := v))]
        by_cases h1 : v.succAbove u' = cwPrev v
        · simp [h1]
        · by_cases h2 : v.succAbove u' = cwNext v
          · simp [h2, hnp_ne.symm]
          · simp [h1, h2]
      have hih := ih n' (by omega) (by omega) T' u'
      omega

theorem triangleCount_eq_degree_sub_one {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) (u : Fin n) :
    T.triangleCount u = T.degree u - 1 := by
  rw [triangleCount_eq_internalDegree_add_one hn, degree_eq_internalDegree_add_two hn]
  omega

/-- The additive triangulation weight equals `∑ v, triangleCount v * w v` (`main.tex:166-168`). -/
theorem additiveWeight_eq_sum_triangleCount {n : ℕ} (w : Fin n → ℝ) (T : Triangulation n) :
    triangulationWeight additiveWeight w T = ∑ v : Fin n, (T.triangleCount v : ℝ) * w v := by
  rw [triangulationWeight_eq_sum]
  simp only [additiveWeight_val]
  have h1 : ∀ t ∈ T.triangles,
      w t.1 + w t.2.1 + w t.2.2 =
        ∑ v : Fin n, if v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 then w v else 0 := by
    intro ⟨a, b, c⟩ ht
    rw [mem_triangles_iff] at ht
    rcases ht with ⟨hab, hbc, _⟩
    have hne1 : a ≠ b := ne_of_lt hab
    have hne2 : b ≠ c := ne_of_lt hbc
    have hne3 : a ≠ c := ne_of_lt (lt_trans hab hbc)
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun v : Fin n ↦ v = a ∨ v = b ∨ v = c) = {a, b, c} := by
      ext v; simp
    rw [hf, Finset.sum_insert (by simp [hne1, hne3]), Finset.sum_insert (by simp [hne2]),
      Finset.sum_singleton, add_assoc]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [triangleCount_eq_card, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- The additive triangulation weight equals `∑ v, (degree v - 1) * w v` (`main.tex:168-170`). -/
theorem additiveWeight_eq_sum_degree_sub_one {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ)
    (T : Triangulation n) :
    triangulationWeight additiveWeight w T = ∑ v : Fin n, ((T.degree v - 1 : ℕ) : ℝ) * w v := by
  rw [additiveWeight_eq_sum_triangleCount]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [triangleCount_eq_degree_sub_one hn]

end Triangulation

end Papers.arxiv_2104_01777

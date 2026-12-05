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

public import Papers.arxiv_2104_01777.EarOps

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Diagonal Splitting, Gluing, and Optimal Substructure

Splitting and gluing triangulations along an internal diagonal `s(0, k)` (`2 ≤ k ≤ n - 2`),
together with exact weight decomposition and optimal substructure on both halves
(`main.tex:340-343`).

## Main definitions

- `Triangulation.glueAtZero`: glue triangulations of `{0, ..., k}` and `{0, k, ..., n - 1}`
  along internal diagonal `s(0, k)`.
- `Triangulation.splitRight`: restrict a triangulation containing `s(0, k)` to the right
  sub-polygon `{0, k, ..., n - 1}`.

## Main results

- `Triangulation.triangulationWeight_splitAtZero`, `Triangulation.triangulationWeight_glueAtZero`:
  additive weight decomposition along an internal diagonal `s(0, k)`.
- `Triangulation.IsOptimal.splitLeft`, `Triangulation.IsOptimal.splitRight`: optimal substructure
  on both halves induced by an internal diagonal (`main.tex:341-343`).
-/

public section

namespace Papers.arxiv_2104_01777

namespace Triangulation

private theorem crosses_orderEmb_mk {m n : ℕ} (e : Fin m ↪o Fin n) (a b c d : Fin m) :
    Crosses s(e a, e b) s(e c, e d) ↔ Crosses s(a, b) s(c, d) := by
  rw [crosses_mk, crosses_mk]
  exact crosses_orderEmb e

private theorem isInternalEdge_leftEmb {n k : ℕ} (hk : k < n) {d : Sym2 (Fin (k + 1))}
    (hd : IsInternalEdge d) :
    IsInternalEdge (Sym2.map (leftEmb (n := n) k hk) d) := by
  induction d using Sym2.ind with
  | _ a b =>
    have hi := isInternalEdge_mk_iff.mp hd
    rw [Sym2.map_mk, isInternalEdge_mk_iff]
    let L := leftEmb (n := n) k hk
    have hlt_case : ∀ {u v : Fin (k + 1)}, u < v → 2 ≤ cwDist u v → 2 ≤ cwDist v u →
        L u ≠ L v ∧ 2 ≤ cwDist (L u) (L v) ∧ 2 ≤ cwDist (L v) (L u) := by
      intro u v huv h1 h2
      rw [cwDist_of_le huv.le] at h1; rw [cwDist_of_lt_symm huv] at h2
      have huv' := L.lt_iff_lt.mpr huv
      rw [cwDist_of_le huv'.le, cwDist_of_lt_symm huv']
      simp only [L, leftEmb_val]
      exact ⟨ne_of_lt huv', by omega, by omega⟩
    rcases lt_or_gt_of_ne hi.1 with hab | hba
    · exact hlt_case hab hi.2.1 hi.2.2
    · have h := hlt_case hba hi.2.2 hi.2.1; exact ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem isInternalEdge_rightEmb {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < n)
    {d : Sym2 (Fin (n - k + 1))} (hd : IsInternalEdge d) :
    IsInternalEdge (Sym2.map (rightEmb (n := n) k hk1 hk2) d) := by
  induction d using Sym2.ind with
  | _ a b =>
    have hi := isInternalEdge_mk_iff.mp hd
    rw [Sym2.map_mk, isInternalEdge_mk_iff]
    let R := rightEmb (n := n) k hk1 hk2
    have hlt_case : ∀ {u v : Fin (n - k + 1)}, u < v → 2 ≤ cwDist u v → 2 ≤ cwDist v u →
        R u ≠ R v ∧ 2 ≤ cwDist (R u) (R v) ∧ 2 ≤ cwDist (R v) (R u) := by
      intro u v huv h1 h2
      rw [cwDist_of_le huv.le] at h1; rw [cwDist_of_lt_symm huv] at h2
      have huv' := R.lt_iff_lt.mpr huv
      rw [cwDist_of_le huv'.le, cwDist_of_lt_symm huv']
      simp only [R, rightEmb_val]
      have hv0 : v.val ≠ 0 := by have : u.val < v.val := huv; omega
      have hvlt : v.val < n - k + 1 := v.isLt
      split_ifs <;> exact ⟨ne_of_lt huv', by omega, by omega⟩
    rcases lt_or_gt_of_ne hi.1 with hab | hba
    · exact hlt_case hab hi.2.1 hi.2.2
    · have h := hlt_case hba hi.2.2 hi.2.1; exact ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Gluing two triangulations `T₁` of `{0, ..., k}` and `T₂` of `{0, k, ..., n - 1}` along
internal diagonal `s(0, k)` (`2 ≤ k ≤ n - 2`). -/
def glueAtZero {n : ℕ} (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ n)
    (T₁ : Triangulation (k + 1)) (T₂ : Triangulation (n - k + 1)) : Triangulation n where
  diags := insert s((⟨0, by omega⟩ : Fin n), (⟨k, by omega⟩ : Fin n))
    (T₁.diags.image (Sym2.map (leftEmb (n := n) k (by omega))) ∪
     T₂.diags.image (Sym2.map (rightEmb (n := n) k (by omega) (by omega))))
  isInternal := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at he
    rcases he with rfl | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [isInternalEdge_mk_iff,
        cwDist_of_le (show (⟨0, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩ from Nat.zero_le k),
        cwDist_of_lt_symm (show (⟨0, by omega⟩ : Fin n) < ⟨k, by omega⟩ by change 0 < k; omega)]
      refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
        by dsimp only; omega, by dsimp only; omega⟩
    · exact isInternalEdge_leftEmb (by omega) (T₁.isInternal _ hd)
    · exact isInternalEdge_rightEmb (by omega) (by omega) (T₂.isInternal _ hd)
  nonCrossing := by
    let L := leftEmb (n := n) k (by omega)
    let R := rightEmb (n := n) k (by omega) (by omega)
    have hL_0k : ∀ d ∈ T₁.diags, ¬ Crosses s(⟨0, by omega⟩, ⟨k, by omega⟩)
        (Sym2.map L d) := by
      intro d _ hc
      induction d using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, crosses_mk, crossesPair_iff, crossesOrdered_iff,
          min_eq_left (show (⟨0, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩ from Nat.zero_le k),
          max_eq_right (show (⟨0, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩ from Nat.zero_le k)] at hc
        rcases hc with ⟨_, _, h3⟩ | ⟨h1, _, _⟩
        · have hmax : (max (L a) (L b)).val ≤ k := by
            rcases max_choice (L a) (L b) with h | h <;> rw [h]
            · simp only [L, leftEmb_val]; exact Nat.le_of_lt_succ a.isLt
            · simp only [L, leftEmb_val]; exact Nat.le_of_lt_succ b.isLt
          change k < _ at h3; omega
        · change _ < 0 at h1; omega
    have hR_val : ∀ x : Fin (n - k + 1), (R x).val = 0 ∨ k ≤ (R x).val := by
      intro x; simp only [R, rightEmb_val]; split_ifs <;> omega
    have hR_0k : ∀ d ∈ T₂.diags, ¬ Crosses s(⟨0, by omega⟩, ⟨k, by omega⟩)
        (Sym2.map R d) := by
      intro d _ hc
      induction d using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, crosses_mk, crossesPair_iff, crossesOrdered_iff,
          min_eq_left (show (⟨0, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩ from Nat.zero_le k),
          max_eq_right (show (⟨0, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩ from Nat.zero_le k)] at hc
        rcases hc with ⟨h1, h2, _⟩ | ⟨h1, _, _⟩
        · rcases min_choice (R a) (R b) with hm | hm <;> rw [hm] at h1 h2
          · rcases hR_val a with h | h <;> (change 0 < _ at h1; change _ < k at h2; omega)
          · rcases hR_val b with h | h <;> (change 0 < _ at h1; change _ < k at h2; omega)
        · change _ < 0 at h1; omega
    have hLR : ∀ d₁ ∈ T₁.diags, ∀ d₂ ∈ T₂.diags,
        ¬ Crosses (Sym2.map L d₁) (Sym2.map R d₂) := by
      intro d₁ _ d₂ _ hc
      induction d₁ using Sym2.ind with
      | _ a b =>
        induction d₂ using Sym2.ind with
        | _ c d =>
          rw [Sym2.map_mk, Sym2.map_mk, crosses_mk, crossesPair_iff, crossesOrdered_iff] at hc
          have hmaxL : (max (L a) (L b)).val ≤ k := by
            rcases max_choice (L a) (L b) with h | h <;> rw [h]
            · simp only [L, leftEmb_val]; exact Nat.le_of_lt_succ a.isLt
            · simp only [L, leftEmb_val]; exact Nat.le_of_lt_succ b.isLt
          have hminR : (min (R c) (R d)).val = 0 ∨ k ≤ (min (R c) (R d)).val := by
            rcases min_choice (R c) (R d) with h | h <;> rw [h]
            · exact hR_val c
            · exact hR_val d
          have hmaxR : (max (R c) (R d)).val = 0 ∨ k ≤ (max (R c) (R d)).val := by
            rcases max_choice (R c) (R d) with h | h <;> rw [h]
            · exact hR_val c
            · exact hR_val d
          rcases hc with ⟨h1, h2, _⟩ | ⟨_, h2, h3⟩
          · rcases hminR with h | h <;> (change _ < _ at h1; change _ < _ at h2; omega)
          · rcases hmaxR with h | h <;> (change _ < _ at h2; change _ < _ at h3; omega)
    intro e₁ he₁ e₂ he₂
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at he₁ he₂
    rcases he₁ with rfl | ⟨d₁, hd₁, rfl⟩ | ⟨d₁, hd₁, rfl⟩ <;>
    rcases he₂ with rfl | ⟨d₂, hd₂, rfl⟩ | ⟨d₂, hd₂, rfl⟩
    · exact crosses_irrefl _
    · exact hL_0k d₂ hd₂
    · exact hR_0k d₂ hd₂
    · exact fun hc ↦ hL_0k d₁ hd₁ (crosses_symm.mp hc)
    · induction d₁ using Sym2.ind with
      | _ a b =>
        induction d₂ using Sym2.ind with
        | _ c d =>
          rw [Sym2.map_mk, Sym2.map_mk, crosses_orderEmb_mk]
          exact T₁.nonCrossing _ hd₁ _ hd₂
    · exact hLR d₁ hd₁ d₂ hd₂
    · exact fun hc ↦ hR_0k d₁ hd₁ (crosses_symm.mp hc)
    · exact fun hc ↦ hLR d₂ hd₂ d₁ hd₁ (crosses_symm.mp hc)
    · induction d₁ using Sym2.ind with
      | _ a b =>
        induction d₂ using Sym2.ind with
        | _ c d =>
          rw [Sym2.map_mk, Sym2.map_mk, crosses_orderEmb_mk]
          exact T₂.nonCrossing _ hd₁ _ hd₂
  maximal := by
    let L := leftEmb (n := n) k (by omega)
    let R := rightEmb (n := n) k (by omega) (by omega)
    intro e hint hnc
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    by_cases h0k : e = s(⟨0, by omega⟩, ⟨k, by omega⟩)
    · exact Or.inl h0k
    · right
      induction e using Sym2.ind with
      | _ x y =>
        wlog hxy : x < y generalizing x y
        · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hxy) (isInternalEdge_ne hint).symm
          simpa only [Sym2.eq_swap (a := y) (b := x)] using this y x (by rwa [Sym2.eq_swap])
            (fun d hd ↦ by rw [Sym2.eq_swap]; exact hnc d hd) (by rwa [Sym2.eq_swap]) hyx
        · have hnot_cross : ¬ Crosses s(x, y) s(⟨0, by omega⟩, ⟨k, by omega⟩) :=
            hnc _ (Finset.mem_insert_self _ _)
          by_cases hyk : y.val ≤ k
          · left
            let x' : Fin (k + 1) := ⟨x.val, by have : x.val < y.val := hxy; omega⟩
            let y' : Fin (k + 1) := ⟨y.val, by omega⟩
            have hmap : Sym2.map L s(x', y') = s(x, y) := by rw [Sym2.map_mk]; rfl
            refine ⟨s(x', y'), T₁.maximal _ ?_ ?_, hmap⟩
            · have hi := isInternalEdge_mk_iff.mp hint
              rw [cwDist_of_le hxy.le, cwDist_of_lt_symm hxy] at hi
              have hxy' : x' < y' := hxy
              rw [isInternalEdge_mk_iff, cwDist_of_le hxy'.le, cwDist_of_lt_symm hxy']
              refine ⟨ne_of_lt hxy', by dsimp [x', y']; omega, ?_⟩
              dsimp [x', y']; by_contra hlt2
              have : x.val = 0 ∧ y.val = k := by omega
              apply h0k; congr 1 <;> [exact Fin.ext this.1; exact Fin.ext this.2]
            · intro d hd hc
              apply hnc (Sym2.map L d)
                (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)))
              rw [← hmap]
              induction d using Sym2.ind with
              | _ a b =>
                rw [Sym2.map_mk, Sym2.map_mk, crosses_orderEmb_mk]; exact hc
          · right
            have hy_gt : k < y.val := Nat.lt_of_not_le hyk
            have hx_ok : x.val = 0 ∨ k ≤ x.val := by
              by_contra hx_mid; push Not at hx_mid
              apply hnot_cross
              rw [crosses_mk_of_le hxy.le
                (show (⟨0, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩ from Nat.zero_le k)]
              right
              exact ⟨by change 0 < x.val; omega, by change x.val < k; omega,
                by change k < y.val; omega⟩
            let x' : Fin (n - k + 1) :=
              if hx0 : x.val = 0 then ⟨0, by omega⟩ else ⟨x.val - k + 1, by omega⟩
            let y' : Fin (n - k + 1) := ⟨y.val - k + 1, by have := y.isLt; omega⟩
            have hx_eq : R x' = x := by
              ext; simp only [R, rightEmb_val]
              by_cases hx0 : x.val = 0
              · have hx'v : x'.val = 0 := by simp [x', hx0]
                simp [hx'v, hx0]
              · have hxk : k ≤ x.val := hx_ok.resolve_left hx0
                have hx'v : x'.val = x.val - k + 1 := by simp [x', hx0]
                rw [hx'v]; simp only [Nat.add_one_ne_zero, ↓reduceIte]; omega
            have hy_eq : R y' = y := by
              ext; simp only [R, rightEmb_val]
              have hy'v : y'.val = y.val - k + 1 := rfl
              rw [hy'v]; simp only [Nat.add_one_ne_zero, ↓reduceIte]; omega
            have hmap : Sym2.map R s(x', y') = s(x, y) := by rw [Sym2.map_mk, hx_eq, hy_eq]
            refine ⟨s(x', y'), T₂.maximal _ ?_ ?_, hmap⟩
            · have hxy' : x' < y' := R.lt_iff_lt.mp (by rwa [hx_eq, hy_eq])
              have hi := isInternalEdge_mk_iff.mp hint
              rw [cwDist_of_le hxy.le, cwDist_of_lt_symm hxy] at hi
              rw [isInternalEdge_mk_iff, cwDist_of_le hxy'.le, cwDist_of_lt_symm hxy']
              have hy'v : y'.val = y.val - k + 1 := rfl
              have hylt : y.val < n := y.isLt
              by_cases hx0 : x.val = 0
              · have hx'v : x'.val = 0 := by simp [x', hx0]
                refine ⟨ne_of_lt hxy', by rw [hx'v, hy'v]; omega, by rw [hx'v, hy'v]; omega⟩
              · have hxk : k ≤ x.val := hx_ok.resolve_left hx0
                have hx'v : x'.val = x.val - k + 1 := by simp [x', hx0]
                refine ⟨ne_of_lt hxy', by rw [hx'v, hy'v]; omega, by rw [hx'v, hy'v]; omega⟩
            · intro d hd hc
              apply hnc (Sym2.map R d)
                (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)))
              rw [← hmap]
              induction d using Sym2.ind with
              | _ a b =>
                rw [Sym2.map_mk, Sym2.map_mk, crosses_orderEmb_mk]; exact hc

theorem mem_diags_glueAtZero_base {n : ℕ} (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ n)
    (T₁ : Triangulation (k + 1)) (T₂ : Triangulation (n - k + 1)) :
    s(⟨0, by omega⟩, ⟨k, by omega⟩) ∈ (glueAtZero k hk1 hk2 T₁ T₂).diags := by
  unfold glueAtZero
  exact Finset.mem_insert_self _ _

/-- Restrict a triangulation `T` containing `s(0, k)` (`2 ≤ k ≤ n - 2`) to the right
sub-polygon `{0, k, k + 1, ..., n - 1}`. -/
def splitRight {n : ℕ} (T : Triangulation n) (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ n)
    (h0k : s(⟨0, by omega⟩, ⟨k, by omega⟩) ∈ T.diags) : Triangulation (n - k + 1) where
  diags := Finset.univ.filter (fun e : Sym2 (Fin (n - k + 1)) ↦
    IsInternalEdge e ∧ Sym2.map (rightEmb (n := n) k (by omega) (by omega)) e ∈ T.diags)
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
        rw [Sym2.map_mk, Sym2.map_mk, crosses_orderEmb_mk]; exact hc
  maximal := by
    let R := rightEmb (n := n) k (by omega) (by omega)
    intro e hint hnc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hint, ?_⟩
    have hint' : IsInternalEdge (Sym2.map R e) := isInternalEdge_rightEmb (by omega) (by omega) hint
    apply T.maximal _ hint'
    intro d hd hcross
    induction e using Sym2.ind with
    | _ a b =>
      induction d using Sym2.ind with
      | _ x y =>
        wlog hab : a < b generalizing a b
        · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) (isInternalEdge_ne hint).symm
          exact this b a (by rwa [Sym2.eq_swap])
            (fun d' hd' ↦ by rw [Sym2.eq_swap]; exact hnc d' hd')
            (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hba
        · wlog hxy : x < y generalizing x y
          · have hyx : y < x :=
              lt_of_le_of_ne (le_of_not_gt hxy) (isInternalEdge_ne (T.isInternal _ hd)).symm
            exact this y x (by rwa [Sym2.eq_swap])
              (by rw [Sym2.eq_swap (a := y) (b := x)]; exact hcross) hyx
          · have hxy_nc := T.nonCrossing _ h0k _ hd
            have hxy_side : y.val ≤ k ∨ (x.val = 0 ∨ k ≤ x.val) := by
              by_contra hbad; push Not at hbad
              rcases hbad with ⟨hyk, hx0, hxk⟩
              apply hxy_nc
              rw [crosses_mk_of_le
                (show (⟨0, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩ from Nat.zero_le k) hxy.le]
              left
              exact ⟨by change 0 < x.val; omega, by change x.val < k; omega,
                by change k < y.val; omega⟩
            have hno_yk : y.val ≤ k → False := by
              intro hyk
              rw [Sym2.map_mk, crosses_mk_of_le (R.le_iff_le.mpr hab.le) hxy.le] at hcross
              have ha_val : (R a).val = 0 ∨ k ≤ (R a).val := by
                simp only [R, rightEmb_val]; split_ifs <;> omega
              have hb_val : k ≤ (R b).val := by
                simp only [R, rightEmb_val]
                have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
                simp only [hb0, ↓reduceIte]; omega
              rcases hcross with ⟨_, _, h3⟩ | ⟨h1, h2, _⟩
              · change _ < _ at h3; omega
              · rcases ha_val with ha0 | hak
                · change _ < _ at h1; omega
                · change _ < _ at h2; omega
            rcases hxy_side with hyk | hx_side
            · exact hno_yk hyk
            · by_cases hyk : y.val ≤ k
              · exact hno_yk hyk
              · have hy_gt : k < y.val := Nat.lt_of_not_le hyk
                let x' : Fin (n - k + 1) :=
                  if hx0 : x.val = 0 then ⟨0, by omega⟩ else ⟨x.val - k + 1, by omega⟩
                let y' : Fin (n - k + 1) := ⟨y.val - k + 1, by have := y.isLt; omega⟩
                have hx_eq : R x' = x := by
                  ext; simp only [R, rightEmb_val]
                  by_cases hx0 : x.val = 0
                  · have hx'v : x'.val = 0 := by simp [x', hx0]
                    simp [hx'v, hx0]
                  · have hxk : k ≤ x.val := hx_side.resolve_left hx0
                    have hx'v : x'.val = x.val - k + 1 := by simp [x', hx0]
                    rw [hx'v]; simp only [Nat.add_one_ne_zero, ↓reduceIte]; omega
                have hy_eq : R y' = y := by
                  ext; simp only [R, rightEmb_val]
                  have hy'v : y'.val = y.val - k + 1 := rfl
                  rw [hy'v]; simp only [Nat.add_one_ne_zero, ↓reduceIte]; omega
                have hmap : Sym2.map R s(x', y') = s(x, y) := by rw [Sym2.map_mk, hx_eq, hy_eq]
                have hxy' : x' < y' := R.lt_iff_lt.mp (by rwa [hx_eq, hy_eq])
                have hi := isInternalEdge_mk_iff.mp (T.isInternal _ hd)
                rw [cwDist_of_le hxy.le, cwDist_of_lt_symm hxy] at hi
                have hint_xy' : IsInternalEdge s(x', y') := by
                  rw [isInternalEdge_mk_iff, cwDist_of_le hxy'.le, cwDist_of_lt_symm hxy']
                  have hy'v : y'.val = y.val - k + 1 := rfl
                  have hylt : y.val < n := y.isLt
                  by_cases hx0 : x.val = 0
                  · have hx'v : x'.val = 0 := by simp [x', hx0]
                    refine ⟨ne_of_lt hxy', by rw [hx'v, hy'v]; omega, by rw [hx'v, hy'v]; omega⟩
                  · have hxk : k ≤ x.val := hx_side.resolve_left hx0
                    have hx'v : x'.val = x.val - k + 1 := by simp [x', hx0]
                    refine ⟨ne_of_lt hxy', by rw [hx'v, hy'v]; omega, by rw [hx'v, hy'v]; omega⟩
                have hmem_filt : s(x', y') ∈ Finset.univ.filter (fun e : Sym2 (Fin (n - k + 1)) ↦
                    IsInternalEdge e ∧
                    Sym2.map (rightEmb (n := n) k (by omega) (by omega)) e ∈ T.diags) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨hint_xy', by change Sym2.map R s(x', y') ∈ T.diags; rwa [hmap]⟩
                apply hnc s(x', y') hmem_filt
                rw [← hmap, Sym2.map_mk, Sym2.map_mk, crosses_orderEmb_mk] at hcross
                exact hcross

theorem isEdge_splitRight_iff {n : ℕ} (T : Triangulation n) (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ n)
    (h0k : s(⟨0, by omega⟩, ⟨k, by omega⟩) ∈ T.diags) (a b : Fin (n - k + 1)) :
    (T.splitRight k hk1 hk2 h0k).isEdge a b ↔
      T.isEdge (rightEmb (n := n) k (by omega) (by omega) a)
        (rightEmb (n := n) k (by omega) (by omega) b) := by
  let R := rightEmb (n := n) k (by omega) (by omega)
  change (T.splitRight k hk1 hk2 h0k).isEdge a b ↔ T.isEdge (R a) (R b)
  wlog hab : a ≤ b generalizing a b
  · rw [show (T.splitRight k hk1 hk2 h0k).isEdge a b ↔ (T.splitRight k hk1 hk2 h0k).isEdge b a
      from ⟨isEdge_symm, isEdge_symm⟩,
      show T.isEdge (R a) (R b) ↔ T.isEdge (R b) (R a) from ⟨isEdge_symm, isEdge_symm⟩]
    exact this b a (le_of_not_ge hab)
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact iff_of_false (fun h ↦ isEdge_ne h rfl) (fun h ↦ isEdge_ne h rfl)
    · constructor
      · intro h
        rcases isEdge_iff.mp h with hb | hd
        · rcases isBoundaryAdj_iff.mp hb with h1 | h2
          · rw [cwDist_of_le hlt.le] at h1
            by_cases ha0 : a.val = 0
            · have hb1 : b.val = 1 := by omega
              have ha_eq : R a = ⟨0, by omega⟩ := by ext; simp [R, rightEmb_val, ha0]
              have hb_eq : R b = ⟨k, by omega⟩ := by ext; simp [R, rightEmb_val, hb1]
              rw [ha_eq, hb_eq]; exact isEdge_iff.mpr (Or.inr h0k)
            · apply isEdge_iff.mpr; left; rw [isBoundaryAdj_iff]; left
              rw [cwDist_of_le (R.le_iff_le.mpr hlt.le)]
              simp only [R, rightEmb_val]
              have hb0 : b.val ≠ 0 := by have : a.val < b.val := hlt; omega
              simp only [ha0, hb0, ↓reduceIte]; omega
          · rw [cwDist_of_lt_symm hlt] at h2
            have ha0 : a.val = 0 ∧ b.val = n - k := by have := b.isLt; omega
            have ha_eq : R a = ⟨0, by omega⟩ := by ext; simp [R, rightEmb_val, ha0.1]
            have hb_eq : R b = ⟨n - 1, by omega⟩ := by
              ext; simp only [R, rightEmb_val, ha0.2]
              have : n - k ≠ 0 := by omega
              simp only [this, ↓reduceIte]; omega
            rw [ha_eq, hb_eq]
            apply isEdge_iff.mpr; left; rw [isBoundaryAdj_iff]; right
            rw [cwDist_of_lt_symm (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by
              change 0 < n - 1; omega)]
            dsimp only; omega
        · simp only [splitRight, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk] at hd
          exact isEdge_iff.mpr (Or.inr hd.2)
      · intro h
        rw [isEdge_iff]
        by_cases hbd : IsBoundaryAdj a b
        · exact Or.inl hbd
        · right
          simp only [splitRight, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk]
          have hint : IsInternalEdge s(a, b) :=
            ⟨mt Sym2.mk_isDiag_iff.mp (ne_of_lt hlt), by rwa [isBoundaryEdge_mk]⟩
          refine ⟨hint, ?_⟩
          rcases isEdge_iff.mp h with hbd' | hd'
          · exfalso
            have hab' := R.lt_iff_lt.mpr hlt
            have hb0 : b.val ≠ 0 := by have : a.val < b.val := hlt; omega
            rcases isBoundaryAdj_iff.mp hbd' with h1 | h2
            · rw [cwDist_of_le hab'.le] at h1
              simp only [R, rightEmb_val, hb0, ↓reduceIte] at h1
              split_ifs at h1 with ha0
              · omega
              · apply hbd; rw [isBoundaryAdj_iff]; left; rw [cwDist_of_le hlt.le]; omega
            · rw [cwDist_of_lt_symm hab'] at h2
              simp only [R, rightEmb_val, hb0, ↓reduceIte] at h2
              split_ifs at h2 with ha0
              · apply hbd; rw [isBoundaryAdj_iff]; right; rw [cwDist_of_lt_symm hlt]; omega
              · have := b.isLt; omega
          · exact hd'

/-- Exact weight decomposition when splitting `T` along an internal diagonal `s(0, k)`. -/
theorem triangulationWeight_splitAtZero {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (T : Triangulation n) (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ n)
    (h0k : s(⟨0, by omega⟩, ⟨k, by omega⟩) ∈ T.diags) :
    triangulationWeight f w T =
      triangulationWeight f (w ∘ leftEmb (n := n) k (by omega))
        (T.splitLeft k hk1 (by omega) (isEdge_iff.mpr (Or.inr h0k))) +
      triangulationWeight f (w ∘ rightEmb (n := n) k (by omega) (by omega))
        (T.splitRight k hk1 hk2 h0k) := by
  let L := leftEmb (n := n) k (by omega)
  let R := rightEmb (n := n) k (by omega) (by omega)
  rw [triangulationWeight_eq_sum, triangulationWeight_eq_sum, triangulationWeight_eq_sum]
  let Lset := (T.splitLeft k hk1 (by omega) (isEdge_iff.mpr (Or.inr h0k))).triangles.image
    (fun t ↦ (L t.1, L t.2.1, L t.2.2))
  let Rset := (T.splitRight k hk1 hk2 h0k).triangles.image
    (fun t ↦ (R t.1, R t.2.1, R t.2.2))
  have hpart : T.triangles = Lset ∪ Rset := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_union, Lset, Rset, Finset.mem_image]
    constructor
    · intro ht
      rw [mem_triangles_iff] at ht
      rcases ht with ⟨hab, hbc, he1, he2, he3⟩
      have hcheck : ∀ u v : Fin n, u < v → T.isEdge u v →
          v.val ≤ k ∨ u.val = 0 ∨ k ≤ u.val := by
        intro u v huv he
        by_contra hbad; push Not at hbad
        rcases hbad with ⟨hvk, hu0, huk⟩
        have hc : Crosses s(⟨0, by omega⟩, ⟨k, by omega⟩) s(u, v) := by
          rw [crosses_mk_of_le (show (⟨0, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩ from Nat.zero_le k)
            huv.le]
          left; exact ⟨by change 0 < u.val; omega, by change u.val < k; omega,
            by change k < v.val; omega⟩
        rcases isEdge_iff.mp he with hbd | hd
        · exact not_crosses_boundaryEdge ((isBoundaryEdge_mk _ _).mpr hbd) (crosses_symm.mp hc)
        · exact T.nonCrossing _ h0k _ hd hc
      by_cases hck : c.val ≤ k
      · left
        have hbk : b.val < k := by have : b.val < c.val := hbc; omega
        have hak : a.val < k := by have : a.val < b.val := hab; omega
        refine ⟨(⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩), ?_, rfl⟩
        rw [mem_triangles_iff]
        exact ⟨hab, hbc,
          (isEdge_splitLeft_iff T k hk1 (by omega) (isEdge_iff.mpr (Or.inr h0k)) _ _).mpr he1,
          (isEdge_splitLeft_iff T k hk1 (by omega) (isEdge_iff.mpr (Or.inr h0k)) _ _).mpr he2,
          (isEdge_splitLeft_iff T k hk1 (by omega) (isEdge_iff.mpr (Or.inr h0k)) _ _).mpr he3⟩
      · right
        have hc_gt : k < c.val := Nat.lt_of_not_le hck
        have hb_ok : b.val = 0 ∨ k ≤ b.val := (hcheck b c hbc he2).resolve_left hck
        have hb_ge : k ≤ b.val := by
          rcases hb_ok with hb0 | h
          · exfalso; have : a.val < b.val := hab; omega
          · exact h
        have ha_ok : a.val = 0 ∨ k ≤ a.val := (hcheck a c (lt_trans hab hbc) he3).resolve_left hck
        let a' : Fin (n - k + 1) :=
          if ha0 : a.val = 0 then ⟨0, by omega⟩ else ⟨a.val - k + 1, by omega⟩
        let b' : Fin (n - k + 1) := ⟨b.val - k + 1, by have := b.isLt; omega⟩
        let c' : Fin (n - k + 1) := ⟨c.val - k + 1, by have := c.isLt; omega⟩
        have ha_eq : R a' = a := by
          ext; simp only [R, rightEmb_val]
          by_cases ha0 : a.val = 0
          · have ha'v : a'.val = 0 := by simp [a', ha0]
            simp [ha'v, ha0]
          · have hak : k ≤ a.val := ha_ok.resolve_left ha0
            have ha'v : a'.val = a.val - k + 1 := by simp [a', ha0]
            rw [ha'v]; simp only [Nat.add_one_ne_zero, ↓reduceIte]; omega
        have hb_eq : R b' = b := by
          ext; simp only [R, rightEmb_val]
          have hb'v : b'.val = b.val - k + 1 := rfl
          rw [hb'v]; simp only [Nat.add_one_ne_zero, ↓reduceIte]; omega
        have hc_eq : R c' = c := by
          ext; simp only [R, rightEmb_val]
          have hc'v : c'.val = c.val - k + 1 := rfl
          rw [hc'v]; simp only [Nat.add_one_ne_zero, ↓reduceIte]; omega
        refine ⟨(a', b', c'), ?_, by simp [ha_eq, hb_eq, hc_eq]⟩
        rw [mem_triangles_iff]
        exact ⟨R.lt_iff_lt.mp (by rwa [ha_eq, hb_eq]),
          R.lt_iff_lt.mp (by rwa [hb_eq, hc_eq]),
          (isEdge_splitRight_iff T k hk1 hk2 h0k a' b').mpr (by rwa [ha_eq, hb_eq]),
          (isEdge_splitRight_iff T k hk1 hk2 h0k b' c').mpr (by rwa [hb_eq, hc_eq]),
          (isEdge_splitRight_iff T k hk1 hk2 h0k a' c').mpr (by rwa [ha_eq, hc_eq])⟩
    · rintro (⟨⟨a', b', c'⟩, ht', heq⟩ | ⟨⟨a', b', c'⟩, ht', heq⟩)
      · rw [Prod.mk.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        rw [mem_triangles_iff] at ht' ⊢
        rcases ht' with ⟨hab, hbc, he1, he2, he3⟩
        exact ⟨L.lt_iff_lt.mpr hab, L.lt_iff_lt.mpr hbc,
          (isEdge_splitLeft_iff T k hk1 (by omega) (isEdge_iff.mpr (Or.inr h0k)) a' b').mp he1,
          (isEdge_splitLeft_iff T k hk1 (by omega) (isEdge_iff.mpr (Or.inr h0k)) b' c').mp he2,
          (isEdge_splitLeft_iff T k hk1 (by omega) (isEdge_iff.mpr (Or.inr h0k)) a' c').mp he3⟩
      · rw [Prod.mk.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        rw [mem_triangles_iff] at ht' ⊢
        rcases ht' with ⟨hab, hbc, he1, he2, he3⟩
        exact ⟨R.lt_iff_lt.mpr hab, R.lt_iff_lt.mpr hbc,
          (isEdge_splitRight_iff T k hk1 hk2 h0k a' b').mp he1,
          (isEdge_splitRight_iff T k hk1 hk2 h0k b' c').mp he2,
          (isEdge_splitRight_iff T k hk1 hk2 h0k a' c').mp he3⟩
  have hdisj : Disjoint Lset Rset := by
    rw [Finset.disjoint_left]
    intro t htL htR
    rcases Finset.mem_image.mp htL with ⟨tL, _, rfl⟩
    rcases Finset.mem_image.mp htR with ⟨⟨r1, r2, r3⟩, htR', heq⟩
    rw [mem_triangles_iff] at htR'
    have hc := congrArg (fun p ↦ p.2.2.val) heq
    have htr_ge : 2 ≤ r3.val := by
      have : r1.val < r2.val := htR'.1; have : r2.val < r3.val := htR'.2.1; omega
    have htr_ne0 : r3.val ≠ 0 := by omega
    simp only [L, R, leftEmb_val, rightEmb_val, htr_ne0, ↓reduceIte] at hc
    have := tL.2.2.isLt; omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_image]
    · rfl
    · intro x _ y _ h
      rw [Prod.mk.injEq, Prod.mk.injEq] at h
      rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
      dsimp at h
      have hi := L.injective
      rw [hi h.1, hi h.2.1, hi h.2.2]
  · rw [Finset.sum_image]
    · rfl
    · intro x _ y _ h
      rw [Prod.mk.injEq, Prod.mk.injEq] at h
      rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
      dsimp at h
      have hi := R.injective
      rw [hi h.1, hi h.2.1, hi h.2.2]

theorem splitLeft_glueAtZero {n : ℕ} (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ n)
    (T₁ : Triangulation (k + 1)) (T₂ : Triangulation (n - k + 1)) :
    (glueAtZero k hk1 hk2 T₁ T₂).splitLeft k hk1 (by omega)
      (isEdge_iff.mpr (Or.inr (mem_diags_glueAtZero_base k hk1 hk2 T₁ T₂))) = T₁ := by
  let G := glueAtZero k hk1 hk2 T₁ T₂
  let h0k : G.isEdge ⟨0, by omega⟩ ⟨k, by omega⟩ :=
    isEdge_iff.mpr (Or.inr (mem_diags_glueAtZero_base k hk1 hk2 T₁ T₂))
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    constructor
    · intro hmem
      have hint : IsInternalEdge s(a, b) := (G.splitLeft k hk1 (by omega) h0k).isInternal _ hmem
      have hedge : G.isEdge (leftEmb (n := n) k (by omega) a) (leftEmb (n := n) k (by omega) b) :=
        (isEdge_splitLeft_iff G k hk1 (by omega) h0k a b).mp (isEdge_iff.mpr (Or.inr hmem))
      have hint' : IsInternalEdge
          s(leftEmb (n := n) k (by omega) a, leftEmb (n := n) k (by omega) b) := by
        simpa [Sym2.map_mk] using isInternalEdge_leftEmb (n := n) (by omega) hint
      have hG : s(leftEmb (n := n) k (by omega) a, leftEmb (n := n) k (by omega) b) ∈ G.diags := by
        rcases isEdge_iff.mp hedge with hbd | hd
        · exact absurd ((isBoundaryEdge_mk _ _).mpr hbd) hint'.2
        · exact hd
      simp only [G, glueAtZero, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hG
      rcases hG with heq | ⟨d, hd, hmap⟩ | ⟨d, hd, hmap⟩
      · exfalso
        rw [Sym2.eq_iff] at heq
        have hi := isInternalEdge_mk_iff.mp hint
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ha : a.val = 0 := by simpa [leftEmb_val] using congrArg Fin.val h1
          have hb : b.val = k := by simpa [leftEmb_val] using congrArg Fin.val h2
          rw [cwDist_of_lt_symm (show a < b by change a.val < b.val; omega)] at hi; omega
        · have ha : a.val = k := by simpa [leftEmb_val] using congrArg Fin.val h1
          have hb : b.val = 0 := by simpa [leftEmb_val] using congrArg Fin.val h2
          rw [cwDist_of_lt_symm (show b < a by change b.val < a.val; omega)] at hi; omega
      · have hmap' : Sym2.map (leftEmb (n := n) k (by omega)) d =
            Sym2.map (leftEmb (n := n) k (by omega)) s(a, b) := by
          rwa [Sym2.map_mk]
        have := Sym2.map.injective (leftEmb (n := n) k (by omega)).injective hmap'
        rwa [← this]
      · exfalso
        induction d using Sym2.ind with
        | _ c d' =>
          have hi := isInternalEdge_mk_iff.mp (T₂.isInternal _ hd)
          have hbig : 2 ≤ max c.val d'.val := by
            rcases lt_or_gt_of_ne hi.1 with hcd | hdc
            · rw [cwDist_of_le hcd.le] at hi; exact le_trans hi.2.1 (by omega)
            · rw [cwDist_of_le hdc.le] at hi; exact le_trans hi.2.2 (by omega)
          rw [Sym2.map_mk, Sym2.eq_iff] at hmap
          have ha : a.val ≤ k := Nat.le_of_lt_succ a.isLt
          have hb : b.val ≤ k := Nat.le_of_lt_succ b.isLt
          rcases hmap with ⟨hc1, hd1⟩ | ⟨hc1, hd1⟩ <;>
          · have hcv := congrArg Fin.val hc1
            have hdv := congrArg Fin.val hd1
            simp only [leftEmb_val, rightEmb_val] at hcv hdv
            split_ifs at hcv hdv <;> omega
    · intro h
      have hint : IsInternalEdge s(a, b) := T₁.isInternal _ h
      have hG : s(leftEmb (n := n) k (by omega) a, leftEmb (n := n) k (by omega) b) ∈ G.diags := by
        simp only [G, glueAtZero, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inl ⟨s(a, b), h, Sym2.map_mk _ _ _⟩)
      have hedge : (G.splitLeft k hk1 (by omega) h0k).isEdge a b :=
        (isEdge_splitLeft_iff G k hk1 (by omega) h0k a b).mpr (isEdge_iff.mpr (Or.inr hG))
      rcases isEdge_iff.mp hedge with hbd | hd
      · exact absurd ((isBoundaryEdge_mk _ _).mpr hbd) hint.2
      · exact hd

theorem splitRight_glueAtZero {n : ℕ} (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ n)
    (T₁ : Triangulation (k + 1)) (T₂ : Triangulation (n - k + 1)) :
    (glueAtZero k hk1 hk2 T₁ T₂).splitRight k hk1 hk2
      (mem_diags_glueAtZero_base k hk1 hk2 T₁ T₂) = T₂ := by
  ext e
  simp only [splitRight, glueAtZero, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hint, heq | ⟨d, hd, hmap⟩ | ⟨d, hd, hmap⟩⟩
    · exfalso
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        have hi := isInternalEdge_mk_iff.mp hint
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ha := congrArg Fin.val h1; have hb := congrArg Fin.val h2
          simp only [rightEmb_val] at ha hb
          split_ifs at ha hb with ha0 hb0
          · omega
          · have : b.val = 1 := by omega
            rw [cwDist_of_le (show a ≤ b by change a.val ≤ b.val; omega)] at hi; omega
          · omega
          · omega
        · have ha := congrArg Fin.val h1; have hb := congrArg Fin.val h2
          simp only [rightEmb_val] at ha hb
          split_ifs at ha hb with ha0 hb0
          · omega
          · omega
          · have : a.val = 1 := by omega
            rw [cwDist_of_le (show b ≤ a by change b.val ≤ a.val; omega)] at hi; omega
          · omega
    · exfalso
      induction e using Sym2.ind with
      | _ a b =>
        induction d using Sym2.ind with
        | _ c d' =>
          have hi := isInternalEdge_mk_iff.mp hint
          have hbig : 2 ≤ max a.val b.val := by
            rcases lt_or_gt_of_ne hi.1 with hab | hba
            · rw [cwDist_of_le hab.le] at hi; exact le_trans hi.2.1 (by omega)
            · rw [cwDist_of_le hba.le] at hi; exact le_trans hi.2.2 (by omega)
          rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hmap
          have hc : c.val ≤ k := Nat.le_of_lt_succ c.isLt
          have hd' : d'.val ≤ k := Nat.le_of_lt_succ d'.isLt
          rcases hmap with ⟨hc1, hd1⟩ | ⟨hc1, hd1⟩ <;>
          · have hcv := congrArg Fin.val hc1; have hdv := congrArg Fin.val hd1
            simp only [leftEmb_val, rightEmb_val] at hcv hdv
            split_ifs at hcv hdv <;> omega
    · have := Sym2.map.injective (rightEmb (n := n) k (by omega) (by omega)).injective hmap
      rwa [← this]
  · intro h
    exact ⟨T₂.isInternal e h, Or.inr (Or.inr ⟨e, h, rfl⟩)⟩

theorem triangulationWeight_glueAtZero {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ n)
    (T₁ : Triangulation (k + 1)) (T₂ : Triangulation (n - k + 1)) :
    triangulationWeight f w (glueAtZero k hk1 hk2 T₁ T₂) =
      triangulationWeight f (w ∘ leftEmb (n := n) k (by omega)) T₁ +
      triangulationWeight f (w ∘ rightEmb (n := n) k (by omega) (by omega)) T₂ := by
  rw [triangulationWeight_splitAtZero f w _ k hk1 hk2 (mem_diags_glueAtZero_base k hk1 hk2 T₁ T₂),
    splitLeft_glueAtZero, splitRight_glueAtZero]

/-- Optimal substructure under splitting along `s(0, k)` (`main.tex:341-343`). -/
theorem IsOptimal.splitLeft {n : ℕ} {f : TriangleWeightFn} {w : Fin n → ℝ}
    {T : Triangulation n} (hopt : IsOptimal f w T) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ n)
    (h0k : s(⟨0, by omega⟩, ⟨k, by omega⟩) ∈ T.diags) :
    IsOptimal f (w ∘ leftEmb (n := n) k (by omega))
      (T.splitLeft k hk1 (by omega) (isEdge_iff.mpr (Or.inr h0k))) := by
  rw [isOptimal_iff] at hopt ⊢
  intro T₁'
  have hle := hopt (glueAtZero k hk1 hk2 T₁' (T.splitRight k hk1 hk2 h0k))
  rw [triangulationWeight_splitAtZero f w T k hk1 hk2 h0k,
    triangulationWeight_glueAtZero f w k hk1 hk2] at hle
  linarith

theorem IsOptimal.splitRight {n : ℕ} {f : TriangleWeightFn} {w : Fin n → ℝ}
    {T : Triangulation n} (hopt : IsOptimal f w T) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ n)
    (h0k : s(⟨0, by omega⟩, ⟨k, by omega⟩) ∈ T.diags) :
    IsOptimal f (w ∘ rightEmb (n := n) k (by omega) (by omega)) (T.splitRight k hk1 hk2 h0k) := by
  rw [isOptimal_iff] at hopt ⊢
  intro T₂'
  have hle := hopt (glueAtZero k hk1 hk2
    (T.splitLeft k hk1 (by omega) (isEdge_iff.mpr (Or.inr h0k))) T₂')
  rw [triangulationWeight_splitAtZero f w T k hk1 hk2 h0k,
    triangulationWeight_glueAtZero f w k hk1 hk2] at hle
  linarith

end Triangulation

end Papers.arxiv_2104_01777

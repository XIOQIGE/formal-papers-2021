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

public import Papers.arxiv_2104_01777.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Apex Decomposition, Diagonal Splitting, and Ear Existence for Polygon Triangulations

Structural decomposition lemmas for convex polygon triangulations (`arXiv:2104.01777`,
Section 1.1).

## Main definitions

- `leftEmb`, `tailEmb`, `rightEmb`: canonical order embeddings of sub-polygons obtained by
  splitting along a diagonal incident to `0` or `n - 1`.
- `Triangulation.splitLeft`, `Triangulation.splitTail`: restricting triangulations to the
  sub-polygons `{0, ..., k}` and `{k, ..., n - 1}`.

## Main results

- `Triangulation.exists_unique_apex`: every triangulation of `P(n)` (`n ≥ 3`) has a unique
  triangle `{0, m, n - 1}` incident to the base edge `(0, n - 1)`.
- `Triangulation.card_diags`, `Triangulation.card_triangles`: every triangulation of `P(n)`
  has exactly `n - 3` internal diagonals and `n - 2` triangles (`main.tex:202-204`).
- `Triangulation.exists_two_external`: every triangulation of `P(n)` (`n ≥ 4`) has at least
  two external nodes (`main.tex:255-256`).
- `Triangulation.isExternal_neighbors_diag`, `Triangulation.isExternal_not_boundaryAdj`:
  the two boundary neighbors of an external node are connected by an internal diagonal, and
  no two external nodes are boundary-adjacent (`main.tex:257-258`).
-/

public section

namespace Papers.arxiv_2104_01777

/-- The canonical order embedding of `{0, ..., k}` into `Fin n` (for `k < n`). -/
@[expose] def leftEmb {n : ℕ} (k : ℕ) (hk : k < n) : Fin (k + 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, by omega⟩) (fun _ _ h ↦ h)

@[simp]
theorem leftEmb_val {n k : ℕ} (hk : k < n) (i : Fin (k + 1)) :
    (leftEmb k hk i).val = i.val := rfl

/-- The canonical order embedding of `{k, k + 1, ..., n - 1}` into `Fin n` (for `k < n`). -/
@[expose] def tailEmb {n : ℕ} (k : ℕ) (hk : k < n) : Fin (n - k) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨k + i.val, by omega⟩) (by
    intro a b hab; change a.val < b.val at hab; change k + a.val < k + b.val; omega)

@[simp]
theorem tailEmb_val {n k : ℕ} (hk : k < n) (i : Fin (n - k)) :
    (tailEmb k hk i).val = k + i.val := rfl

/-- The canonical order embedding of `{0, k, k + 1, ..., n - 1}` into `Fin n`
(for `1 ≤ k`, `k + 1 < n`): index `0` maps to `0`, and `j + 1` maps to `k + j`. -/
@[expose] def rightEmb {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n) :
    Fin (n - k + 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ if h : i.val = 0 then ⟨0, by omega⟩ else ⟨k + i.val - 1, by omega⟩)
    (by
      intro a b hab
      change a.val < b.val at hab
      by_cases ha : a.val = 0
      · have hb : b.val ≠ 0 := by omega
        simp only [ha, hb, ↓reduceDIte]
        change 0 < k + b.val - 1; omega
      · have hb : b.val ≠ 0 := by omega
        simp only [ha, hb, ↓reduceDIte]
        change k + a.val - 1 < k + b.val - 1; omega)

@[simp]
theorem rightEmb_val {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < n) (i : Fin (n - k + 1)) :
    (rightEmb k hk1 hk2 i).val = if i.val = 0 then 0 else k + i.val - 1 := by
  unfold rightEmb; simp only [OrderEmbedding.coe_ofStrictMono]; split_ifs <;> rfl

namespace Triangulation

/-- Every triangulation of `P(n)` (`n ≥ 3`) contains a unique triangle `{0, m, n - 1}`
incident to the base edge `(0, n - 1)`. -/
theorem exists_unique_apex {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) :
    ∃! m : Fin n, 0 < m.val ∧ m.val + 1 < n ∧
      T.isEdge ⟨0, by omega⟩ m ∧ T.isEdge m ⟨n - 1, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zlast : Fin n := ⟨n - 1, by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter
    (fun k : Fin n ↦ 0 < k.val ∧ k.val + 1 < n ∧ T.isEdge z0 k)
  have h1_mem : (⟨1, by omega⟩ : Fin n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by omega, by omega, isEdge_iff.mpr (Or.inl (isBoundaryAdj_iff.mpr (Or.inl ?_)))⟩
    rw [cwDist_of_le (show z0 ≤ ⟨1, by omega⟩ from Nat.zero_le 1)]; simp [z0]
  let m : Fin n := S.max' ⟨⟨1, by omega⟩, h1_mem⟩
  have hm_mem : m ∈ S := Finset.max'_mem S _
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
  have hm_max : ∀ k : Fin n, 0 < k.val → k.val + 1 < n → T.isEdge z0 k → k ≤ m :=
    fun k hk1 hk2 hk3 ↦ Finset.le_max' S k (by simp [S, hk1, hk2, hk3])
  have hm_right : T.isEdge m zlast := by
    rw [isEdge_iff]
    by_cases hlast : m.val + 2 = n
    · left; rw [isBoundaryAdj_iff]; left
      rw [cwDist_of_le (show m ≤ zlast by change m.val ≤ n - 1; omega)]
      simp [zlast]; omega
    · right
      have hint : IsInternalEdge s(m, zlast) := by
        rw [isInternalEdge_mk_iff]
        refine ⟨by intro h; have := congrArg Fin.val h; dsimp [zlast] at this; omega, ?_, ?_⟩
        · rw [cwDist_of_le (show m ≤ zlast by change m.val ≤ n - 1; omega)]
          simp [zlast]; omega
        · rw [cwDist_of_lt_symm (show m < zlast by change m.val < n - 1; omega)]
          simp [zlast]; omega
      apply T.maximal _ hint
      intro d hd hcross
      induction d using Sym2.ind with
      | _ x y =>
        wlog hxy : x < y generalizing x y
        · have hyx : y < x :=
            lt_of_le_of_ne (le_of_not_gt hxy) (isInternalEdge_ne (T.isInternal _ hd)).symm
          exact this y x (by rwa [Sym2.eq_swap])
            (by rw [Sym2.eq_swap (a := y) (b := x)]; exact hcross) hyx
        · rw [crosses_mk_of_le (show m ≤ zlast by change m.val ≤ n - 1; omega) hxy.le] at hcross
          rcases hcross with ⟨_, _, h3⟩ | ⟨h1, h2, h3⟩
          · have : y.val < n := y.isLt
            change n - 1 < y.val at h3; omega
          · by_cases hx0 : x.val = 0
            · have hx_eq : x = z0 := Fin.ext hx0
              rw [hx_eq] at hd
              have hle := hm_max y (by have : m.val < y.val := h2; omega)
                (by change y.val < n - 1 at h3; omega) (isEdge_iff.mpr (Or.inr hd))
              exact not_lt_of_ge hle h2
            · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero hx0
              have hm_gt1 : 1 < m.val := by have : x.val < m.val := h1; omega
              have h0m : s(z0, m) ∈ T.diags := by
                rcases isEdge_iff.mp hm_mem.2.2 with hb | hd0
                · exfalso
                  rcases isBoundaryAdj_iff.mp hb with hb1 | hb2
                  · rw [cwDist_of_le (show z0 ≤ m from Nat.zero_le m.val)] at hb1
                    simp [z0] at hb1; omega
                  · rw [cwDist_of_lt_symm (show z0 < m by change 0 < m.val; omega)] at hb2
                    simp [z0] at hb2; omega
                · exact hd0
              apply T.nonCrossing _ h0m _ hd
              rw [crosses_mk_of_le (show z0 ≤ m from Nat.zero_le m.val) hxy.le]
              left
              exact ⟨by change 0 < x.val; omega, h1, h2⟩
  refine ⟨m, ⟨hm_mem.1, hm_mem.2.1, hm_mem.2.2, hm_right⟩, ?_⟩
  intro m' ⟨hm'1, hm'2, hm'3, hm'4⟩
  by_contra hne
  have hlt : m' < m := lt_of_le_of_ne (hm_max m' hm'1 hm'2 hm'3) hne
  have hm_gt1 : 1 < m.val := by have : m'.val < m.val := hlt; omega
  have h0m : s(z0, m) ∈ T.diags := by
    rcases isEdge_iff.mp hm_mem.2.2 with hb | hd0
    · exfalso
      rcases isBoundaryAdj_iff.mp hb with hb1 | hb2
      · rw [cwDist_of_le (show z0 ≤ m from Nat.zero_le m.val)] at hb1; simp [z0] at hb1; omega
      · rw [cwDist_of_lt_symm (show z0 < m by change 0 < m.val; omega)] at hb2
        simp [z0] at hb2; omega
    · exact hd0
  have hm'last : s(m', zlast) ∈ T.diags := by
    rcases isEdge_iff.mp hm'4 with hb | hdl
    · exfalso
      rcases isBoundaryAdj_iff.mp hb with hb1 | hb2
      · rw [cwDist_of_le (show m' ≤ zlast by change m'.val ≤ n - 1; omega)] at hb1
        simp [zlast] at hb1; have : m'.val < m.val := hlt; omega
      · rw [cwDist_of_lt_symm (show m' < zlast by change m'.val < n - 1; omega)] at hb2
        simp [zlast] at hb2; omega
    · exact hdl
  apply T.nonCrossing _ h0m _ hm'last
  rw [crosses_mk_of_le (show z0 ≤ m from Nat.zero_le m.val)
    (show m' ≤ zlast by change m'.val ≤ n - 1; omega)]
  left
  exact ⟨by change 0 < m'.val; omega, hlt, by change m.val < n - 1; omega⟩

/-- Restrict a triangulation `T` of `P(n)` to `{0, ..., k}` when `T.isEdge 0 k` (`2 ≤ k < n`). -/
def splitLeft {n : ℕ} (T : Triangulation n) (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k < n)
    (hedge : T.isEdge ⟨0, by omega⟩ ⟨k, hk2⟩) : Triangulation (k + 1) where
  diags := Finset.univ.filter (fun e : Sym2 (Fin (k + 1)) ↦
    IsInternalEdge e ∧ Sym2.map (leftEmb k hk2) e ∈ T.diags)
  isInternal := fun _ he ↦ (Finset.mem_filter.mp he).2.1
  nonCrossing := by
    intro e₁ he₁ e₂ he₂ hc
    have h1 := (Finset.mem_filter.mp he₁).2.2
    have h2 := (Finset.mem_filter.mp he₂).2.2
    apply T.nonCrossing _ h1 _ h2
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d => simpa [Sym2.map_mk, crosses_mk, crosses_orderEmb] using hc
  maximal := by
    intro e hint hnc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hint, ?_⟩
    have hint' : IsInternalEdge (Sym2.map (leftEmb k hk2) e) := by
      induction e using Sym2.ind with
      | _ a b =>
        have hmk : a ≠ b ∧ 2 ≤ cwDist a b ∧ 2 ≤ cwDist b a := isInternalEdge_mk_iff.mp hint
        rw [Sym2.map_mk, isInternalEdge_mk_iff]
        have hlt_case : ∀ {u v : Fin (k + 1)}, u < v →
            2 ≤ cwDist u v → 2 ≤ cwDist v u →
            leftEmb k hk2 u ≠ leftEmb k hk2 v ∧
              2 ≤ cwDist (leftEmb k hk2 u) (leftEmb k hk2 v) ∧
              2 ≤ cwDist (leftEmb k hk2 v) (leftEmb k hk2 u) := by
          intro u v huv h1 h2
          rw [cwDist_of_le huv.le] at h1
          rw [cwDist_of_lt_symm huv] at h2
          have huv' := (leftEmb k hk2).lt_iff_lt.mpr huv
          rw [cwDist_of_le huv'.le, cwDist_of_lt_symm huv', leftEmb_val, leftEmb_val]
          exact ⟨ne_of_lt huv', by omega, by omega⟩
        rcases lt_or_gt_of_ne hmk.1 with hab | hba
        · exact hlt_case hab hmk.2.1 hmk.2.2
        · have h := hlt_case hba hmk.2.2 hmk.2.1
          exact ⟨h.1.symm, h.2.2, h.2.1⟩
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
          · rw [Sym2.map_mk,
              crosses_mk_of_le ((leftEmb k hk2).le_iff_le.mpr hab.le) hxy.le] at hcross
            have hb_le : b.val ≤ k := Nat.le_of_lt_succ b.isLt
            by_cases hyk : y.val ≤ k
            · let x' : Fin (k + 1) := ⟨x.val, by have : x.val < y.val := hxy; omega⟩
              let y' : Fin (k + 1) := ⟨y.val, by omega⟩
              have hm : Sym2.map (leftEmb k hk2) s(x', y') = s(x, y) := by
                rw [Sym2.map_mk]; rfl
              have hxy' : x' < y' := hxy
              have hd_mem : s(x', y') ∈ Finset.univ.filter (fun e : Sym2 (Fin (k + 1)) ↦
                  IsInternalEdge e ∧ Sym2.map (leftEmb k hk2) e ∈ T.diags) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨?_, by rwa [hm]⟩
                have hi := isInternalEdge_mk_iff.mp (T.isInternal _ hd)
                rw [cwDist_of_le hxy.le, cwDist_of_lt_symm hxy] at hi
                rw [isInternalEdge_mk_iff, cwDist_of_le hxy'.le, cwDist_of_lt_symm hxy']
                refine ⟨ne_of_lt hxy', by dsimp [x', y']; omega, ?_⟩
                dsimp [x', y']
                by_contra hlt2
                have hx0 : x.val = 0 ∧ y.val = k := by omega
                rcases hcross with ⟨hc1, _, _⟩ | ⟨_, _, hc3⟩
                · have h1 : a.val < x.val := by simpa only [Fin.lt_def, leftEmb_val] using hc1
                  omega
                · have h3 : y.val < b.val := by simpa only [Fin.lt_def, leftEmb_val] using hc3
                  omega
              apply hnc _ hd_mem
              rw [crosses_mk_of_le hab.le hxy'.le]
              rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · simp only [Fin.lt_def, leftEmb_val] at h1 h2 h3
                exact Or.inl ⟨h1, h2, h3⟩
              · simp only [Fin.lt_def, leftEmb_val] at h1 h2 h3
                exact Or.inr ⟨h1, h2, h3⟩
            · have hy_gt : k < y.val := Nat.lt_of_not_ge hyk
              have h0k_cross : Crosses s(⟨0, by omega⟩, ⟨k, hk2⟩) s(x, y) := by
                rw [crosses_mk_of_le (show (⟨0, by omega⟩ : Fin n) ≤ ⟨k, hk2⟩ from Nat.zero_le k)
                  hxy.le]
                left
                rcases hcross with ⟨hc1, hc2, _⟩ | ⟨_, _, hc3⟩
                · simp only [Fin.lt_def, leftEmb_val] at hc1 hc2
                  exact ⟨by change 0 < x.val; omega, by change x.val < k; omega,
                    by change k < y.val; omega⟩
                · simp only [Fin.lt_def, leftEmb_val] at hc3; omega
              rcases isEdge_iff.mp hedge with hbd | h0k
              · exact not_crosses_boundaryEdge ((isBoundaryEdge_mk _ _).mpr hbd) h0k_cross
              · exact T.nonCrossing _ h0k _ hd h0k_cross

/-- Restrict a triangulation `T` of `P(n)` to `{k, k + 1, ..., n - 1}` when
`T.isEdge k (n - 1)` (`k + 2 < n`). -/
def splitTail {n : ℕ} (T : Triangulation n) (k : ℕ) (hk : k + 2 < n)
    (hedge : T.isEdge ⟨k, by omega⟩ ⟨n - 1, by omega⟩) : Triangulation (n - k) where
  diags := Finset.univ.filter (fun e : Sym2 (Fin (n - k)) ↦
    IsInternalEdge e ∧ Sym2.map (tailEmb k (by omega)) e ∈ T.diags)
  isInternal := fun _ he ↦ (Finset.mem_filter.mp he).2.1
  nonCrossing := by
    intro e₁ he₁ e₂ he₂ hc
    have h1 := (Finset.mem_filter.mp he₁).2.2
    have h2 := (Finset.mem_filter.mp he₂).2.2
    apply T.nonCrossing _ h1 _ h2
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d => simpa [Sym2.map_mk, crosses_mk, crosses_orderEmb] using hc
  maximal := by
    intro e hint hnc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hint, ?_⟩
    have hint' : IsInternalEdge (Sym2.map (tailEmb k (by omega)) e) := by
      induction e using Sym2.ind with
      | _ a b =>
        have hmk := isInternalEdge_mk_iff.mp hint
        rw [Sym2.map_mk, isInternalEdge_mk_iff]
        have hlt_case : ∀ {u v : Fin (n - k)}, u < v →
            2 ≤ cwDist u v → 2 ≤ cwDist v u →
            tailEmb k (by omega) u ≠ tailEmb k (by omega) v ∧
              2 ≤ cwDist (tailEmb k (by omega) u) (tailEmb k (by omega) v) ∧
              2 ≤ cwDist (tailEmb k (by omega) v) (tailEmb k (by omega) u) := by
          intro u v huv h1 h2
          rw [cwDist_of_le huv.le] at h1
          rw [cwDist_of_lt_symm huv] at h2
          have huv' := (tailEmb k (by omega)).lt_iff_lt.mpr huv
          rw [cwDist_of_le huv'.le, cwDist_of_lt_symm huv', tailEmb_val, tailEmb_val]
          exact ⟨ne_of_lt huv', by omega, by omega⟩
        rcases lt_or_gt_of_ne hmk.1 with hab | hba
        · exact hlt_case hab hmk.2.1 hmk.2.2
        · have h := hlt_case hba hmk.2.2 hmk.2.1
          exact ⟨h.1.symm, h.2.2, h.2.1⟩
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
          · rw [Sym2.map_mk,
              crosses_mk_of_le ((tailEmb k (by omega)).le_iff_le.mpr hab.le) hxy.le] at hcross
            by_cases hxk : k ≤ x.val
            · let x' : Fin (n - k) := ⟨x.val - k, by omega⟩
              let y' : Fin (n - k) := ⟨y.val - k, by omega⟩
              have hxy' : x' < y' := by
                change x.val - k < y.val - k; have : x.val < y.val := hxy; omega
              have hm : Sym2.map (tailEmb k (by omega)) s(x', y') = s(x, y) := by
                rw [Sym2.map_mk]
                have hlt : x.val < y.val := hxy
                congr 1 <;> (ext; simp only [tailEmb_val, x', y']; omega)
              have hd_mem : s(x', y') ∈ Finset.univ.filter (fun e : Sym2 (Fin (n - k)) ↦
                  IsInternalEdge e ∧ Sym2.map (tailEmb k (by omega)) e ∈ T.diags) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨?_, by rwa [hm]⟩
                have hi := isInternalEdge_mk_iff.mp (T.isInternal _ hd)
                rw [cwDist_of_le hxy.le, cwDist_of_lt_symm hxy] at hi
                rw [isInternalEdge_mk_iff, cwDist_of_le hxy'.le, cwDist_of_lt_symm hxy']
                refine ⟨ne_of_lt hxy', by dsimp [x', y']; omega, ?_⟩
                dsimp [x', y']
                by_contra hlt2
                have hxk' : x.val = k ∧ y.val = n - 1 := by
                  have := y.isLt; have : x.val < y.val := hxy; omega
                rcases hcross with ⟨hc1, _, _⟩ | ⟨_, _, hc3⟩
                · simp only [Fin.lt_def, tailEmb_val] at hc1; omega
                · simp only [Fin.lt_def, tailEmb_val] at hc3; have := b.isLt; omega
              apply hnc _ hd_mem
              rw [crosses_mk_of_le hab.le hxy'.le]
              rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · simp only [Fin.lt_def, tailEmb_val] at h1 h2 h3
                left; exact ⟨by change a.val < x.val - k; omega,
                  by change x.val - k < b.val; omega, by change b.val < y.val - k; omega⟩
              · simp only [Fin.lt_def, tailEmb_val] at h1 h2 h3
                right; exact ⟨by change x.val - k < a.val; omega,
                  by change a.val < y.val - k; omega, by change y.val - k < b.val; omega⟩
            · have hx_lt : x.val < k := Nat.lt_of_not_le hxk
              have hkn_cross : Crosses s(⟨k, by omega⟩, ⟨n - 1, by omega⟩) s(x, y) := by
                rw [crosses_mk_of_le (show (⟨k, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by
                    change k ≤ n - 1; omega) hxy.le]
                right
                rcases hcross with ⟨hc1, _, _⟩ | ⟨_, hc2, hc3⟩
                · simp only [Fin.lt_def, tailEmb_val] at hc1; omega
                · simp only [Fin.lt_def, tailEmb_val] at hc2 hc3
                  exact ⟨by change x.val < k; omega, by change k < y.val; omega,
                    by change y.val < n - 1; have := b.isLt; omega⟩
              rcases isEdge_iff.mp hedge with hbd | hkn
              · exact not_crosses_boundaryEdge ((isBoundaryEdge_mk _ _).mpr hbd) hkn_cross
              · exact T.nonCrossing _ hkn _ hd hkn_cross

theorem isEdge_splitLeft_iff {n : ℕ} (T : Triangulation n) (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k < n)
    (hedge : T.isEdge ⟨0, by omega⟩ ⟨k, hk2⟩) (a b : Fin (k + 1)) :
    (T.splitLeft k hk1 hk2 hedge).isEdge a b ↔ T.isEdge (leftEmb k hk2 a) (leftEmb k hk2 b) := by
  wlog hab : a ≤ b generalizing a b
  · rw [show (T.splitLeft k hk1 hk2 hedge).isEdge a b ↔ (T.splitLeft k hk1 hk2 hedge).isEdge b a
      from ⟨isEdge_symm, isEdge_symm⟩,
      show T.isEdge (leftEmb k hk2 a) (leftEmb k hk2 b) ↔
        T.isEdge (leftEmb k hk2 b) (leftEmb k hk2 a) from ⟨isEdge_symm, isEdge_symm⟩]
    exact this b a (le_of_not_ge hab)
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact iff_of_false (fun h ↦ isEdge_ne h rfl) (fun h ↦ isEdge_ne h rfl)
    · constructor
      · intro h
        rcases isEdge_iff.mp h with hb | hd
        · rcases isBoundaryAdj_iff.mp hb with h1 | h2
          · rw [cwDist_of_le hlt.le] at h1
            apply isEdge_iff.mpr; left; rw [isBoundaryAdj_iff]; left
            rw [cwDist_of_le ((leftEmb k hk2).le_iff_le.mpr hlt.le)]
            dsimp [leftEmb]; exact h1
          · rw [cwDist_of_lt_symm hlt] at h2
            have ha0 : a.val = 0 ∧ b.val = k := by have := b.isLt; omega
            have ha : leftEmb k hk2 a = ⟨0, by omega⟩ := Fin.ext ha0.1
            have hb' : leftEmb k hk2 b = ⟨k, hk2⟩ := Fin.ext ha0.2
            rw [ha, hb']; exact hedge
        · simp only [splitLeft, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk] at hd
          exact isEdge_iff.mpr (Or.inr hd.2)
      · intro h
        rw [isEdge_iff]
        by_cases hbd : IsBoundaryAdj a b
        · exact Or.inl hbd
        · right
          simp only [splitLeft, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk]
          have hint : IsInternalEdge s(a, b) :=
            ⟨mt Sym2.mk_isDiag_iff.mp (ne_of_lt hlt), by rwa [isBoundaryEdge_mk]⟩
          refine ⟨hint, ?_⟩
          rcases isEdge_iff.mp h with hbd' | hd'
          · exfalso
            rcases isBoundaryAdj_iff.mp hbd' with h1 | h2
            · rw [cwDist_of_le ((leftEmb k hk2).le_iff_le.mpr hlt.le),
                leftEmb_val, leftEmb_val] at h1
              apply hbd; rw [isBoundaryAdj_iff]; left; rw [cwDist_of_le hlt.le]; exact h1
            · rw [cwDist_of_lt_symm ((leftEmb k hk2).lt_iff_lt.mpr hlt),
                leftEmb_val, leftEmb_val] at h2
              have : a.val = 0 ∧ b.val = n - 1 := by have := b.isLt; omega
              apply hbd; rw [isBoundaryAdj_iff]; right; rw [cwDist_of_lt_symm hlt]; omega
          · exact hd'

theorem isEdge_splitTail_iff {n : ℕ} (T : Triangulation n) (k : ℕ) (hk : k + 2 < n)
    (hedge : T.isEdge ⟨k, by omega⟩ ⟨n - 1, by omega⟩) (a b : Fin (n - k)) :
    (T.splitTail k hk hedge).isEdge a b ↔
      T.isEdge (tailEmb k (by omega) a) (tailEmb k (by omega) b) := by
  wlog hab : a ≤ b generalizing a b
  · rw [show (T.splitTail k hk hedge).isEdge a b ↔ (T.splitTail k hk hedge).isEdge b a
      from ⟨isEdge_symm, isEdge_symm⟩,
      show T.isEdge (tailEmb k (by omega) a) (tailEmb k (by omega) b) ↔
        T.isEdge (tailEmb k (by omega) b) (tailEmb k (by omega) a)
      from ⟨isEdge_symm, isEdge_symm⟩]
    exact this b a (le_of_not_ge hab)
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact iff_of_false (fun h ↦ isEdge_ne h rfl) (fun h ↦ isEdge_ne h rfl)
    · constructor
      · intro h
        rcases isEdge_iff.mp h with hb | hd
        · rcases isBoundaryAdj_iff.mp hb with h1 | h2
          · rw [cwDist_of_le hlt.le] at h1
            apply isEdge_iff.mpr; left; rw [isBoundaryAdj_iff]; left
            rw [cwDist_of_le ((tailEmb k (by omega)).le_iff_le.mpr hlt.le)]
            dsimp [tailEmb]; omega
          · rw [cwDist_of_lt_symm hlt] at h2
            have ha0 : a.val = 0 ∧ b.val = n - k - 1 := by have := b.isLt; omega
            have ha : tailEmb k (by omega) a = ⟨k, by omega⟩ := by
              ext; simp [tailEmb, ha0.1]
            have hb' : tailEmb k (by omega) b = ⟨n - 1, by omega⟩ := by
              ext; simp [tailEmb, ha0.2]; omega
            rw [ha, hb']; exact hedge
        · simp only [splitTail, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk] at hd
          exact isEdge_iff.mpr (Or.inr hd.2)
      · intro h
        rw [isEdge_iff]
        by_cases hbd : IsBoundaryAdj a b
        · exact Or.inl hbd
        · right
          simp only [splitTail, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk]
          have hint : IsInternalEdge s(a, b) :=
            ⟨mt Sym2.mk_isDiag_iff.mp (ne_of_lt hlt), by rwa [isBoundaryEdge_mk]⟩
          refine ⟨hint, ?_⟩
          rcases isEdge_iff.mp h with hbd' | hd'
          · exfalso
            have hab' := (tailEmb k (by omega)).lt_iff_lt.mpr hlt
            rcases isBoundaryAdj_iff.mp hbd' with h1 | h2
            · rw [cwDist_of_le hab'.le, tailEmb_val, tailEmb_val] at h1
              apply hbd; rw [isBoundaryAdj_iff]; left; rw [cwDist_of_le hlt.le]; omega
            · rw [cwDist_of_lt_symm hab', tailEmb_val, tailEmb_val] at h2
              have : a.val = 0 ∧ k = 0 ∧ b.val = n - 1 := by have := b.isLt; omega
              apply hbd; rw [isBoundaryAdj_iff]; right; rw [cwDist_of_lt_symm hlt]; omega
          · exact hd'

/-- Every internal diagonal of `T` lies strictly inside `{0, ..., m}` or `{m, ..., n - 1}`
where `m` is the unique apex on the base edge `(0, n - 1)`. -/
theorem diag_mem_apex_partition {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) (m : Fin n)
    (h0m : T.isEdge ⟨0, by omega⟩ m) (hmn : T.isEdge m ⟨n - 1, by omega⟩)
    {x y : Fin n} (hxy : x < y) (hd : s(x, y) ∈ T.diags) :
    y ≤ m ∨ m ≤ x := by
  by_contra h
  push Not at h
  rcases h with ⟨hmy, hxm⟩
  by_cases hx0 : x.val = 0
  · have hyn : y.val < n - 1 := by
      by_contra hy_ge
      have hy_eq : y = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; have := y.isLt; omega)
      have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
      have hd' : s((⟨0, by omega⟩ : Fin n), ⟨n - 1, by omega⟩) ∈ T.diags := by
        rwa [← hx_eq, ← hy_eq]
      apply (T.isInternal _ hd').2
      rw [isBoundaryEdge_mk, isBoundaryAdj_iff]; right
      rw [cwDist_of_lt_symm (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by
        change 0 < n - 1; omega)]
      dsimp only; omega
    have hc : Crosses s(x, y) s(m, ⟨n - 1, by omega⟩) := by
      rw [crosses_mk_of_le hxy.le (show m ≤ ⟨n - 1, by omega⟩ by change m.val ≤ n - 1; omega)]
      left; exact ⟨hxm, hmy, by change y.val < n - 1; omega⟩
    rcases isEdge_iff.mp hmn with hbd | hmn_d
    · exact not_crosses_boundaryEdge ((isBoundaryEdge_mk _ _).mpr hbd) (crosses_symm.mp hc)
    · exact T.nonCrossing _ hd _ hmn_d hc
  · have hc : Crosses s(⟨0, by omega⟩, m) s(x, y) := by
      rw [crosses_mk_of_le (show (⟨0, by omega⟩ : Fin n) ≤ m from Nat.zero_le m.val) hxy.le]
      left; exact ⟨by change 0 < x.val; omega, hxm, hmy⟩
    rcases isEdge_iff.mp h0m with hbd | h0m_d
    · exact not_crosses_boundaryEdge ((isBoundaryEdge_mk _ _).mpr hbd) hc
    · exact T.nonCrossing _ h0m_d _ hd hc

/-- Every triangulation of `P(n)` (`n ≥ 3`) has exactly `n - 3` internal diagonals
(`main.tex:202`). -/
theorem card_diags {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) : T.diags.card = n - 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst hn3; rw [diags_eq_empty_three]; rfl
    · obtain ⟨m, ⟨hm1, hm2, h0m, hmn⟩, _⟩ := exists_unique_apex hn T
      let L : Finset (Sym2 (Fin n)) :=
        T.diags.filter (fun e ↦ e ≠ s(⟨0, by omega⟩, m) ∧ ∀ v ∈ e, v ≤ m)
      let R : Finset (Sym2 (Fin n)) :=
        T.diags.filter (fun e ↦ e ≠ s(m, ⟨n - 1, by omega⟩) ∧ ∀ v ∈ e, m ≤ v)
      let M : Finset (Sym2 (Fin n)) :=
        T.diags.filter (fun e ↦ e = s(⟨0, by omega⟩, m) ∨ e = s(m, ⟨n - 1, by omega⟩))
      have hpart : T.diags = L ∪ R ∪ M := by
        ext e
        simp only [L, R, M, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro he
          by_cases hM : e = s(⟨0, by omega⟩, m) ∨ e = s(m, ⟨n - 1, by omega⟩)
          · exact Or.inr ⟨he, hM⟩
          · push Not at hM
            induction e using Sym2.ind with
            | _ x y =>
              wlog hxy : x < y generalizing x y
              · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hxy)
                  (isInternalEdge_ne (T.isInternal _ he)).symm
                rw [Sym2.eq_swap] at hM he ⊢
                exact this y x he hM hyx
              · rcases diag_mem_apex_partition hn T m h0m hmn hxy he with hy | hx
                · left; left; refine ⟨he, hM.1, ?_⟩
                  intro v hv; simp only [Sym2.mem_iff] at hv
                  rcases hv with rfl | rfl
                  · exact le_trans hxy.le hy
                  · exact hy
                · left; right; refine ⟨he, hM.2, ?_⟩
                  intro v hv; simp only [Sym2.mem_iff] at hv
                  rcases hv with rfl | rfl
                  · exact hx
                  · exact le_trans hx hxy.le
        · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
      have hdisj_LR : Disjoint L R := by
        rw [Finset.disjoint_filter]
        intro e he ⟨_, hL⟩ ⟨_, hR⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hx : x = m := le_antisymm (hL x (by simp)) (hR x (by simp))
          have hy : y = m := le_antisymm (hL y (by simp)) (hR y (by simp))
          exact isInternalEdge_ne (T.isInternal _ he) (hx.trans hy.symm)
      have hdisj_M : Disjoint (L ∪ R) M := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [L, R, M, Finset.mem_union, Finset.mem_filter] at he1 he2
        rcases he2.2 with rfl | rfl
        · rcases he1 with ⟨_, hne, _⟩ | ⟨_, _, hge⟩
          · exact hne rfl
          · have := hge ⟨0, by omega⟩ (by simp); change m.val ≤ 0 at this; omega
        · rcases he1 with ⟨_, _, hle⟩ | ⟨_, hne, _⟩
          · have := hle ⟨n - 1, by omega⟩ (by simp); change n - 1 ≤ m.val at this; omega
          · exact hne rfl
      have hcard_L : L.card = m.val - 2 := by
        by_cases hm_eq1 : m.val = 1
        · have hLe : L = ∅ := by
            ext e; simp only [L, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro he _ hle
            induction e using Sym2.ind with
            | _ x y =>
              have hi := isInternalEdge_mk_iff.mp (T.isInternal _ he)
              have hx : x.val ≤ 1 := by have : x.val ≤ m.val := hle x (by simp); omega
              have hy : y.val ≤ 1 := by have : y.val ≤ m.val := hle y (by simp); omega
              rcases lt_or_gt_of_ne hi.1 with hxy | hyx
              · rw [cwDist_of_le hxy.le] at hi; omega
              · rw [cwDist_of_le hyx.le] at hi; omega
          rw [hLe]; simp [hm_eq1]
        · have hm2' : 2 ≤ m.val := by omega
          have hL_eq : L = (T.splitLeft m.val hm2' m.isLt h0m).diags.image
              (Sym2.map (leftEmb m.val m.isLt)) := by
            ext e
            simp only [L, splitLeft, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨he, hne, hle⟩
              induction e using Sym2.ind with
              | _ x y =>
                let x' : Fin (m.val + 1) := ⟨x.val, Nat.lt_succ_of_le (hle x (by simp))⟩
                let y' : Fin (m.val + 1) := ⟨y.val, Nat.lt_succ_of_le (hle y (by simp))⟩
                have hm_eq : Sym2.map (leftEmb m.val m.isLt) s(x', y') = s(x, y) := by
                  rw [Sym2.map_mk]; rfl
                refine ⟨s(x', y'), ⟨?_, by rwa [hm_eq]⟩, hm_eq⟩
                have hi := isInternalEdge_mk_iff.mp (T.isInternal _ he)
                have hcheck_lt : ∀ {u v : Fin n} (hu : u.val ≤ m.val) (hv : v.val ≤ m.val),
                    u < v → 2 ≤ cwDist u v → s(u, v) ≠ s(⟨0, by omega⟩, m) →
                    IsInternalEdge s((⟨u.val, by omega⟩ : Fin (m.val + 1)), ⟨v.val, by omega⟩) := by
                  intro u v hu hv huv h2 hne'
                  rw [cwDist_of_le huv.le] at h2
                  have huv' : (⟨u.val, by omega⟩ : Fin (m.val + 1)) < ⟨v.val, by omega⟩ := huv
                  rw [isInternalEdge_mk_iff, cwDist_of_le huv'.le, cwDist_of_lt_symm huv']
                  refine ⟨ne_of_lt huv', by dsimp only; omega, ?_⟩
                  dsimp only
                  by_contra hlt2
                  have h0m' : u.val = 0 ∧ v.val = m.val := by omega
                  apply hne'; congr 1 <;> [exact Fin.ext h0m'.1; exact Fin.ext h0m'.2]
                rcases lt_or_gt_of_ne hi.1 with hxy | hyx
                · exact hcheck_lt (hle x (by simp)) (hle y (by simp)) hxy hi.2.1 hne
                · rw [Sym2.eq_swap]
                  exact hcheck_lt (hle y (by simp)) (hle x (by simp)) hyx hi.2.2
                    (by rwa [Sym2.eq_swap])
            · rintro ⟨e', ⟨hint', hd'⟩, rfl⟩
              refine ⟨hd', ?_, ?_⟩
              · intro heq
                induction e' using Sym2.ind with
                | _ a b =>
                  rw [Sym2.map_mk, Sym2.eq_iff] at heq
                  have hi := isInternalEdge_mk_iff.mp hint'
                  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have ha : a.val = 0 := by simpa [leftEmb_val] using congrArg Fin.val h1
                    have hb : b.val = m.val := by simpa [leftEmb_val] using congrArg Fin.val h2
                    rw [cwDist_of_lt_symm (show a < b by change a.val < b.val; omega)] at hi
                    omega
                  · have ha : a.val = m.val := by simpa [leftEmb_val] using congrArg Fin.val h1
                    have hb : b.val = 0 := by simpa [leftEmb_val] using congrArg Fin.val h2
                    rw [cwDist_of_lt_symm (show b < a by change b.val < a.val; omega)] at hi
                    omega
              · intro v hv
                rcases Sym2.mem_map.mp hv with ⟨u, _, rfl⟩
                change (leftEmb m.val m.isLt u).val ≤ m.val
                rw [leftEmb_val]; exact Nat.le_of_lt_succ u.isLt
          rw [hL_eq, Finset.card_image_of_injective _
            (Sym2.map.injective (leftEmb m.val m.isLt).injective)]
          rw [ih (m.val + 1) (by omega) (by omega)]
          omega
      have hcard_R : R.card = n - m.val - 3 := by
        by_cases hm_last : m.val + 2 = n
        · have hRe : R = ∅ := by
            ext e; simp only [R, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro he _ hge
            induction e using Sym2.ind with
            | _ x y =>
              have hi := isInternalEdge_mk_iff.mp (T.isInternal _ he)
              have hx : m.val ≤ x.val := hge x (by simp)
              have hy : m.val ≤ y.val := hge y (by simp)
              rcases lt_or_gt_of_ne hi.1 with hxy | hyx
              · rw [cwDist_of_le hxy.le] at hi; have := y.isLt; omega
              · rw [cwDist_of_le hyx.le] at hi; have := x.isLt; omega
          rw [hRe]; simp; omega
        · have hm_lt : m.val + 2 < n := by omega
          have hR_eq : R = (T.splitTail m.val hm_lt hmn).diags.image
              (Sym2.map (tailEmb m.val m.isLt)) := by
            ext e
            simp only [R, splitTail, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨he, hne, hge⟩
              induction e using Sym2.ind with
              | _ x y =>
                let x' : Fin (n - m.val) := ⟨x.val - m.val, by omega⟩
                let y' : Fin (n - m.val) := ⟨y.val - m.val, by omega⟩
                have hm_eq : Sym2.map (tailEmb m.val m.isLt) s(x', y') = s(x, y) := by
                  rw [Sym2.map_mk]
                  have hx : m.val ≤ x.val := hge x (by simp)
                  have hy : m.val ≤ y.val := hge y (by simp)
                  congr 1 <;> (ext; simp only [tailEmb_val, x', y']; omega)
                refine ⟨s(x', y'), ⟨?_, by rwa [hm_eq]⟩, hm_eq⟩
                have hi := isInternalEdge_mk_iff.mp (T.isInternal _ he)
                have hcheck_lt : ∀ {u v : Fin n} (hu : m.val ≤ u.val) (hv : m.val ≤ v.val),
                    u < v → 2 ≤ cwDist u v → s(u, v) ≠ s(m, ⟨n - 1, by omega⟩) →
                    IsInternalEdge s((⟨u.val - m.val, by omega⟩ : Fin (n - m.val)),
                      ⟨v.val - m.val, by omega⟩) := by
                  intro u v hu hv huv h2 hne'
                  rw [cwDist_of_le huv.le] at h2
                  have huv' : (⟨u.val - m.val, by omega⟩ : Fin (n - m.val)) <
                      ⟨v.val - m.val, by omega⟩ := by
                    change u.val - m.val < v.val - m.val; have : u.val < v.val := huv; omega
                  rw [isInternalEdge_mk_iff, cwDist_of_le huv'.le, cwDist_of_lt_symm huv']
                  refine ⟨ne_of_lt huv', by dsimp only; omega, ?_⟩
                  dsimp only
                  by_contra hlt2
                  have hmn' : u.val = m.val ∧ v.val = n - 1 := by have := v.isLt; omega
                  apply hne'; congr 1 <;> [exact Fin.ext hmn'.1; exact Fin.ext hmn'.2]
                rcases lt_or_gt_of_ne hi.1 with hxy | hyx
                · exact hcheck_lt (hge x (by simp)) (hge y (by simp)) hxy hi.2.1 hne
                · rw [Sym2.eq_swap]
                  exact hcheck_lt (hge y (by simp)) (hge x (by simp)) hyx hi.2.2
                    (by rwa [Sym2.eq_swap])
            · rintro ⟨e', ⟨hint', hd'⟩, rfl⟩
              refine ⟨hd', ?_, ?_⟩
              · intro heq
                induction e' using Sym2.ind with
                | _ a b =>
                  rw [Sym2.map_mk, Sym2.eq_iff] at heq
                  have hi := isInternalEdge_mk_iff.mp hint'
                  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have ha : m.val + a.val = m.val := by
                      simpa [tailEmb_val] using congrArg Fin.val h1
                    have hb : m.val + b.val = n - 1 := by
                      simpa [tailEmb_val] using congrArg Fin.val h2
                    rw [cwDist_of_lt_symm (show a < b by change a.val < b.val; omega)] at hi
                    omega
                  · have ha : m.val + a.val = n - 1 := by
                      simpa [tailEmb_val] using congrArg Fin.val h1
                    have hb : m.val + b.val = m.val := by
                      simpa [tailEmb_val] using congrArg Fin.val h2
                    rw [cwDist_of_lt_symm (show b < a by change b.val < a.val; omega)] at hi
                    omega
              · intro v hv
                rcases Sym2.mem_map.mp hv with ⟨u, _, rfl⟩
                change m.val ≤ (tailEmb m.val m.isLt u).val
                rw [tailEmb_val]; omega
          rw [hR_eq, Finset.card_image_of_injective _
            (Sym2.map.injective (tailEmb m.val m.isLt).injective)]
          exact ih (n - m.val) (by omega) (by omega) (T.splitTail m.val hm_lt hmn)
      have hcard_M : M.card = (if m.val = 1 then 0 else 1) + (if m.val + 2 = n then 0 else 1) := by
        have h1 : s(⟨0, by omega⟩, m) ∈ T.diags ↔ m.val ≠ 1 := by
          constructor
          · intro h hm1'
            apply (T.isInternal _ h).2; rw [isBoundaryEdge_mk, isBoundaryAdj_iff]; left
            rw [cwDist_of_le (show (⟨0, by omega⟩ : Fin n) ≤ m from Nat.zero_le m.val)]
            simp [hm1']
          · intro hne
            rcases isEdge_iff.mp h0m with hbd | hd
            · exfalso
              rcases isBoundaryAdj_iff.mp hbd with h1 | h2
              · rw [cwDist_of_le (show (⟨0, by omega⟩ : Fin n) ≤ m from Nat.zero_le m.val)] at h1
                exact hne (by simpa using h1)
              · rw [cwDist_of_lt_symm (show (⟨0, by omega⟩ : Fin n) < m by
                  change 0 < m.val; omega)] at h2; simp at h2; omega
            · exact hd
        have h2 : s(m, ⟨n - 1, by omega⟩) ∈ T.diags ↔ m.val + 2 ≠ n := by
          constructor
          · intro h hm2'
            apply (T.isInternal _ h).2; rw [isBoundaryEdge_mk, isBoundaryAdj_iff]; left
            rw [cwDist_of_le (show m ≤ ⟨n - 1, by omega⟩ by change m.val ≤ n - 1; omega)]
            simp; omega
          · intro hne
            rcases isEdge_iff.mp hmn with hbd | hd
            · exfalso
              rcases isBoundaryAdj_iff.mp hbd with h1 | h2
              · rw [cwDist_of_le (show m ≤ ⟨n - 1, by omega⟩ by change m.val ≤ n - 1; omega)] at h1
                simp at h1; omega
              · rw [cwDist_of_lt_symm
                  (show m < ⟨n - 1, by omega⟩ by change m.val < n - 1; omega)] at h2
                simp at h2; omega
            · exact hd
        have hne_pair : s(⟨0, by omega⟩, m) ≠ s(m, ⟨n - 1, by omega⟩) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · have hv : (⟨0, by omega⟩ : Fin n).val = m.val := congrArg Fin.val h1
            dsimp only at hv; omega
          · have hv : (⟨0, by omega⟩ : Fin n).val = (⟨n - 1, by omega⟩ : Fin n).val :=
              congrArg Fin.val h1
            dsimp only at hv; omega
        have hM_eq : M = (if m.val = 1 then ∅ else {s(⟨0, by omega⟩, m)}) ∪
            (if m.val + 2 = n then ∅ else {s(m, ⟨n - 1, by omega⟩)}) := by
          ext e
          simp only [M, Finset.mem_filter, Finset.mem_union]
          split_ifs with c1 c2 c2
          · omega
          · simp only [Finset.notMem_empty, Finset.mem_singleton, false_or]
            constructor
            · rintro ⟨he, rfl | rfl⟩
              · exact absurd c1 (h1.mp he)
              · rfl
            · rintro rfl; exact ⟨h2.mpr c2, Or.inr rfl⟩
          · simp only [Finset.notMem_empty, Finset.mem_singleton, or_false]
            constructor
            · rintro ⟨he, rfl | rfl⟩
              · rfl
              · exact absurd c2 (h2.mp he)
            · rintro rfl; exact ⟨h1.mpr c1, Or.inl rfl⟩
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨_, h⟩; exact h
            · rintro (rfl | rfl)
              · exact ⟨h1.mpr c1, Or.inl rfl⟩
              · exact ⟨h2.mpr c2, Or.inr rfl⟩
        rw [hM_eq, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · split_ifs <;> simp [hne_pair]
      rw [hpart, Finset.card_union_of_disjoint hdisj_M, Finset.card_union_of_disjoint hdisj_LR,
        hcard_L, hcard_R, hcard_M]
      split_ifs <;> omega

/-- Partition of the triangles of `T` induced by the unique apex `m` on `(0, n - 1)`. -/
theorem triangles_apex_partition {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) (m : Fin n)
    (hm1 : 0 < m.val) (hm2 : m.val + 1 < n)
    (h0m : T.isEdge ⟨0, by omega⟩ m) (hmn : T.isEdge m ⟨n - 1, by omega⟩)
    (t : Fin n × Fin n × Fin n) (ht : t ∈ T.triangles) :
    t = (⟨0, by omega⟩, m, ⟨n - 1, by omega⟩) ∨ t.2.2 ≤ m ∨ m ≤ t.1 := by
  rcases t with ⟨a, b, c⟩
  rw [mem_triangles_iff] at ht
  rcases ht with ⟨hab, hbc, he1, he2, he3⟩
  have hcheck : ∀ u v : Fin n, u < v → T.isEdge u v → v ≤ m ∨ m ≤ u ∨
      (u = ⟨0, by omega⟩ ∧ v = ⟨n - 1, by omega⟩) := by
    intro u v huv he
    rcases isEdge_iff.mp he with hbd | hd
    · rcases isBoundaryAdj_iff.mp hbd with h1 | h2
      · rw [cwDist_of_le huv.le] at h1
        by_cases hvm : v ≤ m
        · exact Or.inl hvm
        · right; left; change m.val ≤ u.val; change ¬ (v.val ≤ m.val) at hvm; omega
      · rw [cwDist_of_lt_symm huv] at h2
        right; right
        have hlt : u.val < v.val := huv
        have hvlt : v.val < n := v.isLt
        exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
    · rcases diag_mem_apex_partition hn T m h0m hmn huv hd with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  rcases hcheck a c (lt_trans hab hbc) he3 with h1 | h2 | ⟨h0, hlast⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)
  · left
    have hm_prop : 0 < m.val ∧ m.val + 1 < n ∧
        T.isEdge ⟨0, by omega⟩ m ∧ T.isEdge m ⟨n - 1, by omega⟩ := ⟨hm1, hm2, h0m, hmn⟩
    have hb_prop : 0 < b.val ∧ b.val + 1 < n ∧
        T.isEdge ⟨0, by omega⟩ b ∧ T.isEdge b ⟨n - 1, by omega⟩ := by
      refine ⟨by have : (⟨0, by omega⟩ : Fin n) < b := h0 ▸ hab; exact this,
        by have : b < ⟨n - 1, by omega⟩ := hlast ▸ hbc; change b.val < n - 1 at this; omega,
        h0 ▸ he1, hlast ▸ he2⟩
    have hbm : b = m := (exists_unique_apex hn T).unique hb_prop hm_prop
    rw [h0, hbm, hlast]

/-- Exact disjoint decomposition of `T.triangles` at the unique apex `m` on `(0, n - 1)`. -/
theorem triangles_eq_apex_decomp {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) (m : Fin n)
    (hm1 : 0 < m.val) (hm2 : m.val + 1 < n)
    (h0m : T.isEdge ⟨0, by omega⟩ m) (hmn : T.isEdge m ⟨n - 1, by omega⟩) :
    T.triangles =
      insert (⟨0, by omega⟩, m, ⟨n - 1, by omega⟩)
        ((if hL : 2 ≤ m.val then
            (T.splitLeft m.val hL m.isLt h0m).triangles.image
              (fun t ↦ (leftEmb m.val m.isLt t.1, leftEmb m.val m.isLt t.2.1,
                leftEmb m.val m.isLt t.2.2))
          else ∅) ∪
         (if hR : m.val + 2 < n then
            (T.splitTail m.val hR hmn).triangles.image
              (fun t ↦ (tailEmb m.val m.isLt t.1, tailEmb m.val m.isLt t.2.1,
                tailEmb m.val m.isLt t.2.2))
          else ∅)) := by
  ext ⟨a, b, c⟩
  simp only [Finset.mem_insert, Finset.mem_union]
  constructor
  · intro ht
    rcases triangles_apex_partition hn T m hm1 hm2 h0m hmn (a, b, c) ht with heq | hc_le | ha_ge
    · exact Or.inl heq
    · right; left
      rw [mem_triangles_iff] at ht
      rcases ht with ⟨hab, hbc, he1, he2, he3⟩
      have hL : 2 ≤ m.val := by
        have : a.val < b.val := hab; have : b.val < c.val := hbc
        have : c.val ≤ m.val := hc_le; omega
      simp only [hL, ↓reduceDIte, Finset.mem_image]
      let a' : Fin (m.val + 1) :=
        ⟨a.val, by
          have : a.val < b.val := hab; have : b.val < c.val := hbc
          have : c.val ≤ m.val := hc_le; omega⟩
      let b' : Fin (m.val + 1) :=
        ⟨b.val, by have : b.val < c.val := hbc; have : c.val ≤ m.val := hc_le; omega⟩
      let c' : Fin (m.val + 1) := ⟨c.val, Nat.lt_succ_of_le hc_le⟩
      refine ⟨(a', b', c'), ?_, rfl⟩
      rw [mem_triangles_iff]
      refine ⟨hab, hbc,
        (isEdge_splitLeft_iff T m.val hL m.isLt h0m a' b').mpr he1,
        (isEdge_splitLeft_iff T m.val hL m.isLt h0m b' c').mpr he2,
        (isEdge_splitLeft_iff T m.val hL m.isLt h0m a' c').mpr he3⟩
    · right; right
      rw [mem_triangles_iff] at ht
      rcases ht with ⟨hab, hbc, he1, he2, he3⟩
      have hR : m.val + 2 < n := by
        have : a.val < b.val := hab; have : b.val < c.val := hbc
        have : m.val ≤ a.val := ha_ge; have := c.isLt; omega
      simp only [hR, ↓reduceDIte, Finset.mem_image]
      let a' : Fin (n - m.val) := ⟨a.val - m.val, by omega⟩
      let b' : Fin (n - m.val) := ⟨b.val - m.val, by omega⟩
      let c' : Fin (n - m.val) := ⟨c.val - m.val, by omega⟩
      have ha_eq : tailEmb m.val m.isLt a' = a := by
        ext; dsimp [tailEmb, a']; have : m.val ≤ a.val := ha_ge; omega
      have hb_eq : tailEmb m.val m.isLt b' = b := by
        ext; dsimp [tailEmb, b']; have : m.val ≤ a.val := ha_ge; have : a.val < b.val := hab; omega
      have hc_eq : tailEmb m.val m.isLt c' = c := by
        ext; dsimp [tailEmb, c']; have : m.val ≤ a.val := ha_ge; have : a.val < b.val := hab
        have : b.val < c.val := hbc; omega
      refine ⟨(a', b', c'), ?_, by simp [ha_eq, hb_eq, hc_eq]⟩
      rw [mem_triangles_iff]
      have ha_lt_b : a.val < b.val := hab
      have hb_lt_c : b.val < c.val := hbc
      have hm_le_a : m.val ≤ a.val := ha_ge
      refine ⟨by change a.val - m.val < b.val - m.val; omega,
        by change b.val - m.val < c.val - m.val; omega,
        (isEdge_splitTail_iff T m.val hR hmn a' b').mpr (by rwa [ha_eq, hb_eq]),
        (isEdge_splitTail_iff T m.val hR hmn b' c').mpr (by rwa [hb_eq, hc_eq]),
        (isEdge_splitTail_iff T m.val hR hmn a' c').mpr (by rwa [ha_eq, hc_eq])⟩
  · rintro (heq | hL_mem | hR_mem)
    · rw [heq, mem_triangles_iff]
      refine ⟨by change 0 < m.val; omega, by change m.val < n - 1; omega, h0m, hmn, ?_⟩
      rw [isEdge_iff]; left; rw [isBoundaryAdj_iff]; right
      rw [cwDist_of_lt_symm (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by
        change 0 < n - 1; omega)]
      simp; omega
    · split_ifs at hL_mem with hL
      · rcases Finset.mem_image.mp hL_mem with ⟨⟨a', b', c'⟩, ht', heq⟩
        rw [Prod.mk.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        rw [mem_triangles_iff] at ht' ⊢
        rcases ht' with ⟨hab, hbc, he1, he2, he3⟩
        exact ⟨(leftEmb m.val m.isLt).lt_iff_lt.mpr hab,
          (leftEmb m.val m.isLt).lt_iff_lt.mpr hbc,
          (isEdge_splitLeft_iff T m.val hL m.isLt h0m a' b').mp he1,
          (isEdge_splitLeft_iff T m.val hL m.isLt h0m b' c').mp he2,
          (isEdge_splitLeft_iff T m.val hL m.isLt h0m a' c').mp he3⟩
      · simp at hL_mem
    · split_ifs at hR_mem with hR
      · rcases Finset.mem_image.mp hR_mem with ⟨⟨a', b', c'⟩, ht', heq⟩
        rw [Prod.mk.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        rw [mem_triangles_iff] at ht' ⊢
        rcases ht' with ⟨hab, hbc, he1, he2, he3⟩
        exact ⟨(tailEmb m.val m.isLt).lt_iff_lt.mpr hab,
          (tailEmb m.val m.isLt).lt_iff_lt.mpr hbc,
          (isEdge_splitTail_iff T m.val hR hmn a' b').mp he1,
          (isEdge_splitTail_iff T m.val hR hmn b' c').mp he2,
          (isEdge_splitTail_iff T m.val hR hmn a' c').mp he3⟩
      · simp at hR_mem

/-- Every triangulation of `P(n)` (`n ≥ 3`) has exactly `n - 2` triangles (`main.tex:202`). -/
theorem card_triangles {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) : T.triangles.card = n - 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, ⟨hm1, hm2, h0m, hmn⟩, _⟩ := exists_unique_apex hn T
    have hdec := triangles_eq_apex_decomp hn T m hm1 hm2 h0m hmn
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
      · intro h
        dsimp [Lset] at h; split_ifs at h with hL
        · rcases Finset.mem_image.mp h with ⟨t, _, heq⟩
          have hc := congrArg (fun p ↦ p.2.2.val) heq
          simp only [leftEmb_val] at hc; have := t.2.2.isLt; omega
        · simp at h
      · intro h
        dsimp [Rset] at h; split_ifs at h with hR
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
        have : t1.val < t2.val := htL'.1
        have : t2.val < t3.val := htL'.2.1
        have := t3.isLt; omega
      · simp at htR
      · simp at htL
      · simp at htL
    have hL_card : Lset.card = m.val - 1 := by
      dsimp [Lset]; split_ifs with hL
      · rw [Finset.card_image_of_injective]
        · rw [ih (m.val + 1) (by omega) (by omega)]; omega
        · intro x y h
          rw [Prod.mk.injEq, Prod.mk.injEq] at h
          rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
          dsimp at h
          have hi := (leftEmb m.val m.isLt).injective
          rw [hi h.1, hi h.2.1, hi h.2.2]
      · simp; omega
    have hR_card : Rset.card = n - m.val - 2 := by
      dsimp [Rset]; split_ifs with hR
      · rw [Finset.card_image_of_injective]
        · exact ih (n - m.val) (by omega) (by omega) (T.splitTail m.val hR hmn)
        · intro x y h
          rw [Prod.mk.injEq, Prod.mk.injEq] at h
          rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
          dsimp at h
          have hi := (tailEmb m.val m.isLt).injective
          rw [hi h.1, hi h.2.1, hi h.2.2]
      · simp; omega
    rw [hdec, Finset.card_insert_of_notMem hnotMem, Finset.card_union_of_disjoint hdisj,
      hL_card, hR_card]
    omega

private theorem isExternal_of_splitLeft {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) (m : Fin n)
    (hL : 2 ≤ m.val)
    (h0m : T.isEdge ⟨0, by omega⟩ m) (hmn : T.isEdge m ⟨n - 1, by omega⟩)
    {u' : Fin (m.val + 1)} (hu1 : 0 < u'.val) (hu2 : u'.val < m.val)
    (huext : (T.splitLeft m.val hL m.isLt h0m).IsExternal u') :
    T.IsExternal (leftEmb m.val m.isLt u') := by
  rw [isExternal_iff]
  intro v hd
  have hv_le : v ≤ m := by
    by_cases hlt : leftEmb m.val m.isLt u' < v
    · rcases diag_mem_apex_partition hn T m h0m hmn hlt hd with h1 | h2
      · exact h1
      · exfalso; change m.val ≤ u'.val at h2; omega
    · exact le_trans (le_of_not_gt hlt) (Nat.le_of_lt_succ u'.isLt)
  let v' : Fin (m.val + 1) := ⟨v.val, Nat.lt_succ_of_le hv_le⟩
  have hv_eq : leftEmb m.val m.isLt v' = v := rfl
  have hmem : s(u', v') ∈ (T.splitLeft m.val hL m.isLt h0m).diags := by
    simp only [splitLeft, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk, hv_eq]
    refine ⟨?_, hd⟩
    have hi := isInternalEdge_mk_iff.mp (T.isInternal _ hd)
    rw [← hv_eq] at hi
    have hne : u' ≠ v' := fun h ↦ hi.1 (congrArg (leftEmb m.val m.isLt) h)
    rw [isInternalEdge_mk_iff]
    refine ⟨hne, ?_, ?_⟩
    · by_cases hle : u' ≤ v'
      · rw [cwDist_of_le hle]
        rw [cwDist_of_le ((leftEmb m.val m.isLt).le_iff_le.mpr hle), leftEmb_val, leftEmb_val] at hi
        exact hi.2.1
      · rw [cwDist_of_lt_symm (lt_of_not_ge hle)]; omega
    · by_cases hle : v' ≤ u'
      · rw [cwDist_of_le hle]
        rw [cwDist_of_le ((leftEmb m.val m.isLt).le_iff_le.mpr hle), leftEmb_val, leftEmb_val] at hi
        exact hi.2.2
      · rw [cwDist_of_lt_symm (lt_of_not_ge hle)]; have := v'.isLt; omega
  exact (isExternal_iff.mp huext) v' hmem

private theorem isExternal_of_splitTail {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) (m : Fin n)
    (hR : m.val + 2 < n)
    (h0m : T.isEdge ⟨0, by omega⟩ m) (hmn : T.isEdge m ⟨n - 1, by omega⟩)
    {u' : Fin (n - m.val)} (hu1 : 0 < u'.val) (hu2 : u'.val + 1 < n - m.val)
    (huext : (T.splitTail m.val hR hmn).IsExternal u') :
    T.IsExternal (tailEmb m.val m.isLt u') := by
  rw [isExternal_iff]
  intro v hd
  have hv_ge : m ≤ v := by
    by_cases hlt : v < tailEmb m.val m.isLt u'
    · rcases diag_mem_apex_partition hn T m h0m hmn hlt (by rwa [Sym2.eq_swap])
        with h1 | h2
      · exfalso; change m.val + u'.val ≤ m.val at h1; omega
      · exact h2
    · exact le_trans (show m ≤ tailEmb m.val m.isLt u' by
        change m.val ≤ (tailEmb m.val m.isLt u').val; rw [tailEmb_val]; omega)
        (le_of_not_gt hlt)
  let v' : Fin (n - m.val) := ⟨v.val - m.val, by omega⟩
  have hv_eq : tailEmb m.val m.isLt v' = v := by
    ext; simp only [tailEmb_val, v']; have : m.val ≤ v.val := hv_ge; omega
  have hmem : s(u', v') ∈ (T.splitTail m.val hR hmn).diags := by
    simp only [splitTail, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk, hv_eq]
    refine ⟨?_, hd⟩
    have hi := isInternalEdge_mk_iff.mp (T.isInternal _ hd)
    rw [← hv_eq] at hi
    have hne : u' ≠ v' := fun h ↦ hi.1 (congrArg (tailEmb m.val m.isLt) h)
    rw [isInternalEdge_mk_iff]
    refine ⟨hne, ?_, ?_⟩
    · by_cases hle : u' ≤ v'
      · rw [cwDist_of_le hle]
        rw [cwDist_of_le ((tailEmb m.val m.isLt).le_iff_le.mpr hle), tailEmb_val, tailEmb_val] at hi
        omega
      · rw [cwDist_of_lt_symm (lt_of_not_ge hle)]; omega
    · by_cases hle : v' ≤ u'
      · rw [cwDist_of_le hle]
        rw [cwDist_of_le ((tailEmb m.val m.isLt).le_iff_le.mpr hle), tailEmb_val, tailEmb_val] at hi
        omega
      · rw [cwDist_of_lt_symm (lt_of_not_ge hle)]; have := v'.isLt; omega
  exact (isExternal_iff.mp huext) v' hmem

/-- Every triangulation of `P(n)` (`n ≥ 3`) has an external node strictly between `0` and
`n - 1`. -/
theorem exists_external_interior {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) :
    ∃ u : Fin n, 0 < u.val ∧ u.val + 1 < n ∧ T.IsExternal u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst hn3
      refine ⟨⟨1, by omega⟩, by decide, by decide, isExternal_iff.mpr fun v hv ↦ ?_⟩
      rw [diags_eq_empty_three] at hv; simp at hv
    · obtain ⟨m, ⟨hm1, hm2, h0m, hmn⟩, _⟩ := exists_unique_apex hn T
      by_cases hL : 2 ≤ m.val
      · obtain ⟨u', hu1, hu2, huext⟩ :=
          ih (m.val + 1) (by omega) (by omega) (T.splitLeft m.val hL m.isLt h0m)
        exact ⟨leftEmb m.val m.isLt u', by simp [hu1], by simp; omega,
          isExternal_of_splitLeft hn T m hL h0m hmn hu1 (by omega) huext⟩
      · have hR : m.val + 2 < n := by omega
        obtain ⟨u', hu1, hu2, huext⟩ :=
          ih (n - m.val) (by omega) (by omega) (T.splitTail m.val hR hmn)
        exact ⟨tailEmb m.val m.isLt u', by simp; omega, by simp; omega,
          isExternal_of_splitTail hn T m hR h0m hmn hu1 hu2 huext⟩

/-- Every triangulation of `P(n)` (`n ≥ 4`) has at least two distinct external nodes
(`main.tex:255-256`). -/
theorem exists_two_external {n : ℕ} (hn : 4 ≤ n) (T : Triangulation n) :
    ∃ u v : Fin n, u ≠ v ∧ T.IsExternal u ∧ T.IsExternal v := by
  obtain ⟨m, ⟨hm1, hm2, h0m, hmn⟩, _⟩ := exists_unique_apex (by omega) T
  by_cases hL : 2 ≤ m.val
  · obtain ⟨u', hu1, hu2, huext⟩ :=
      exists_external_interior (by omega) (T.splitLeft m.val hL m.isLt h0m)
    have hu_ext := isExternal_of_splitLeft (by omega) T m hL h0m hmn hu1 (by omega) huext
    by_cases hR : m.val + 2 < n
    · obtain ⟨w', hw1, hw2, hwext⟩ :=
        exists_external_interior (by omega) (T.splitTail m.val hR hmn)
      have hw_ext := isExternal_of_splitTail (by omega) T m hR h0m hmn hw1 hw2 hwext
      refine ⟨leftEmb m.val m.isLt u', tailEmb m.val m.isLt w', ?_, hu_ext, hw_ext⟩
      intro heq; have := congrArg Fin.val heq; simp only [leftEmb_val, tailEmb_val] at this; omega
    · have hlast_ext : T.IsExternal ⟨n - 1, by omega⟩ := by
        rw [isExternal_iff]
        intro v hd
        have hlt : v < ⟨n - 1, by omega⟩ :=
          lt_of_le_of_ne (Nat.le_sub_one_of_lt v.isLt) (isInternalEdge_ne (T.isInternal _ hd)).symm
        rcases diag_mem_apex_partition (by omega) T m h0m hmn hlt (by rwa [Sym2.eq_swap])
          with h1 | h2
        · change n - 1 ≤ m.val at h1; omega
        · have hi := isInternalEdge_mk_iff.mp (T.isInternal _ hd)
          rw [cwDist_of_le hlt.le] at hi
          change m.val ≤ v.val at h2; omega
      refine ⟨leftEmb m.val m.isLt u', ⟨n - 1, by omega⟩, ?_, hu_ext, hlast_ext⟩
      intro heq; have := congrArg Fin.val heq; simp only [leftEmb_val] at this; omega
  · have h0_ext : T.IsExternal ⟨0, by omega⟩ := by
      rw [isExternal_iff]
      intro v hd
      have hlt : (⟨0, by omega⟩ : Fin n) < v :=
        lt_of_le_of_ne (Nat.zero_le v.val) (isInternalEdge_ne (T.isInternal _ hd))
      rcases diag_mem_apex_partition (by omega) T m h0m hmn hlt hd with h1 | h2
      · have hi := isInternalEdge_mk_iff.mp (T.isInternal _ hd)
        rw [cwDist_of_le hlt.le] at hi
        change v.val ≤ m.val at h1; simp at hi; omega
      · change m.val ≤ 0 at h2; omega
    have hR : m.val + 2 < n := by omega
    obtain ⟨w', hw1, hw2, hwext⟩ := exists_external_interior (by omega) (T.splitTail m.val hR hmn)
    have hw_ext := isExternal_of_splitTail (by omega) T m hR h0m hmn hw1 hw2 hwext
    refine ⟨⟨0, by omega⟩, tailEmb m.val m.isLt w', ?_, h0_ext, hw_ext⟩
    intro heq; have := congrArg Fin.val heq; simp only [tailEmb_val] at this; omega

/-- Helper: `cwDist (cwPrev u) (cwNext u) = 2` for `n ≥ 3`. -/
theorem cwDist_prev_next {n : ℕ} (hn : 3 ≤ n) (u : Fin n) : cwDist (cwPrev u) (cwNext u) = 2 := by
  have h1 : cwNext u = cwShift 2 (cwPrev u) := by
    ext; rw [cwNext_val, cwShift_val, cwPrev_val]
    rw [Nat.mod_add_mod]
    have : u.val + n - 1 + 2 = (u.val + 1) + n := by omega
    rw [this, Nat.add_mod_right]
  rw [h1, cwDist_cwShift_self (cwPrev u) (by omega)]

/-- Helper: the unique vertex strictly clockwise between `cwPrev u` and `cwNext u` is `u`. -/
theorem eq_of_inStrictArc_prev_next {n : ℕ} (hn : 3 ≤ n) {u z : Fin n}
    (hz : InStrictArc (cwPrev u) (cwNext u) z) : z = u := by
  have hd2 := cwDist_prev_next hn u
  have hz' := inStrictArc_iff.mp hz
  have hz1 : cwDist (cwPrev u) z = 1 := by omega
  have hzu := (cwDist_eq_one_iff (by omega)).mp hz1
  rwa [cwNext_cwPrev] at hzu

/-- If `u` is external in `T` (`n ≥ 4`), its two boundary neighbors are connected by an
internal diagonal of `T` (`main.tex:257-258`). -/
theorem isExternal_neighbors_diag {n : ℕ} (hn : 4 ≤ n) {T : Triangulation n} {u : Fin n}
    (hu : T.IsExternal u) : s(cwPrev u, cwNext u) ∈ T.diags := by
  have hd2 := cwDist_prev_next (by omega) u
  have hne : cwPrev u ≠ cwNext u := by intro h; rw [h, cwDist_self] at hd2; omega
  have hd_rev : cwDist (cwNext u) (cwPrev u) = n - 2 := by
    have := cwDist_add_symm hne; omega
  have hint : IsInternalEdge s(cwPrev u, cwNext u) :=
    isInternalEdge_mk_iff.mpr ⟨hne, by omega, by omega⟩
  apply T.maximal _ hint
  intro d hd hcross
  induction d using Sym2.ind with
  | _ x y =>
    rw [crosses_mk, crossesPair_iff_strictArc hne] at hcross
    rcases hcross with ⟨hx, _⟩ | ⟨hy, _⟩
    · rw [eq_of_inStrictArc_prev_next (by omega) hx] at hd; exact (isExternal_iff.mp hu) y hd
    · rw [eq_of_inStrictArc_prev_next (by omega) hy, Sym2.eq_swap] at hd
      exact (isExternal_iff.mp hu) x hd

/-- In any triangulation of `P(n)` (`n ≥ 4`), two external nodes cannot be boundary-adjacent. -/
theorem isExternal_not_boundaryAdj {n : ℕ} (hn : 4 ≤ n) {T : Triangulation n} {u v : Fin n}
    (hu : T.IsExternal u) (hv : T.IsExternal v) : ¬ IsBoundaryAdj u v := by
  intro hadj
  have hdiag := isExternal_neighbors_diag hn hu
  rw [isBoundaryAdj_iff_next_or_prev (by omega)] at hadj
  rcases hadj with rfl | rfl
  · exact (isExternal_iff.mp hv) (cwPrev u) (by rwa [Sym2.eq_swap])
  · exact (isExternal_iff.mp hv) (cwNext u) hdiag

end Triangulation

end Papers.arxiv_2104_01777

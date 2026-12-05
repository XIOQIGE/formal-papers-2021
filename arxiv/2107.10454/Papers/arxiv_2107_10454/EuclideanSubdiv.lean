module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.EuclideanPatching

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadtree Cell Geometry, Portals, Atomic Walks & Grid-Segment Subdivision (`main.tex:507-510`)

This module provides the quadtree cell geometry, portal refinement, 4-connected atomic walk
representation (`AtomicStep D`, `ValidAtomicWalk`), coordinate-swap involution (`swapXY`), and
Phase-0 exact grid-segment subdivision (`subdivideGridWalk`) needed for Arora's structure theorem
(`EuclideanStructure.lean`) and bottom-up quadtree DP (`EuclideanPTAS.lean`).
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators

/-! ### Quadtree Cell & Portal Geometry -/

section CellGeometry

/-- Side length of a level-`ℓ` quadtree cell in a depth-`D` grid (`2^(D - ℓ)`). -/
@[expose] def cellWidth (D ℓ : ℕ) : ℝ :=
  ((2 ^ (D - ℓ) : ℕ) : ℝ)

theorem cellWidth_eq (D ℓ : ℕ) : cellWidth D ℓ = ((2 ^ (D - ℓ) : ℕ) : ℝ) := rfl

theorem cellWidth_pos (D ℓ : ℕ) : 0 < cellWidth D ℓ := by
  unfold cellWidth; positivity

/-- Left `x`-boundary of quadtree cell `(ℓ, cx, cy)`. -/
@[expose] noncomputable def cellXMin (D ℓ cx : ℕ) : ℝ :=
  ((cx * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2

theorem cellXMin_eq (D ℓ cx : ℕ) : cellXMin D ℓ cx = ((cx * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 := rfl

/-- Right `x`-boundary of quadtree cell `(ℓ, cx, cy)`. -/
@[expose] noncomputable def cellXMax (D ℓ cx : ℕ) : ℝ :=
  (((cx + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2

/-- Bottom `y`-boundary of quadtree cell `(ℓ, cx, cy)`. -/
@[expose] noncomputable def cellYMin (D ℓ cy : ℕ) : ℝ :=
  ((cy * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2

theorem cellYMin_eq (D ℓ cy : ℕ) : cellYMin D ℓ cy = ((cy * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 := rfl

/-- Top `y`-boundary of quadtree cell `(ℓ, cx, cy)`. -/
@[expose] noncomputable def cellYMax (D ℓ cy : ℕ) : ℝ :=
  (((cy + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2

theorem cellYMax_eq_sub (D ℓ cy : ℕ) :
    cellYMax D ℓ cy = (((cy + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 := rfl

theorem cellXMax_eq (D ℓ cx : ℕ) : cellXMax D ℓ cx = cellXMin D ℓ cx + cellWidth D ℓ := by
  unfold cellXMax cellXMin cellWidth
  push_cast
  ring

theorem cellYMax_eq (D ℓ cy : ℕ) : cellYMax D ℓ cy = cellYMin D ℓ cy + cellWidth D ℓ := by
  unfold cellYMax cellYMin cellWidth
  push_cast
  ring

/-- Membership of a planar point `p` in the closed quadtree cell `(ℓ, cx, cy)`. -/
def inCell (D ℓ cx cy : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  cellXMin D ℓ cx ≤ ptX p ∧ ptX p ≤ cellXMax D ℓ cx ∧
  cellYMin D ℓ cy ≤ ptY p ∧ ptY p ≤ cellYMax D ℓ cy

/-- Membership in leaf cell `(D, cx, cy) = [cx - 1/2, cx + 1/2] × [cy - 1/2, cy + 1/2]`. -/
def inLeafCell (D : ℕ) (cx cy : Fin (2 ^ D)) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  inCell D D cx.val cy.val p

theorem inLeafCell_iff (D : ℕ) (cx cy : Fin (2 ^ D)) (p : EuclideanSpace ℝ (Fin 2)) :
    inLeafCell D cx cy p ↔
      (cx.val : ℝ) - 1 / 2 ≤ ptX p ∧ ptX p ≤ (cx.val : ℝ) + 1 / 2 ∧
      (cy.val : ℝ) - 1 / 2 ≤ ptY p ∧ ptY p ≤ (cy.val : ℝ) + 1 / 2 := by
  unfold inLeafCell inCell cellXMin cellXMax cellYMin cellYMax
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
  constructor <;> (rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by linarith, h3, by linarith⟩)

/-- Integer center `(cx, cy)` of leaf cell `(D, cx, cy)`. -/
@[expose] def leafCenter {D : ℕ} (cx cy : Fin (2 ^ D)) : EuclideanSpace ℝ (Fin 2) :=
  mkPt (cx.val : ℝ) (cy.val : ℝ)

theorem leafCenter_eq {D : ℕ} (cx cy : Fin (2 ^ D)) :
    leafCenter cx cy = mkPt (cx.val : ℝ) (cy.val : ℝ) := rfl

theorem leafCenter_inLeafCell {D : ℕ} (cx cy : Fin (2 ^ D)) :
    inLeafCell D cx cy (leafCenter cx cy) := by
  rw [inLeafCell_iff]
  simp only [leafCenter, ptX_mkPt, ptY_mkPt]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem inCell_of_inLeafCell {D ℓ : ℕ} (_hℓ : ℓ ≤ D) {lx ly : Fin (2 ^ D)}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : inLeafCell D lx ly p) :
    inCell D ℓ (lx.val / 2 ^ (D - ℓ)) (ly.val / 2 ^ (D - ℓ)) p := by
  rw [inLeafCell_iff] at hp
  have hw_pos : 0 < 2 ^ (D - ℓ) := Nat.two_pow_pos _
  have hx1 : lx.val / 2 ^ (D - ℓ) * 2 ^ (D - ℓ) ≤ lx.val := Nat.div_mul_le_self _ _
  have hx2 : lx.val + 1 ≤ (lx.val / 2 ^ (D - ℓ) + 1) * 2 ^ (D - ℓ) := by
    have := Nat.lt_mul_div_succ lx.val hw_pos; rw [mul_comm] at this; omega
  have hy1 : ly.val / 2 ^ (D - ℓ) * 2 ^ (D - ℓ) ≤ ly.val := Nat.div_mul_le_self _ _
  have hy2 : ly.val + 1 ≤ (ly.val / 2 ^ (D - ℓ) + 1) * 2 ^ (D - ℓ) := by
    have := Nat.lt_mul_div_succ ly.val hw_pos; rw [mul_comm] at this; omega
  have hx1R : ((lx.val / 2 ^ (D - ℓ) * 2 ^ (D - ℓ) : ℕ) : ℝ) ≤ (lx.val : ℝ) := by exact_mod_cast hx1
  have hx2R : (lx.val : ℝ) + 1 ≤ (((lx.val / 2 ^ (D - ℓ) + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) := by
    exact_mod_cast hx2
  have hy1R : ((ly.val / 2 ^ (D - ℓ) * 2 ^ (D - ℓ) : ℕ) : ℝ) ≤ (ly.val : ℝ) := by exact_mod_cast hy1
  have hy2R : (ly.val : ℝ) + 1 ≤ (((ly.val / 2 ^ (D - ℓ) + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) := by
    exact_mod_cast hy2
  unfold inCell cellXMin cellXMax cellYMin cellYMax
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Endpoint tag for a sub-walk inside a quadtree cell with `m + 1` portals per side (including
corners) plus the two segment-endpoint markers `segStart` and `segEnd`. -/
inductive EndpointTag (m : ℕ)
  | west (j : Fin (m + 1)) : EndpointTag m
  | east (j : Fin (m + 1)) : EndpointTag m
  | south (j : Fin (m + 1)) : EndpointTag m
  | north (j : Fin (m + 1)) : EndpointTag m
  | segStart : EndpointTag m
  | segEnd : EndpointTag m
  deriving DecidableEq

/-- Explicit equivalence `EndpointTag m ≃ Fin (4 * m + 6)` establishing polynomial cardinality. -/
def endpointTagEquiv (m : ℕ) :
    EndpointTag m ≃
      ((((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin (m + 1) ⊕ Fin (m + 1))) ⊕ Unit) ⊕ Unit) where
  toFun
    | .west j => Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))
    | .east j => Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))
    | .south j => Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))
    | .north j => Sum.inl (Sum.inl (Sum.inr (Sum.inr j)))
    | .segStart => Sum.inl (Sum.inr ())
    | .segEnd => Sum.inr ()
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl j))) => .west j
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) => .east j
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl j))) => .south j
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr j))) => .north j
    | Sum.inl (Sum.inr ()) => .segStart
    | Sum.inr () => .segEnd
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (((((j | j) | (j | j)) | ⟨⟩) | ⟨⟩)) <;> rfl

instance instFintypeEndpointTag (m : ℕ) : Fintype (EndpointTag m) :=
  Fintype.ofEquiv _ (endpointTagEquiv m).symm

theorem card_endpointTag (m : ℕ) : Fintype.card (EndpointTag m) = 4 * m + 6 := by
  rw [Fintype.card_congr (endpointTagEquiv m)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Coordinate of the `j`-th portal along an interval `[lo, lo + width]` with `m` equal parts. -/
@[expose] noncomputable def portalCoord (lo width : ℝ) (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  lo + (j.val : ℝ) * width / (m : ℝ)

theorem portalCoord_eq (lo width : ℝ) (m : ℕ) (j : Fin (m + 1)) :
    portalCoord lo width m j = lo + (j.val : ℝ) * width / (m : ℝ) := rfl

/-- Geometric point in `ℝ²` corresponding to an `EndpointTag m` on cell `(ℓ, cx, cy)`. -/
@[expose] noncomputable def tagPt (D ℓ cx cy m : ℕ) (pStart pEnd : EuclideanSpace ℝ (Fin 2)) :
    EndpointTag m → EuclideanSpace ℝ (Fin 2)
  | .west j => mkPt (cellXMin D ℓ cx) (portalCoord (cellYMin D ℓ cy) (cellWidth D ℓ) m j)
  | .east j => mkPt (cellXMax D ℓ cx) (portalCoord (cellYMin D ℓ cy) (cellWidth D ℓ) m j)
  | .south j => mkPt (portalCoord (cellXMin D ℓ cx) (cellWidth D ℓ) m j) (cellYMin D ℓ cy)
  | .north j => mkPt (portalCoord (cellXMin D ℓ cx) (cellWidth D ℓ) m j) (cellYMax D ℓ cy)
  | .segStart => pStart
  | .segEnd => pEnd

theorem tagPt_west (D ℓ cx cy m : ℕ) (pStart pEnd : EuclideanSpace ℝ (Fin 2))
    (j : Fin (m + 1)) :
    tagPt D ℓ cx cy m pStart pEnd (.west j) =
      mkPt (cellXMin D ℓ cx) (portalCoord (cellYMin D ℓ cy) (cellWidth D ℓ) m j) := rfl

theorem tagPt_east (D ℓ cx cy m : ℕ) (pStart pEnd : EuclideanSpace ℝ (Fin 2))
    (j : Fin (m + 1)) :
    tagPt D ℓ cx cy m pStart pEnd (.east j) =
      mkPt (cellXMax D ℓ cx) (portalCoord (cellYMin D ℓ cy) (cellWidth D ℓ) m j) := rfl

theorem tagPt_south (D ℓ cx cy m : ℕ) (pStart pEnd : EuclideanSpace ℝ (Fin 2))
    (j : Fin (m + 1)) :
    tagPt D ℓ cx cy m pStart pEnd (.south j) =
      mkPt (portalCoord (cellXMin D ℓ cx) (cellWidth D ℓ) m j) (cellYMin D ℓ cy) := rfl

theorem tagPt_north (D ℓ cx cy m : ℕ) (pStart pEnd : EuclideanSpace ℝ (Fin 2))
    (j : Fin (m + 1)) :
    tagPt D ℓ cx cy m pStart pEnd (.north j) =
      mkPt (portalCoord (cellXMin D ℓ cx) (cellWidth D ℓ) m j) (cellYMax D ℓ cy) := rfl

theorem tagPt_segStart (D ℓ cx cy m : ℕ) (pStart pEnd : EuclideanSpace ℝ (Fin 2)) :
    tagPt D ℓ cx cy m pStart pEnd .segStart = pStart := rfl

theorem tagPt_segEnd (D ℓ cx cy m : ℕ) (pStart pEnd : EuclideanSpace ℝ (Fin 2)) :
    tagPt D ℓ cx cy m pStart pEnd .segEnd = pEnd := rfl

/-- Nearest portal index `j : Fin (m + 1)` on `[lo, lo + width]` within `width / (2 * m)`. -/
noncomputable def nearestPortalIdx (lo width : ℝ) (m : ℕ) (y : ℝ) : Fin (m + 1) :=
  ⟨min ⌊(y - lo) * (m : ℝ) / width + 1 / 2⌋₊ m, by omega⟩

theorem abs_sub_nearestPortal_le {lo width : ℝ} (hw : 0 < width) {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hlo : lo ≤ y) (hhi : y ≤ lo + width) :
    |y - portalCoord lo width m (nearestPortalIdx lo width m y)| ≤ width / (2 * (m : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  set t : ℝ := (y - lo) * (m : ℝ) / width
  have ht0 : 0 ≤ t := by positivity
  have ht_le : t ≤ (m : ℝ) := by
    dsimp only [t]; rw [div_le_iff₀ hw]; nlinarith
  set k : ℕ := min ⌊t + 1 / 2⌋₊ m
  have hk_val : (nearestPortalIdx lo width m y).val = k := rfl
  have ht_sub : |t - (k : ℝ)| ≤ 1 / 2 := by
    by_cases hfl : ⌊t + 1 / 2⌋₊ ≤ m
    · have hk : k = ⌊t + 1 / 2⌋₊ := Nat.min_eq_left hfl
      rw [hk]
      have h1 : (⌊t + 1 / 2⌋₊ : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
      have h2 : t + 1 / 2 < (⌊t + 1 / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t + 1 / 2)
      rw [abs_le]; constructor <;> linarith
    · have hk : k = m := Nat.min_eq_right (by omega)
      rw [hk]
      have hm_lt : (m : ℝ) < (⌊t + 1 / 2⌋₊ : ℝ) := by
        exact_mod_cast (show m < ⌊t + 1 / 2⌋₊ by omega)
      have h1 : (⌊t + 1 / 2⌋₊ : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
      rw [abs_le]; constructor <;> linarith
  have hdiff : y - portalCoord lo width m (nearestPortalIdx lo width m y) =
      (t - (k : ℝ)) * (width / (m : ℝ)) := by
    unfold portalCoord; rw [hk_val]; dsimp only [t]; field_simp; ring
  rw [hdiff, abs_mul, abs_of_pos (div_pos hw hmR)]
  calc |t - (k : ℝ)| * (width / (m : ℝ))
      ≤ (1 / 2) * (width / (m : ℝ)) := by
        exact mul_le_mul_of_nonneg_right ht_sub (div_nonneg hw.le hmR.le)
    _ = width / (2 * (m : ℝ)) := by ring

theorem portalCoord_mem_Icc {lo width : ℝ} (hw : 0 ≤ width) {m : ℕ} (hm : 1 ≤ m)
    (j : Fin (m + 1)) :
    lo ≤ portalCoord lo width m j ∧ portalCoord lo width m j ≤ lo + width := by
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  unfold portalCoord
  have hj_le : (j.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show j.val ≤ m by omega)
  constructor
  · have : 0 ≤ (j.val : ℝ) * width / (m : ℝ) := by positivity
    linarith
  · have : (j.val : ℝ) * width / (m : ℝ) ≤ width := by
      rw [div_le_iff₀ hmR]; nlinarith
    linarith

/-- **Portal Refinement Theorem**: Every level-`ℓ_u` portal on a line `u` that falls inside a
finer level-`ℓ` cell side (`ℓ_u ≤ ℓ ≤ D`) is automatically a valid level-`ℓ` portal (`0 ≤ j' ≤ m`),
for every `m ≥ 1`. -/
theorem portal_refines_level {D ℓ_u ℓ m v₀ cy : ℕ} (hℓu_le : ℓ_u ≤ ℓ) (hℓD : ℓ ≤ D)
    (hm : 1 ≤ m) (hv₀ : 2 ^ (D - ℓ_u) ∣ v₀) (j : Fin (m + 1))
    {y : ℝ} (hy_eq : y = ((v₀ : ℝ) - 1 / 2) + (j.val : ℝ) * cellWidth D ℓ_u / (m : ℝ))
    (hlo : cellYMin D ℓ cy ≤ y) (hhi : y ≤ cellYMax D ℓ cy) :
    ∃ j' : Fin (m + 1), y = portalCoord (cellYMin D ℓ cy) (cellWidth D ℓ) m j' := by
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hwd_pos : 0 < cellWidth D ℓ := cellWidth_pos D ℓ
  have hdiv_pow : 2 ^ (D - ℓ) ∣ 2 ^ (D - ℓ_u) := Nat.pow_dvd_pow 2 (by omega)
  have hv₀_div : 2 ^ (D - ℓ) ∣ v₀ := dvd_trans hdiv_pow hv₀
  obtain ⟨q₀, hq₀⟩ := hv₀_div
  have hpow_rel : (2 ^ (D - ℓ_u) : ℕ) = 2 ^ (ℓ - ℓ_u) * 2 ^ (D - ℓ) := by
    rw [← pow_add, show ℓ - ℓ_u + (D - ℓ) = D - ℓ_u by omega]
  let N : ℤ := ((q₀ : ℤ) - (cy : ℤ)) * (m : ℤ) + (j.val : ℤ) * ((2 ^ (ℓ - ℓ_u) : ℕ) : ℤ)
  have hy_N : y = cellYMin D ℓ cy + (N : ℝ) * cellWidth D ℓ / (m : ℝ) := by
    rw [hy_eq]
    unfold cellYMin cellWidth
    have hqR : (v₀ : ℝ) = (q₀ : ℝ) * ((2 ^ (D - ℓ) : ℕ) : ℝ) := by
      have : v₀ = q₀ * 2 ^ (D - ℓ) := by rw [hq₀, mul_comm]
      exact_mod_cast this
    have hpR : ((2 ^ (D - ℓ_u) : ℕ) : ℝ) = ((2 ^ (ℓ - ℓ_u) : ℕ) : ℝ) * ((2 ^ (D - ℓ) : ℕ) : ℝ) := by
      exact_mod_cast hpow_rel
    have hNR : (N : ℝ) = ((q₀ : ℝ) - (cy : ℝ)) * (m : ℝ) +
        (j.val : ℝ) * ((2 ^ (ℓ - ℓ_u) : ℕ) : ℝ) := by
      dsimp only [N]; push_cast; ring
    rw [hqR, hpR, hNR]
    push_cast
    field_simp
    ring
  have hN_nonneg : 0 ≤ N := by
    have h0 : 0 ≤ (N : ℝ) * cellWidth D ℓ / (m : ℝ) := by linarith
    have h1 : 0 ≤ (N : ℝ) := by
      have hpos : 0 < cellWidth D ℓ / (m : ℝ) := div_pos hwd_pos hmR
      have : (N : ℝ) * (cellWidth D ℓ / (m : ℝ)) = (N : ℝ) * cellWidth D ℓ / (m : ℝ) := by ring
      nlinarith
    exact_mod_cast h1
  have hN_le : N ≤ (m : ℤ) := by
    rw [cellYMax_eq] at hhi
    have h0 : (N : ℝ) * cellWidth D ℓ / (m : ℝ) ≤ cellWidth D ℓ := by linarith
    have h1 : (N : ℝ) ≤ (m : ℝ) := by
      have : (N : ℝ) * cellWidth D ℓ ≤ (m : ℝ) * cellWidth D ℓ := by
        have := (div_le_iff₀ hmR).mp h0; linarith
      nlinarith
    exact_mod_cast h1
  refine ⟨⟨N.toNat, by omega⟩, ?_⟩
  unfold portalCoord
  have htoNat : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hN_nonneg
  rw [htoNat, hy_N]

/-- Every gridline strictly inside a level-`ℓ` interval `[v₀, v₀ + 2^(D - ℓ))` has strictly higher
(finer) level than `ℓ`, hence strictly finer than any line `u` with `lineLevel D u ≤ ℓ`. -/
theorem lineLevel_strict_between {D ℓ u v₀ v : ℕ} (hD : 1 ≤ D) (hℓ1 : 1 ≤ ℓ) (hℓD : ℓ ≤ D)
    (hu : lineLevel D u ≤ ℓ) (hv₀ : 2 ^ (D - ℓ) ∣ v₀)
    (hv_lo : v₀ < v) (hv_hi : v < v₀ + 2 ^ (D - ℓ)) :
    lineLevel D u < lineLevel D v := by
  have hnot : ¬ (2 ^ (D - ℓ) ∣ v) := by
    intro hdvd
    obtain ⟨q₀, rfl⟩ := hv₀
    obtain ⟨q₁, rfl⟩ := hdvd
    have hpow_pos : 0 < 2 ^ (D - ℓ) := Nat.two_pow_pos _
    have h1 : q₀ < q₁ := by nlinarith
    have h2 : q₁ < q₀ + 1 := by nlinarith
    omega
  have hgt : ℓ < lineLevel D v := by
    by_contra hle
    have hlv_le : lineLevel D v ≤ ℓ := by omega
    exact hnot ((lineLevel_le_iff hD hℓ1 hℓD).mp hlv_le)
  omega

/-- If `lineLevel D u < lineLevel D v` and `lineLevel D v ≤ ℓ`, then `2^(D - ℓ) ∣ u`, so `u`
cannot lie strictly inside any level-`ℓ` interval `(u₀, u₀ + 2^(D - ℓ))`. -/
theorem not_strict_between_of_lineLevel_lt {D ℓ u u₀ : ℕ} (hD : 1 ≤ D) (hℓ1 : 1 ≤ ℓ) (hℓD : ℓ ≤ D)
    (hu : lineLevel D u ≤ ℓ) (hu₀ : 2 ^ (D - ℓ) ∣ u₀) :
    ¬ (u₀ < u ∧ u < u₀ + 2 ^ (D - ℓ)) := by
  rintro ⟨h1, h2⟩
  have hdvd : 2 ^ (D - ℓ) ∣ u := (lineLevel_le_iff hD hℓ1 hℓD).mp hu
  obtain ⟨q₀, rfl⟩ := hu₀
  obtain ⟨q₁, rfl⟩ := hdvd
  have hpow_pos : 0 < 2 ^ (D - ℓ) := Nat.two_pow_pos _
  have hq1 : q₀ < q₁ := by nlinarith
  have hq2 : q₁ < q₀ + 1 := by nlinarith
  omega

end CellGeometry

/-! ### 4-Connected Atomic Walks & Coordinate-Swap Involution -/

section AtomicWalks

/-- A single atomic walk segment staying entirely inside one leaf cell `(D, cx, cy)`. -/
structure AtomicStep (D : ℕ) where
  /-- Leaf-cell horizontal column index. -/
  cx : Fin (2 ^ D)
  /-- Leaf-cell vertical row index. -/
  cy : Fin (2 ^ D)
  /-- Start point of the atomic segment inside leaf cell `(cx, cy)`. -/
  p : EuclideanSpace ℝ (Fin 2)
  /-- End point of the atomic segment inside leaf cell `(cx, cy)`. -/
  q : EuclideanSpace ℝ (Fin 2)
  hp : inLeafCell D cx cy p
  hq : inLeafCell D cx cy q

/-- Euclidean length of a single atomic step. -/
@[expose] noncomputable def AtomicStep.len {D : ℕ} (s : AtomicStep D) : ℝ :=
  dist s.p s.q

theorem AtomicStep.len_eq {D : ℕ} (s : AtomicStep D) : s.len = dist s.p s.q := rfl

theorem AtomicStep.len_nonneg {D : ℕ} (s : AtomicStep D) : 0 ≤ s.len :=
  dist_nonneg

/-- Reverse an atomic step in place within the same leaf cell. -/
@[expose] def AtomicStep.rev {D : ℕ} (s : AtomicStep D) : AtomicStep D :=
  ⟨s.cx, s.cy, s.q, s.p, s.hq, s.hp⟩

theorem AtomicStep.rev_cx {D : ℕ} (s : AtomicStep D) : s.rev.cx = s.cx := rfl
theorem AtomicStep.rev_cy {D : ℕ} (s : AtomicStep D) : s.rev.cy = s.cy := rfl
theorem AtomicStep.rev_p {D : ℕ} (s : AtomicStep D) : s.rev.p = s.q := rfl
theorem AtomicStep.rev_q {D : ℕ} (s : AtomicStep D) : s.rev.q = s.p := rfl

theorem AtomicStep.len_rev {D : ℕ} (s : AtomicStep D) : s.rev.len = s.len :=
  dist_comm _ _

/-- Total Euclidean length of a list of atomic steps. -/
noncomputable def walkAtomicLen {D : ℕ} (W : List (AtomicStep D)) : ℝ :=
  (W.map AtomicStep.len).sum

theorem walkAtomicLen_nonneg {D : ℕ} (W : List (AtomicStep D)) : 0 ≤ walkAtomicLen W :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact s.len_nonneg

@[simp] theorem walkAtomicLen_nil {D : ℕ} : walkAtomicLen ([] : List (AtomicStep D)) = 0 := by
  unfold walkAtomicLen; rfl

@[simp] theorem walkAtomicLen_cons {D : ℕ} (s : AtomicStep D) (W : List (AtomicStep D)) :
    walkAtomicLen (s :: W) = s.len + walkAtomicLen W := by
  unfold walkAtomicLen; rfl

@[simp] theorem walkAtomicLen_append {D : ℕ} (W₁ W₂ : List (AtomicStep D)) :
    walkAtomicLen (W₁ ++ W₂) = walkAtomicLen W₁ + walkAtomicLen W₂ := by
  simp [walkAtomicLen]

/-- Reverse an entire atomic walk. -/
@[expose] def revAtomicWalk {D : ℕ} (W : List (AtomicStep D)) : List (AtomicStep D) :=
  (W.map AtomicStep.rev).reverse

theorem revAtomicWalk_eq {D : ℕ} (W : List (AtomicStep D)) :
    revAtomicWalk W = (W.map AtomicStep.rev).reverse := rfl

@[simp] theorem revAtomicWalk_nil {D : ℕ} :
    revAtomicWalk ([] : List (AtomicStep D)) = [] := rfl

@[simp] theorem revAtomicWalk_singleton {D : ℕ} (s : AtomicStep D) :
    revAtomicWalk [s] = [s.rev] := rfl

theorem revAtomicWalk_cons {D : ℕ} (s : AtomicStep D) (W : List (AtomicStep D)) :
    revAtomicWalk (s :: W) = revAtomicWalk W ++ [s.rev] := by
  simp [revAtomicWalk]

theorem revAtomicWalk_ne_nil {D : ℕ} {W : List (AtomicStep D)} (hW : W ≠ []) :
    revAtomicWalk W ≠ [] := by
  simp [revAtomicWalk, hW]

theorem revAtomicWalk_head {D : ℕ} {W : List (AtomicStep D)} (hW : W ≠ []) :
    (revAtomicWalk W).head (revAtomicWalk_ne_nil hW) = (W.getLast hW).rev := by
  simp [revAtomicWalk, List.head_reverse]

theorem revAtomicWalk_getLast {D : ℕ} {W : List (AtomicStep D)} (hW : W ≠ []) :
    (revAtomicWalk W).getLast (revAtomicWalk_ne_nil hW) = (W.head hW).rev := by
  simp [revAtomicWalk, List.getLast_reverse]

theorem mem_revAtomicWalk {D : ℕ} {W : List (AtomicStep D)} {s : AtomicStep D} :
    s ∈ revAtomicWalk W ↔ ∃ t ∈ W, t.rev = s := by
  simp [revAtomicWalk]

theorem walkAtomicLen_revAtomicWalk {D : ℕ} (W : List (AtomicStep D)) :
    walkAtomicLen (revAtomicWalk W) = walkAtomicLen W := by
  unfold walkAtomicLen revAtomicWalk
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ ↦ s.len_rev

theorem revAtomicWalk_revAtomicWalk {D : ℕ} (W : List (AtomicStep D)) :
    revAtomicWalk (revAtomicWalk W) = W := by
  unfold revAtomicWalk
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have h1 : AtomicStep.rev ∘ AtomicStep.rev = (id : AtomicStep D → AtomicStep D) := by
    funext s; cases s; rfl
  rw [h1, List.map_id]

/-- Coordinate-swap isometry `(x, y) ↦ (y, x)` on `ℝ²`. -/
@[expose] def swapPt (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkPt (ptY p) (ptX p)

@[simp] theorem ptX_swapPt (p : EuclideanSpace ℝ (Fin 2)) : ptX (swapPt p) = ptY p :=
  ptX_mkPt _ _

@[simp] theorem ptY_swapPt (p : EuclideanSpace ℝ (Fin 2)) : ptY (swapPt p) = ptX p :=
  ptY_mkPt _ _

@[simp] theorem swapPt_swapPt (p : EuclideanSpace ℝ (Fin 2)) : swapPt (swapPt p) = p := by
  unfold swapPt; rw [ptY_mkPt, ptX_mkPt, mkPt_eta]

theorem dist_swapPt (p q : EuclideanSpace ℝ (Fin 2)) : dist (swapPt p) (swapPt q) = dist p q := by
  rw [dist_eq_sqrt, dist_eq_sqrt, ptX_swapPt, ptX_swapPt, ptY_swapPt, ptY_swapPt, add_comm]

theorem inLeafCell_swapPt {D : ℕ} {cx cy : Fin (2 ^ D)} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : inLeafCell D cx cy p) : inLeafCell D cy cx (swapPt p) := by
  rw [inLeafCell_iff] at hp ⊢
  simp only [ptX_swapPt, ptY_swapPt]
  exact ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩

/-- Coordinate-swap involution on `AtomicStep D`, turning horizontal lines into vertical lines. -/
@[expose] def AtomicStep.swapXY {D : ℕ} (s : AtomicStep D) : AtomicStep D :=
  ⟨s.cy, s.cx, swapPt s.p, swapPt s.q, inLeafCell_swapPt s.hp, inLeafCell_swapPt s.hq⟩

theorem AtomicStep.swapXY_cx {D : ℕ} (s : AtomicStep D) : s.swapXY.cx = s.cy := rfl
theorem AtomicStep.swapXY_cy {D : ℕ} (s : AtomicStep D) : s.swapXY.cy = s.cx := rfl
theorem AtomicStep.swapXY_p {D : ℕ} (s : AtomicStep D) : s.swapXY.p = swapPt s.p := rfl
theorem AtomicStep.swapXY_q {D : ℕ} (s : AtomicStep D) : s.swapXY.q = swapPt s.q := rfl

@[simp] theorem AtomicStep.swapXY_swapXY {D : ℕ} (s : AtomicStep D) : s.swapXY.swapXY = s := by
  cases s; simp [AtomicStep.swapXY]

theorem AtomicStep.len_swapXY {D : ℕ} (s : AtomicStep D) : s.swapXY.len = s.len :=
  dist_swapPt _ _

theorem walkAtomicLen_swapXY {D : ℕ} (W : List (AtomicStep D)) :
    walkAtomicLen (W.map AtomicStep.swapXY) = walkAtomicLen W := by
  unfold walkAtomicLen
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun s _ ↦ s.len_swapXY

/-- Two consecutive atomic steps are 4-connected (`AdjSteps`): their shared endpoint matches and
at most one of `(cx, cy)` changes by `±1`. -/
@[expose] def AdjSteps {D : ℕ} (s₁ s₂ : AtomicStep D) : Prop :=
  s₁.q = s₂.p ∧
  ((s₁.cx = s₂.cx ∧ s₁.cy = s₂.cy) ∨
   (s₁.cy = s₂.cy ∧ (s₁.cx.val + 1 = s₂.cx.val ∨ s₂.cx.val + 1 = s₁.cx.val)) ∨
   (s₁.cx = s₂.cx ∧ (s₁.cy.val + 1 = s₂.cy.val ∨ s₂.cy.val + 1 = s₁.cy.val)))

theorem AdjSteps.rev {D : ℕ} {s₁ s₂ : AtomicStep D} (h : AdjSteps s₁ s₂) :
    AdjSteps s₂.rev s₁.rev := by
  rcases h with ⟨heq, h1 | h2 | h3⟩
  · exact ⟨heq.symm, Or.inl ⟨h1.1.symm, h1.2.symm⟩⟩
  · exact ⟨heq.symm, Or.inr (Or.inl ⟨h2.1.symm, h2.2.symm⟩)⟩
  · exact ⟨heq.symm, Or.inr (Or.inr ⟨h3.1.symm, h3.2.symm⟩)⟩

theorem AdjSteps.swapXY {D : ℕ} {s₁ s₂ : AtomicStep D} (h : AdjSteps s₁ s₂) :
    AdjSteps s₁.swapXY s₂.swapXY := by
  rcases h with ⟨heq, h1 | h2 | h3⟩
  · exact ⟨congrArg swapPt heq, Or.inl ⟨h1.2, h1.1⟩⟩
  · exact ⟨congrArg swapPt heq, Or.inr (Or.inr ⟨h2.1, h2.2⟩)⟩
  · exact ⟨congrArg swapPt heq, Or.inr (Or.inl ⟨h3.1, h3.2⟩)⟩

/-- A nonempty 4-connected atomic walk. -/
abbrev ValidAtomicWalk {D : ℕ} (W : List (AtomicStep D)) : Prop :=
  W ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < W.length), AdjSteps (W[i]'(by omega)) (W[i + 1]'hi)

theorem ValidAtomicWalk.rev {D : ℕ} {W : List (AtomicStep D)} (hW : ValidAtomicWalk W) :
    ValidAtomicWalk (revAtomicWalk W) := by
  refine ⟨by simp [revAtomicWalk, hW.1], fun i hi ↦ ?_⟩
  have hlen : (revAtomicWalk W).length = W.length := by simp [revAtomicWalk]
  have hi' : i + 1 < W.length := by omega
  have hget1 : (revAtomicWalk W)[i]'(by omega) = (W[W.length - 1 - i]'(by omega)).rev := by
    simp only [revAtomicWalk, List.getElem_reverse, List.getElem_map, List.length_map]
  have hget2 : (revAtomicWalk W)[i + 1]'hi = (W[W.length - 1 - (i + 1)]'(by omega)).rev := by
    simp only [revAtomicWalk, List.getElem_reverse, List.getElem_map, List.length_map]
  rw [hget1, hget2]
  have hadj := (hW.2 (W.length - 2 - i) (by omega)).rev
  have hidx1 : W.length - 2 - i = W.length - 1 - (i + 1) := by omega
  have hidx2 : W.length - 2 - i + 1 = W.length - 1 - i := by omega
  have h1 : W[W.length - 2 - i]'(by omega) = W[W.length - 1 - (i + 1)]'(by omega) := by
    congr 1
  have h2 : W[W.length - 2 - i + 1]'(by omega) = W[W.length - 1 - i]'(by omega) := by
    congr 1
  rwa [h1, h2] at hadj

theorem ValidAtomicWalk.swapXY {D : ℕ} {W : List (AtomicStep D)} (hW : ValidAtomicWalk W) :
    ValidAtomicWalk (W.map AtomicStep.swapXY) := by
  refine ⟨by simp [hW.1], fun i hi ↦ ?_⟩
  simp only [List.getElem_map]
  exact (hW.2 i (by simpa using hi)).swapXY

theorem ValidAtomicWalk.append {D : ℕ} {W₁ W₂ : List (AtomicStep D)}
    (h1 : ValidAtomicWalk W₁) (h2 : ValidAtomicWalk W₂)
    (hjoin : AdjSteps (W₁.getLast h1.1) (W₂.head h2.1)) :
    ValidAtomicWalk (W₁ ++ W₂) := by
  refine ⟨by simp [h1.1], fun i hi ↦ ?_⟩
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < W₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h1.2 i hlt
  · by_cases heq : i + 1 = W₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hw1 : W₁[i]'(by omega) = W₁.getLast h1.1 := by
        rw [List.getLast_eq_getElem h1.1]; congr 1; omega
      have hw2 : W₂[i + 1 - W₁.length]'(by omega) = W₂.head h2.1 := by
        rw [List.head_eq_getElem h2.1]; congr 1; omega
      rw [hw1, hw2]; exact hjoin
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : i - W₁.length + 1 = i + 1 - W₁.length := by omega
      have hadj := h2.2 (i - W₁.length) (by omega)
      simpa only [hidx] using hadj

/-- Whether an atomic walk `W` visits leaf center `(cx, cy)`. -/
@[expose] def atomicWalkVisits {D : ℕ} (W : List (AtomicStep D)) (cx cy : Fin (2 ^ D)) : Prop :=
  ∃ s ∈ W, s.cx = cx ∧ s.cy = cy ∧ (s.p = leafCenter cx cy ∨ s.q = leafCenter cx cy)

theorem atomicWalkVisits_rev {D : ℕ} {W : List (AtomicStep D)} {cx cy : Fin (2 ^ D)} :
    atomicWalkVisits (revAtomicWalk W) cx cy ↔ atomicWalkVisits W cx cy := by
  unfold atomicWalkVisits revAtomicWalk
  constructor
  · rintro ⟨s', hs', hcx, hcy, hpq⟩
    rw [List.mem_reverse, List.mem_map] at hs'
    obtain ⟨s, hs, rfl⟩ := hs'
    exact ⟨s, hs, hcx, hcy, hpq.symm⟩
  · rintro ⟨s, hs, hcx, hcy, hpq⟩
    exact ⟨s.rev, List.mem_reverse.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩), hcx, hcy, hpq.symm⟩

theorem atomicWalkVisits_swapXY {D : ℕ} {W : List (AtomicStep D)} {cx cy : Fin (2 ^ D)} :
    atomicWalkVisits (W.map AtomicStep.swapXY) cy cx ↔ atomicWalkVisits W cx cy := by
  unfold atomicWalkVisits
  constructor
  · rintro ⟨s', hs', hcy, hcx, hpq⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    refine ⟨s, hs, hcx, hcy, ?_⟩
    rcases hpq with h | h
    · left
      have := congrArg swapPt h
      simpa [AtomicStep.swapXY, leafCenter, swapPt, mkPt_eta] using this
    · right
      have := congrArg swapPt h
      simpa [AtomicStep.swapXY, leafCenter, swapPt, mkPt_eta] using this
  · rintro ⟨s, hs, hcx, hcy, hpq⟩
    refine ⟨s.swapXY, List.mem_map.mpr ⟨s, hs, rfl⟩, hcy, hcx, ?_⟩
    rcases hpq with h | h
    · left; change swapPt s.p = leafCenter cy cx; rw [h]; simp [leafCenter, swapPt]
    · right; change swapPt s.q = leafCenter cy cx; rw [h]; simp [leafCenter, swapPt]

/-- Pure vertical crossing of vertical line `x = u - 1/2` between two consecutive atomic steps. -/
@[expose] def isVertCross {D : ℕ} (u : ℕ) (s₁ s₂ : AtomicStep D) : Prop :=
  s₁.cy = s₂.cy ∧
  ((s₁.cx.val + 1 = u ∧ s₂.cx.val = u) ∨ (s₁.cx.val = u ∧ s₂.cx.val + 1 = u))

theorem isVertCross_iff {D : ℕ} (u : ℕ) (s₁ s₂ : AtomicStep D) :
    isVertCross u s₁ s₂ ↔
      s₁.cy = s₂.cy ∧
      ((s₁.cx.val + 1 = u ∧ s₂.cx.val = u) ∨ (s₁.cx.val = u ∧ s₂.cx.val + 1 = u)) :=
  Iff.rfl

/-- Pure horizontal crossing of horizontal line `y = v - 1/2` between two consecutive steps. -/
@[expose] def isHorizCross {D : ℕ} (v : ℕ) (s₁ s₂ : AtomicStep D) : Prop :=
  s₁.cx = s₂.cx ∧
  ((s₁.cy.val + 1 = v ∧ s₂.cy.val = v) ∨ (s₁.cy.val = v ∧ s₂.cy.val + 1 = v))

instance instDecidableIsVertCross {D : ℕ} (u : ℕ) (s₁ s₂ : AtomicStep D) :
    Decidable (isVertCross u s₁ s₂) := by
  unfold isVertCross; infer_instance

instance instDecidableIsHorizCross {D : ℕ} (v : ℕ) (s₁ s₂ : AtomicStep D) :
    Decidable (isHorizCross v s₁ s₂) := by
  unfold isHorizCross; infer_instance

theorem isVertCross_swapXY {D : ℕ} (u : ℕ) (s₁ s₂ : AtomicStep D) :
    isVertCross u s₁.swapXY s₂.swapXY ↔ isHorizCross u s₁ s₂ := by
  rfl

theorem isHorizCross_swapXY {D : ℕ} (v : ℕ) (s₁ s₂ : AtomicStep D) :
    isHorizCross v s₁.swapXY s₂.swapXY ↔ isVertCross v s₁ s₂ := by
  rfl

theorem isVertCross_ptX {D : ℕ} {u : ℕ} {s₁ s₂ : AtomicStep D}
    (hq : s₁.q = s₂.p) (hc : isVertCross u s₁ s₂) :
    ptX s₁.q = (u : ℝ) - 1 / 2 := by
  have h1 := (inLeafCell_iff D s₁.cx s₁.cy s₁.q).mp s₁.hq
  have h2 := (inLeafCell_iff D s₂.cx s₂.cy s₂.p).mp s₂.hp
  rw [← hq] at h2
  rcases hc.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hlR : (s₁.cx.val : ℝ) + 1 = (u : ℝ) := by exact_mod_cast hl
    have hrR : (s₂.cx.val : ℝ) = (u : ℝ) := by exact_mod_cast hr
    linarith
  · have hlR : (s₁.cx.val : ℝ) = (u : ℝ) := by exact_mod_cast hl
    have hrR : (s₂.cx.val : ℝ) + 1 = (u : ℝ) := by exact_mod_cast hr
    linarith

theorem isHorizCross_ptY {D : ℕ} {v : ℕ} {s₁ s₂ : AtomicStep D}
    (hq : s₁.q = s₂.p) (hc : isHorizCross v s₁ s₂) :
    ptY s₁.q = (v : ℝ) - 1 / 2 := by
  have h := isVertCross_ptX (u := v) (s₁ := s₁.swapXY) (s₂ := s₂.swapXY)
    (congrArg swapPt hq) ((isVertCross_swapXY v s₁ s₂).mpr hc)
  simpa [AtomicStep.swapXY] using h

/-- Convert a valid atomic walk into an ordinary point list `List (ℝ²)` of equal length. -/
def atomicWalkPoints {D : ℕ} : List (AtomicStep D) → List (EuclideanSpace ℝ (Fin 2))
  | [] => []
  | [s] => [s.p, s.q]
  | s :: tl => s.p :: atomicWalkPoints tl

theorem atomicWalkPoints_head? {D : ℕ} {W : List (AtomicStep D)} (hne : W ≠ []) :
    (atomicWalkPoints W).head? = some (W.head hne).p := by
  cases W with
  | nil => exact absurd rfl hne
  | cons s tl => cases tl <;> rfl

theorem atomicWalkPoints_getLast? {D : ℕ} {W : List (AtomicStep D)} (hne : W ≠ []) :
    (atomicWalkPoints W).getLast? = some (W.getLast hne).q := by
  induction W with
  | nil => exact absurd rfl hne
  | cons s tl ih =>
    cases tl with
    | nil => rfl
    | cons s₂ tl' =>
      simp only [atomicWalkPoints, List.getLast_cons_cons]
      have hne' : s₂ :: tl' ≠ [] := List.cons_ne_nil _ _
      have hpt_ne : atomicWalkPoints (s₂ :: tl') ≠ [] := by cases tl' <;> simp [atomicWalkPoints]
      rw [List.getLast?_cons_of_ne_nil hpt_ne]
      exact ih hne'

theorem walkLen_atomicWalkPoints {D : ℕ} {W : List (AtomicStep D)}
    (hch : ∀ (i : ℕ) (hi : i + 1 < W.length), (W[i]'(by omega)).q = (W[i + 1]'hi).p) :
    walkLen (atomicWalkPoints W) = walkAtomicLen W := by
  induction W with
  | nil => simp [atomicWalkPoints]
  | cons s tl ih =>
    cases tl with
    | nil => simp [atomicWalkPoints, walkLen_cons_cons, walkLen_singleton, AtomicStep.len]
    | cons s₂ tl' =>
      have h0 : s.q = s₂.p := hch 0 (by simp)
      have hch' : ∀ (i : ℕ) (hi : i + 1 < (s₂ :: tl').length),
          ((s₂ :: tl')[i]'(by omega)).q = ((s₂ :: tl')[i + 1]'hi).p :=
        fun i hi ↦ hch (i + 1) (by simpa using hi)
      have hhd : atomicWalkPoints (s₂ :: tl') = s₂.p :: (atomicWalkPoints (s₂ :: tl')).tail := by
        cases tl' <;> rfl
      have hih := ih hch'
      simp only [atomicWalkPoints, walkAtomicLen_cons, AtomicStep.len]
      conv_lhs => rw [hhd]
      rw [walkLen_cons_cons, ← hhd, hih, h0, walkAtomicLen_cons, AtomicStep.len]

theorem mem_atomicWalkPoints_of_visits {D : ℕ} {W : List (AtomicStep D)}
    (hch : ∀ (i : ℕ) (hi : i + 1 < W.length), (W[i]'(by omega)).q = (W[i + 1]'hi).p)
    {cx cy : Fin (2 ^ D)} (hvis : atomicWalkVisits W cx cy) :
    leafCenter cx cy ∈ atomicWalkPoints W := by
  obtain ⟨s, hs, _, _, hpq⟩ := hvis
  induction W with
  | nil => cases hs
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hs; subst hs
      rcases hpq with h | h <;> simp [atomicWalkPoints, h]
    | cons b tl' =>
      have h0 : a.q = b.p := hch 0 (by simp)
      have hch' : ∀ (i : ℕ) (hi : i + 1 < (b :: tl').length),
          ((b :: tl')[i]'(by omega)).q = ((b :: tl')[i + 1]'hi).p :=
        fun i hi ↦ hch (i + 1) (by simpa using hi)
      rcases List.mem_cons.mp hs with rfl | hmem
      · rcases hpq with h | h
        · simp [atomicWalkPoints, h]
        · refine List.mem_cons_of_mem _ ?_
          have hbp : b.p = leafCenter cx cy := h0.symm.trans h
          cases tl' <;> simp [atomicWalkPoints, hbp]
      · exact List.mem_cons_of_mem _ (ih hch' hmem)


/-- Multiset of `(line, y)` pairs for all vertical crossings of an atomic walk `W`. -/
@[expose] noncomputable def vertCrossList {D : ℕ} (W : List (AtomicStep D)) : List (ℕ × ℝ) :=
  W.consecutivePairs.filterMap fun e ↦
    if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then some (e.2.cx.val, ptY e.1.q)
    else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then some (e.1.cx.val, ptY e.1.q)
    else none

theorem vertCrossList_eq_filterMap {D : ℕ} (W : List (AtomicStep D)) :
    vertCrossList W =
      W.consecutivePairs.filterMap fun e ↦
        if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then some (e.2.cx.val, ptY e.1.q)
        else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then some (e.1.cx.val, ptY e.1.q)
        else none := rfl

@[simp] theorem vertCrossList_nil {D : ℕ} :
    vertCrossList ([] : List (AtomicStep D)) = [] := rfl

@[simp] theorem vertCrossList_singleton {D : ℕ} (s : AtomicStep D) :
    vertCrossList [s] = [] := rfl

/-- Multiset of `(line, x)` pairs for all horizontal crossings of an atomic walk `W`. -/
@[expose] noncomputable def horizCrossList {D : ℕ} (W : List (AtomicStep D)) : List (ℕ × ℝ) :=
  W.consecutivePairs.filterMap fun e ↦
    if e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val then some (e.2.cy.val, ptX e.1.q)
    else if e.1.cx = e.2.cx ∧ e.2.cy.val + 1 = e.1.cy.val then some (e.1.cy.val, ptX e.1.q)
    else none

theorem horizCrossList_eq_filterMap {D : ℕ} (W : List (AtomicStep D)) :
    horizCrossList W =
      W.consecutivePairs.filterMap fun e ↦
        if e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val then some (e.2.cy.val, ptX e.1.q)
        else if e.1.cx = e.2.cx ∧ e.2.cy.val + 1 = e.1.cy.val then some (e.1.cy.val, ptX e.1.q)
        else none := rfl

@[simp] theorem horizCrossList_nil {D : ℕ} :
    horizCrossList ([] : List (AtomicStep D)) = [] := rfl

@[simp] theorem horizCrossList_singleton {D : ℕ} (s : AtomicStep D) :
    horizCrossList [s] = [] := rfl

theorem vertCrossList_swapXY {D : ℕ} (W : List (AtomicStep D)) :
    vertCrossList (W.map AtomicStep.swapXY) = horizCrossList W := by
  unfold vertCrossList horizCrossList
  induction W with
  | nil => simp [List.consecutivePairs]
  | cons a tl ih =>
    cases tl with
    | nil => simp [List.consecutivePairs]
    | cons b tl' =>
      simp only [List.map_cons, List.consecutivePairs_cons_cons, List.filterMap_cons] at ih ⊢
      rw [ih]
      simp [AtomicStep.swapXY]

theorem horizCrossList_swapXY {D : ℕ} (W : List (AtomicStep D)) :
    horizCrossList (W.map AtomicStep.swapXY) = vertCrossList W := by
  have h := vertCrossList_swapXY (W.map AtomicStep.swapXY)
  rw [List.map_map] at h
  have hid : AtomicStep.swapXY ∘ AtomicStep.swapXY = (id : AtomicStep D → AtomicStep D) := by
    funext s; exact s.swapXY_swapXY
  rw [hid, List.map_id] at h
  exact h.symm

/-- Multiset of `(line, cy, y)` triples for all vertical crossings of an atomic walk `W`. -/
@[expose]
noncomputable def vertCrossRowList {D : ℕ} (W : List (AtomicStep D)) : List (ℕ × ℕ × ℝ) :=
  W.consecutivePairs.filterMap fun e ↦
    if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then some (e.2.cx.val, e.1.cy.val, ptY e.1.q)
    else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then
      some (e.1.cx.val, e.1.cy.val, ptY e.1.q)
    else none

theorem vertCrossRowList_eq_filterMap {D : ℕ} (W : List (AtomicStep D)) :
    vertCrossRowList W =
      W.consecutivePairs.filterMap fun e ↦
        if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then
          some (e.2.cx.val, e.1.cy.val, ptY e.1.q)
        else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then
          some (e.1.cx.val, e.1.cy.val, ptY e.1.q)
        else none := rfl

@[simp] theorem vertCrossRowList_nil {D : ℕ} :
    vertCrossRowList ([] : List (AtomicStep D)) = [] := rfl

@[simp] theorem vertCrossRowList_singleton {D : ℕ} (s : AtomicStep D) :
    vertCrossRowList [s] = [] := rfl

/-- Multiset of `(line, cx, x)` triples for all horizontal crossings of an atomic walk `W`. -/
@[expose]
noncomputable def horizCrossColList {D : ℕ} (W : List (AtomicStep D)) : List (ℕ × ℕ × ℝ) :=
  W.consecutivePairs.filterMap fun e ↦
    if e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val then some (e.2.cy.val, e.1.cx.val, ptX e.1.q)
    else if e.1.cx = e.2.cx ∧ e.2.cy.val + 1 = e.1.cy.val then
      some (e.1.cy.val, e.1.cx.val, ptX e.1.q)
    else none

theorem horizCrossColList_eq_filterMap {D : ℕ} (W : List (AtomicStep D)) :
    horizCrossColList W =
      W.consecutivePairs.filterMap fun e ↦
        if e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val then
          some (e.2.cy.val, e.1.cx.val, ptX e.1.q)
        else if e.1.cx = e.2.cx ∧ e.2.cy.val + 1 = e.1.cy.val then
          some (e.1.cy.val, e.1.cx.val, ptX e.1.q)
        else none := rfl

@[simp] theorem horizCrossColList_nil {D : ℕ} :
    horizCrossColList ([] : List (AtomicStep D)) = [] := rfl

@[simp] theorem horizCrossColList_singleton {D : ℕ} (s : AtomicStep D) :
    horizCrossColList [s] = [] := rfl

theorem vertCrossList_eq_map_rowList {D : ℕ} (W : List (AtomicStep D)) :
    vertCrossList W = (vertCrossRowList W).map fun t ↦ (t.1, t.2.2) := by
  unfold vertCrossList vertCrossRowList
  rw [List.map_filterMap]
  refine List.filterMap_congr fun e _ ↦ ?_
  split_ifs <;> rfl

theorem horizCrossList_eq_map_colList {D : ℕ} (W : List (AtomicStep D)) :
    horizCrossList W = (horizCrossColList W).map fun t ↦ (t.1, t.2.2) := by
  unfold horizCrossList horizCrossColList
  rw [List.map_filterMap]
  refine List.filterMap_congr fun e _ ↦ ?_
  split_ifs <;> rfl

theorem vertCrossRowList_swapXY {D : ℕ} (W : List (AtomicStep D)) :
    vertCrossRowList (W.map AtomicStep.swapXY) = horizCrossColList W := by
  unfold vertCrossRowList horizCrossColList
  induction W with
  | nil => simp [List.consecutivePairs]
  | cons a tl ih =>
    cases tl with
    | nil => simp [List.consecutivePairs]
    | cons b tl' =>
      simp only [List.map_cons, List.consecutivePairs_cons_cons, List.filterMap_cons] at ih ⊢
      rw [ih]; simp [AtomicStep.swapXY]

theorem horizCrossColList_swapXY {D : ℕ} (W : List (AtomicStep D)) :
    horizCrossColList (W.map AtomicStep.swapXY) = vertCrossRowList W := by
  have h := vertCrossRowList_swapXY (W.map AtomicStep.swapXY)
  rw [List.map_map] at h
  have hid : AtomicStep.swapXY ∘ AtomicStep.swapXY = (id : AtomicStep D → AtomicStep D) := by
    funext s; exact s.swapXY_swapXY
  rw [hid, List.map_id] at h
  exact h.symm


end AtomicWalks

end Papers.arxiv_2107_10454

end

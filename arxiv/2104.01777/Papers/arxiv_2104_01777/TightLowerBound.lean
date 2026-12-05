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

public import Papers.arxiv_2104_01777.BranchingSearchTree

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight $\Theta(n^2)$ Lower Bound Construction $P^*(2n, w)$ (Section 4)

Formalization of the extremal polygon family $P^*(2n, w)$ and Theorem 4.1 (`\label{tightbound}`,
`main.tex:630-665`), proving that both Yao's cone-counting algorithm and the branching search-tree
algorithm encounter $\Theta(n^2)$ distinct cones in the worst case.

## Main definitions

- `starRank`, `starPos`: inverse bijections between clockwise position on $P^*(2n, w)$ and
  0-indexed weight rank (`v₁ - v₂ - v₄ - ⋯ - v₂ₙ - v₂ₙ₋₁ - ⋯ - v₅ - v₃`).
- `starWeight`, `starWeightStd`: weight assignment on $P^*(2n, w)$ for any strictly increasing
  `g : Fin (2 * n) → ℝ` (and the canonical positive instance `g r = r + 1`).
- `starBridgeU`, `starBridgeV`: the `2 * n - 2` bridges `b₁, …, b_{2n-2}` (`0`-indexed `i < 2n-2`).
- `starSuffix`: the rank-suffix sub-polygon `S_i = {p | i ≤ starRank p}`.

## Main results

- `isBridge_starWeight_iff`, `card_bridges_starWeight`: the bridges of $P^*(2n, w)$ are precisely
  `b₁, …, b_{2n-2}`, numbering `2 * n - 2`.
- `card_cones_starWeight`, `card_cones_starWeight_isTheta`: $P^*(2n, w)$ has exactly
  `(n - 1) * (2 * n - 1) = Θ(n^2)` cones (tight lower bound for Yao's algorithm).
- `theorem_4_1`: every cone defined by every bridge of $P^*(2n, w)$ is
  visited (`BSTReachable`) by the branching search-tree algorithm.
- `card_bstReachable_starWeight_ge`, `card_bstReachable_starWeight_isTheta`: the branching
  search-tree algorithm encounters at least `2 * n ^ 2 + 4 - 5 * n` distinct sub-problems,
  establishing exact `Θ(n^2)` worst-case complexity.
-/

public section

namespace Papers.arxiv_2104_01777

/-! ### Section 1: The Extremal Polygon $P^*(2n, w)$ (`main.tex:640-641`) -/

/-- 0-indexed weight rank of clockwise vertex `p` in $P^*(2n, w)$:
`0 ↦ 0 (v₁)`, `1 ≤ p ≤ n ↦ 2*p - 1 (v₂, v₄, …, v₂ₙ)`,
`n + 1 ≤ p < 2*n ↦ 2*(2*n - p) (v₂ₙ₋₁, …, v₃)`. -/
def starRank (n : ℕ) (p : Fin (2 * n)) : Fin (2 * n) :=
  if h0 : p.val = 0 then ⟨0, by omega⟩
  else if hle : p.val ≤ n then ⟨2 * p.val - 1, by omega⟩
  else ⟨2 * (2 * n - p.val), by omega⟩

/-- Clockwise position in $P^*(2n, w)$ of the vertex with 0-indexed weight rank `r`. -/
def starPos (n : ℕ) (r : Fin (2 * n)) : Fin (2 * n) :=
  if h0 : r.val = 0 then ⟨0, by omega⟩
  else if hmod : r.val % 2 = 1 then ⟨(r.val + 1) / 2, by omega⟩
  else ⟨2 * n - r.val / 2, by omega⟩

private theorem starRank_val (n : ℕ) (p : Fin (2 * n)) :
    (starRank n p).val =
      if p.val = 0 then 0
      else if p.val ≤ n then 2 * p.val - 1
      else 2 * (2 * n - p.val) := by
  unfold starRank; split_ifs <;> rfl

private theorem starPos_val (n : ℕ) (r : Fin (2 * n)) :
    (starPos n r).val =
      if r.val = 0 then 0
      else if r.val % 2 = 1 then (r.val + 1) / 2
      else 2 * n - r.val / 2 := by
  unfold starPos; split_ifs <;> rfl

theorem starPos_starRank (n : ℕ) (p : Fin (2 * n)) : starPos n (starRank n p) = p := by
  ext
  rw [starPos_val, starRank_val]
  split_ifs <;> omega

theorem starRank_starPos (n : ℕ) (r : Fin (2 * n)) : starRank n (starPos n r) = r := by
  ext
  rw [starRank_val, starPos_val]
  split_ifs <;> omega

theorem starRank_injective (n : ℕ) : Function.Injective (starRank n) :=
  Function.LeftInverse.injective (starPos_starRank n)

theorem starPos_injective (n : ℕ) : Function.Injective (starPos n) :=
  Function.LeftInverse.injective (starRank_starPos n)

/-- Weight assignment on $P^*(2n, w)$ induced by any strictly increasing sequence `g`. -/
def starWeight {n : ℕ} (g : Fin (2 * n) → ℝ) (p : Fin (2 * n)) : ℝ :=
  g (starRank n p)

/-- Canonical positive weight assignment on $P^*(2n, w)$: `w(v_r) = r`. -/
def starWeightStd (n : ℕ) : Fin (2 * n) → ℝ :=
  starWeight (fun r : Fin (2 * n) ↦ (r.val + 1 : ℝ))

theorem starWeight_injective {n : ℕ} {g : Fin (2 * n) → ℝ} (hg : StrictMono g) :
    Function.Injective (starWeight g) :=
  hg.injective.comp (starRank_injective n)

theorem starWeight_lt_iff {n : ℕ} {g : Fin (2 * n) → ℝ} (hg : StrictMono g)
    (p q : Fin (2 * n)) :
    starWeight g p < starWeight g q ↔ (starRank n p).val < (starRank n q).val :=
  hg.lt_iff_lt

theorem starWeightStd_strictMono (n : ℕ) :
    StrictMono (fun r : Fin (2 * n) ↦ (r.val + 1 : ℝ)) := by
  intro a b hab
  have h : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab
  linarith

theorem starWeightStd_injective (n : ℕ) : Function.Injective (starWeightStd n) :=
  starWeight_injective (starWeightStd_strictMono n)

theorem starWeightStd_pos (n : ℕ) (p : Fin (2 * n)) : 0 < starWeightStd n p := by
  unfold starWeightStd starWeight
  positivity

/-! ### Section 2: Bridges and Cones of $P^*(2n, w)$ (`main.tex:642-645`) -/

/-- Left endpoint of bridge `b_{i+1}` (`0 ≤ i < 2 * n - 2`) on $P^*(2n, w)$. -/
def starBridgeU (n i : ℕ) (hi : i < 2 * n - 2) : Fin (2 * n) :=
  ⟨i / 2 + 1, by omega⟩

/-- Right endpoint of bridge `b_{i+1}` (`0 ≤ i < 2 * n - 2`) on $P^*(2n, w)$. -/
def starBridgeV (n i : ℕ) (hi : i < 2 * n - 2) : Fin (2 * n) :=
  if h0 : i = 0 then ⟨0, by omega⟩ else ⟨2 * n - (i + 1) / 2, by omega⟩

private theorem starBridgeU_val (n i : ℕ) (hi : i < 2 * n - 2) :
    (starBridgeU n i hi).val = i / 2 + 1 := rfl

private theorem starBridgeV_val (n i : ℕ) (hi : i < 2 * n - 2) :
    (starBridgeV n i hi).val = if i = 0 then 0 else 2 * n - (i + 1) / 2 := by
  unfold starBridgeV; split_ifs <;> rfl

/-- The rank-suffix vertex set `S_i = {p : Fin (2 * n) | i ≤ (starRank n p).val}`. -/
def starSuffix (n i : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun p : Fin (2 * n) ↦ i ≤ (starRank n p).val

theorem mem_starSuffix_iff {n i : ℕ} {p : Fin (2 * n)} :
    p ∈ starSuffix n i ↔ i ≤ (starRank n p).val := by
  simp [starSuffix]

theorem starSuffix_zero (n : ℕ) : starSuffix n 0 = Finset.univ := by
  ext p; simp [mem_starSuffix_iff]

theorem card_starSuffix (n i : ℕ) :
    (starSuffix n i).card = 2 * n - i := by
  have heq : starSuffix n i =
      (Finset.univ.filter fun r : Fin (2 * n) ↦ i ≤ r.val).image (starPos n) := by
    ext p
    simp only [mem_starSuffix_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨starRank n p, h, starPos_starRank n p⟩
    · rintro ⟨r, hr, rfl⟩; rwa [starRank_starPos]
  rw [heq, Finset.card_image_of_injective _ (starPos_injective n)]
  have hbij : (Finset.univ.filter fun r : Fin (2 * n) ↦ i ≤ r.val) =
      (Finset.Ico i (2 * n)).attach.image (fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_Ico]
    constructor
    · intro hr; exact ⟨r.val, ⟨hr, r.isLt⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, h⟩; have := congrArg Fin.val h; dsimp at this; omega
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Nat.card_Ico]

private theorem cwDist_starBridge {n i : ℕ} (hi : i < 2 * n - 2) :
    cwDist (starBridgeU n i hi) (starBridgeV n i hi) = 2 * n - 1 - i := by
  by_cases h0 : i = 0
  · subst h0
    rw [cwDist_of_lt_symm (Fin.lt_def.mpr (by rw [starBridgeU_val, starBridgeV_val]; simp)),
      starBridgeU_val, starBridgeV_val]
    simp
  · rw [cwDist_of_le (Fin.le_def.mpr (by rw [starBridgeU_val, starBridgeV_val]; simp [h0]; omega)),
      starBridgeU_val, starBridgeV_val]
    simp only [h0, ↓reduceIte]; omega

private theorem starBridge_ranks {n i : ℕ} (hi : i < 2 * n - 2) :
    ((starRank n (starBridgeU n i hi)).val = i ∧
      (starRank n (starBridgeV n i hi)).val = i + 1) ∨
    ((starRank n (starBridgeU n i hi)).val = i + 1 ∧
      (starRank n (starBridgeV n i hi)).val = i) := by
  have hu : (starRank n (starBridgeU n i hi)).val = 2 * (i / 2) + 1 := by
    rw [starRank_val, starBridgeU_val]
    have h1 : ¬ (i / 2 + 1 = 0) := by omega
    have h2 : i / 2 + 1 ≤ n := by omega
    simp only [h1, h2, ↓reduceIte]; omega
  by_cases h0 : i = 0
  · subst h0; right
    refine ⟨by omega, ?_⟩
    rw [starRank_val, starBridgeV_val]; simp
  · have hv : (starRank n (starBridgeV n i hi)).val = 2 * ((i + 1) / 2) := by
      rw [starRank_val, starBridgeV_val]
      simp only [h0, ↓reduceIte]
      have h1 : ¬ (2 * n - (i + 1) / 2 = 0) := by omega
      have h2 : ¬ (2 * n - (i + 1) / 2 ≤ n) := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    by_cases hodd : i % 2 = 1
    · left; omega
    · right; omega

/-- The clockwise arc of bridge `b_{i+1}` is precisely the rank-suffix `starSuffix n i`. -/
theorem cwArc_starBridge {n i : ℕ} (hi : i < 2 * n - 2) :
    cwArc (starBridgeU n i hi) (starBridgeV n i hi) = starSuffix n i := by
  ext p
  rw [mem_cwArc, mem_starSuffix_iff, cwDist_starBridge hi, starRank_val]
  by_cases h0 : i = 0
  · subst h0
    have hlt := cwDist_lt (starBridgeU n 0 hi) p
    constructor
    · intro _; omega
    · intro _; omega
  · by_cases hle : (starBridgeU n i hi).val ≤ p.val
    · rw [cwDist_of_le (Fin.le_def.mpr hle), starBridgeU_val]
      rw [starBridgeU_val] at hle
      split_ifs <;> omega
    · rw [cwDist_of_lt_symm (Fin.lt_def.mpr (by omega)), starBridgeU_val]
      rw [starBridgeU_val] at hle
      split_ifs <;> omega

/-- Every `x ∈ strictArc (starBridgeU n i hi) (starBridgeV n i hi)` has `i + 2 ≤ starRank n x`. -/
theorem inStrictArc_starBridge_iff {n i : ℕ} (hi : i < 2 * n - 2) (x : Fin (2 * n)) :
    InStrictArc (starBridgeU n i hi) (starBridgeV n i hi) x ↔ i + 2 ≤ (starRank n x).val := by
  have huv : starBridgeU n i hi ≠ starBridgeV n i hi := by
    intro h; have := cwDist_starBridge hi; rw [h, cwDist_self] at this; omega
  have hr := starBridge_ranks hi
  constructor
  · intro hx
    have hmem : x ∈ starSuffix n i := by
      rw [← cwArc_starBridge hi]; exact mem_cwArc_of_inStrictArc hx
    rw [mem_starSuffix_iff] at hmem
    have hne1 : starRank n x ≠ starRank n (starBridgeU n i hi) :=
      (starRank_injective n).ne (inStrictArc_ne_left hx)
    have hne2 : starRank n x ≠ starRank n (starBridgeV n i hi) :=
      (starRank_injective n).ne (inStrictArc_ne_right hx)
    have h1 : (starRank n x).val ≠ (starRank n (starBridgeU n i hi)).val :=
      fun h ↦ hne1 (Fin.ext h)
    have h2 : (starRank n x).val ≠ (starRank n (starBridgeV n i hi)).val :=
      fun h ↦ hne2 (Fin.ext h)
    rcases hr with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega
  · intro hge
    have hmem : x ∈ cwArc (starBridgeU n i hi) (starBridgeV n i hi) := by
      rw [cwArc_starBridge hi, mem_starSuffix_iff]; omega
    have hne1 : x ≠ starBridgeU n i hi := fun h ↦ by
      rw [h] at hge; rcases hr with ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega
    have hne2 : x ≠ starBridgeV n i hi := fun h ↦ by
      rw [h] at hge; rcases hr with ⟨_, hv⟩ | ⟨_, hv⟩ <;> omega
    exact inStrictArc_of_mem_cwArc_ne hmem hne1 hne2

/-- Every `(starBridgeU n i hi, starBridgeV n i hi)` is a bridge of $P^*(2n, w)$. -/
theorem starBridge_isBridge {n i : ℕ} (hi : i < 2 * n - 2) {g : Fin (2 * n) → ℝ}
    (hg : StrictMono g) :
    IsBridge (starWeight g) (starBridgeU n i hi) (starBridgeV n i hi) := by
  rw [isBridge_iff, cwDist_starBridge hi]
  refine ⟨by omega, fun x hx ↦ ?_⟩
  rw [inStrictArc_starBridge_iff hi] at hx
  rw [starWeight_lt_iff hg, starWeight_lt_iff hg]
  rcases starBridge_ranks hi with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega

/-- **Exact Bridge Characterization (`main.tex:642-643`)**: `(u, v)` is a bridge of $P^*(2n, w)$
if and only if `(u, v) = (starBridgeU n i hi, starBridgeV n i hi)` for some `i < 2 * n - 2`. -/
theorem isBridge_starWeight_iff {n : ℕ} (hn : 2 ≤ n) {g : Fin (2 * n) → ℝ} (hg : StrictMono g)
    (u v : Fin (2 * n)) :
    IsBridge (starWeight g) u v ↔
      ∃ (i : ℕ) (hi : i < 2 * n - 2), u = starBridgeU n i hi ∧ v = starBridgeV n i hi := by
  constructor
  · intro hbr
    have hbr' := isBridge_iff.mp hbr
    have huv : u ≠ v := hbr.ne
    -- First rule out `u = 0` (`p = 1` lies in `strictArc 0 v` with smaller rank than `v`).
    have hu_ne0 : u.val ≠ 0 := by
      intro hu0
      have hv_ge2 : 2 ≤ v.val := by
        have h1 : u = ⟨0, by omega⟩ := Fin.ext hu0
        rw [h1, cwDist_of_le (Fin.le_def.mpr (by dsimp; omega))] at hbr'
        dsimp at hbr'; omega
      let p1 : Fin (2 * n) := ⟨1, by omega⟩
      have hp1_in : InStrictArc u v p1 := by
        have h1 : u = ⟨0, by omega⟩ := Fin.ext hu0
        rw [h1, inStrictArc_iff, cwDist_of_le (Fin.le_def.mpr (by dsimp; omega)),
          cwDist_of_le (Fin.le_def.mpr (by dsimp; omega))]
        dsimp [p1]; omega
      have hlt := (starWeight_lt_iff hg v p1).mp (hbr'.2 p1 hp1_in).2
      unfold starRank at hlt; dsimp [p1] at hlt
      split_ifs at hlt <;> dsimp only at hlt <;> omega
    -- Next rule out `0 ∈ strictArc u v`, so either `v = 0` or `u.val < v.val`.
    have h_order : v.val = 0 ∨ u.val < v.val := by
      by_contra hnot; push Not at hnot
      have hvu : v.val < u.val := lt_of_le_of_ne hnot.2 (fun h ↦ huv (Fin.ext h.symm))
      let p0 : Fin (2 * n) := ⟨0, by omega⟩
      have hp0_in : InStrictArc u v p0 := by
        rw [inStrictArc_iff, cwDist_of_lt_symm (Fin.lt_def.mpr (by dsimp [p0]; omega)),
          cwDist_of_lt_symm (Fin.lt_def.mpr hvu)]
        dsimp [p0]; omega
      have hlt := (starWeight_lt_iff hg u p0).mp (hbr'.2 p0 hp0_in).1
      unfold starRank at hlt; dsimp [p0] at hlt
      split_ifs at hlt <;> dsimp only at hlt <;> omega
    -- `u` must satisfy `u.val ≤ n - 1` (if `u.val ≥ n`, then `cwNext u` has strictly smaller rank).
    have hu_le : u.val ≤ n - 1 := by
      by_contra hgt
      let nxt : Fin (2 * n) := cwNext u
      have hnxt_in : InStrictArc u v nxt := by
        rw [inStrictArc_iff, cwDist_cwNext (by omega)]; omega
      have hlt := (starWeight_lt_iff hg u nxt).mp (hbr'.2 nxt hnxt_in).1
      have hnxt_val : nxt.val = (u.val + 1) % (2 * n) := rfl
      unfold starRank at hlt
      by_cases hu_last : u.val + 1 = 2 * n
      · have : nxt.val = 0 := by rw [hnxt_val, hu_last, Nat.mod_self]
        split_ifs at hlt <;> dsimp only at hlt <;> omega
      · have : nxt.val = u.val + 1 := by rw [hnxt_val, Nat.mod_eq_of_lt (by omega)]
        split_ifs at hlt <;> dsimp only at hlt <;> omega
    rcases h_order with hv0 | huv_lt
    · -- `v = 0`: then `u.val = 1` (else `p = 2n - 1` has rank `2 < rank u`), giving `i = 0`.
      have hu1 : u.val = 1 := by
        by_contra hne1
        let plast : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
        have hpl_in : InStrictArc u v plast := by
          have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
          rw [hv_eq, inStrictArc_iff, cwDist_of_le (Fin.le_def.mpr (by dsimp [plast]; omega)),
            cwDist_of_lt_symm (Fin.lt_def.mpr (by dsimp; omega))]
          dsimp [plast]; omega
        have hlt := (starWeight_lt_iff hg u plast).mp (hbr'.2 plast hpl_in).1
        unfold starRank at hlt; dsimp [plast] at hlt
        split_ifs at hlt <;> dsimp only at hlt <;> omega
      exact ⟨0, by omega, Fin.ext (by rw [starBridgeU_val]; omega),
        Fin.ext (by rw [starBridgeV_val]; simp [hv0])⟩
    · -- `1 ≤ u.val ≤ n - 1` and `u.val < v.val`: `v` must be on the right chain (`n + 1 ≤ v.val`).
      have hv_ge : n + 1 ≤ v.val := by
        by_contra hlt_v
        let p_mid : Fin (2 * n) := ⟨u.val + 1, by omega⟩
        have hmid_in : InStrictArc u v p_mid := by
          rw [inStrictArc_iff, cwDist_of_le (Fin.le_def.mpr (by dsimp [p_mid]; omega)),
            cwDist_of_le (Fin.le_def.mpr huv_lt.le)]
          dsimp [p_mid]
          have hd : cwDist u v = v.val - u.val := cwDist_of_le huv_lt.le
          omega
        have hlt := (starWeight_lt_iff hg v p_mid).mp (hbr'.2 p_mid hmid_in).2
        unfold starRank at hlt; dsimp [p_mid] at hlt
        split_ifs at hlt <;> dsimp only at hlt <;> omega
      -- Compare `u` with `v - 1` and `v` with `u + 1` (both lie in `strictArc u v`).
      have hd_uv : cwDist u v = v.val - u.val := cwDist_of_le huv_lt.le
      let pu1 : Fin (2 * n) := ⟨u.val + 1, by omega⟩
      let pv1 : Fin (2 * n) := ⟨v.val - 1, by omega⟩
      have hpu1_in : InStrictArc u v pu1 := by
        rw [inStrictArc_iff, cwDist_of_le (Fin.le_def.mpr (by dsimp [pu1]; omega)), hd_uv]
        dsimp [pu1]; omega
      have hpv1_in : InStrictArc u v pv1 := by
        rw [inStrictArc_iff, cwDist_of_le (Fin.le_def.mpr (by dsimp [pv1]; omega)), hd_uv]
        dsimp [pv1]; omega
      have h1 := (starWeight_lt_iff hg v pu1).mp (hbr'.2 pu1 hpu1_in).2
      have h2 := (starWeight_lt_iff hg u pv1).mp (hbr'.2 pv1 hpv1_in).1
      unfold starRank at h1 h2; dsimp [pu1, pv1] at h1 h2
      have hrel : v.val = 2 * n - u.val ∨ v.val = 2 * n - u.val + 1 := by
        split_ifs at h1 <;> split_ifs at h2 <;> dsimp only at h1 h2 <;> omega
      rcases hrel with heq | heq
      · refine ⟨2 * u.val - 1, by omega, Fin.ext ?_, Fin.ext ?_⟩
        · simp [starBridgeU]; omega
        · simp [starBridgeV, show 2 * u.val - 1 ≠ 0 by omega]; omega
      · refine ⟨2 * u.val - 2, by omega, Fin.ext ?_, Fin.ext ?_⟩
        · simp [starBridgeU]; omega
        · have hne : 2 * u.val - 2 ≠ 0 := by omega
          simp [starBridgeV, hne]; omega
  · rintro ⟨i, hi, rfl, rfl⟩
    exact starBridge_isBridge hi hg

/-- Exact bridge count of $P^*(2n, w)$: `2 * n - 2` (`main.tex:642-643`). -/
theorem card_bridges_starWeight {n : ℕ} (hn : 2 ≤ n) {g : Fin (2 * n) → ℝ} (hg : StrictMono g) :
    (bridges (starWeight g)).card = 2 * n - 2 := by
  have heq : bridges (starWeight g) =
      (Finset.univ : Finset (Fin (2 * n - 2))).image
        (fun i ↦ (starBridgeU n i.val i.isLt, starBridgeV n i.val i.isLt)) := by
    ext ⟨u, v⟩
    simp only [mem_bridges_iff, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
      isBridge_starWeight_iff hn hg]
    constructor
    · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨⟨i, hi⟩, rfl, rfl⟩
    · rintro ⟨i, h1, h2⟩; exact ⟨i.val, i.isLt, h1.symm, h2.symm⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by
    have h1 := congrArg (fun p ↦ cwDist p.1 p.2) h
    simp only [cwDist_starBridge] at h1
    exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]

/-- Exact cone count of $P^*(2n, w)$ (`main.tex:643-645`): `(n - 1) * (2 * n - 1) = Θ(n^2)`. -/
theorem card_cones_starWeight {n : ℕ} (hn : 2 ≤ n) {g : Fin (2 * n) → ℝ} (hg : StrictMono g) :
    Fintype.card (Cone (starWeight g)) = (n - 1) * (2 * n - 1) := by
  classical
  let S := (Finset.univ : Finset (Fin (2 * n - 2) × Option (Fin (2 * n)))).filter
    fun p ↦ match p.2 with
      | none => True
      | some z => (starRank n z).val < p.1.val
  let toS : Cone (starWeight g) → {p // p ∈ S} := fun c ↦
    let h := (isBridge_starWeight_iff hn hg c.u c.v).mp c.isBridge
    let i := Nat.find h
    have hi_spec : ∃ hi : i < 2 * n - 2,
        c.u = starBridgeU n i hi ∧ c.v = starBridgeV n i hi := Nat.find_spec h
    let hi := hi_spec.1
    ⟨(⟨i, hi⟩, c.apex), by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hap : c.apex with
      | none => trivial
      | some z =>
        obtain ⟨hz_arc, hzu, hzv⟩ := c.apex_valid z hap
        rw [starWeight_lt_iff hg] at hzu hzv
        rcases hi_spec with ⟨_, hu, hv⟩
        rw [hu] at hzu; rw [hv] at hzv
        rcases starBridge_ranks hi with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> omega⟩
  have hbij : Function.Bijective toS := by
    constructor
    · intro c₁ c₂ heq
      have hval := congrArg Subtype.val heq
      have h1 := congrArg (fun p : Fin (2 * n - 2) × Option (Fin (2 * n)) ↦ p.1.val) hval
      have h2 := congrArg Prod.snd hval
      dsimp only [toS] at h1 h2
      have hs1 := Nat.find_spec ((isBridge_starWeight_iff hn hg c₁.u c₁.v).mp c₁.isBridge)
      have hs2 := Nat.find_spec ((isBridge_starWeight_iff hn hg c₂.u c₂.v).mp c₂.isBridge)
      have hu : c₁.u = c₂.u := by
        rw [hs1.2.1, hs2.2.1]; ext; rw [starBridgeU_val, starBridgeU_val, h1]
      have hv : c₁.v = c₂.v := by
        rw [hs1.2.2, hs2.2.2]; ext; rw [starBridgeV_val, starBridgeV_val, h1]
      exact Cone.ext hu hv h2
    · rintro ⟨⟨⟨i, hi⟩, a⟩, hm⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      let c : Cone (starWeight g) :=
        ⟨starBridgeU n i hi, starBridgeV n i hi, a, starBridge_isBridge hi hg, fun z hz ↦ by
          rw [hz] at hm
          have hnot : z ∉ cwArc (starBridgeU n i hi) (starBridgeV n i hi) := by
            rw [cwArc_starBridge hi, mem_starSuffix_iff]; omega
          have huv : starBridgeU n i hi ≠ starBridgeV n i hi := (starBridge_isBridge hi hg).ne
          have hz_arc : InStrictArc (starBridgeV n i hi) (starBridgeU n i hi) z :=
            (mem_cwArc_or_inStrictArc huv z).resolve_left hnot
          refine ⟨hz_arc, ?_, ?_⟩ <;> rw [starWeight_lt_iff hg] <;>
            rcases starBridge_ranks hi with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> omega⟩
      refine ⟨c, Subtype.ext (Prod.ext ?_ rfl)⟩
      ext; dsimp only [toS]
      have hs := Nat.find_spec ((isBridge_starWeight_iff hn hg c.u c.v).mp c.isBridge)
      have hd1 := cwDist_starBridge hi
      have hd2 := cwDist_starBridge hs.1
      have hdeq : cwDist (starBridgeU n i hi) (starBridgeV n i hi) =
          cwDist (starBridgeU n (Nat.find _) hs.1) (starBridgeV n (Nat.find _) hs.1) :=
        congr_arg₂ cwDist hs.2.1 hs.2.2
      rw [hd1, hd2] at hdeq; omega
  rw [Fintype.card_of_bijective hbij, Fintype.card_coe]
  -- Count `S` fiberwise over `i : Fin (2 * n - 2)`: each fiber has cardinality `i.val + 1`.
  have hS_eq : S = Finset.univ.biUnion fun i : Fin (2 * n - 2) ↦
      insert (i, none) ((Finset.univ.filter fun z : Fin (2 * n) ↦
        (starRank n z).val < i.val).image fun z ↦ (i, some z)) := by
    ext ⟨i, a⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
    cases a with
    | none => simp
    | some z =>
      simp only [reduceCtorEq, and_false, false_or, Option.some.injEq]
      constructor
      · intro hz; exact ⟨i, z, hz, rfl, rfl⟩
      · rintro ⟨j, z', hz', rfl, rfl⟩; exact hz'
  rw [hS_eq, Finset.card_biUnion (fun i _ j _ hij ↦ by
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp1 hp2
    rcases hp1 with rfl | ⟨_, _, rfl⟩ <;> rcases hp2 with h | ⟨_, _, h⟩ <;>
      exact hij (by have hf := congrArg Prod.fst h; dsimp at hf; first | exact hf | exact hf.symm))]
  have hfiber : ∀ i : Fin (2 * n - 2),
      (insert (i, (none : Option (Fin (2 * n)))) ((Finset.univ.filter fun z : Fin (2 * n) ↦
        (starRank n z).val < i.val).image fun z ↦ (i, some z))).card = i.val + 1 := by
    intro i
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h)]
    have hlt_eq : (Finset.univ.filter fun z : Fin (2 * n) ↦ (starRank n z).val < i.val) =
        (Finset.range i.val).attach.image (fun x ↦ starPos n ⟨x.1, by
          have := Finset.mem_range.mp x.2; omega⟩) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      constructor
      · intro hz; exact ⟨(starRank n z).val, hz, starPos_starRank n z⟩
      · rintro ⟨k, hk, rfl⟩; rw [starRank_starPos]; exact hk
    rw [hlt_eq, Finset.card_image_of_injective _ (fun a b h ↦ by
      have := congrArg Fin.val (starPos_injective n h); exact Subtype.ext this),
      Finset.card_attach, Finset.card_range]
  simp_rw [hfiber]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k + 1)]
  have hsum : ∀ m : ℕ, 2 * ∑ k ∈ Finset.range m, (k + 1) = m * (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring
  have h2 := hsum (2 * n - 2)
  have heq_mul : (2 * n - 2) * (2 * n - 2 + 1) = 2 * ((n - 1) * (2 * n - 1)) := by
    have hsub : 2 * (n - 1) = 2 * n - 2 := by omega
    have hsub2 : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    rw [hsub2, ← hsub]; ring
  omega

/-- Tight `Θ(n^2)` asymptotic cone count of $P^*(2n, w)$ (Yao's algorithm lower bound). -/
theorem card_cones_starWeight_isTheta :
    (fun n : ℕ ↦ (Fintype.card (Cone (starWeightStd n)) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨4, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
    unfold starWeightStd
    rw [card_cones_starWeight hn (starWeightStd_strictMono n),
      Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
    have h1 : (n - 1) * (2 * n - 1) ≤ 4 * n ^ 2 := by
      have hle1 : n - 1 ≤ n := Nat.sub_le n 1
      have hle2 : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ 1
      nlinarith
    exact_mod_cast h1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
    unfold starWeightStd
    rw [card_cones_starWeight hn (starWeightStd_strictMono n),
      Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
    have h1 : n ^ 2 ≤ 2 * ((n - 1) * (2 * n - 1)) := by
      have hsub1 : n - 1 + 1 = n := by omega
      have hsub2 : 2 * n - 1 + 1 = 2 * n := by omega
      nlinarith
    exact_mod_cast h1

/-! ### Section 3: Theorem 4.1 — Every Cone Is Visited -/

/-- Expanding the suffix sub-polygon `starSuffix n i` (`i + 4 ≤ 2 * n`) generates BOTH
`starSuffix n (i + 1)` (Branch 1) and, when `i + 2 < 2 * n - 2`,
`insert (starPos n ⟨i, _⟩) (starSuffix n (i + 2))` (Branch 2). -/
private theorem bstChild_starSuffix {n i : ℕ} (hn : 2 ≤ n) (hi4 : i + 4 ≤ 2 * n)
    {g : Fin (2 * n) → ℝ} (hg : StrictMono g) :
    BSTChild (starWeight g) (starSuffix n i) (starSuffix n (i + 1)) ∧
    BSTChild (starWeight g) (starSuffix n i)
      (insert (starPos n ⟨i, by omega⟩) (starSuffix n (i + 2))) := by
  set w := starWeight g
  have hw : Function.Injective w := starWeight_injective hg
  set S := starSuffix n i
  have hS4 : 4 ≤ S.card := by rw [card_starSuffix]; omega
  have hwS : Function.Injective (subWeight w S) := subWeight_injective hw S
  have hi : i < 2 * n - 2 := by omega
  have hSeq : S = cwArc (starBridgeU n i hi) (starBridgeV n i hi) := (cwArc_starBridge hi).symm
  have hmem_r : ∀ k : ℕ, (hk : k < 2 * n) → i ≤ k → starPos n ⟨k, hk⟩ ∈ S := fun k hk hge ↦ by
    rw [mem_starSuffix_iff, starRank_starPos]; exact hge
  obtain ⟨r0, hr0⟩ := subEmb_surj (hmem_r i (by omega) le_rfl)
  obtain ⟨r1, hr1⟩ := subEmb_surj (hmem_r (i + 1) (by omega) (by omega))
  obtain ⟨r2, hr2⟩ := subEmb_surj (hmem_r (i + 2) (by omega) (by omega))
  obtain ⟨r3, hr3⟩ := subEmb_surj (hmem_r (i + 3) (by omega) (by omega))
  have hrank0 : rankVert (subWeight w S) ⟨0, by omega⟩ = r0 :=
    rankVert_zero_eq_of_isMin (by omega) hwS (isMinVert_iff.mpr fun x hx ↦ by
      simp only [subWeight_apply, hr0, w, starWeight_lt_iff hg, starRank_starPos]
      have hge := mem_starSuffix_iff.mp (subEmb_mem S x)
      have hne : (starRank n (subEmb S x)).val ≠ i := fun h ↦ hx ((subEmb S).injective (by
        rw [hr0, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
      omega)
  have hrank1 : rankVert (subWeight w S) ⟨1, by omega⟩ = r1 :=
    rankVert_one_eq_of_isSecond (by omega) hwS hrank0 (isSecondMinVert_iff.mpr
      ⟨fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr1, hr0, starRank_starPos, starRank_starPos] at this; dsimp at this; omega,
       fun x hx0 hx1 ↦ by
        simp only [subWeight_apply, hr1, w, starWeight_lt_iff hg, starRank_starPos]
        have hge := mem_starSuffix_iff.mp (subEmb_mem S x)
        have hne0 : (starRank n (subEmb S x)).val ≠ i := fun h ↦ hx0 ((subEmb S).injective (by
          rw [hr0, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
        have hne1 : (starRank n (subEmb S x)).val ≠ i + 1 := fun h ↦ hx1 ((subEmb S).injective (by
          rw [hr1, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
        omega⟩)
  have hrank2 : rankVert (subWeight w S) ⟨2, by omega⟩ = r2 :=
    rankVert_two_eq_of_isThird (by omega) hwS hrank0 hrank1 (isThirdMinVert_iff.mpr
      ⟨fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr2, hr0, starRank_starPos, starRank_starPos] at this; dsimp at this; omega,
       fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr2, hr1, starRank_starPos, starRank_starPos] at this; dsimp at this; omega,
       fun x hx0 hx1 hx2 ↦ by
        simp only [subWeight_apply, hr2, w, starWeight_lt_iff hg, starRank_starPos]
        have hge := mem_starSuffix_iff.mp (subEmb_mem S x)
        have hne0 : (starRank n (subEmb S x)).val ≠ i := fun h ↦ hx0 ((subEmb S).injective (by
          rw [hr0, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
        have hne1 : (starRank n (subEmb S x)).val ≠ i + 1 := fun h ↦ hx1 ((subEmb S).injective (by
          rw [hr1, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
        have hne2 : (starRank n (subEmb S x)).val ≠ i + 2 := fun h ↦ hx2 ((subEmb S).injective (by
          rw [hr2, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
        omega⟩)
  have hrank3 : rankVert (subWeight w S) ⟨3, by omega⟩ = r3 := by
    by_contra hne
    have h4 := isFourthMinVert_iff.mp (rankVert_isFourthMinVert hS4 hwS)
    rw [hrank0, hrank1, hrank2] at h4
    have hne3 : ∀ y : Fin S.card, y ≠ r0 → y ≠ r1 → y ≠ r2 → y ≠ r3 →
        (subWeight w S) r3 < (subWeight w S) y := fun y hy0 hy1 hy2 hy3 ↦ by
      simp only [subWeight_apply, hr3, w, starWeight_lt_iff hg, starRank_starPos]
      have hge := mem_starSuffix_iff.mp (subEmb_mem S y)
      have hn0 : (starRank n (subEmb S y)).val ≠ i := fun h ↦ hy0 ((subEmb S).injective (by
        rw [hr0, ← starPos_starRank n (subEmb S y)]; congr 1; exact Fin.ext h))
      have hn1 : (starRank n (subEmb S y)).val ≠ i + 1 := fun h ↦ hy1 ((subEmb S).injective (by
        rw [hr1, ← starPos_starRank n (subEmb S y)]; congr 1; exact Fin.ext h))
      have hn2 : (starRank n (subEmb S y)).val ≠ i + 2 := fun h ↦ hy2 ((subEmb S).injective (by
        rw [hr2, ← starPos_starRank n (subEmb S y)]; congr 1; exact Fin.ext h))
      have hn3 : (starRank n (subEmb S y)).val ≠ i + 3 := fun h ↦ hy3 ((subEmb S).injective (by
        rw [hr3, ← starPos_starRank n (subEmb S y)]; congr 1; exact Fin.ext h))
      omega
    have hlt1 := h4.2.2.2 r3
      (fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr3, hr0, starRank_starPos, starRank_starPos] at this; dsimp at this; omega)
      (fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr3, hr1, starRank_starPos, starRank_starPos] at this; dsimp at this; omega)
      (fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr3, hr2, starRank_starPos, starRank_starPos] at this; dsimp at this; omega)
      (Ne.symm hne)
    have hlt2 := hne3 _ h4.1 h4.2.1 h4.2.2.1 hne
    linarith
  -- Adjacency of `r0` with `r1` and `r2` in `S`, plus the exact branch set equalities!
  have hr0_ne1 : r0 ≠ r1 := fun h ↦ by
    have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
    rw [hr0, hr1, starRank_starPos, starRank_starPos] at this; dsimp at this; omega
  have hr0_ne2 : r0 ≠ r2 := fun h ↦ by
    have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
    rw [hr0, hr2, starRank_starPos, starRank_starPos] at this; dsimp at this; omega
  have h12_adj : IsBoundaryAdj r0 r1 := by
    rw [isBoundaryAdj_subEmb_iff S r0 r1 hr0_ne1, hr0, hr1]
    have hbr_eq : (starPos n ⟨i, by omega⟩ = starBridgeU n i hi ∧
        starPos n ⟨i + 1, by omega⟩ = starBridgeV n i hi) ∨
        (starPos n ⟨i, by omega⟩ = starBridgeV n i hi ∧
        starPos n ⟨i + 1, by omega⟩ = starBridgeU n i hi) := by
      rcases starBridge_ranks hi with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left; exact ⟨starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hu.symm),
          starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hv.symm)⟩
      · right; exact ⟨starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hv.symm),
          starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hu.symm)⟩
    rcases hbr_eq with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · right; rw [h0, h1, hSeq]; ext x
      simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
      exact not_inStrictArc_of_mem_cwArc (starBridge_isBridge hi hg).ne
    · left; rw [h0, h1, hSeq]; ext x
      simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
      exact not_inStrictArc_of_mem_cwArc (starBridge_isBridge hi hg).ne
  have h13_adj : IsBoundaryAdj r0 r2 := by
    rw [isBoundaryAdj_subEmb_iff S r0 r2 hr0_ne2, hr0, hr2]
    have hdist1 : cwDist (starPos n ⟨i, by omega⟩) (starPos n ⟨i + 2, by omega⟩) = 1 ∨
        cwDist (starPos n ⟨i + 2, by omega⟩) (starPos n ⟨i, by omega⟩) = 1 := by
      have hp0 := starPos_val n ⟨i, by omega⟩
      have hp2 := starPos_val n ⟨i + 2, by omega⟩
      dsimp only at hp0 hp2
      by_cases h0 : i = 0
      · subst h0; right
        rw [cwDist_of_lt_symm (Fin.lt_def.mpr (by rw [hp0, hp2]; simp; omega)), hp0, hp2]
        simp; omega
      · by_cases hodd : i % 2 = 1
        · left
          rw [cwDist_of_le (Fin.le_def.mpr (by
            rw [hp0, hp2]; simp [h0, hodd, show (i + 2) % 2 = 1 by omega]; omega)), hp0, hp2]
          simp [h0, hodd, show (i + 2) % 2 = 1 by omega]; omega
        · right
          rw [cwDist_of_le (Fin.le_def.mpr (by
            rw [hp0, hp2]; simp [h0, hodd]; omega)), hp0, hp2]
          simp [h0, hodd]; omega
    rcases hdist1 with hd | hd
    · left; ext x
      simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
      intro _ hx; have := inStrictArc_iff.mp hx; omega
    · right; ext x
      simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
      intro _ hx; have := inStrictArc_iff.mp hx; omega
  have hbst := bstBranches_caseA w S hS4 hrank0.symm hrank1.symm hrank2.symm hrank3.symm
    h12_adj h13_adj
  rw [hr0, hr1, hr2, hr3] at hbst
  -- Match Branch 1 (`starSuffix n (i + 1)`) and Branch 2 (`insert v_i (starSuffix n (i + 2))`).
  have hi1 : i + 1 < 2 * n - 2 := by omega
  have hbr1_eq : (starPos n ⟨i + 1, by omega⟩ = starBridgeU n (i + 1) hi1 ∧
      starPos n ⟨i + 2, by omega⟩ = starBridgeV n (i + 1) hi1) ∨
      (starPos n ⟨i + 1, by omega⟩ = starBridgeV n (i + 1) hi1 ∧
      starPos n ⟨i + 2, by omega⟩ = starBridgeU n (i + 1) hi1) := by
    rcases starBridge_ranks hi1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · left; exact ⟨starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hu.symm),
        starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hv.symm)⟩
    · right; exact ⟨starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hv.symm),
        starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hu.symm)⟩
  have hsub_s1 : starSuffix n (i + 1) ⊆ S := by
    intro x hx; rw [mem_starSuffix_iff] at hx ⊢; omega
  have hchild1 : BSTChild w S (starSuffix n (i + 1)) := by
    refine bstChild_of_mem hS4 (by rw [hbst]; exact List.mem_cons_self) ?_
    rcases hbr1_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h12 : S ∩ cwArc (starPos n ⟨i + 1, by omega⟩) (starPos n ⟨i + 2, by omega⟩) =
          starSuffix n (i + 1) := by
        rw [h1, h2, cwArc_starBridge hi1, Finset.inter_eq_right.mpr hsub_s1]
      rw [← h12]; exact List.mem_cons_self
    · have h21 : S ∩ cwArc (starPos n ⟨i + 2, by omega⟩) (starPos n ⟨i + 1, by omega⟩) =
          starSuffix n (i + 1) := by
        rw [h1, h2, cwArc_starBridge hi1, Finset.inter_eq_right.mpr hsub_s1]
      rw [← h21]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hchild2 : BSTChild w S (insert (starPos n ⟨i, by omega⟩) (starSuffix n (i + 2))) := by
    refine bstChild_of_mem hS4 (by rw [hbst]; exact List.mem_cons_of_mem _ List.mem_cons_self) ?_
    by_cases heven : i % 2 = 0
    · -- `i` even (`0, 2, ...`): `v_i` is on right chain (or `0`), `v_{i+3}` on left (`i/2 + 2`).
      -- `S ∩ cwArc v_{i+3} v_i = insert v_i (starSuffix n (i + 2))`!
      apply List.mem_cons_of_mem _
      have heq : S ∩ cwArc (starPos n ⟨i + 3, by omega⟩) (starPos n ⟨i, by omega⟩) =
          insert (starPos n ⟨i, by omega⟩) (starSuffix n (i + 2)) := by
        have hp0 := starPos_val n ⟨i, by omega⟩
        have hp3 := starPos_val n ⟨i + 3, by omega⟩
        dsimp only at hp0 hp3
        by_cases h0 : i = 0
        · subst h0
          have hp0' : (starPos n ⟨0, by omega⟩).val = 0 := by simpa using hp0
          have hp3' : (starPos n ⟨0 + 3, by omega⟩).val = 2 := by simpa using hp3
          have hd : cwDist (starPos n ⟨0 + 3, by omega⟩) (starPos n ⟨0, by omega⟩) = 2 * n - 2 := by
            rw [cwDist_of_lt_symm (Fin.lt_def.mpr (by rw [hp0', hp3']; omega)), hp0', hp3']; omega
          ext x
          simp only [Finset.mem_inter, S, mem_starSuffix_iff, mem_cwArc, Finset.mem_insert, hd]
          by_cases hle2 : 2 ≤ x.val
          · rw [cwDist_of_le (Fin.le_def.mpr (by rw [hp3']; exact hle2)), hp3', starRank_val]
            split_ifs <;> exact ⟨fun _ ↦ by right; omega, fun _ ↦ by omega⟩
          · rw [cwDist_of_lt_symm (Fin.lt_def.mpr (by rw [hp3']; omega)), hp3', starRank_val]
            constructor
            · rintro ⟨_, hx2⟩
              left; exact Fin.ext (by rw [hp0']; omega)
            · rintro (rfl | hx)
              · rw [hp0']; exact ⟨Nat.zero_le _, by omega⟩
              · split_ifs at hx <;> omega
        · have hp0' : (starPos n ⟨i, by omega⟩).val = 2 * n - i / 2 := by
            rw [hp0]; simp only [h0, show ¬ (i % 2 = 1) by omega, ↓reduceIte]
          have hp3' : (starPos n ⟨i + 3, by omega⟩).val = (i + 4) / 2 := by
            rw [hp3]
            simp only [show ¬ (i + 3 = 0) by omega, show (i + 3) % 2 = 1 by omega, ↓reduceIte]
          have hd : cwDist (starPos n ⟨i + 3, by omega⟩) (starPos n ⟨i, by omega⟩) =
              (2 * n - i / 2) - (i + 4) / 2 := by
            rw [cwDist_of_le (Fin.le_def.mpr (by rw [hp0', hp3']; omega)), hp0', hp3']
          ext x
          simp only [Finset.mem_inter, S, mem_starSuffix_iff, mem_cwArc, Finset.mem_insert, hd]
          by_cases hle : (i + 4) / 2 ≤ x.val
          · rw [cwDist_of_le (Fin.le_def.mpr (by rw [hp3']; exact hle)), hp3', starRank_val]
            constructor
            · rintro ⟨hx1, hx2⟩
              by_cases hxi : x.val = 2 * n - i / 2
              · left; exact Fin.ext (by rw [hp0']; exact hxi)
              · right; split_ifs <;> omega
            · rintro (rfl | hx)
              · rw [hp0']; constructor <;> (try split_ifs) <;> omega
              · split_ifs at hx <;> constructor <;> (try split_ifs) <;> omega
          · rw [cwDist_of_lt_symm (Fin.lt_def.mpr (by rw [hp3']; omega)), hp3', starRank_val]
            constructor
            · rintro ⟨_, hx2⟩; omega
            · rintro (rfl | hx)
              · rw [hp0'] at hle; omega
              · split_ifs at hx <;> omega
      rw [heq]; exact List.mem_cons_self
    · -- `i` odd (`1, 3, ...`): `v_i` on left (`(i+1)/2`), `v_{i+3}` on right (`2n - (i+3)/2`).
      -- `S ∩ cwArc v_i v_{i+3} = insert v_i (starSuffix n (i + 2))`!
      have heq : S ∩ cwArc (starPos n ⟨i, by omega⟩) (starPos n ⟨i + 3, by omega⟩) =
          insert (starPos n ⟨i, by omega⟩) (starSuffix n (i + 2)) := by
        have hp0 := starPos_val n ⟨i, by omega⟩
        have hp3 := starPos_val n ⟨i + 3, by omega⟩
        dsimp only at hp0 hp3
        have hp0' : (starPos n ⟨i, by omega⟩).val = (i + 1) / 2 := by
          rw [hp0]; simp only [show ¬ (i = 0) by omega, show i % 2 = 1 by omega, ↓reduceIte]
        have hp3' : (starPos n ⟨i + 3, by omega⟩).val = 2 * n - (i + 3) / 2 := by
          rw [hp3]
          simp only [show ¬ (i + 3 = 0) by omega, show ¬ ((i + 3) % 2 = 1) by omega, ↓reduceIte]
        have hd : cwDist (starPos n ⟨i, by omega⟩) (starPos n ⟨i + 3, by omega⟩) =
            (2 * n - (i + 3) / 2) - (i + 1) / 2 := by
          rw [cwDist_of_le (Fin.le_def.mpr (by rw [hp0', hp3']; omega)), hp0', hp3']
        ext x
        simp only [Finset.mem_inter, S, mem_starSuffix_iff, mem_cwArc, Finset.mem_insert, hd]
        by_cases hle : (i + 1) / 2 ≤ x.val
        · rw [cwDist_of_le (Fin.le_def.mpr (by rw [hp0']; exact hle)), hp0', starRank_val]
          constructor
          · rintro ⟨hx1, hx2⟩
            by_cases hxi : x.val = (i + 1) / 2
            · left; exact Fin.ext (by rw [hp0']; exact hxi)
            · right; split_ifs <;> omega
          · rintro (rfl | hx)
            · rw [hp0']; constructor <;> (try split_ifs) <;> omega
            · split_ifs at hx <;> constructor <;> (try split_ifs) <;> omega
        · rw [cwDist_of_lt_symm (Fin.lt_def.mpr (by rw [hp0']; omega)), hp0', starRank_val]
          constructor
          · rintro ⟨_, hx2⟩; omega
          · rintro (rfl | hx)
            · rw [hp0'] at hle; omega
            · split_ifs at hx <;> omega
      rw [heq]; exact List.mem_cons_self
  exact ⟨hchild1, hchild2⟩

/-- Expanding the apex cone `insert (starPos n ⟨m, _⟩) (starSuffix n i)` (`m + 2 ≤ i`,
`i + 4 ≤ 2 * n`) generates `insert (starPos n ⟨m, _⟩) (starSuffix n (i + 1))` (Branch 2). -/
private theorem bstChild_starApex {n i m : ℕ} (hn : 2 ≤ n) (hm : m + 2 ≤ i) (hi4 : i + 4 ≤ 2 * n)
    {g : Fin (2 * n) → ℝ} (hg : StrictMono g) :
    BSTChild (starWeight g) (insert (starPos n ⟨m, by omega⟩) (starSuffix n i))
      (insert (starPos n ⟨m, by omega⟩) (starSuffix n (i + 1))) := by
  set w := starWeight g
  have hw : Function.Injective w := starWeight_injective hg
  set z := starPos n ⟨m, by omega⟩
  set S := insert z (starSuffix n i)
  have hi : i < 2 * n - 2 := by omega
  have hz_not : z ∉ starSuffix n i := by
    rw [mem_starSuffix_iff, starRank_starPos]; dsimp; omega
  have hS4 : 4 ≤ S.card := by
    rw [Finset.card_insert_of_notMem hz_not, card_starSuffix]; omega
  have hwS : Function.Injective (subWeight w S) := subWeight_injective hw S
  have hSeq : S = insert z (cwArc (starBridgeU n i hi) (starBridgeV n i hi)) := by
    rw [cwArc_starBridge hi]
  have hmem_r : ∀ k : ℕ, (hk : k < 2 * n) → i ≤ k → starPos n ⟨k, hk⟩ ∈ S := fun k hk hge ↦
    Finset.mem_insert_of_mem (by rw [mem_starSuffix_iff, starRank_starPos]; exact hge)
  obtain ⟨r0, hr0⟩ := subEmb_surj (Finset.mem_insert_self z (starSuffix n i))
  obtain ⟨r1, hr1⟩ := subEmb_surj (hmem_r i (by omega) le_rfl)
  obtain ⟨r2, hr2⟩ := subEmb_surj (hmem_r (i + 1) (by omega) (by omega))
  obtain ⟨r3, hr3⟩ := subEmb_surj (hmem_r (i + 2) (by omega) (by omega))
  have hrank_mem : ∀ x : Fin S.card,
      (starRank n (subEmb S x)).val = m ∨ i ≤ (starRank n (subEmb S x)).val := fun x ↦ by
    rcases Finset.mem_insert.mp (subEmb_mem S x) with h | h
    · left; rw [h, starRank_starPos]
    · right; exact mem_starSuffix_iff.mp h
  have hrank0 : rankVert (subWeight w S) ⟨0, by omega⟩ = r0 :=
    rankVert_zero_eq_of_isMin (by omega) hwS (isMinVert_iff.mpr fun x hx ↦ by
      rw [subWeight_apply, subWeight_apply, hr0, starWeight_lt_iff hg]
      have hz_rk : (starRank n z).val = m := by rw [starRank_starPos]
      rw [hz_rk]
      have hne : (starRank n (subEmb S x)).val ≠ m := fun h ↦ hx ((subEmb S).injective (by
        rw [hr0, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
      rcases hrank_mem x with h | h <;> omega)
  have hrank1 : rankVert (subWeight w S) ⟨1, by omega⟩ = r1 :=
    rankVert_one_eq_of_isSecond (by omega) hwS hrank0 (isSecondMinVert_iff.mpr
      ⟨fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr1, hr0, starRank_starPos, starRank_starPos] at this; dsimp at this; omega,
       fun x hx0 hx1 ↦ by
        simp only [subWeight_apply, hr1, w, starWeight_lt_iff hg, starRank_starPos]
        have hn0 : (starRank n (subEmb S x)).val ≠ m := fun h ↦ hx0 ((subEmb S).injective (by
          rw [hr0, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
        have hn1 : (starRank n (subEmb S x)).val ≠ i := fun h ↦ hx1 ((subEmb S).injective (by
          rw [hr1, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
        rcases hrank_mem x with h | h <;> omega⟩)
  have hrank2 : rankVert (subWeight w S) ⟨2, by omega⟩ = r2 :=
    rankVert_two_eq_of_isThird (by omega) hwS hrank0 hrank1 (isThirdMinVert_iff.mpr
      ⟨fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr2, hr0, starRank_starPos, starRank_starPos] at this; dsimp at this; omega,
       fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr2, hr1, starRank_starPos, starRank_starPos] at this; dsimp at this; omega,
       fun x hx0 hx1 hx2 ↦ by
        simp only [subWeight_apply, hr2, w, starWeight_lt_iff hg, starRank_starPos]
        have hn0 : (starRank n (subEmb S x)).val ≠ m := fun h ↦ hx0 ((subEmb S).injective (by
          rw [hr0, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
        have hn1 : (starRank n (subEmb S x)).val ≠ i := fun h ↦ hx1 ((subEmb S).injective (by
          rw [hr1, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
        have hn2 : (starRank n (subEmb S x)).val ≠ i + 1 := fun h ↦ hx2 ((subEmb S).injective (by
          rw [hr2, ← starPos_starRank n (subEmb S x)]; congr 1; exact Fin.ext h))
        rcases hrank_mem x with h | h <;> omega⟩)
  have hrank3 : rankVert (subWeight w S) ⟨3, by omega⟩ = r3 := by
    by_contra hne
    have h4 := isFourthMinVert_iff.mp (rankVert_isFourthMinVert hS4 hwS)
    rw [hrank0, hrank1, hrank2] at h4
    have hne3 : ∀ y : Fin S.card, y ≠ r0 → y ≠ r1 → y ≠ r2 → y ≠ r3 →
        (subWeight w S) r3 < (subWeight w S) y := fun y hy0 hy1 hy2 hy3 ↦ by
      simp only [subWeight_apply, hr3, w, starWeight_lt_iff hg, starRank_starPos]
      have hn0 : (starRank n (subEmb S y)).val ≠ m := fun h ↦ hy0 ((subEmb S).injective (by
        rw [hr0, ← starPos_starRank n (subEmb S y)]; congr 1; exact Fin.ext h))
      have hn1 : (starRank n (subEmb S y)).val ≠ i := fun h ↦ hy1 ((subEmb S).injective (by
        rw [hr1, ← starPos_starRank n (subEmb S y)]; congr 1; exact Fin.ext h))
      have hn2 : (starRank n (subEmb S y)).val ≠ i + 1 := fun h ↦ hy2 ((subEmb S).injective (by
        rw [hr2, ← starPos_starRank n (subEmb S y)]; congr 1; exact Fin.ext h))
      have hn3 : (starRank n (subEmb S y)).val ≠ i + 2 := fun h ↦ hy3 ((subEmb S).injective (by
        rw [hr3, ← starPos_starRank n (subEmb S y)]; congr 1; exact Fin.ext h))
      rcases hrank_mem y with h | h <;> omega
    have hlt1 := h4.2.2.2 r3
      (fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr3, hr0, starRank_starPos, starRank_starPos] at this; dsimp at this; omega)
      (fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr3, hr1, starRank_starPos, starRank_starPos] at this; dsimp at this; omega)
      (fun h ↦ by have := congrArg (fun x ↦ (starRank n (subEmb S x)).val) h
                  rw [hr3, hr2, starRank_starPos, starRank_starPos] at this; dsimp at this; omega)
      (Ne.symm hne)
    have hlt2 := hne3 _ h4.1 h4.2.1 h4.2.2.1 hne
    linarith
  -- `z` is adjacent to BOTH endpoints `starBridgeU n i hi` and `starBridgeV n i hi` in `S`.
  have huv : starBridgeU n i hi ≠ starBridgeV n i hi := (starBridge_isBridge hi hg).ne
  have hz_arc : InStrictArc (starBridgeV n i hi) (starBridgeU n i hi) z :=
    (mem_cwArc_or_inStrictArc huv z).resolve_left (by rw [cwArc_starBridge hi]; exact hz_not)
  have hbr_eq : (starPos n ⟨i, by omega⟩ = starBridgeU n i hi ∧
      starPos n ⟨i + 1, by omega⟩ = starBridgeV n i hi) ∨
      (starPos n ⟨i, by omega⟩ = starBridgeV n i hi ∧
      starPos n ⟨i + 1, by omega⟩ = starBridgeU n i hi) := by
    rcases starBridge_ranks hi with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · left; exact ⟨starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hu.symm),
        starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hv.symm)⟩
    · right; exact ⟨starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hv.symm),
        starRank_injective n (by rw [starRank_starPos]; exact Fin.ext hu.symm)⟩
  have hadj_zu : ∀ r : Fin S.card, subEmb S r = starBridgeU n i hi → IsBoundaryAdj r0 r := by
    intro r hr
    have hne : r0 ≠ r := fun h ↦ hz_not (by
      have : z = starBridgeU n i hi := by rw [← hr0, h, hr]
      rw [this, ← cwArc_starBridge hi, mem_cwArc, cwDist_self]; exact Nat.zero_le _)
    rw [isBoundaryAdj_subEmb_iff S r0 r hne, hr0, hr]
    left; ext x
    simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
    intro hxS hx_arc; rw [hSeq, Finset.mem_insert] at hxS
    rcases hxS with rfl | hcw
    · exact inStrictArc_ne_left hx_arc rfl
    · exact not_inStrictArc_of_mem_cwArc huv hcw (inStrictArc_trans_right hz_arc hx_arc)
  have hadj_zv : ∀ r : Fin S.card, subEmb S r = starBridgeV n i hi → IsBoundaryAdj r0 r := by
    intro r hr
    have hne : r0 ≠ r := fun h ↦ hz_not (by
      have : z = starBridgeV n i hi := by rw [← hr0, h, hr]
      rw [this, ← cwArc_starBridge hi, mem_cwArc])
    rw [isBoundaryAdj_subEmb_iff S r0 r hne, hr0, hr]
    right; ext x
    simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
    intro hxS hx_arc; rw [hSeq, Finset.mem_insert] at hxS
    rcases hxS with rfl | hcw
    · exact inStrictArc_ne_right hx_arc rfl
    · exact not_inStrictArc_of_mem_cwArc huv hcw (inStrictArc_trans_left hz_arc hx_arc)
  have h12_adj : IsBoundaryAdj r0 r1 := by
    rcases hbr_eq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hadj_zu r1 (hr1.trans h1)
    · exact hadj_zv r1 (hr1.trans h1)
  have h13_adj : IsBoundaryAdj r0 r2 := by
    rcases hbr_eq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hadj_zv r2 (hr2.trans h2)
    · exact hadj_zu r2 (hr2.trans h2)
  have hbst := bstBranches_caseA w S hS4 hrank0.symm hrank1.symm hrank2.symm hrank3.symm
    h12_adj h13_adj
  rw [hr0, hr1, hr2, hr3] at hbst
  -- Branch 2 (`z` connected to `v_{i+2}`) produces `insert z (starSuffix n (i + 1))`!
  refine bstChild_of_mem hS4 (by rw [hbst]; exact List.mem_cons_of_mem _ List.mem_cons_self) ?_
  set v4 := starPos n ⟨i + 2, by omega⟩
  have hv4_in : InStrictArc (starBridgeU n i hi) (starBridgeV n i hi) v4 := by
    rw [inStrictArc_starBridge_iff hi, starRank_starPos]
  have h1 := cwDist_add_of_inStrictArc hv4_in
  have h2 := cwDist_add_of_inStrictArc hz_arc
  have h3 := cwDist_add_symm huv
  have h4v_pos : 0 < cwDist v4 (starBridgeV n i hi) :=
    Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv4_in) (cwDist_eq_zero_iff.mp h)
  have hzu_pos : 0 < cwDist z (starBridgeU n i hi) :=
    Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hz_arc) (cwDist_eq_zero_iff.mp h)
  have hu4_pos := (inStrictArc_iff.mp hv4_in).1
  have hvz_pos := (inStrictArc_iff.mp hz_arc).1
  have hd4z : cwDist v4 z = cwDist v4 (starBridgeV n i hi) + cwDist (starBridgeV n i hi) z :=
    cwDist_add_of_sum_lt (by omega)
  have hd4u : cwDist v4 (starBridgeU n i hi) =
      cwDist v4 (starBridgeV n i hi) + cwDist (starBridgeV n i hi) (starBridgeU n i hi) :=
    cwDist_add_of_sum_lt (by omega)
  have hdz4 : cwDist z v4 = cwDist z (starBridgeU n i hi) + cwDist (starBridgeU n i hi) v4 :=
    cwDist_add_of_sum_lt (by omega)
  have hz_in_4u : InStrictArc v4 (starBridgeU n i hi) z := inStrictArc_iff.mpr ⟨by omega, by omega⟩
  have hu_in_z4 : InStrictArc z v4 (starBridgeU n i hi) := inStrictArc_iff.mpr ⟨by omega, by omega⟩
  have hv_in_4z : InStrictArc v4 z (starBridgeV n i hi) := inStrictArc_iff.mpr ⟨by omega, by omega⟩
  have h_z4_eq : S ∩ cwArc z v4 = insert z (cwArc (starBridgeU n i hi) v4) := by
    rw [hSeq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | h1x, h2x⟩
      · exact Or.inl rfl
      · right
        rcases mem_cwArc_or_mem_cwArc_of_inStrictArc hv4_in h1x with hL | hR
        · exact hL
        · by_cases hx4 : x = v4
          · rw [hx4, mem_cwArc]
          · exfalso
            have hx_in : InStrictArc v4 z x := by
              by_cases hxv : x = starBridgeV n i hi
              · rwa [hxv]
              · exact inStrictArc_trans_left hv_in_4z (inStrictArc_of_mem_cwArc_ne hR hx4 hxv)
            exact not_inStrictArc_of_mem_cwArc (inStrictArc_ne_left hz_in_4u) h2x hx_in
    · rintro (rfl | hx)
      · exact ⟨Or.inl rfl, by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _⟩
      · exact ⟨Or.inr (Finset.mem_inter.mp ((cwArc_inter_cwArc_left hv4_in).symm ▸ hx)).1,
          (Finset.mem_inter.mp ((cwArc_inter_cwArc_right hu_in_z4).symm ▸ hx)).1⟩
  have h_4z_eq : S ∩ cwArc v4 z = insert z (cwArc v4 (starBridgeV n i hi)) := by
    rw [hSeq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | h1x, h2x⟩
      · exact Or.inl rfl
      · right
        rcases mem_cwArc_or_mem_cwArc_of_inStrictArc hv4_in h1x with hL | hR
        · by_cases hx4 : x = v4
          · rw [hx4, mem_cwArc, cwDist_self]; exact Nat.zero_le _
          · exfalso
            have hx_in : InStrictArc z v4 x := by
              by_cases hxu : x = starBridgeU n i hi
              · rwa [hxu]
              · exact inStrictArc_trans_right hu_in_z4 (inStrictArc_of_mem_cwArc_ne hL hxu hx4)
            exact not_inStrictArc_of_mem_cwArc (inStrictArc_ne_left hz_in_4u).symm h2x hx_in
        · exact hR
    · rintro (rfl | hx)
      · exact ⟨Or.inl rfl, by rw [mem_cwArc]⟩
      · exact ⟨Or.inr (Finset.mem_inter.mp ((cwArc_inter_cwArc_right hv4_in).symm ▸ hx)).1,
          (Finset.mem_inter.mp ((cwArc_inter_cwArc_left hv_in_4z).symm ▸ hx)).1⟩
  have hi1 : i + 1 < 2 * n - 2 := by omega
  by_cases heven : i % 2 = 0
  · -- `i` even (`2, 4, ...`): `starBridgeU n (i+1) = starBridgeU n i`, `starBridgeV n (i+1) = v4`.
    have hu_eq : starBridgeU n i hi = starBridgeU n (i + 1) hi1 := by
      ext; rw [starBridgeU_val, starBridgeU_val]; omega
    have hv_eq : v4 = starBridgeV n (i + 1) hi1 := by
      ext; rw [starBridgeV_val, starPos_val]; dsimp only
      split_ifs <;> omega
    have heq : S ∩ cwArc z v4 = insert z (starSuffix n (i + 1)) := by
      rw [h_z4_eq, hu_eq, hv_eq, cwArc_starBridge hi1]
    rw [heq]; exact List.mem_cons_self
  · -- `i` odd (`3, 5, ...`): `starBridgeU n (i+1) = v4`, `starBridgeV n (i+1) = starBridgeV n i`.
    have hu_eq : v4 = starBridgeU n (i + 1) hi1 := by
      ext; rw [starBridgeU_val, starPos_val]; dsimp only
      split_ifs <;> omega
    have hv_eq : starBridgeV n i hi = starBridgeV n (i + 1) hi1 := by
      ext
      rw [starBridgeV_val, starBridgeV_val]
      simp only [show i ≠ 0 by omega, show i + 1 ≠ 0 by omega, ↓reduceIte]
      have hdiv : (i + 1) / 2 = (i + 1 + 1) / 2 := by omega
      rw [hdiv]
    have heq : S ∩ cwArc v4 z = insert z (starSuffix n (i + 1)) := by
      rw [h_4z_eq, hu_eq, hv_eq, cwArc_starBridge hi1]
    rw [heq]; exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Inductive core of Theorem 4.1: for every `i < 2 * n - 2`, both `starSuffix n i` and every
apex cone `insert (starPos n ⟨m, _⟩) (starSuffix n i)` (`m < i`) are visited (`BSTReachable`). -/
private theorem starCones_reachable {n : ℕ} (hn : 2 ≤ n) {g : Fin (2 * n) → ℝ} (hg : StrictMono g) :
    ∀ (i : ℕ) (hi : i < 2 * n - 2),
      BSTReachable (starWeight g) (starSuffix n i) ∧
      ∀ m : ℕ, (hm : m < i) →
        BSTReachable (starWeight g) (insert (starPos n ⟨m, by omega⟩) (starSuffix n i)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hdeg : BSTReachable (starWeight g) (starSuffix n i) := by
      cases i with
      | zero => rw [starSuffix_zero]; exact bstReachable_root (starWeight g)
      | succ j =>
        have hj := (ih j (by omega) (by omega)).1
        exact bstReachable_step hj (bstChild_starSuffix hn (by omega) hg).1
    refine ⟨hdeg, fun m hm ↦ ?_⟩
    by_cases hm1 : m + 1 = i
    · have heq : insert (starPos n ⟨m, by omega⟩) (starSuffix n i) = starSuffix n m := by
        ext p
        simp only [Finset.mem_insert, mem_starSuffix_iff]
        constructor
        · rintro (rfl | hp)
          · rw [starRank_starPos]
          · omega
        · intro hp
          by_cases hpm : (starRank n p).val = m
          · left; rw [← starPos_starRank n p]; congr 1; exact Fin.ext hpm
          · right; omega
      rw [heq]; exact (ih m hm (by omega)).1
    · by_cases hm2 : m + 2 = i
      · subst hm2
        have hm_reach := (ih m (by omega) (by omega)).1
        exact bstReachable_step hm_reach (bstChild_starSuffix hn (by omega) hg).2
      · have hprev := (ih (i - 1) (by omega) (by omega)).2 m (by omega)
        have hstep := bstChild_starApex hn (i := i - 1) (m := m) (by omega) (by omega) hg
        have hi_eq : i - 1 + 1 = i := by omega
        rw [hi_eq] at hstep
        exact bstReachable_step hprev hstep

/-- **Theorem 4.1 (`\label{tightbound}`, `main.tex:646-665`)**:
For every `n ≥ 2` and any strictly increasing vertex weights `g` on $P^*(2n, w)$, EVERY cone `c`
defined by EVERY bridge `b_i` (`1 ≤ i ≤ 2 * n - 2`) is visited (`BSTReachable`) by the branching
search-tree algorithm. -/
theorem theorem_4_1 {n : ℕ} (hn : 2 ≤ n) {g : Fin (2 * n) → ℝ} (hg : StrictMono g)
    (c : Cone (starWeight g)) :
    BSTReachable (starWeight g) c.subpolygon := by
  obtain ⟨i, hi, hu, hv⟩ := (isBridge_starWeight_iff hn hg c.u c.v).mp c.isBridge
  cases hap : c.apex with
  | none =>
    rw [c.subpolygon_none hap, hu, hv, cwArc_starBridge hi]
    exact (starCones_reachable hn hg i hi).1
  | some z =>
    rw [c.subpolygon_some hap, hu, hv, cwArc_starBridge hi]
    obtain ⟨_, hzu, hzv⟩ := c.apex_valid z hap
    rw [starWeight_lt_iff hg, hu] at hzu
    rw [starWeight_lt_iff hg, hv] at hzv
    have hz_lt : (starRank n z).val < i := by
      rcases starBridge_ranks hi with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> omega
    have hz_eq : z = starPos n ⟨(starRank n z).val, (starRank n z).isLt⟩ :=
      (starPos_starRank n z).symm
    rw [hz_eq]
    exact (starCones_reachable hn hg i hi).2 (starRank n z).val hz_lt

/-! ### Section 4: Exact Quadratic Lower Bound on Distinct Visited Sub-Problems -/

/-- The branching search-tree algorithm visits at least `2 * n ^ 2 + 4 - 5 * n` distinct
sub-problems on $P^*(2n, w)$ (`n ≥ 2`). -/
theorem card_bstReachable_starWeight_ge {n : ℕ} (hn : 2 ≤ n) {g : Fin (2 * n) → ℝ}
    (hg : StrictMono g) :
    2 * n ^ 2 + 4 - 5 * n ≤ (bstReachableFinset (starWeight g)).card := by
  -- Distinct visited sub-polygons:
  -- (A) `starSuffix n i` for `0 ≤ i < 2 * n - 2` (`2 * n - 2` sets),
  -- (B) `insert (starPos n ⟨m, _⟩) (starSuffix n i)` for `2 ≤ i < 2 * n - 2`, `m + 2 ≤ i`
  --     (`(n - 2) * (2 * n - 3)` sets), all pairwise distinct and disjoint from (A).
  let A : Finset (Finset (Fin (2 * n))) :=
    (Finset.range (2 * n - 2)).image (starSuffix n)
  let pairs := (Finset.univ : Finset (Fin (2 * n - 2) × Fin (2 * n))).filter
    fun p ↦ p.2.val + 2 ≤ p.1.val
  let B : Finset (Finset (Fin (2 * n))) :=
    pairs.image fun p ↦ insert (starPos n p.2) (starSuffix n p.1.val)
  have hsub : A ∪ B ⊆ bstReachableFinset (starWeight g) := by
    intro S hS
    rw [mem_bstReachableFinset_iff]
    rcases Finset.mem_union.mp hS with hA | hB
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      exact (starCones_reachable hn hg i (Finset.mem_range.mp hi)).1
    · rcases Finset.mem_image.mp hB with ⟨⟨i, m⟩, hm, rfl⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact (starCones_reachable hn hg i.val i.isLt).2 m.val (by omega)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    rcases Finset.mem_image.mp hSA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hSB with ⟨⟨j, m⟩, hm, hEq⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    -- `m` is in `S` so `i ≤ m`; hence `j - 1` (since `i ≤ m < j - 1`) must be in `starSuffix n i`,
    -- contradicting `j - 1 ∉ insert (starPos n m) (starSuffix n j)`!
    have hm_in : starPos n m ∈ starSuffix n i := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    rw [mem_starSuffix_iff, starRank_starPos] at hm_in
    have hgap_in : starPos n ⟨j.val - 1, by omega⟩ ∈ starSuffix n i := by
      rw [mem_starSuffix_iff, starRank_starPos]; dsimp; omega
    rw [← hEq, Finset.mem_insert, mem_starSuffix_iff, starRank_starPos] at hgap_in
    dsimp at hgap_in
    rcases hgap_in with h | h
    · have := congrArg Fin.val (starPos_injective n h); dsimp at this; omega
    · omega
  have hcardA : A.card = 2 * n - 2 := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hab ↦ by
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have hc := congrArg Finset.card hab
      rw [card_starSuffix, card_starSuffix] at hc; omega),
      Finset.card_range]
  have hcardB : B.card = pairs.card := by
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    have hp1 : p₁.2.val + 2 ≤ p₁.1.val := (Finset.mem_filter.mp hp₁).2
    have hp2 : p₂.2.val + 2 ≤ p₂.1.val := (Finset.mem_filter.mp hp₂).2
    -- Cardinality identifies `p₁.1 = p₂.1`.
    have hnot1 : starPos n p₁.2 ∉ starSuffix n p₁.1.val := by
      rw [mem_starSuffix_iff, starRank_starPos]; omega
    have hnot2 : starPos n p₂.2 ∉ starSuffix n p₂.1.val := by
      rw [mem_starSuffix_iff, starRank_starPos]; omega
    have hc := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      card_starSuffix, card_starSuffix] at hc
    have h1 : p₁.1 = p₂.1 := Fin.ext (by omega)
    -- Minimum rank identifies `p₁.2 = p₂.2`.
    have hm1 : starPos n p₁.2 ∈ insert (starPos n p₂.2) (starSuffix n p₂.1.val) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    rw [Finset.mem_insert, mem_starSuffix_iff, starRank_starPos] at hm1
    have h2 : p₁.2 = p₂.2 := by
      rcases hm1 with h | h
      · exact starPos_injective n h
      · have h1v : p₁.1.val = p₂.1.val := congrArg Fin.val h1; omega
    exact Prod.ext h1 h2
  have hpairs_card : pairs.card = (n - 2) * (2 * n - 3) := by
    have hU : pairs = Finset.univ.biUnion fun i : Fin (2 * n - 2) ↦
        (Finset.univ.filter fun m : Fin (2 * n) ↦ m.val + 2 ≤ i.val).image fun m ↦ (i, m) := by
      ext ⟨i, m⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨i, m, h, rfl, rfl⟩
      · rintro ⟨j, m', hm', rfl, rfl⟩; exact hm'
    rw [hU, Finset.card_biUnion (fun i _ j _ hij ↦ by
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
      exact hij (by have hf := congrArg Prod.fst h; exact hf.symm))]
    have hfib : ∀ i : Fin (2 * n - 2),
        ((Finset.univ.filter fun m : Fin (2 * n) ↦ m.val + 2 ≤ i.val).image fun m ↦ (i, m)).card =
          i.val - 1 := by
      intro i
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h)]
      have heq_f : (Finset.univ.filter fun m : Fin (2 * n) ↦ m.val + 2 ≤ i.val) =
          (Finset.range (i.val - 1)).attach.image
            (fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hm; exact ⟨m.val, by omega, rfl⟩
        · rintro ⟨k, hk, h⟩; have := congrArg Fin.val h; dsimp at this; omega
      rw [heq_f, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    simp_rw [hfib]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k - 1)]
    have hsum : ∀ m : ℕ, 2 * ∑ k ∈ Finset.range m, (k - 1) = (m - 2) * (m - 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        cases m with
        | zero => simp
        | succ m' =>
          cases m' with
          | zero => simp
          | succ m'' =>
            simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
            ring
    have h2 := hsum (2 * n - 2)
    have hmul : (2 * n - 2 - 2) * (2 * n - 2 - 1) = 2 * ((n - 2) * (2 * n - 3)) := by
      have ha : 2 * n - 2 - 2 = 2 * (n - 2) := by omega
      have hb : 2 * n - 2 - 1 = 2 * n - 3 := by omega
      rw [ha, hb]; ring
    omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB, hpairs_card] at hle
  have hident : 2 * n ^ 2 + 4 - 5 * n = (2 * n - 2) + (n - 2) * (2 * n - 3) := by
    have h1 : n - 2 + 2 = n := by omega
    have h2 : 2 * n - 3 + 3 = 2 * n := by omega
    have h3 : 2 * n - 2 + 2 = 2 * n := by omega
    have hsq : n ^ 2 = n * n := sq n
    have hsub5 : 5 * n ≤ 2 * n ^ 2 + 4 := by nlinarith
    have hcancel : 2 * n ^ 2 + 4 - 5 * n + 5 * n = 2 * n ^ 2 + 4 := Nat.sub_add_cancel hsub5
    nlinarith
  omega

/-- **Tight `Θ(n^2)` Asymptotic Bound for the Branching Search-Tree Algorithm (`main.tex:648`)**:
on $P^*(2n, w)$, the number of distinct sub-problems encountered by the branching search-tree
algorithm is `Θ(n^2)`. -/
theorem card_bstReachable_starWeight_isTheta :
    (fun n : ℕ ↦ ((bstReachableFinset (starWeightStd n)).card : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨20, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
    have hup := corollary_2_1 (by omega : 4 ≤ 2 * n) (starWeightStd_injective n)
    have h1 : 5 * (1 + (2 * n - 2) ^ 2) ≤ 20 * n ^ 2 := by
      have hsub : 2 * n - 2 + 2 = 2 * n := by omega
      nlinarith
    rw [Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
    exact_mod_cast le_trans hup h1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩
    unfold starWeightStd
    have hlo := card_bstReachable_starWeight_ge (by omega : 2 ≤ n) (starWeightStd_strictMono n)
    have h1 : n ^ 2 ≤ 2 * (2 * n ^ 2 + 4 - 5 * n) := by
      have hsub : 5 * n ≤ 2 * n ^ 2 + 4 := by nlinarith
      have hcancel : 2 * n ^ 2 + 4 - 5 * n + 5 * n = 2 * n ^ 2 + 4 := Nat.sub_add_cancel hsub
      nlinarith
    rw [Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
    exact_mod_cast le_trans h1 (Nat.mul_le_mul_left 2 hlo)

end Papers.arxiv_2104_01777

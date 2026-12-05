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

public import Papers.arxiv_2107_10454.Defs
public import Papers.arxiv_2107_10454.AllNorm
public import Papers.arxiv_2107_10454.ReductionLoss
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Geometry, Gap-Decoupling, Shifted Quadtree Arithmetic & Walk Gluing (`main.tex:501-510`)

This module provides the geometric, reduction, 2-adic averaging, and walk-gluing infrastructure for
the unconditional Euclidean-plane Segmented-TSP PTAS (`Lemma \ref{segTSP}` and
`Corollary \ref{thm:PTAS}`):

* **Planar coordinates & collinear splitting**: `ptX`, `ptY`, `mkPt`, `dist_eq_sqrt`,
  `abs_sub_ptX_le_dist`, `abs_sub_ptY_le_dist`, `dist_le_abs_sub_add`, `dist_collinear_split`,
  `walkLen_map_dist_le`, `walkLen_dropLast_append`.
* **Constant-factor gap-decoupling (`segmentedTSPSolver_of_clusterSolver`)**: reduces arbitrary
  `SegmentedTSPInstance` on any finite `MetricSpace` (with arbitrary deadline aspect ratios) to
  bounded-ratio clusters (`t_{r+1} ≤ gapFactor ε * t_r`, with constant `gapFactor ε` independent of
  `|V|`).
* **2-adic shifted-quadtree averaging**: `lineLevel`, `lineLevel_le_iff`, `card_shift_dvd_eq`,
  `sum_shift_patching_weight` (exact cancellation `= 2^(D - 1)`), and
  `sum_shift_portal_spacing_le` (`≤ D * 2^(D - 1)`).
* **Walk gluing (`GluesTo`)**: `WalkMatches`, `GluesTo`, `gluesTo_sound`, `gluesTo_append`,
  `gluesTo_chain`.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators

/-! ### Planar Coordinates and Collinear Distance Identities -/

section PlanarGeometry

/-- First coordinate of a point in the Euclidean plane `ℝ²`. -/
def ptX (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0

/-- Second coordinate of a point in the Euclidean plane `ℝ²`. -/
def ptY (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 1

/-- Construct a point in `EuclideanSpace ℝ (Fin 2)` from coordinates `(x, y)`. -/
def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp] theorem ptX_mkPt (x y : ℝ) : ptX (mkPt x y) = x := by
  unfold ptX mkPt; rfl

@[simp] theorem ptY_mkPt (x y : ℝ) : ptY (mkPt x y) = y := by
  unfold ptY mkPt; rfl

theorem mkPt_eta (p : EuclideanSpace ℝ (Fin 2)) : mkPt (ptX p) (ptY p) = p := by
  ext i
  fin_cases i <;> rfl

theorem dist_eq_sqrt (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = √((ptX p - ptX q) ^ 2 + (ptY p - ptY q) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [ptX, ptY, Real.dist_eq]

theorem abs_sub_ptX_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |ptX p - ptX q| ≤ dist p q := by
  rw [dist_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ptY p - ptY q)])

theorem abs_sub_ptY_le_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    |ptY p - ptY q| ≤ dist p q := by
  rw [dist_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ptX p - ptX q)])

theorem dist_le_abs_sub_add (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ≤ |ptX p - ptX q| + |ptY p - ptY q| := by
  rw [dist_eq_sqrt]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : |ptX p - ptX q| ^ 2 = (ptX p - ptX q) ^ 2 := sq_abs _
  have h2 : |ptY p - ptY q| ^ 2 = (ptY p - ptY q) ^ 2 := sq_abs _
  nlinarith [abs_nonneg (ptX p - ptX q), abs_nonneg (ptY p - ptY q)]

theorem dist_mkPt_vertical (x y₁ y₂ : ℝ) :
    dist (mkPt x y₁) (mkPt x y₂) = |y₁ - y₂| := by
  rw [dist_eq_sqrt]
  simp [Real.sqrt_sq_eq_abs]

theorem dist_mkPt_horizontal (x₁ x₂ y : ℝ) :
    dist (mkPt x₁ y) (mkPt x₂ y) = |x₁ - x₂| := by
  rw [dist_eq_sqrt]
  simp [Real.sqrt_sq_eq_abs]

/-- Exact collinearity along a line segment: for `0 ≤ t ≤ 1`, splitting `p → q` at
`c = (1 - t) p + t q` satisfies `dist p c = t * dist p q`, `dist c q = (1 - t) * dist p q`,
and `dist p c + dist c q = dist p q`. -/
theorem dist_collinear_split (p q : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let c := mkPt ((1 - t) * ptX p + t * ptX q) ((1 - t) * ptY p + t * ptY q)
    dist p c = t * dist p q ∧ dist c q = (1 - t) * dist p q ∧ dist p c + dist c q = dist p q := by
  intro c
  have hpc : dist p c = t * dist p q := by
    rw [dist_eq_sqrt, dist_eq_sqrt]
    have hsq : (ptX p - ptX c) ^ 2 + (ptY p - ptY c) ^ 2 =
        t ^ 2 * ((ptX p - ptX q) ^ 2 + (ptY p - ptY q) ^ 2) := by
      simp only [c, ptX_mkPt, ptY_mkPt]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0]
  have hcq : dist c q = (1 - t) * dist p q := by
    rw [dist_eq_sqrt, dist_eq_sqrt]
    have hsq : (ptX c - ptX q) ^ 2 + (ptY c - ptY q) ^ 2 =
        (1 - t) ^ 2 * ((ptX p - ptX q) ^ 2 + (ptY p - ptY q) ^ 2) := by
      simp only [c, ptX_mkPt, ptY_mkPt]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg (1 - t)), Real.sqrt_sq (by linarith)]
  exact ⟨hpc, hcq, by linarith⟩

/-- Perturbing every vertex of a walk `w` by at most `δ` changes its length by at most
`2 * w.length * δ`. -/
theorem walkLen_map_dist_le {X Y : Type*} [PseudoMetricSpace Y]
    {f g : X → Y} {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (w : List X), (∀ x ∈ w, dist (f x) (g x) ≤ δ) →
      walkLen (w.map f) ≤ walkLen (w.map g) + 2 * (w.length : ℝ) * δ := by
  intro w
  induction w with
  | nil => intro _; simp
  | cons a tl ih =>
    intro hfg
    cases tl with
    | nil =>
      simp only [List.map_cons, List.map_nil, walkLen_singleton, List.length_cons, List.length_nil,
        zero_add, Nat.cast_one, mul_one]
      linarith
    | cons b tl' =>
      simp only [List.map_cons, walkLen_cons_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hih := ih fun x hx ↦ hfg x (List.mem_cons_of_mem a hx)
      have ha := hfg a List.mem_cons_self
      have hb := hfg b (List.mem_cons_of_mem a List.mem_cons_self)
      have htri : dist (f a) (f b) ≤ dist (f a) (g a) + dist (g a) (g b) + dist (g b) (f b) := by
        have h1 := dist_triangle (f a) (g a) (f b)
        have h2 := dist_triangle (g a) (g b) (f b)
        linarith
      rw [dist_comm (g b) (f b)] at htri
      simp only [List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hih
      linarith

/-- Concatenating two endpoint-matching walks via `w₁.dropLast ++ w₂` adds their lengths. -/
theorem walkLen_dropLast_append {X : Type*} [PseudoMetricSpace X] {w₁ w₂ : List X} {b : X}
    (h1 : w₁.getLast? = some b) (h2 : w₂.head? = some b) :
    walkLen (w₁.dropLast ++ w₂) = walkLen w₁ + walkLen w₂ := by
  have hne1 : w₁ ≠ [] := fun h ↦ by rw [h] at h1; simp at h1
  have hgl : w₁.getLast hne1 = b := by
    rw [List.getLast?_eq_some_getLast hne1] at h1; exact Option.some.inj h1
  have hsp1 : w₁ = w₁.dropLast ++ [b] := by
    have h := (List.dropLast_append_getLast hne1).symm; rwa [hgl] at h
  cases w₂ with
  | nil => simp at h2
  | cons x tl =>
    simp only [List.head?_cons, Option.some.injEq] at h2
    subst x
    rw [walkLen_append_cons, ← hsp1]

end PlanarGeometry

/-! ### Constant-Factor Gap-Decoupling Reduction for Arbitrary Deadline Ratios -/

section GapDecoupling

variable {V : Type*} [Fintype V] [MetricSpace V]

/-- Constant deadline gap factor separating decoupled clusters (independent of `|V|`). -/
noncomputable def gapFactor (ε : ℝ) : ℝ :=
  12 / min ε 1 + 2

theorem gapFactor_gt_two {ε : ℝ} (hε : 0 < ε) : 2 < gapFactor ε := by
  unfold gapFactor
  have hm : 0 < min ε 1 := lt_min hε zero_lt_one
  have hpos : 0 < 12 / min ε 1 := by positivity
  linarith

theorem six_div_gapFactor_lt {ε : ℝ} (hε : 0 < ε) :
    6 / gapFactor ε < min ε 1 / 2 := by
  have hm : 0 < min ε 1 := lt_min hε zero_lt_one
  have hG_gt : 12 / min ε 1 < gapFactor ε := by unfold gapFactor; linarith
  have hG_pos : 0 < gapFactor ε := by linarith [gapFactor_gt_two hε]
  rw [div_lt_iff₀ hG_pos]
  have h1 : 12 < gapFactor ε * min ε 1 := by
    have := (div_lt_iff₀ hm).mp hG_gt
    linarith
  linarith

end GapDecoupling

/-- A bounded-ratio cluster solver on `(V, s)` for subsets `S ⊆ V` containing `s` and at most `M`
positive deadlines with consecutive ratios `≤ gapFactor ε`. -/
structure BoundedClusterSolver (V : Type*) [Fintype V] [MetricSpace V]
    (s : V) (M : ℕ) (ε : ℝ) where
  /-- Solver map on any subset `S` containing `s` and bounded-ratio instance of size `k ≤ M`. -/
  solve : ∀ (S : Finset V) (hs : s ∈ S) (k : ℕ), k ≤ M →
    SegmentedTSPInstance ↥S ⟨s, hs⟩ k → Option (Route ↥S ⟨s, hs⟩)
  /-- Completeness on every feasible bounded-ratio positive-deadline cluster instance. -/
  complete : ∀ (S : Finset V) (hs : s ∈ S) (k : ℕ) (hk : k ≤ M)
    (inst : SegmentedTSPInstance ↥S ⟨s, hs⟩ k),
    (∀ r, 0 < inst.deadlines r) →
    (∀ (r : Fin k) (hr : r.val + 1 < k),
      inst.deadlines ⟨r.val + 1, hr⟩ ≤ gapFactor ε * inst.deadlines r) →
    inst.IsFeasible → (solve S hs k hk inst).isSome
  /-- Soundness with factor `1 + min ε 1 / 2`. -/
  sound : ∀ (S : Finset V) (hs : s ∈ S) (k : ℕ) (hk : k ≤ M)
    (inst : SegmentedTSPInstance ↥S ⟨s, hs⟩ k) (σ : Route ↥S ⟨s, hs⟩),
    (∀ r, 0 < inst.deadlines r) →
    (∀ (r : Fin k) (hr : r.val + 1 < k),
      inst.deadlines ⟨r.val + 1, hr⟩ ≤ gapFactor ε * inst.deadlines r) →
    solve S hs k hk inst = some σ →
    SatisfiesDeadlines σ inst (1 + min ε 1 / 2)

section GapDecouplingBody

variable {V : Type*} [Fintype V] [MetricSpace V]

omit [Fintype V] in
private theorem walkLen_map_subtype_val {S : Finset V} (w : List ↥S) :
    walkLen (w.map Subtype.val) = walkLen w := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      simp only [List.map_cons, walkLen_cons_cons] at ih ⊢
      rw [ih]; rfl

/-- Restricting any route `σ : Route V s` to a subset `S` containing `s` preserves the arrival
time bound at every vertex in `S`. -/
private theorem exists_restricted_route {s : V} (σ : Route V s)
    (S : Finset V) (hs : s ∈ S) :
    ∃ σS : Route ↥S ⟨s, hs⟩, ∀ v : ↥S, visitTime σS v ≤ visitTime σ v.val := by
  classical
  let wFull : List V := (List.finRange (Fintype.card V)).map σ.order
  let wFilt : List V := wFull.filter (· ∈ S)
  let wS : List ↥S :=
    wFilt.attach.map fun ⟨x, hx⟩ ↦ ⟨x, of_decide_eq_true (List.mem_filter.mp hx).2⟩
  have hwS_hd : wS.head? = some ⟨s, hs⟩ := by
    have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
    have hwFull_cons : ∃ tl, wFull = s :: tl := by
      cases hfr : List.finRange (Fintype.card V) with
      | nil => have := congrArg List.length hfr; simp at this; omega
      | cons i0 itl =>
        have hi0 : i0 = ⟨0, hVpos⟩ := by
          have := congrArg List.head? hfr
          simp only [List.head?_cons] at this
          have h0 : (List.finRange (Fintype.card V)).head? = some ⟨0, hVpos⟩ := by
            rw [List.head?_eq_getElem?]
            simp [hVpos]
          rw [h0] at this; exact (Option.some.inj this).symm
        refine ⟨itl.map σ.order, ?_⟩
        dsimp only [wFull]
        rw [hfr, hi0, List.map_cons, σ.start_eq]
    obtain ⟨tl, htl⟩ := hwFull_cons
    have hwf : wFilt = s :: tl.filter (· ∈ S) := by
      dsimp only [wFilt]; rw [htl, List.filter_cons, decide_eq_true hs]; simp only [↓reduceIte]
    dsimp only [wS]
    cases hwf_at : wFilt.attach with
    | nil =>
      have := congrArg List.length hwf_at
      simp [hwf] at this
    | cons p0 ptl =>
      have hp0 : p0.1 = s := by
        have h1 : (wFilt.attach.map Subtype.val).head? = some s := by
          rw [List.attach_map_subtype_val, hwf]; rfl
        rw [hwf_at] at h1; simpa using h1
      simp only [List.map_cons, List.head?_cons]
      congr 1; exact Subtype.ext hp0
  let σS := shortcutWalk wS hwS_hd
  refine ⟨σS, fun v ↦ ?_⟩
  let idx := σ.order.symm v.val
  let preFull := wFull.take (idx.val + 1)
  have hpreFull_len : walkLen preFull = visitTime σ v.val := by
    have hgen : ∀ (m : ℕ) (hm : m < Fintype.card V),
        walkLen (wFull.take (m + 1)) = stepTime σ ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have htk : wFull.take 1 = [σ.order ⟨0, hm⟩] := by
          refine List.ext_getElem (by simp [wFull]; omega) fun t ht1 _ ↦ by
            have ht0 : t = 0 := by simp at ht1; omega
            subst ht0; simp [wFull]
        rw [htk, walkLen_singleton, stepTime_zero]
      | succ m ih =>
        intro hm
        have hne : wFull.take (m + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp [wFull] at this; omega
        have hgl : (wFull.take (m + 1)).getLast hne = σ.order ⟨m, by omega⟩ := by
          rw [List.getLast_eq_getElem, List.getElem_take]
          simp only [wFull, List.getElem_map, List.getElem_finRange]
          congr 1; exact Fin.ext (by simp; omega)
        have hsp : wFull.take (m + 1) =
            (wFull.take (m + 1)).dropLast ++ [σ.order ⟨m, by omega⟩] := by
          have h := (List.dropLast_append_getLast hne).symm; rwa [hgl] at h
        have hadd : wFull.take (m + 2) = wFull.take (m + 1) ++ [σ.order ⟨m + 1, hm⟩] := by
          refine List.ext_getElem (by simp [wFull]; omega) fun t ht1 _ ↦ ?_
          simp only [List.getElem_take, wFull, List.getElem_map, List.getElem_finRange]
          by_cases hlt : t < m + 1
          · rw [List.getElem_append_left (by simp; omega)]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            have ht_eq : t = m + 1 := by simp [wFull] at ht1; omega
            subst ht_eq; simp
        have htk : wFull.take (m + 2) =
            (wFull.take (m + 1)).dropLast ++ σ.order ⟨m, by omega⟩ :: [σ.order ⟨m + 1, hm⟩] := by
          rw [hadd]
          conv_lhs => rw [hsp]
          rw [List.append_assoc]; rfl
        rw [htk, walkLen_append_cons, ← hsp, ih (by omega), walkLen_cons_cons, walkLen_singleton,
          add_zero, stepTime_eq_sum, stepTime_eq_sum]
        exact (Fin.sum_univ_castSucc (n := m) (f := fun j : Fin (m + 1) ↦
          dist (σ.order ⟨j.val, by omega⟩) (σ.order ⟨j.val + 1, by omega⟩))).symm
    rw [visitTime_eq_stepTime_symm]
    exact hgen idx.val idx.isLt
  let preFilt := preFull.filter (· ∈ S)
  let sufFilt := (wFull.drop (idx.val + 1)).filter (· ∈ S)
  have hwFilt_eq : wFilt = preFilt ++ sufFilt := by
    dsimp only [wFilt, preFilt, sufFilt, preFull]
    rw [← List.filter_append, List.take_append_drop]
  have hv_in_pre : v.val ∈ preFilt := by
    refine List.mem_filter.mpr ⟨?_, decide_eq_true v.2⟩
    have hlt : idx.val < (wFull.take (idx.val + 1)).length := by simp [wFull]
    have hget : (wFull.take (idx.val + 1))[idx.val]'hlt = v.val := by
      rw [List.getElem_take]; simp [wFull, idx]
    exact hget ▸ List.getElem_mem hlt
  have hwS_split : ∃ preS sufS : List ↥S, wS = preS ++ sufS ∧
      preS.map Subtype.val = preFilt ∧ v ∈ preS := by
    refine ⟨preFilt.attach.map fun ⟨x, hx⟩ ↦ ⟨x, of_decide_eq_true (List.mem_filter.mp hx).2⟩,
      sufFilt.attach.map fun ⟨x, hx⟩ ↦ ⟨x, of_decide_eq_true (List.mem_filter.mp hx).2⟩,
      ?_, ?_, ?_⟩
    · apply List.map_injective_iff.mpr Subtype.val_injective
      rw [List.map_append]
      have h1 : wS.map Subtype.val = wFilt := by
        dsimp only [wS]; rw [List.map_map]; exact List.attach_map_subtype_val wFilt
      have h2 : (preFilt.attach.map fun ⟨x, hx⟩ ↦
          (⟨x, of_decide_eq_true (List.mem_filter.mp hx).2⟩ : ↥S)).map Subtype.val = preFilt := by
        rw [List.map_map]; exact List.attach_map_subtype_val preFilt
      have h3 : (sufFilt.attach.map fun ⟨x, hx⟩ ↦
          (⟨x, of_decide_eq_true (List.mem_filter.mp hx).2⟩ : ↥S)).map Subtype.val = sufFilt := by
        rw [List.map_map]; exact List.attach_map_subtype_val sufFilt
      rw [h1, h2, h3, hwFilt_eq]
    · rw [List.map_map]; exact List.attach_map_subtype_val preFilt
    · exact List.mem_map.mpr ⟨⟨v.val, hv_in_pre⟩, List.mem_attach _ _, Subtype.ext rfl⟩
  obtain ⟨preS, sufS, hwS_sp, hpreS_val, hv_preS⟩ := hwS_split
  have hsp_v : ∃ p q : List ↥S, preS = p ++ v :: q ∧ v ∉ p := by
    clear hwS_sp hpreS_val
    induction preS with
    | nil => cases hv_preS
    | cons a tl ih =>
      by_cases hva : v = a
      · exact ⟨[], tl, by simp [hva], by simp⟩
      · obtain ⟨p, q, rfl, hvp⟩ := ih ((List.mem_cons.mp hv_preS).resolve_left hva)
        exact ⟨a :: p, q, rfl, by simp [hva, hvp]⟩
  obtain ⟨p, q, hpq, hvp⟩ := hsp_v
  have hwS_sp2 : wS = p ++ v :: (q ++ sufS) := by rw [hwS_sp, hpq]; simp [List.append_assoc]
  calc visitTime σS v
      ≤ walkLen (p ++ [v]) := visitTime_shortcutWalk_le_of_prefix hwS_hd hwS_sp2 hvp
    _ ≤ walkLen preS := by
        conv_rhs => rw [hpq, walkLen_append_cons]
        linarith [walkLen_nonneg (v :: q)]
    _ = walkLen preFilt := by rw [← hpreS_val, walkLen_map_subtype_val]
    _ ≤ walkLen preFull := walkLen_sublist_le List.filter_sublist
    _ = visitTime σ v.val := hpreFull_len

/-- Split a list of deadline indices into maximal contiguous clusters where consecutive deadlines
satisfy `dl r₂ ≤ G * dl r₁`. -/
private noncomputable def splitClusters {M : ℕ} (dl : Fin M → ℝ) (G : ℝ) :
    List (Fin M) → List (List (Fin M))
  | [] => []
  | [r] => [[r]]
  | r₁ :: r₂ :: rest =>
    match splitClusters dl G (r₂ :: rest) with
    | [] => [[r₁]]
    | c :: cs =>
      if dl r₂ ≤ G * dl r₁ then (r₁ :: c) :: cs else [r₁] :: c :: cs

private theorem splitClusters_spec {M : ℕ} (dl : Fin M → ℝ) (G : ℝ) :
    ∀ L : List (Fin M),
      (splitClusters dl G L).flatten = L ∧
      (∀ c ∈ splitClusters dl G L, c ≠ []) ∧
      (∀ c ∈ splitClusters dl G L, ∀ (i : ℕ) (hi : i + 1 < c.length),
        dl (c[i + 1]'hi) ≤ G * dl (c[i]'(by omega))) ∧
      (∀ (j : ℕ) (hj : j + 1 < (splitClusters dl G L).length),
        let c₁ := (splitClusters dl G L)[j]'(by omega)
        let c₂ := (splitClusters dl G L)[j + 1]'hj
        ∀ (h1 : c₁ ≠ []) (h2 : c₂ ≠ []), G * dl (c₁.getLast h1) < dl (c₂.head h2)) := by
  intro L
  induction L with
  | nil => simp [splitClusters]
  | cons r₁ rest ih =>
    cases rest with
    | nil =>
      refine ⟨by simp [splitClusters], by simp [splitClusters], ?_, ?_⟩
      · intro c hc i hi
        simp only [splitClusters, List.mem_singleton] at hc; subst hc; simp at hi
      · intro j hj; simp [splitClusters] at hj
    | cons r₂ tl =>
      obtain ⟨hflat, hne, hinner, houter⟩ := ih
      have hstep : ∀ (sc : List (List (Fin M))),
          sc.flatten = r₂ :: tl →
          (∀ c ∈ sc, c ≠ []) →
          (∀ c ∈ sc, ∀ (i : ℕ) (hi : i + 1 < c.length),
            dl (c[i + 1]'hi) ≤ G * dl (c[i]'(by omega))) →
          (∀ (j : ℕ) (hj : j + 1 < sc.length),
            let c₁ := sc[j]'(by omega)
            let c₂ := sc[j + 1]'hj
            ∀ (h1 : c₁ ≠ []) (h2 : c₂ ≠ []), G * dl (c₁.getLast h1) < dl (c₂.head h2)) →
          let res := match sc with
            | [] => [[r₁]]
            | c :: cs => if dl r₂ ≤ G * dl r₁ then (r₁ :: c) :: cs else [r₁] :: c :: cs
          res.flatten = r₁ :: r₂ :: tl ∧
          (∀ c ∈ res, c ≠ []) ∧
          (∀ c ∈ res, ∀ (i : ℕ) (hi : i + 1 < c.length),
            dl (c[i + 1]'hi) ≤ G * dl (c[i]'(by omega))) ∧
          (∀ (j : ℕ) (hj : j + 1 < res.length),
            let c₁ := res[j]'(by omega)
            let c₂ := res[j + 1]'hj
            ∀ (h1 : c₁ ≠ []) (h2 : c₂ ≠ []), G * dl (c₁.getLast h1) < dl (c₂.head h2)) := by
        intro sc hfl hn hi ho
        cases sc with
        | nil => simp at hfl
        | cons c cs =>
          have hc_ne : c ≠ [] := hn c List.mem_cons_self
          have hc_hd : c.head hc_ne = r₂ := by
            cases c with
            | nil => exact absurd rfl hc_ne
            | cons a ct =>
              simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hfl
              exact hfl.1
          dsimp only
          split_ifs with hratio
          · refine ⟨by simpa [List.flatten_cons] using hfl, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact List.cons_ne_nil _ _
              · exact hn x (List.mem_cons_of_mem c hmem)
            · intro x hx i hi'
              rcases List.mem_cons.mp hx with rfl | hmem
              · cases i with
                | zero =>
                  simp only [Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero]
                  have hc0 : c[0]'(by simp at hi'; omega) = r₂ := by
                    rw [← List.head_eq_getElem hc_ne]; exact hc_hd
                  rw [hc0]; exact hratio
                | succ i' =>
                  exact hi c List.mem_cons_self i' (by simp at hi'; omega)
              · exact hi x (List.mem_cons_of_mem c hmem) i hi'
            · intro j hj h1 h2
              cases j with
              | zero =>
                have hgl : (r₁ :: c).getLast (List.cons_ne_nil r₁ c) = c.getLast hc_ne :=
                  List.getLast_cons hc_ne
                have ho0 := ho 0 (by simpa using hj) hc_ne h2
                simpa [hgl] using ho0
              | succ j' =>
                exact ho (j' + 1) (by simpa using hj) h1 h2
          · push Not at hratio
            refine ⟨by simpa [List.flatten_cons] using hfl, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact List.cons_ne_nil _ _
              · exact hn x hmem
            · intro x hx i hi'
              rcases List.mem_cons.mp hx with rfl | hmem
              · simp at hi'
              · exact hi x hmem i hi'
            · intro j hj h1 h2
              cases j with
              | zero =>
                simpa [hc_hd] using hratio
              | succ j' =>
                exact ho j' (by simpa using hj) h1 h2
      exact hstep (splitClusters dl G (r₂ :: tl)) hflat hne hinner houter

/-- Helper: build the cluster sub-instance on `S = insert s (univ \ covered)` for cluster `c`. -/
private noncomputable def clusterSubInstance [DecidableEq V] {s : V} {M : ℕ}
    (inst : SegmentedTSPInstance V s M) (covered : Finset V) (hs_cov : s ∈ covered)
    (c : List (Fin M))
    (hcnt_mono : Monotone fun i : Fin c.length ↦ inst.counts c[i.val])
    (hdl_mono : Monotone fun i : Fin c.length ↦ inst.deadlines c[i.val]) :
    SegmentedTSPInstance ↥(insert s (Finset.univ \ covered))
      ⟨s, Finset.mem_insert_self s _⟩ c.length where
  counts i :=
    if inst.counts c[i.val] ≤ covered.card then 1
    else inst.counts c[i.val] - covered.card + 1
  deadlines i := inst.deadlines c[i.val]
  counts_mono i₁ i₂ hi := by
    have hm := hcnt_mono hi
    dsimp only at hm ⊢
    split_ifs <;> omega
  counts_le i := by
    have hle := inst.counts_le c[i.val]
    have hnot : s ∉ (Finset.univ \ covered : Finset V) := by simp [hs_cov]
    have hcardS : Fintype.card ↥(insert s (Finset.univ \ covered)) =
        Fintype.card V - covered.card + 1 := by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem hnot, Finset.card_sdiff,
        Finset.inter_univ, Finset.card_univ]
    have hcov_le : covered.card ≤ Fintype.card V := Finset.card_le_univ _
    split_ifs <;> omega
  deadlines_mono := hdl_mono
  deadlines_nonneg i := inst.deadlines_nonneg c[i.val]

/-- Sequential cluster solver recursion over bounded-ratio clusters `cs`. -/
private noncomputable def solveClustersAux [DecidableEq V] {s : V} {M : ℕ} {ε : ℝ}
    (solver : BoundedClusterSolver V s M ε) (inst : SegmentedTSPInstance V s M) :
    List (List (Fin M)) → (covered : Finset V) → s ∈ covered → Option (List (List V))
  | [], _, _ => some []
  | c :: cs, covered, hs_cov =>
    if hc_len : c.length ≤ M then
      if hc_ne : 0 < c.length then
        if hc_mono : (Monotone fun i : Fin c.length ↦ inst.counts c[i.val]) ∧
            (Monotone fun i : Fin c.length ↦ inst.deadlines c[i.val]) then
          let S : Finset V := insert s (Finset.univ \ covered)
          have hsS : s ∈ S := Finset.mem_insert_self s _
          let subInst := clusterSubInstance inst covered hs_cov c hc_mono.1 hc_mono.2
          match solver.solve S hsS c.length hc_len subInst with
          | none => none
          | some σ_c =>
            let last : Fin c.length := ⟨c.length - 1, by omega⟩
            let m_c := subInst.counts last
            let w_c : List V :=
              (routePrefixClosedWalk σ_c m_c (subInst.counts_le last)).map Subtype.val
            let covered' := covered ∪ w_c.toFinset
            have hs_cov' : s ∈ covered' := Finset.mem_union_left _ hs_cov
            match solveClustersAux solver inst cs covered' hs_cov' with
            | none => none
            | some restWs => some (w_c :: restWs)
        else none
      else none
    else none

private theorem solveClustersAux_complete [DecidableEq V] {s : V} {M : ℕ} {ε : ℝ}
    (solver : BoundedClusterSolver V s M ε) (inst : SegmentedTSPInstance V s M)
    (hfeas : inst.IsFeasible) :
    ∀ (cs : List (List (Fin M))) (covered : Finset V) (hs_cov : s ∈ covered),
      (∀ c ∈ cs, c.length ≤ M ∧ 0 < c.length ∧
        (Monotone fun i : Fin c.length ↦ inst.counts c[i.val]) ∧
        (Monotone fun i : Fin c.length ↦ inst.deadlines c[i.val]) ∧
        (∀ i : Fin c.length, 0 < inst.deadlines c[i.val]) ∧
        (∀ (i : Fin c.length) (hi : i.val + 1 < c.length),
          inst.deadlines (c[i.val + 1]'hi) ≤ gapFactor ε * inst.deadlines c[i.val])) →
      (solveClustersAux solver inst cs covered hs_cov).isSome := by
  obtain ⟨σ, hσ⟩ := hfeas
  have hσ_card := (satisfiesDeadlines_iff_card_le σ inst 1).mp hσ
  intro cs
  induction cs with
  | nil => intro _ _ _; simp [solveClustersAux]
  | cons c rest ih =>
    intro covered hs_cov hall
    obtain ⟨hc_len, hc_ne, hc_cm, hc_dm, hc_pos, hc_rat⟩ := hall c List.mem_cons_self
    unfold solveClustersAux
    simp only [hc_len, hc_ne, hc_cm, hc_dm, and_self, ↓reduceDIte]
    set S : Finset V := insert s (Finset.univ \ covered)
    have hsS : s ∈ S := Finset.mem_insert_self s _
    set subInst := clusterSubInstance inst covered hs_cov c hc_cm hc_dm
    have hsub_feas : subInst.IsFeasible := by
      obtain ⟨σS, hσS⟩ := exists_restricted_route σ S hsS
      refine ⟨σS, (satisfiesDeadlines_iff_card_le σS subInst 1).mpr fun i ↦ ?_⟩
      have hfilt_eq : (Finset.univ.filter fun v : ↥S ↦ visitTime σS v ≤ 1 * subInst.deadlines i) =
          Finset.univ.filter fun v : ↥S ↦ visitTime σS v ≤ inst.deadlines c[i.val] := by
        ext v; simp [subInst, clusterSubInstance]
      rw [hfilt_eq]
      dsimp only [subInst, clusterSubInstance]
      split_ifs with hle
      · have hs_mem : (⟨s, hsS⟩ : ↥S) ∈ Finset.univ.filter
            (fun v : ↥S ↦ visitTime σS v ≤ inst.deadlines c[i.val]) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [inst.deadlines_nonneg]⟩
        exact Finset.card_pos.mpr ⟨_, hs_mem⟩
      · push Not at hle
        set A : Finset V := Finset.univ.filter fun v : V ↦ visitTime σ v ≤ inst.deadlines c[i.val]
        have hA_card : inst.counts c[i.val] ≤ A.card := by
          have := hσ_card c[i.val]; rw [one_mul] at this; exact this
        have hsub : insert (⟨s, hsS⟩ : ↥S) ((A \ covered).attach.image fun ⟨x, hx⟩ ↦
            ⟨x, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩)⟩) ⊆
            Finset.univ.filter fun v : ↥S ↦ visitTime σS v ≤ inst.deadlines c[i.val] := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [inst.deadlines_nonneg]⟩
          · obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hv'
            have hxA : visitTime σ x ≤ inst.deadlines c[i.val] :=
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hσS _).trans hxA⟩
        have hs_not : (⟨s, hsS⟩ : ↥S) ∉ (A \ covered).attach.image (fun ⟨x, hx⟩ ↦
            (⟨x, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩)⟩ : ↥S)) := by
          intro hm
          obtain ⟨⟨x, hx⟩, _, hEq⟩ := Finset.mem_image.mp hm
          have hxs : x = s := congrArg Subtype.val hEq
          exact (Finset.mem_sdiff.mp hx).2 (hxs ▸ hs_cov)
        have hinj : Function.Injective (fun p : ↥(A \ covered) ↦
            (⟨p.1, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ p.1, (Finset.mem_sdiff.mp p.2).2⟩)⟩ : ↥S)) :=
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := (· ∈ S))) h)
        have hdiff_ge : A.card - covered.card ≤ (A \ covered).card := by
          rw [Finset.card_sdiff]
          have : (covered ∩ A).card ≤ covered.card := Finset.card_le_card Finset.inter_subset_left
          omega
        have hc1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hs_not, Finset.card_image_of_injective _ hinj,
          Finset.card_attach] at hc1
        omega
    have hsome := solver.complete S hsS c.length hc_len subInst hc_pos hc_rat hsub_feas
    cases hsol : solver.solve S hsS c.length hc_len subInst with
    | none => simp [hsol] at hsome
    | some σ_c =>
      let last : Fin c.length := ⟨c.length - 1, by omega⟩
      let m_c := subInst.counts last
      let w_c : List V := (routePrefixClosedWalk σ_c m_c (subInst.counts_le last)).map Subtype.val
      let covered' := covered ∪ w_c.toFinset
      have hs_cov' : s ∈ covered' := Finset.mem_union_left _ hs_cov
      have hih := ih covered' hs_cov' fun x hx ↦ hall x (List.mem_cons_of_mem c hx)
      cases hrec : solveClustersAux solver inst rest covered' hs_cov' with
      | none => simp [hrec] at hih
      | some restWs => dsimp only; rw [hrec]; rfl

private theorem solveClustersAux_sound [DecidableEq V] {s : V} {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    (solver : BoundedClusterSolver V s M ε) (inst : SegmentedTSPInstance V s M) :
    ∀ (cs : List (List (Fin M))) (covered : Finset V) (hs_cov : s ∈ covered)
      (prevWs : List (List V)) (Tprev : ℝ) (ws : List (List V)),
      (∀ u ∈ prevWs, u.head? = some s ∧ u.getLast? = some s) →
      (∀ v ∈ covered, v ∈ joinClosedWalks s prevWs) →
      (prevWs.map walkLen).sum ≤ 6 * Tprev →
      (0 ≤ Tprev) →
      (∀ (c0 : List (Fin M)) (hcs : cs ≠ []), cs.head hcs = c0 →
        ∀ h0 : c0 ≠ [], gapFactor ε * Tprev < inst.deadlines (c0.head h0)) →
      (∀ c ∈ cs, c.length ≤ M ∧ 0 < c.length ∧
        (Monotone fun i : Fin c.length ↦ inst.counts c[i.val]) ∧
        (Monotone fun i : Fin c.length ↦ inst.deadlines c[i.val]) ∧
        (∀ i : Fin c.length, 0 < inst.deadlines c[i.val]) ∧
        (∀ (i : Fin c.length) (hi : i.val + 1 < c.length),
          inst.deadlines (c[i.val + 1]'hi) ≤ gapFactor ε * inst.deadlines c[i.val])) →
      (∀ (j : ℕ) (hj : j + 1 < cs.length),
        let c₁ := cs[j]'(by omega)
        let c₂ := cs[j + 1]'hj
        ∀ (h1 : c₁ ≠ []) (h2 : c₂ ≠ []),
          gapFactor ε * inst.deadlines (c₁.getLast h1) < inst.deadlines (c₂.head h2)) →
      solveClustersAux solver inst cs covered hs_cov = some ws →
      (∀ u ∈ ws, u.head? = some s ∧ u.getLast? = some s) ∧
      (∀ c ∈ cs, ∀ r ∈ c, ∃ pre suf : List V,
        joinClosedWalks s (prevWs ++ ws) = pre ++ suf ∧
        inst.counts r ≤ pre.toFinset.card ∧
        walkLen pre ≤ (1 + ε) * inst.deadlines r) := by
  have hε₀_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hε₀_le1 : min ε 1 ≤ 1 := min_le_right ε 1
  have hε₀_le : min ε 1 ≤ ε := min_le_left ε 1
  have hG_gt2 : 2 < gapFactor ε := gapFactor_gt_two hε
  have h6G : 6 / gapFactor ε < min ε 1 / 2 := six_div_gapFactor_lt hε
  intro cs
  induction cs with
  | nil =>
    intro covered hs_cov prevWs Tprev ws _ _ _ _ _ _ _ hsol
    unfold solveClustersAux at hsol
    injection hsol with hws; subst hws
    exact ⟨by simp, by simp⟩
  | cons c rest ih =>
    intro covered hs_cov prevWs Tprev ws hprev_all hcov_in hprev_len hTprev_nn
      hgap_prev hall houter hsol
    obtain ⟨hc_len, hc_ne, hc_cm, hc_dm, hc_pos, hc_rat⟩ := hall c List.mem_cons_self
    unfold solveClustersAux at hsol
    simp only [hc_len, hc_ne, hc_cm, hc_dm, and_self, ↓reduceDIte] at hsol
    set S : Finset V := insert s (Finset.univ \ covered)
    have hsS : s ∈ S := Finset.mem_insert_self s _
    set subInst := clusterSubInstance inst covered hs_cov c hc_cm hc_dm
    cases hsolve : solver.solve S hsS c.length hc_len subInst with
    | none => rw [hsolve] at hsol; cases hsol
    | some σ_c =>
      rw [hsolve] at hsol
      dsimp only at hsol
      set last : Fin c.length := ⟨c.length - 1, by omega⟩
      set m_c := subInst.counts last
      have hm_c_leS : m_c ≤ Fintype.card ↥S := subInst.counts_le last
      set w_c : List V := (routePrefixClosedWalk σ_c m_c hm_c_leS).map Subtype.val
      set covered' := covered ∪ w_c.toFinset
      have hs_cov' : s ∈ covered' := Finset.mem_union_left _ hs_cov
      cases hrec : solveClustersAux solver inst rest covered' hs_cov' with
      | none => rw [hrec] at hsol; cases hsol
      | some restWs =>
        rw [hrec] at hsol
        injection hsol with hws_eq
        subst hws_eq
        have hsat_c : SatisfiesDeadlines σ_c subInst (1 + min ε 1 / 2) :=
          solver.sound S hsS c.length hc_len subInst σ_c hc_pos hc_rat hsolve
        have hm_c_pos : 0 < m_c := by dsimp [m_c, subInst, clusterSubInstance]; split_ifs <;> omega
        have hwc_sp := routePrefixClosedWalk_spec σ_c m_c hm_c_leS
        have hwc_hd : w_c.head? = some s := by
          dsimp only [w_c]; rw [List.head?_map, hwc_sp.1]; rfl
        have hwc_gl : w_c.getLast? = some s := by
          dsimp only [w_c]; rw [List.getLast?_map, hwc_sp.2.1]; rfl
        have hstep_last : stepTime σ_c ⟨m_c - 1, by omega⟩ ≤
            (1 + min ε 1 / 2) * inst.deadlines c[last.val] :=
          hsat_c last hm_c_pos
        have hwc_len : walkLen w_c ≤ 3 * inst.deadlines c[last.val] := by
          have h1 : walkLen w_c ≤ 2 * stepTime σ_c ⟨m_c - 1, by omega⟩ := by
            dsimp only [w_c]; rw [walkLen_map_subtype_val]; exact hwc_sp.2.2.1 hm_c_pos
          have hdl_nn : 0 ≤ inst.deadlines c[last.val] := inst.deadlines_nonneg _
          nlinarith
        have hgap_c0 : gapFactor ε * Tprev < inst.deadlines c[0] := by
          have hc_ne' : c ≠ [] := List.ne_nil_of_length_pos hc_ne
          have h1 := hgap_prev c (List.cons_ne_nil c rest) rfl hc_ne'
          rwa [List.head_eq_getElem] at h1
        have hprev_all' : ∀ u ∈ prevWs ++ [w_c], u.head? = some s ∧ u.getLast? = some s := by
          intro u hu
          rcases List.mem_append.mp hu with h1 | h2
          · exact hprev_all u h1
          · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hwc_hd, hwc_gl⟩
        have hcov_in' : ∀ v ∈ covered', v ∈ joinClosedWalks s (prevWs ++ [w_c]) := by
          intro v hv
          rcases Finset.mem_union.mp hv with h1 | h2
          · obtain ⟨suf, hsuf, _⟩ := walkLen_joinClosedWalks_take_prefix s prevWs [w_c]
              hprev_all (fun u hu ↦ by
                simp only [List.mem_singleton] at hu; subst hu; exact ⟨hwc_hd, hwc_gl⟩)
            exact hsuf ▸ List.mem_append_left suf (hcov_in v h1)
          · exact mem_joinClosedWalks_of_mem s (prevWs ++ [w_c]) hprev_all'
              (List.mem_append_right _ List.mem_cons_self) (List.mem_toFinset.mp h2)
        have hprev_len' : ((prevWs ++ [w_c]).map walkLen).sum ≤
            6 * inst.deadlines c[last.val] := by
          rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have hdl0_le : inst.deadlines c[0] ≤ inst.deadlines c[last.val] :=
            hc_dm (show (⟨0, hc_ne⟩ : Fin c.length) ≤ last from Fin.le_def.mpr (Nat.zero_le _))
          have hTprev_lt : 6 * Tprev < 3 * inst.deadlines c[last.val] := by
            have h1 : 2 * Tprev < inst.deadlines c[last.val] := by nlinarith
            linarith
          linarith
        have hgap_next : ∀ (c0 : List (Fin M)) (hcs : rest ≠ []), rest.head hcs = c0 →
            ∀ h0 : c0 ≠ [], gapFactor ε * inst.deadlines c[last.val] <
              inst.deadlines (c0.head h0) := by
          intro c0 hcs hhd h0
          have ho := houter 0 (by cases rest with | nil => exact absurd rfl hcs | cons _ _ => simp)
            (List.ne_nil_of_length_pos hc_ne) (by
              cases rest with
              | nil => exact absurd rfl hcs
              | cons c' _ => simp only [List.head_cons] at hhd; simpa [hhd] using h0)
          have hgl_c : c.getLast (List.ne_nil_of_length_pos hc_ne) = c[last.val] :=
            List.getLast_eq_getElem _
          cases rest with
          | nil => exact absurd rfl hcs
          | cons c' rest' =>
            simp only [List.head_cons] at hhd; subst c'
            simpa [hgl_c] using ho
        obtain ⟨hrest_all, hrest_sat⟩ := ih covered' hs_cov' (prevWs ++ [w_c])
          (inst.deadlines c[last.val]) restWs hprev_all' hcov_in' hprev_len'
          (inst.deadlines_nonneg _) hgap_next
          (fun x hx ↦ hall x (List.mem_cons_of_mem c hx))
          (fun j hj h1 h2 ↦ houter (j + 1) (by simpa using hj) h1 h2) hrec
        refine ⟨fun u hu ↦ ?_, fun x hx r hr ↦ ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hm
          · exact ⟨hwc_hd, hwc_gl⟩
          · exact hrest_all u hm
        · rcases List.mem_cons.mp hx with hxc | hmem_rest
          · subst x
            obtain ⟨i_nat, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hr
            set i : Fin c.length := ⟨i_nat, hi_lt⟩
            set d_i := subInst.counts i
            have hd_pos : 0 < d_i := by
              dsimp [d_i, subInst, clusterSubInstance]; split_ifs <;> omega
            have hd_le_mc : d_i ≤ m_c :=
              subInst.counts_mono (Fin.le_def.mpr (by dsimp [last, i]; omega))
            have hd_le_card : d_i ≤ Fintype.card ↥S := subInst.counts_le i
            obtain ⟨suf_c, hsuf_c⟩ := routePrefixClosedWalk_prefix_open σ_c hd_pos hd_le_mc hm_c_leS
            set open_i : List V := (routePrefixOpenWalk σ_c d_i hd_le_card).map Subtype.val
            have hopen_hd : open_i.head? = some s := by
              dsimp only [open_i]
              rw [List.head?_map, routePrefixOpenWalk_head σ_c hd_pos hd_le_card]; rfl
            have hwc_split : w_c = open_i ++ suf_c.map Subtype.val := by
              dsimp only [w_c, open_i]; rw [hsuf_c, List.map_append]
            obtain ⟨tail1, hjoin1, hlen1⟩ := exists_prefix_joinClosedWalks_append prevWs w_c open_i
              (suf_c.map Subtype.val) hprev_all ⟨hwc_hd, hwc_gl⟩ hopen_hd hwc_split
            obtain ⟨tail2, hjoin2, _⟩ := walkLen_joinClosedWalks_take_prefix s (prevWs ++ [w_c])
              restWs hprev_all' hrest_all
            have hjoin_full : joinClosedWalks s (prevWs ++ w_c :: restWs) =
                ((joinClosedWalks s prevWs).dropLast ++ open_i) ++ (tail1 ++ tail2) := by
              have hassoc : prevWs ++ w_c :: restWs = (prevWs ++ [w_c]) ++ restWs := by
                simp [List.append_assoc]
              rw [hassoc, hjoin2, hjoin1, List.append_assoc]
            refine ⟨(joinClosedWalks s prevWs).dropLast ++ open_i, tail1 ++ tail2, hjoin_full,
              ?_, ?_⟩
            · have hpre_cov : covered ∪ open_i.toFinset ⊆
                  ((joinClosedWalks s prevWs).dropLast ++ open_i).toFinset := by
                intro v hv
                rw [List.mem_toFinset]
                rcases Finset.mem_union.mp hv with hv_c | hv_o
                · have hv_j := hcov_in v hv_c
                  have hne_j : joinClosedWalks s prevWs ≠ [] := fun hnil ↦ by
                    have := joinClosedWalks_head s prevWs fun u hu ↦ (hprev_all u hu).1
                    rw [hnil] at this; simp at this
                  have hgl_j : (joinClosedWalks s prevWs).getLast hne_j = s := by
                    have := joinClosedWalks_getLast? s prevWs hprev_all
                    rw [List.getLast?_eq_some_getLast hne_j] at this
                    exact Option.some.inj this
                  have hsp_j : joinClosedWalks s prevWs =
                      (joinClosedWalks s prevWs).dropLast ++ [s] := by
                    have h := (List.dropLast_append_getLast hne_j).symm; rwa [hgl_j] at h
                  rw [hsp_j, List.mem_append, List.mem_singleton] at hv_j
                  rcases hv_j with hdl | rfl
                  · exact List.mem_append_left _ hdl
                  · exact List.mem_append_right _ (List.mem_of_mem_head? hopen_hd)
                · exact List.mem_append_right _ (List.mem_toFinset.mp hv_o)
              have hopen_toF : open_i.toFinset =
                  (routePrefixOpenWalk σ_c d_i hd_le_card).toFinset.image Subtype.val := by
                ext y; simp [open_i]
              have hopen_card : open_i.toFinset.card = d_i := by
                rw [hopen_toF, Finset.card_image_of_injective _ Subtype.val_injective,
                  routePrefixOpenWalk_card σ_c hd_le_card]
              have hs_in_open : s ∈ open_i.toFinset :=
                List.mem_toFinset.mpr (List.mem_of_mem_head? hopen_hd)
              have hdisj_co : Disjoint covered (open_i.toFinset.erase s) := by
                rw [Finset.disjoint_left]
                intro v hvc hvo
                obtain ⟨hne_s, hv_in⟩ := Finset.mem_erase.mp hvo
                obtain ⟨⟨y, hyS⟩, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv_in)
                rcases Finset.mem_insert.mp hyS with rfl | hy_diff
                · exact hne_s rfl
                · exact (Finset.mem_sdiff.mp hy_diff).2 hvc
              have hunion_eq : covered ∪ open_i.toFinset = covered ∪ (open_i.toFinset.erase s) := by
                ext v
                by_cases hvs : v = s
                · subst hvs; simp [hs_cov]
                · simp [hvs]
              have hcard_u : (covered ∪ open_i.toFinset).card = covered.card + (d_i - 1) := by
                rw [hunion_eq, Finset.card_union_of_disjoint hdisj_co,
                  Finset.card_erase_of_mem hs_in_open, hopen_card]
              have hcard_ge : inst.counts c[i.val] ≤ covered.card + (d_i - 1) := by
                dsimp only [d_i, subInst, clusterSubInstance]; split_ifs <;> omega
              exact hcard_ge.trans (hcard_u ▸ Finset.card_le_card hpre_cov)
            · rw [hlen1]
              have hopen_len : walkLen open_i ≤ (1 + min ε 1 / 2) * inst.deadlines c[i.val] := by
                dsimp only [open_i]
                rw [walkLen_map_subtype_val, routePrefixOpenWalk_walkLen σ_c hd_pos hd_le_card]
                exact hsat_c i hd_pos
              have hdl_le_i : inst.deadlines c[0] ≤ inst.deadlines c[i.val] :=
                hc_dm (show (⟨0, hc_ne⟩ : Fin c.length) ≤ i from Fin.le_def.mpr (Nat.zero_le _))
              have hprev_lt : 6 * Tprev < (min ε 1 / 2) * inst.deadlines c[i.val] := by
                have hG_pos : 0 < gapFactor ε := by linarith
                have hT_lt : Tprev < inst.deadlines c[i.val] / gapFactor ε :=
                  (lt_div_iff₀ hG_pos).mpr (by linarith)
                have h1 : 6 * Tprev < (6 / gapFactor ε) * inst.deadlines c[i.val] := by
                  rw [div_mul_eq_mul_div, mul_div_assoc]
                  exact mul_lt_mul_of_pos_left hT_lt (by norm_num : (0 : ℝ) < 6)
                have h2 := mul_lt_mul_of_pos_right h6G (hc_pos i)
                linarith
              have hdl_nn := inst.deadlines_nonneg c[i.val]
              nlinarith
          · obtain ⟨pre, suf, hsp, hcard, hlen⟩ := hrest_sat x hmem_rest r hr
            have hassoc : prevWs ++ w_c :: restWs = (prevWs ++ [w_c]) ++ restWs := by
              simp [List.append_assoc]
            exact ⟨pre, suf, hassoc ▸ hsp, hcard, hlen⟩

/-- **Gap-Decoupling Theorem**: On any finite `MetricSpace V`, any bounded-ratio cluster solver
lifts to a full unconditional `(1 + ε)`-approximate `SegmentedTSPSolver V s M (1 + ε)` for
arbitrary deadline ratios. -/
noncomputable def segmentedTSPSolver_of_clusterSolver [DecidableEq V] {s : V} {M : ℕ}
    {ε : ℝ} (hε : 0 < ε) (solver : BoundedClusterSolver V s M ε) :
    SegmentedTSPSolver V s M (1 + ε) where
  solve inst := by
    classical
    exact if hzero : ∃ r : Fin M, inst.deadlines r = 0 ∧ 1 < inst.counts r then
      none
    else
      let active : List (Fin M) :=
        (List.finRange M).filter fun r ↦ 0 < inst.deadlines r ∧ 1 < inst.counts r
      let clusters := splitClusters inst.deadlines (gapFactor ε) active
      match solveClustersAux solver inst clusters {s} (Finset.mem_singleton_self s) with
      | none => none
      | some ws =>
        if hall : ∀ u ∈ ws, u.head? = some s ∧ u.getLast? = some s then
          some (shortcutWalk (joinClosedWalks s ws)
            (joinClosedWalks_head s ws fun u hu ↦ (hall u hu).1))
        else none
  complete inst hfeas := by
    classical
    obtain ⟨σ, hσ⟩ := hfeas
    have hσ_card := (satisfiesDeadlines_iff_card_le σ inst 1).mp hσ
    have hno_zero : ¬∃ r : Fin M, inst.deadlines r = 0 ∧ 1 < inst.counts r := by
      rintro ⟨r, hdl0, hcnt1⟩
      have hsat_r := hσ_card r
      rw [one_mul, hdl0] at hsat_r
      have hsub : (Finset.univ.filter fun v : V ↦ visitTime σ v ≤ 0) ⊆ {s} := by
        intro v hv
        have hle : dist s v ≤ 0 := (dist_start_le_visitTime σ v).trans (Finset.mem_filter.mp hv).2
        exact Finset.mem_singleton.mpr (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm
      have hc := hsat_r.trans (Finset.card_le_card hsub)
      simp at hc; omega
    simp only [hno_zero, ↓reduceDIte]
    set active : List (Fin M) :=
      (List.finRange M).filter fun r ↦ 0 < inst.deadlines r ∧ 1 < inst.counts r
    set clusters := splitClusters inst.deadlines (gapFactor ε) active
    obtain ⟨hflat, hne, hinner, houter⟩ := splitClusters_spec inst.deadlines (gapFactor ε) active
    have hact_pw : active.Pairwise (· < ·) := (List.pairwise_lt_finRange M).filter _
    have hact_len : active.length ≤ M := (List.length_filter_le _ _).trans (by simp)
    have hcl_pw : ∀ c ∈ clusters, c.Pairwise (· < ·) := by
      have hfl_pw : clusters.flatten.Pairwise (· < ·) := hflat ▸ hact_pw
      have hgen : ∀ (L : List (List (Fin M))), L.flatten.Pairwise (· < ·) →
          ∀ c ∈ L, c.Pairwise (· < ·) := by
        intro L
        induction L with
        | nil => intro _ _ hc; cases hc
        | cons a tl ih =>
          intro hpw c hc
          rw [List.flatten_cons, List.pairwise_append] at hpw
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact hpw.1
          · exact ih hpw.2.1 c hmem
      exact hgen clusters hfl_pw
    have hall_cl : ∀ c ∈ clusters, c.length ≤ M ∧ 0 < c.length ∧
        (Monotone fun i : Fin c.length ↦ inst.counts c[i.val]) ∧
        (Monotone fun i : Fin c.length ↦ inst.deadlines c[i.val]) ∧
        (∀ i : Fin c.length, 0 < inst.deadlines c[i.val]) ∧
        (∀ (i : Fin c.length) (hi : i.val + 1 < c.length),
          inst.deadlines (c[i.val + 1]'hi) ≤ gapFactor ε * inst.deadlines c[i.val]) := by
      intro c hc
      have hc_sub : ∀ r ∈ c, r ∈ active := fun r hr ↦
        hflat ▸ List.mem_flatten.mpr ⟨c, hc, hr⟩
      have hc_len : c.length ≤ M := by
        have h1 : c.length ≤ clusters.flatten.length := by
          have hgen : ∀ (L : List (List (Fin M))), ∀ x ∈ L, x.length ≤ L.flatten.length := by
            intro L
            induction L with
            | nil => intro _ hx; cases hx
            | cons a tl ih =>
              intro x hx
              rw [List.flatten_cons, List.length_append]
              rcases List.mem_cons.mp hx with rfl | hmem
              · omega
              · have := ih x hmem; omega
          exact hgen clusters c hc
        rw [hflat] at h1; exact h1.trans hact_len
      have hc_mono_fin : Monotone fun i : Fin c.length ↦ c[i.val] := by
        intro i₁ i₂ hi
        rcases hi.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact ((List.pairwise_iff_getElem.mp (hcl_pw c hc)) i₁.val i₂.val i₁.isLt i₂.isLt hlt).le
      refine ⟨hc_len, List.length_pos_of_ne_nil (hne c hc),
        fun _ _ hi ↦ inst.counts_mono (hc_mono_fin hi),
        fun _ _ hi ↦ inst.deadlines_mono (hc_mono_fin hi),
        fun i ↦ (of_decide_eq_true (List.mem_filter.mp (hc_sub _ (List.getElem_mem i.isLt))).2).1,
        fun i hi ↦ hinner c hc i.val hi⟩
    have hsome := solveClustersAux_complete solver inst ⟨σ, hσ⟩ clusters {s}
      (Finset.mem_singleton_self s) hall_cl
    cases hsol : solveClustersAux solver inst clusters {s} (Finset.mem_singleton_self s) with
    | none => simp [hsol] at hsome
    | some ws =>
      have hs_in_nil : s ∈ joinClosedWalks s [] :=
        List.mem_of_mem_head? (joinClosedWalks_head s [] (by simp))
      have hsound := solveClustersAux_sound hε solver inst clusters {s}
        (Finset.mem_singleton_self s) [] 0 ws (by simp)
        (fun v hv ↦ by simp only [Finset.mem_singleton] at hv; subst hv; exact hs_in_nil)
        (by simp) le_rfl
        (fun c0 hcs hhd h0 ↦ by
          have hc0_mem : c0 ∈ clusters := hhd ▸ List.head_mem hcs
          have hpos := (hall_cl c0 hc0_mem).2.2.2.2.1 ⟨0, List.length_pos_of_ne_nil h0⟩
          rw [mul_zero, List.head_eq_getElem]; exact hpos)
        hall_cl houter hsol
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd hsound.1 h
  sound inst σOut hsol := by
    classical
    dsimp only at hsol
    split_ifs at hsol with hzero
    set active : List (Fin M) :=
      (List.finRange M).filter fun r ↦ 0 < inst.deadlines r ∧ 1 < inst.counts r
    set clusters := splitClusters inst.deadlines (gapFactor ε) active
    cases haux : solveClustersAux solver inst clusters {s} (Finset.mem_singleton_self s) with
    | none => rw [haux] at hsol; cases hsol
    | some ws =>
      rw [haux] at hsol
      dsimp only at hsol
      split_ifs at hsol with hall
      injection hsol with hσOut
      subst hσOut
      obtain ⟨hflat, hne, hinner, houter⟩ := splitClusters_spec inst.deadlines (gapFactor ε) active
      have hact_pw : active.Pairwise (· < ·) := (List.pairwise_lt_finRange M).filter _
      have hact_len : active.length ≤ M := (List.length_filter_le _ _).trans (by simp)
      have hcl_pw : ∀ c ∈ clusters, c.Pairwise (· < ·) := by
        have hfl_pw : clusters.flatten.Pairwise (· < ·) := hflat ▸ hact_pw
        have hgen : ∀ (L : List (List (Fin M))), L.flatten.Pairwise (· < ·) →
            ∀ c ∈ L, c.Pairwise (· < ·) := by
          intro L
          induction L with
          | nil => intro _ _ hc; cases hc
          | cons a tl ih =>
            intro hpw c hc
            rw [List.flatten_cons, List.pairwise_append] at hpw
            rcases List.mem_cons.mp hc with rfl | hmem
            · exact hpw.1
            · exact ih hpw.2.1 c hmem
        exact hgen clusters hfl_pw
      have hall_cl : ∀ c ∈ clusters, c.length ≤ M ∧ 0 < c.length ∧
          (Monotone fun i : Fin c.length ↦ inst.counts c[i.val]) ∧
          (Monotone fun i : Fin c.length ↦ inst.deadlines c[i.val]) ∧
          (∀ i : Fin c.length, 0 < inst.deadlines c[i.val]) ∧
          (∀ (i : Fin c.length) (hi : i.val + 1 < c.length),
            inst.deadlines (c[i.val + 1]'hi) ≤ gapFactor ε * inst.deadlines c[i.val]) := by
        intro c hc
        have hc_sub : ∀ r ∈ c, r ∈ active := fun r hr ↦
          hflat ▸ List.mem_flatten.mpr ⟨c, hc, hr⟩
        have hc_len : c.length ≤ M := by
          have h1 : c.length ≤ clusters.flatten.length := by
            have hgen : ∀ (L : List (List (Fin M))), ∀ x ∈ L, x.length ≤ L.flatten.length := by
              intro L
              induction L with
              | nil => intro _ hx; cases hx
              | cons a tl ih =>
                intro x hx
                rw [List.flatten_cons, List.length_append]
                rcases List.mem_cons.mp hx with rfl | hmem
                · omega
                · have := ih x hmem; omega
            exact hgen clusters c hc
          rw [hflat] at h1; exact h1.trans hact_len
        have hc_mono_fin : Monotone fun i : Fin c.length ↦ c[i.val] := by
          intro i₁ i₂ hi
          rcases hi.eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact ((List.pairwise_iff_getElem.mp (hcl_pw c hc))
              i₁.val i₂.val i₁.isLt i₂.isLt hlt).le
        refine ⟨hc_len, List.length_pos_of_ne_nil (hne c hc),
          fun _ _ hi ↦ inst.counts_mono (hc_mono_fin hi),
          fun _ _ hi ↦ inst.deadlines_mono (hc_mono_fin hi),
          fun i ↦ (of_decide_eq_true (List.mem_filter.mp (hc_sub _ (List.getElem_mem i.isLt))).2).1,
          fun i hi ↦ hinner c hc i.val hi⟩
      have hs_in_nil : s ∈ joinClosedWalks s [] :=
        List.mem_of_mem_head? (joinClosedWalks_head s [] (by simp))
      have hsound := solveClustersAux_sound hε solver inst clusters {s}
        (Finset.mem_singleton_self s) [] 0 ws (by simp)
        (fun v hv ↦ by simp only [Finset.mem_singleton] at hv; subst hv; exact hs_in_nil)
        (by simp) le_rfl
        (fun c0 hcs hhd h0 ↦ by
          have hc0_mem : c0 ∈ clusters := hhd ▸ List.head_mem hcs
          have hpos := (hall_cl c0 hc0_mem).2.2.2.2.1 ⟨0, List.length_pos_of_ne_nil h0⟩
          rw [mul_zero, List.head_eq_getElem]; exact hpos)
        hall_cl houter haux
      intro r hr_pos
      by_cases hcnt1 : inst.counts r ≤ 1
      · have h1 : inst.counts r - 1 = 0 := by omega
        have hfin : (⟨inst.counts r - 1, by have := inst.counts_le r; omega⟩ :
            Fin (Fintype.card V)) = ⟨0, Fintype.card_pos_iff.mpr ⟨s⟩⟩ := Fin.ext h1
        rw [hfin, stepTime_zero]
        exact mul_nonneg (by linarith) (inst.deadlines_nonneg r)
      · push Not at hcnt1
        have hdl_pos : 0 < inst.deadlines r := by
          rcases (inst.deadlines_nonneg r).eq_or_lt with h0 | hpos
          · exact absurd ⟨r, h0.symm, hcnt1⟩ hzero
          · exact hpos
        have hr_act : r ∈ active := List.mem_filter.mpr
          ⟨List.mem_finRange r, decide_eq_true ⟨hdl_pos, hcnt1⟩⟩
        obtain ⟨c, hc_mem, hr_c⟩ := List.mem_flatten.mp (hflat.symm ▸ hr_act)
        obtain ⟨pre, suf, hsp, hcard, hlen⟩ := hsound.2 c hc_mem r hr_c
        rw [List.nil_append] at hsp
        exact (stepTime_shortcutWalk_le_of_prefix_card
          (joinClosedWalks_head s ws fun u hu ↦ (hall u hu).1) hsp hcard
          ⟨inst.counts r - 1, lt_of_lt_of_le (Nat.sub_lt hr_pos Nat.zero_lt_one) (inst.counts_le r)⟩
          (by dsimp; omega)).trans hlen

end GapDecouplingBody

/-! ### 2-Adic Shifted-Quadtree Arithmetic (`main.tex:507-510`) -/

section ShiftedQuadtreeArithmetic

/-- Level `ℓ ∈ {1, ..., D}` of a half-integer dissection line `u - 1/2` in a depth-`D` quadtree:
the smallest `ℓ ∈ {1, ..., D}` such that `2^(D - ℓ) ∣ u`. -/
def lineLevel (D u : ℕ) : ℕ :=
  if h : ((Finset.Icc 1 D).filter fun ℓ ↦ 2 ^ (D - ℓ) ∣ u).Nonempty then
    ((Finset.Icc 1 D).filter fun ℓ ↦ 2 ^ (D - ℓ) ∣ u).min' h
  else D

theorem lineLevel_bounds {D : ℕ} (hD : 1 ≤ D) (u : ℕ) :
    1 ≤ lineLevel D u ∧ lineLevel D u ≤ D := by
  unfold lineLevel
  have hne : ((Finset.Icc 1 D).filter fun ℓ ↦ 2 ^ (D - ℓ) ∣ u).Nonempty :=
    ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hD, le_rfl⟩, by simp⟩⟩
  split_ifs
  exact Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

theorem lineLevel_le_iff {D : ℕ} (hD : 1 ≤ D) {u ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓD : ℓ ≤ D) :
    lineLevel D u ≤ ℓ ↔ 2 ^ (D - ℓ) ∣ u := by
  unfold lineLevel
  have hne : ((Finset.Icc 1 D).filter fun t ↦ 2 ^ (D - t) ∣ u).Nonempty :=
    ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hD, le_rfl⟩, by simp⟩⟩
  split_ifs
  constructor
  · intro hle
    have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    exact (Nat.pow_dvd_pow 2 (by omega)).trans hmem.2
  · intro hdvd
    exact Finset.min'_le _ ℓ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ1, hℓD⟩, hdvd⟩)

/-- Exact divisibility count across all `2^(D - 1)` integer shifts `a ∈ Fin (2^(D - 1))`:
for any `m ≤ D - 1` and `k : ℕ`, exactly `2^(D - 1 - m)` shifts satisfy `2^m ∣ k + a + 1`. -/
theorem card_shift_dvd_eq {D m : ℕ} (hm : m ≤ D - 1) (k : ℕ) :
    (Finset.univ.filter fun a : Fin (2 ^ (D - 1)) ↦ 2 ^ m ∣ k + a.val + 1).card =
      2 ^ (D - 1 - m) := by
  have hpow : 2 ^ (D - 1 - m) * 2 ^ m = 2 ^ (D - 1) := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  let r₀ : ℕ := (2 ^ m - (k + 1) % 2 ^ m) % 2 ^ m
  have hr₀_lt : r₀ < 2 ^ m := Nat.mod_lt _ h2m_pos
  have hr₀_dvd : 2 ^ m ∣ k + r₀ + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h1 : (k + r₀ + 1) % 2 ^ m = ((k + 1) % 2 ^ m + r₀) % 2 ^ m := by
      rw [show k + r₀ + 1 = (k + 1) + r₀ by omega, Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl,
        ← Nat.add_mod]
    rw [h1]
    by_cases h0 : (k + 1) % 2 ^ m = 0
    · simp [r₀, h0]
    · have hlt : (k + 1) % 2 ^ m < 2 ^ m := Nat.mod_lt _ h2m_pos
      have hr : r₀ = 2 ^ m - (k + 1) % 2 ^ m := Nat.mod_eq_of_lt (by omega)
      rw [hr, Nat.add_sub_of_le hlt.le, Nat.mod_self]
  let f : Fin (2 ^ (D - 1 - m)) → Fin (2 ^ (D - 1)) := fun q ↦
    ⟨q.val * 2 ^ m + r₀, by
      have hq : q.val + 1 ≤ 2 ^ (D - 1 - m) := q.isLt
      have hmul : (q.val + 1) * 2 ^ m ≤ 2 ^ (D - 1) := by
        rw [← hpow]; exact Nat.mul_le_mul_right _ hq
      nlinarith⟩
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hEq
    have hv := congrArg Fin.val hEq
    dsimp only [f] at hv
    have : q₁.val * 2 ^ m = q₂.val * 2 ^ m := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right h2m_pos this)
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun a : Fin (2 ^ (D - 1)) ↦ 2 ^ m ∣ k + a.val + 1) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨q, rfl⟩
      dsimp only [f]
      rw [show k + (q.val * 2 ^ m + r₀) + 1 = (k + r₀ + 1) + q.val * 2 ^ m by omega]
      exact dvd_add hr₀_dvd (dvd_mul_left _ _)
    · intro hdvd
      have hq_lt : a.val / 2 ^ m < 2 ^ (D - 1 - m) := by
        rw [Nat.div_lt_iff_lt_mul h2m_pos, hpow]; exact a.isLt
      have hrem : a.val % 2 ^ m = r₀ := by
        have hd1 : 2 ^ m ∣ k + a.val % 2 ^ m + 1 := by
          have hdiv := Nat.div_add_mod a.val (2 ^ m)
          have h2 : k + a.val + 1 = (k + a.val % 2 ^ m + 1) + (a.val / 2 ^ m) * 2 ^ m := by
            linarith
          rw [h2] at hdvd
          exact (Nat.dvd_add_left (dvd_mul_left _ _)).mp hdvd
        have hlt_a : a.val % 2 ^ m < 2 ^ m := Nat.mod_lt _ h2m_pos
        rw [Nat.dvd_iff_mod_eq_zero] at hd1 hr₀_dvd
        have hmod : ((k + 1) % 2 ^ m + a.val % 2 ^ m) % 2 ^ m = 0 := by
          simpa [Nat.add_mod, show k + a.val % 2 ^ m + 1 = (k + 1) + a.val % 2 ^ m by omega]
            using hd1
        have hlt_k : (k + 1) % 2 ^ m < 2 ^ m := Nat.mod_lt _ h2m_pos
        by_cases hk0 : (k + 1) % 2 ^ m = 0
        · simp only [hk0, zero_add] at hmod
          rw [Nat.mod_eq_of_lt hlt_a] at hmod
          simp [r₀, hk0, hmod]
        · have hsum_eq : (k + 1) % 2 ^ m + a.val % 2 ^ m = 2 ^ m := by
            have hlt2 : (k + 1) % 2 ^ m + a.val % 2 ^ m < 2 * 2 ^ m := by omega
            have hge1 : 0 < (k + 1) % 2 ^ m + a.val % 2 ^ m := by omega
            obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hmod
            have hc1 : c = 1 := by nlinarith
            rw [hc1, mul_one] at hc; exact hc
          have hr : r₀ = 2 ^ m - (k + 1) % 2 ^ m := Nat.mod_eq_of_lt (by omega)
          omega
      refine ⟨⟨a.val / 2 ^ m, hq_lt⟩, Fin.ext ?_⟩
      dsimp only [f]
      have hdiv := Nat.div_add_mod a.val (2 ^ m)
      rw [hrem] at hdiv
      linarith
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- **Exact Arora Patching-Weight Cancellation**: Averaged over all `2^(D - 1)` shifts `a`,
`∑ a, 1_{lineLevel D (k + a + 1) ≤ ℓ} * 2^(D - ℓ) = 2^(D - 1)` for every `1 ≤ ℓ ≤ D`. -/
theorem sum_shift_patching_weight {D ℓ : ℕ} (hD : 1 ≤ D) (hℓ1 : 1 ≤ ℓ) (hℓD : ℓ ≤ D) (k : ℕ) :
    ∑ a : Fin (2 ^ (D - 1)),
      (if lineLevel D (k + a.val + 1) ≤ ℓ then ((2 ^ (D - ℓ) : ℕ) : ℝ) else 0) =
      ((2 ^ (D - 1) : ℕ) : ℝ) := by
  have hconv : ∀ a : Fin (2 ^ (D - 1)),
      (if lineLevel D (k + a.val + 1) ≤ ℓ then ((2 ^ (D - ℓ) : ℕ) : ℝ) else 0) =
      (if 2 ^ (D - ℓ) ∣ k + a.val + 1 then ((2 ^ (D - ℓ) : ℕ) : ℝ) else 0) := fun a ↦ by
    simp only [lineLevel_le_iff hD hℓ1 hℓD]
  simp_rw [hconv, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [card_shift_dvd_eq (by omega) k]
  exact_mod_cast (show 2 ^ (D - 1 - (D - ℓ)) * 2 ^ (D - ℓ) = 2 ^ (D - 1) by
    rw [← pow_add, Nat.sub_add_cancel (by omega)])

/-- **Arora Portal-Spacing Averaging Bound**:
`∑ a : Fin (2^(D - 1)), 2^(D - lineLevel D (k + a + 1)) ≤ D * 2^(D - 1)`. -/
theorem sum_shift_portal_spacing_le {D : ℕ} (hD : 1 ≤ D) (k : ℕ) :
    ∑ a : Fin (2 ^ (D - 1)), ((2 ^ (D - lineLevel D (k + a.val + 1)) : ℕ) : ℝ) ≤
      (D : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ) := by
  have hpoint : ∀ a : Fin (2 ^ (D - 1)),
      ((2 ^ (D - lineLevel D (k + a.val + 1)) : ℕ) : ℝ) ≤
      ∑ ℓ ∈ Finset.Icc 1 D,
        if lineLevel D (k + a.val + 1) ≤ ℓ then ((2 ^ (D - ℓ) : ℕ) : ℝ) else 0 := by
    intro a
    set ℓ₀ := lineLevel D (k + a.val + 1)
    have hbd := lineLevel_bounds hD (k + a.val + 1)
    have hle := Finset.single_le_sum
      (f := fun ℓ ↦ if ℓ₀ ≤ ℓ then ((2 ^ (D - ℓ) : ℕ) : ℝ) else 0)
      (fun ℓ _ ↦ by split_ifs <;> positivity)
      (Finset.mem_Icc.mpr hbd)
    simpa only [ℓ₀, le_refl, ↓reduceIte] using hle
  calc ∑ a : Fin (2 ^ (D - 1)), ((2 ^ (D - lineLevel D (k + a.val + 1)) : ℕ) : ℝ)
      ≤ ∑ a : Fin (2 ^ (D - 1)), ∑ ℓ ∈ Finset.Icc 1 D,
          if lineLevel D (k + a.val + 1) ≤ ℓ then ((2 ^ (D - ℓ) : ℕ) : ℝ) else 0 :=
        Finset.sum_le_sum fun a _ ↦ hpoint a
    _ = ∑ ℓ ∈ Finset.Icc 1 D, ∑ a : Fin (2 ^ (D - 1)),
          if lineLevel D (k + a.val + 1) ≤ ℓ then ((2 ^ (D - ℓ) : ℕ) : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ _ℓ ∈ Finset.Icc 1 D, ((2 ^ (D - 1) : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun ℓ hℓ ↦
          sum_shift_patching_weight hD (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2 k
    _ = (D : ℝ) * ((2 ^ (D - 1) : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        norm_cast

end ShiftedQuadtreeArithmetic

/-! ### Walk Gluing (`GluesTo`) -/

section WalkGluing

/-- A walk `w : List X` matches endpoint pair `e = (a, b)` when `w` starts at `a` and ends at
`b`. -/
@[expose] def WalkMatches {X : Type*} (w : List X) (e : X × X) : Prop :=
  w.head? = some e.1 ∧ w.getLast? = some e.2

theorem walkMatches_of_endpoints {X : Type*} {w : List X} {e : X × X}
    (h1 : w.head? = some e.1) (h2 : w.getLast? = some e.2) : WalkMatches w e :=
  ⟨h1, h2⟩

/-- Inductive relation `GluesTo L M` stating that endpoint-pair multiset `M` can be obtained from
`L` by reversing walks, permuting walks, and concatenating endpoint-matching walks. -/
inductive GluesTo {X : Type*} : List (X × X) → List (X × X) → Prop
  | refl (L : List (X × X)) : GluesTo L L
  | swap (a b : X) (L : List (X × X)) : GluesTo ((a, b) :: L) ((b, a) :: L)
  | concat (a b c : X) (L : List (X × X)) : GluesTo ((a, b) :: (b, c) :: L) ((a, c) :: L)
  | perm {L₁ L₂ : List (X × X)} : L₁.Perm L₂ → GluesTo L₁ L₂
  | trans {L₁ L₂ L₃ : List (X × X)} : GluesTo L₁ L₂ → GluesTo L₂ L₃ → GluesTo L₁ L₃

/-- **Soundness of `GluesTo`**: any realization of endpoint-pair list `L` by walks `ws` can be
glued into a realization `ws'` of `M` preserving total length and every visited vertex. -/
theorem gluesTo_sound {X : Type*} [PseudoMetricSpace X] {L M : List (X × X)}
    (hG : GluesTo L M) :
    ∀ (ws : List (List X)) (hlen : ws.length = L.length),
      (∀ (i : ℕ) (hi : i < L.length), WalkMatches (ws[i]'(by omega)) (L[i]'hi)) →
      ∃ (ws' : List (List X)) (hlen' : ws'.length = M.length),
        (∀ (i : ℕ) (hi : i < M.length), WalkMatches (ws'[i]'(by omega)) (M[i]'hi)) ∧
        (ws'.map walkLen).sum = (ws.map walkLen).sum ∧
        (∀ x : X, (∃ w ∈ ws, x ∈ w) → ∃ w' ∈ ws', x ∈ w') := by
  induction hG with
  | refl L =>
    intro ws hlen hmat
    exact ⟨ws, hlen, hmat, rfl, fun _ h ↦ h⟩
  | swap a b L =>
    intro ws hlen hmat
    cases ws with
    | nil => simp at hlen
    | cons w rest =>
      have hw := hmat 0 (Nat.zero_lt_succ _)
      simp only [WalkMatches, List.getElem_cons_zero] at hw
      refine ⟨w.reverse :: rest, by simpa using hlen, fun i hi ↦ ?_, ?_, ?_⟩
      · cases i with
        | zero =>
          simp only [WalkMatches, List.getElem_cons_zero, List.head?_reverse, List.getLast?_reverse]
          exact ⟨hw.2, hw.1⟩
        | succ i' =>
          exact hmat (i' + 1) (by simpa using hi)
      · simp [walkLen_reverse]
      · rintro x ⟨u, hu, hxu⟩
        rcases List.mem_cons.mp hu with huw | hmem
        · subst u; exact ⟨w.reverse, List.mem_cons_self, List.mem_reverse.mpr hxu⟩
        · exact ⟨u, List.mem_cons_of_mem _ hmem, hxu⟩
  | concat a b c L =>
    intro ws hlen hmat
    cases ws with
    | nil => simp at hlen
    | cons w₁ tl =>
      cases tl with
      | nil => simp at hlen
      | cons w₂ rest =>
        have hw₁ := hmat 0 (by simp)
        have hw₂ := hmat 1 (by simp)
        simp only [WalkMatches, List.getElem_cons_zero, List.getElem_cons_succ] at hw₁ hw₂
        have hne1 : w₁ ≠ [] := fun h ↦ by rw [h] at hw₁; simp at hw₁
        have hne2 : w₂ ≠ [] := fun h ↦ by rw [h] at hw₂; simp at hw₂
        have hgl1 : w₁.getLast hne1 = b := by
          rw [List.getLast?_eq_some_getLast hne1] at hw₁; exact Option.some.inj hw₁.2
        have hsp1 : w₁ = w₁.dropLast ++ [b] := by
          have h := (List.dropLast_append_getLast hne1).symm; rwa [hgl1] at h
        let w12 := w₁.dropLast ++ w₂
        have hw12_hd : w12.head? = some a := by
          cases hdl : w₁.dropLast with
          | nil =>
            rw [hdl, List.nil_append] at hsp1
            have hab : a = b := by rw [hsp1] at hw₁; simpa using hw₁.1.symm
            subst hab; simpa [w12, hdl] using hw₂.1
          | cons p pt =>
            have hpa : p = a := by rw [hsp1, hdl] at hw₁; simpa using hw₁.1
            subst hpa; simp [w12, hdl]
        have hw12_gl : w12.getLast? = some c := by
          dsimp only [w12]; rw [List.getLast?_append_of_ne_nil _ hne2]; exact hw₂.2
        refine ⟨w12 :: rest, by simp at hlen ⊢; omega, fun i hi ↦ ?_, ?_, ?_⟩
        · cases i with
          | zero => exact ⟨hw12_hd, hw12_gl⟩
          | succ i' => exact hmat (i' + 2) (by simp at hi ⊢; omega)
        · simp only [List.map_cons, List.sum_cons, w12, walkLen_dropLast_append hw₁.2 hw₂.1,
            add_assoc]
        · rintro x ⟨u, hu, hxu⟩
          rcases List.mem_cons.mp hu with hu1 | hmem
          · subst u
            refine ⟨w12, List.mem_cons_self, ?_⟩
            rw [hsp1, List.mem_append, List.mem_singleton] at hxu
            rcases hxu with hx1 | rfl
            · exact List.mem_append_left _ hx1
            · exact List.mem_append_right _ (List.mem_of_mem_head? hw₂.1)
          · rcases List.mem_cons.mp hmem with hu2 | hmem2
            · subst u; exact ⟨w12, List.mem_cons_self, List.mem_append_right _ hxu⟩
            · exact ⟨u, List.mem_cons_of_mem _ hmem2, hxu⟩
  | perm hperm =>
    induction hperm with
    | nil => intro ws hlen hmat; exact ⟨ws, hlen, hmat, rfl, fun _ h ↦ h⟩
    | cons e _ ih =>
      intro ws hlen hmat
      cases ws with
      | nil => simp at hlen
      | cons w rest =>
        obtain ⟨rest', hr_len, hr_mat, hr_sum, hr_cov⟩ :=
          ih rest (by simpa using hlen) (fun i hi ↦ hmat (i + 1) (by simpa using hi))
        refine ⟨w :: rest', by simpa using hr_len, fun i hi ↦ ?_, by simp [hr_sum], ?_⟩
        · cases i with
          | zero => exact hmat 0 (Nat.zero_lt_succ _)
          | succ i' =>
            simp only [List.getElem_cons_succ]
            exact hr_mat i' (by simpa using hi)
        · rintro x ⟨u, hu, hxu⟩
          rcases List.mem_cons.mp hu with huw | hm
          · subst u; exact ⟨w, List.mem_cons_self, hxu⟩
          · obtain ⟨w', hw', hxw'⟩ := hr_cov x ⟨u, hm, hxu⟩
            exact ⟨w', List.mem_cons_of_mem _ hw', hxw'⟩
    | swap e₁ e₂ L =>
      intro ws hlen hmat
      cases ws with
      | nil => simp at hlen
      | cons w₁ tl =>
        cases tl with
        | nil => simp at hlen
        | cons w₂ rest =>
          refine ⟨w₂ :: w₁ :: rest, by simpa using hlen, fun i hi ↦ ?_,
            by simp [add_left_comm], ?_⟩
          · cases i with
            | zero => exact hmat 1 (by simp)
            | succ i' =>
              cases i' with
              | zero => exact hmat 0 (by simp)
              | succ i'' => exact hmat (i'' + 2) (by simpa using hi)
          · rintro x ⟨u, hu, hxu⟩
            rcases List.mem_cons.mp hu with hu1 | h1
            · subst u; exact ⟨w₁, List.mem_cons_of_mem _ List.mem_cons_self, hxu⟩
            · rcases List.mem_cons.mp h1 with hu2 | h2
              · subst u; exact ⟨w₂, List.mem_cons_self, hxu⟩
              · exact ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2), hxu⟩
    | trans _ _ ih1 ih2 =>
      intro ws hlen hmat
      obtain ⟨ws1, h1len, h1mat, h1sum, h1cov⟩ := ih1 ws hlen hmat
      obtain ⟨ws2, h2len, h2mat, h2sum, h2cov⟩ := ih2 ws1 h1len h1mat
      exact ⟨ws2, h2len, h2mat, h2sum.trans h1sum, fun x hx ↦ h2cov x (h1cov x hx)⟩
  | trans _ _ ih1 ih2 =>
    intro ws hlen hmat
    obtain ⟨ws1, h1len, h1mat, h1sum, h1cov⟩ := ih1 ws hlen hmat
    obtain ⟨ws2, h2len, h2mat, h2sum, h2cov⟩ := ih2 ws1 h1len h1mat
    exact ⟨ws2, h2len, h2mat, h2sum.trans h1sum, fun x hx ↦ h2cov x (h1cov x hx)⟩

theorem gluesTo_append_right {X : Type*} {L₁ M₁ : List (X × X)} (L₂ : List (X × X))
    (h : GluesTo L₁ M₁) : GluesTo (L₁ ++ L₂) (M₁ ++ L₂) := by
  induction h with
  | refl L => exact GluesTo.refl _
  | swap a b L => exact GluesTo.swap a b (L ++ L₂)
  | concat a b c L => exact GluesTo.concat a b c (L ++ L₂)
  | perm hp => exact GluesTo.perm (hp.append_right L₂)
  | trans _ _ ih1 ih2 => exact GluesTo.trans ih1 ih2

theorem gluesTo_append {X : Type*} {L₁ M₁ L₂ M₂ : List (X × X)}
    (h1 : GluesTo L₁ M₁) (h2 : GluesTo L₂ M₂) : GluesTo (L₁ ++ L₂) (M₁ ++ M₂) :=
  GluesTo.trans (gluesTo_append_right L₂ h1)
    (GluesTo.trans (GluesTo.perm List.perm_append_comm)
      (GluesTo.trans (gluesTo_append_right M₁ h2) (GluesTo.perm List.perm_append_comm)))

/-- Any nonempty chain of matching pairs `[(p₀, p₁), (p₁, p₂), ..., (p_{k-1}, p_k)]` glues to
`[(p₀, p_k)]`. -/
theorem gluesTo_chain {X : Type*} :
    ∀ (L : List (X × X)) (a b : X) (hne : L ≠ []),
      (L.head hne).1 = a →
      (L.getLast hne).2 = b →
      (∀ (i : ℕ) (hi : i + 1 < L.length), (L[i]'(by omega)).2 = (L[i + 1]'hi).1) →
      GluesTo L [(a, b)] := by
  intro L
  induction L with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons p tl ih =>
    intro a b _ hhd hgl hch
    cases tl with
    | nil =>
      rcases p with ⟨x, y⟩
      simp only [List.head_cons, List.getLast_singleton] at hhd hgl
      subst hhd; subst hgl; exact GluesTo.refl _
    | cons q tl' =>
      rcases p with ⟨x, y⟩
      rcases q with ⟨y', z⟩
      simp only [List.head_cons] at hhd
      have hy : y = y' := by simpa using hch 0 (by simp)
      subst x; subst hy
      have hgl' : ((y, z) :: tl').getLast (List.cons_ne_nil _ _) =
          ((a, y) :: (y, z) :: tl').getLast (List.cons_ne_nil _ _) := rfl
      have hih := ih y b (List.cons_ne_nil _ _) rfl (hgl' ▸ hgl)
        (fun i hi ↦ hch (i + 1) (by simpa using hi))
      have hstep : GluesTo ((a, y) :: (y, z) :: tl') [(a, y), (y, b)] := by
        have h1 := gluesTo_append (GluesTo.refl [(a, y)]) hih
        simpa using h1
      exact GluesTo.trans hstep (GluesTo.concat a y b [])

end WalkGluing

end Papers.arxiv_2107_10454

end

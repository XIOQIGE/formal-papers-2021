module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Message Delivery in the Plane by Robots with Different
   Speeds", arXiv:2109.12185, https://arxiv.org/abs/2109.12185. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12185.GridRounding

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offline `√2`-Approximation Algorithm on a Finite Grid

Formalization of the finite-grid dynamic program, Phase 1 + Phase 2 trajectory gluing, and
Theorem 3.1 (`\label{thm:grid}`, `main.tex:1019-1070`) of
*Message Delivery in the Plane by Robots with Different Speeds* (`arXiv:2109.12185`).

## Main definitions

* `GridBox`: a finite axis-aligned bounding box `[xmin, xmax] × [ymin, ymax]` of integer grid
  coordinates with vertex set `GridBox.vertices` and 1-Lipschitz clamping `GridBox.clamp`.
* `gridDP`: explicit speed-ordered multi-source shortest-path dynamic program computing the exact
  optimal grid delivery time on a finite bounding box (following Carvalho et al., 2019).

## Main results

* `gridDP_eq_optGrid`: exact optimality and schedule achievability of the finite-grid DP.
* `exists_phase1_phase2_schedule`: gluing of Phase 1 grid alignment with Phase 2 delivery.
* `thm_grid_aligned`: grid-aligned special case (`I.source 1 = I.dest 1`, `∀ i, 1 ≤ I.speed i`)
  with explicit grid spacing `ε ≤ ε' / (2 * n)` and `gridDP` realization.
* `thm_grid` (Theorem 3.1, `\label{thm:grid}`, `main.tex:1019-1024`): completely general WLOG-free
  delivery-time guarantee — for every `I : Instance n` with at least one positive-speed robot and
  any `ε' > 0`, Algorithm 3 (applied in the rotated and speed-normalized frame) produces a valid
  Euclidean delivery schedule of time at most `√2 * optEucl I + ε'`.
* `thm_grid_complexity`: the `2n`-round Dijkstra complexity bound
  `O(n³ (Δ / ε')² log (n Δ / ε'))` (`main.tex:1021, 1068`).
-/

public section

namespace Papers.arxiv_2109_12185

/-! ### Section 1: Finite-Grid Bounding Box and Speed-Ordered Optimal DP Algorithm -/

/-- A finite axis-aligned grid box `[xmin, xmax] × [ymin, ymax]` of integer grid coordinates. -/
structure GridBox where
  /-- Minimum `x` grid index. -/
  xmin : ℤ
  /-- Maximum `x` grid index. -/
  xmax : ℤ
  /-- Minimum `y` grid index. -/
  ymin : ℤ
  /-- Maximum `y` grid index. -/
  ymax : ℤ
  /-- Nonempty `x`-range. -/
  hx : xmin ≤ xmax
  /-- Nonempty `y`-range. -/
  hy : ymin ≤ ymax

/-- Finite set of all integer pairs `(ix, iy)` inside a `GridBox`. -/
def GridBox.vertices (B : GridBox) : Finset (ℤ × ℤ) :=
  (Finset.Icc B.xmin B.xmax) ×ˢ (Finset.Icc B.ymin B.ymax)

/-- A `GridBox` always has at least one vertex. -/
theorem GridBox.vertices_nonempty (B : GridBox) : B.vertices.Nonempty :=
  ⟨(B.xmin, B.ymin), Finset.mem_product.mpr ⟨Finset.left_mem_Icc.mpr B.hx,
    Finset.left_mem_Icc.mpr B.hy⟩⟩

/-- Clamp an integer grid coordinate pair into the `GridBox`. -/
def GridBox.clamp (B : GridBox) (u : ℤ × ℤ) : ℤ × ℤ :=
  (max B.xmin (min B.xmax u.1), max B.ymin (min B.ymax u.2))

/-- Clamped coordinates always belong to `B.vertices`. -/
theorem GridBox.clamp_mem (B : GridBox) (u : ℤ × ℤ) : B.clamp u ∈ B.vertices := by
  simp only [GridBox.vertices, GridBox.clamp, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨le_max_left _ _, max_le B.hx (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le B.hy (min_le_left _ _)⟩⟩

/-- Clamping fixes vertices already in `B.vertices`. -/
theorem GridBox.clamp_of_mem {B : GridBox} {u : ℤ × ℤ} (hu : u ∈ B.vertices) :
    B.clamp u = u := by
  simp only [GridBox.vertices, Finset.mem_product, Finset.mem_Icc] at hu
  ext <;> simp [GridBox.clamp, min_eq_right hu.1.2, max_eq_right hu.1.1,
    min_eq_right hu.2.2, max_eq_right hu.2.1]

/-- 1D clamping is 1-Lipschitz on `ℤ`. -/
private theorem abs_clamp_sub_le (lo hi a b : ℤ) (h : lo ≤ hi) :
    |(max lo (min hi a) : ℝ) - (max lo (min hi b) : ℝ)| ≤ |(a : ℝ) - (b : ℝ)| := by
  have hle : ∀ u v : ℤ, u ≤ v →
      (max lo (min hi v) : ℝ) - (max lo (min hi u) : ℝ) ≤ (v : ℝ) - (u : ℝ) ∧
      0 ≤ (max lo (min hi v) : ℝ) - (max lo (min hi u) : ℝ) := by
    intro u v huv
    have hlo : (lo : ℝ) ≤ (hi : ℝ) := Int.cast_le.mpr h
    have huvr : (u : ℝ) ≤ (v : ℝ) := Int.cast_le.mpr huv
    constructor
    · rcases le_total (hi : ℝ) u with h1 | h1
      · have h2 : (hi : ℝ) ≤ v := le_trans h1 huvr
        rw [min_eq_left h1, min_eq_left h2]; linarith
      · rcases le_total (lo : ℝ) u with h2 | h2
        · rcases le_total (hi : ℝ) v with h3 | h3
          · rw [min_eq_right h1, max_eq_right h2, min_eq_left h3, max_eq_right hlo]; linarith
          · have h4 : (lo : ℝ) ≤ v := le_trans h2 huvr
            rw [min_eq_right h1, max_eq_right h2, min_eq_right h3, max_eq_right h4]
        · rcases le_total (lo : ℝ) v with h3 | h3
          · rcases le_total (hi : ℝ) v with h4 | h4
            · rw [min_eq_right h1, max_eq_left h2, min_eq_left h4, max_eq_right hlo]; linarith
            · rw [min_eq_right h1, max_eq_left h2, min_eq_right h4, max_eq_right h3]; linarith
          · have h4 : (v : ℝ) ≤ hi := le_trans h3 hlo
            rw [min_eq_right h1, max_eq_left h2, min_eq_right h4, max_eq_left h3]; linarith
    · have hmono : max (lo : ℝ) (min (hi : ℝ) (u : ℝ)) ≤ max (lo : ℝ) (min (hi : ℝ) (v : ℝ)) :=
        max_le_max_left _ (min_le_min_left _ huvr)
      exact sub_nonneg.mpr hmono
  rcases le_total a b with hab | hab
  · obtain ⟨hup, hnn⟩ := hle a b hab
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm (a : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hab))]
    exact hup
  · obtain ⟨hup, hnn⟩ := hle b a hab
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hab))]
    exact hup

/-- Clamping onto a `GridBox` does not increase rectilinear distance. -/
theorem GridBox.rectDist_clamp_le (B : GridBox) (S : Plane) {ε : ℝ} (hε : 0 ≤ ε) (u v : ℤ × ℤ) :
    rectDist (gridPoint S ε (B.clamp u).1 (B.clamp u).2)
      (gridPoint S ε (B.clamp v).1 (B.clamp v).2) ≤
      rectDist (gridPoint S ε u.1 u.2) (gridPoint S ε v.1 v.2) := by
  rw [rectDist_gridPoint S hε, rectDist_gridPoint S hε]
  dsimp only [GridBox.clamp]
  push_cast
  exact mul_le_mul_of_nonneg_right
    (add_le_add (abs_clamp_sub_le B.xmin B.xmax u.1 v.1 B.hx)
      (abs_clamp_sub_le B.ymin B.ymax u.2 v.2 B.hy)) hε

/-- Explicit speed-ordered dynamic program computing the exact optimal grid delivery time from
source `uS` to every grid vertex `u ∈ B.vertices` using robots `ord 0, ..., ord j`
(Carvalho et al., 2019). -/
noncomputable def gridDP (B : GridBox) (S : Plane) (ε : ℝ) {n : ℕ} (I : Instance n)
    (ord : Fin n → Fin n) (uS : ℤ × ℤ) : ℕ → (ℤ × ℤ) → ℝ
  | 0, u =>
    if h : 0 < n then
      let r0 := ord ⟨0, h⟩
      (rectDist (I.pos r0) (gridPoint S ε uS.1 uS.2) +
        rectDist (gridPoint S ε uS.1 uS.2) (gridPoint S ε u.1 u.2)) / I.speed r0
    else 0
  | j + 1, u =>
    if h : j + 1 < n then
      let prev := gridDP B S ε I ord uS j
      let rj := ord ⟨j + 1, h⟩
      let bestHandover := B.vertices.inf' B.vertices_nonempty fun w ↦
        max (if w = uS then 0 else prev w)
          (rectDist (I.pos rj) (gridPoint S ε w.1 w.2) / I.speed rj) +
          rectDist (gridPoint S ε w.1 w.2) (gridPoint S ε u.1 u.2) / I.speed rj
      min (prev u) bestHandover
    else
      gridDP B S ε I ord uS j u

/-- Soundness of `gridDP`: for every `j < n` and every `u ∈ B.vertices`, `gridDP ... j u` is
achieved by a valid `GridDeliverySchedule` delivering to `gridPoint S ε u.1 u.2` using ONLY a
subset of robots `{ord 0, ..., ord j}`. -/
private theorem gridDP_achievable (B : GridBox) (S : Plane) {ε : ℝ}
    {n : ℕ} (I : Instance n) (ord : Fin n ≃ Fin n)
    (hspd_pos : ∀ i, 0 < I.speed i)
    (uS : ℤ × ℤ) (hS_eq : I.source = gridPoint S ε uS.1 uS.2) :
    ∀ j, j < n → ∀ u : ℤ × ℤ, u ∈ B.vertices →
      ∃ (k : ℕ) (_ : 0 < k) (c : Fin k → Fin n) (q : Fin (k + 1) → Plane) (t : Fin (k + 1) → ℝ),
        Function.Injective c ∧
        (∀ a, (ord.symm (c a)).val ≤ j) ∧
        (∀ a, IsGridPoint S ε (q a)) ∧
        0 ≤ t 0 ∧ Monotone t ∧
        q 0 = I.source ∧ q ⟨k, Nat.lt_succ_self k⟩ = gridPoint S ε u.1 u.2 ∧
        t ⟨k, Nat.lt_succ_self k⟩ = gridDP B S ε I ord uS j u ∧
        (∀ a : Fin k, rectDist (I.pos (c a)) (q a.castSucc) ≤ I.speed (c a) * t a.castSucc) ∧
        (∀ a : Fin k, rectDist (q a.castSucc) (q a.succ) ≤
          I.speed (c a) * (t a.succ - t a.castSucc)) := by
  intro j
  induction j with
  | zero =>
    intro hj u _
    let r0 := ord ⟨0, hj⟩
    have hv0 : 0 < I.speed r0 := hspd_pos r0
    let t0 : ℝ := rectDist (I.pos r0) I.source / I.speed r0
    let t1 : ℝ := (rectDist (I.pos r0) I.source +
      rectDist I.source (gridPoint S ε u.1 u.2)) / I.speed r0
    refine ⟨1, Nat.one_pos, fun _ ↦ r0, ![I.source, gridPoint S ε u.1 u.2], ![t0, t1],
      fun a b _ ↦ Subsingleton.elim a b,
      fun a ↦ by simp [r0],
      fun a ↦ by
        fin_cases a
        · rw [isGridPoint_iff]; exact ⟨uS.1, uS.2, hS_eq⟩
        · rw [isGridPoint_iff]; exact ⟨u.1, u.2, rfl⟩,
      div_nonneg (rectDist_nonneg _ _) hv0.le,
      fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact div_le_div_of_nonneg_right
            (by linarith [rectDist_nonneg I.source (gridPoint S ε u.1 u.2)]) hv0.le
        · exact absurd hab (by decide)
        · exact le_rfl,
      rfl, rfl, ?_, ?_, ?_⟩
    · simp only [gridDP, hj, ↓reduceDIte, t1, hS_eq, r0]; rfl
    · intro a; fin_cases a
      change rectDist (I.pos r0) I.source ≤ I.speed r0 * t0
      dsimp [t0]; rw [mul_div_cancel₀ _ hv0.ne']
    · intro a; fin_cases a
      change rectDist I.source (gridPoint S ε u.1 u.2) ≤ I.speed r0 * (t1 - t0)
      have hdiff : t1 - t0 = rectDist I.source (gridPoint S ε u.1 u.2) / I.speed r0 := by
        dsimp [t0, t1]; ring
      rw [hdiff, mul_div_cancel₀ _ hv0.ne']
  | succ j ihj =>
    intro hj u hu
    let rj := ord ⟨j + 1, hj⟩
    have hvj : 0 < I.speed rj := hspd_pos rj
    let F : (ℤ × ℤ) → ℝ := fun w ↦
      max (if w = uS then 0 else gridDP B S ε I ord uS j w)
        (rectDist (I.pos rj) (gridPoint S ε w.1 w.2) / I.speed rj) +
        rectDist (gridPoint S ε w.1 w.2) (gridPoint S ε u.1 u.2) / I.speed rj
    have hdp_eq : gridDP B S ε I ord uS (j + 1) u =
        min (gridDP B S ε I ord uS j u) (B.vertices.inf' B.vertices_nonempty F) := by
      simp [gridDP, hj, F, rj]
    rcases le_total (gridDP B S ε I ord uS j u) (B.vertices.inf' B.vertices_nonempty F) with
      hkeep | hnew
    · obtain ⟨k, hk, c, q, t, hinj, hbound, hgrid, ht0, hmono, hq0, hqk, hlast, hst, hlg⟩ :=
        ihj (Nat.lt_of_succ_lt hj) u hu
      refine ⟨k, hk, c, q, t, hinj, fun a ↦ Nat.le_succ_of_le (hbound a), hgrid, ht0, hmono,
        hq0, hqk, ?_, hst, hlg⟩
      rw [hdp_eq, min_eq_left hkeep]
      exact hlast
    · obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := B.vertices.exists_mem_eq_inf' B.vertices_nonempty F
      by_cases hwS : w₀ = uS
      · let t0 : ℝ := rectDist (I.pos rj) I.source / I.speed rj
        let t1 : ℝ := t0 + rectDist I.source (gridPoint S ε u.1 u.2) / I.speed rj
        have hFval : F w₀ = t1 := by
          dsimp [F, t1, t0]
          rw [hwS]
          simp only [↓reduceIte, max_eq_right (div_nonneg (rectDist_nonneg _ _) hvj.le), ← hS_eq]
        refine ⟨1, Nat.one_pos, fun _ ↦ rj, ![I.source, gridPoint S ε u.1 u.2], ![t0, t1],
          fun a b _ ↦ Subsingleton.elim a b,
          fun a ↦ by simp [rj],
          fun a ↦ by
            fin_cases a
            · rw [isGridPoint_iff]; exact ⟨uS.1, uS.2, hS_eq⟩
            · rw [isGridPoint_iff]; exact ⟨u.1, u.2, rfl⟩,
          div_nonneg (rectDist_nonneg _ _) hvj.le,
          fun a b hab ↦ by
            fin_cases a <;> fin_cases b
            · exact le_rfl
            · exact le_add_of_nonneg_right (div_nonneg (rectDist_nonneg _ _) hvj.le)
            · exact absurd hab (by decide)
            · exact le_rfl,
          rfl, rfl, ?_, ?_, ?_⟩
        · rw [hdp_eq, min_eq_right hnew, hw₀_eq, hFval]; rfl
        · intro a; fin_cases a
          change rectDist (I.pos rj) I.source ≤ I.speed rj * t0
          dsimp [t0]; rw [mul_div_cancel₀ _ hvj.ne']
        · intro a; fin_cases a
          change rectDist I.source (gridPoint S ε u.1 u.2) ≤ I.speed rj * (t1 - t0)
          have hsub : t1 - t0 = rectDist I.source (gridPoint S ε u.1 u.2) / I.speed rj := by
            dsimp [t1]; ring
          rw [hsub, mul_div_cancel₀ _ hvj.ne']
      · obtain ⟨k, hk, c, q, t, hinj, hbound, hgrid, ht0, hmono, hq0, hqk, hlast, hst, hlg⟩ :=
          ihj (Nat.lt_of_succ_lt hj) w₀ hw₀_mem
        let tMeet : ℝ := max (gridDP B S ε I ord uS j w₀)
          (rectDist (I.pos rj) (gridPoint S ε w₀.1 w₀.2) / I.speed rj)
        let tEnd : ℝ :=
          tMeet + rectDist (gridPoint S ε w₀.1 w₀.2) (gridPoint S ε u.1 u.2) / I.speed rj
        have hFval : F w₀ = tEnd := by simp [F, hwS, tMeet, tEnd]
        have htk_le : t ⟨k, Nat.lt_succ_self k⟩ ≤ tMeet := by
          rw [hlast]; exact le_max_left _ _
        have htMeet_le : tMeet ≤ tEnd :=
          le_add_of_nonneg_right (div_nonneg (rectDist_nonneg _ _) hvj.le)
        let c' : Fin (k + 1) → Fin n := Fin.snoc c rj
        let q' : Fin (k + 2) → Plane := Fin.snoc q (gridPoint S ε u.1 u.2)
        let t' : Fin (k + 2) → ℝ := fun a ↦
          if h1 : a.val < k then t ⟨a.val, by omega⟩
          else if a.val = k then tMeet
          else tEnd
        have hrj_not_in : ∀ a : Fin k, c a ≠ rj := by
          intro a heq
          have hb := hbound a
          have hsym : ord.symm (c a) = ⟨j + 1, hj⟩ := by rw [heq]; simp [rj]
          rw [hsym] at hb
          simp at hb
        have hinj' : Function.Injective c' := by
          intro a b
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · refine Fin.lastCases (fun _ ↦ rfl) (fun b' h ↦ ?_) b
            simp only [c', Fin.snoc_last, Fin.snoc_castSucc] at h
            exact absurd h.symm (hrj_not_in b')
          · refine Fin.lastCases (fun h ↦ ?_) (fun b' h ↦ ?_) b
            · simp only [c', Fin.snoc_last, Fin.snoc_castSucc] at h
              exact absurd h (hrj_not_in a')
            · simp only [c', Fin.snoc_castSucc] at h
              rw [hinj h]
        have hbound' : ∀ a : Fin (k + 1), (ord.symm (c' a)).val ≤ j + 1 :=
          Fin.lastCases (by simp [c', rj]) (fun a' ↦ by
            simp only [c', Fin.snoc_castSucc]
            exact Nat.le_succ_of_le (hbound a'))
        have hgrid' : ∀ a : Fin (k + 2), IsGridPoint S ε (q' a) :=
          Fin.lastCases (by rw [isGridPoint_iff]; exact ⟨u.1, u.2, Fin.snoc_last _ _⟩)
            (fun a' ↦ by simp [q', hgrid a'])
        have ht'0 : 0 ≤ t' 0 := by
          dsimp [t']; simp [hk, ht0]
        have ht'_mono : Monotone t' := by
          intro a b hab
          have hab' : a.val ≤ b.val := hab
          dsimp [t']
          split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
          · exact hmono (show (⟨a.val, by omega⟩ : Fin (k + 1)) ≤ ⟨b.val, by omega⟩ from hab')
          · exact le_trans
              (hmono (show (⟨a.val, by omega⟩ : Fin (k + 1)) ≤ ⟨k, Nat.lt_succ_self k⟩ from
                Nat.le_of_lt ha1)) htk_le
          · exact le_trans (le_trans
              (hmono (show (⟨a.val, by omega⟩ : Fin (k + 1)) ≤ ⟨k, Nat.lt_succ_self k⟩ from
                Nat.le_of_lt ha1)) htk_le) htMeet_le
          · exfalso; omega
          · exact le_rfl
          · exact htMeet_le
          · exfalso; omega
          · exfalso; omega
          · exact le_rfl
        have hq'0 : q' 0 = I.source := by
          have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
          rw [h0]; simp [q', hq0]
        have hq'last : q' ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = gridPoint S ε u.1 u.2 := by
          have hlast : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
          rw [hlast]
          exact Fin.snoc_last (α := fun _ ↦ Plane) (gridPoint S ε u.1 u.2) q
        have ht'last : t' ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = gridDP B S ε I ord uS (j + 1) u := by
          rw [hdp_eq, min_eq_right hnew, hw₀_eq, hFval]
          dsimp [t']
          have h1 : ¬ (k + 1 < k) := by omega
          simp [h1]
        refine ⟨k + 1, Nat.succ_pos k, c', q', t', hinj', hbound', hgrid', ht'0, ht'_mono,
          hq'0, hq'last, ht'last, ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun a' ↦ ?_)
          · have hq_k : q' (Fin.last k).castSucc = gridPoint S ε w₀.1 w₀.2 := by
              simp only [q', Fin.snoc_castSucc]; exact hqk
            have ht_k : t' (Fin.last k).castSucc = tMeet := by
              dsimp [t']; simp
            simp only [c', Fin.snoc_last]
            rw [hq_k, ht_k]
            have hle : rectDist (I.pos rj) (gridPoint S ε w₀.1 w₀.2) / I.speed rj ≤ tMeet :=
              le_max_right _ _
            exact (div_le_iff₀' hvj).mp hle
          · have hq_a : q' a'.castSucc.castSucc = q a'.castSucc := by simp [q']
            have ht_a : t' a'.castSucc.castSucc = t a'.castSucc := by
              dsimp [t']; simp [a'.isLt]; rfl
            simp only [c', Fin.snoc_castSucc]
            rw [hq_a, ht_a]
            exact hst a'
        · refine Fin.lastCases ?_ (fun a' ↦ ?_)
          · have hq1 : q' (Fin.last k).castSucc = gridPoint S ε w₀.1 w₀.2 := by
              simp only [q', Fin.snoc_castSucc]; exact hqk
            have hq2 : q' (Fin.last k).succ = gridPoint S ε u.1 u.2 := by
              have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
              rw [hlast]
              exact Fin.snoc_last (α := fun _ ↦ Plane) (gridPoint S ε u.1 u.2) q
            have ht1 : t' (Fin.last k).castSucc = tMeet := by dsimp [t']; simp
            have ht2 : t' (Fin.last k).succ = tEnd := by
              dsimp [t']; simp [show ¬ (k + 1 < k) by omega]
            simp only [c', Fin.snoc_last]
            rw [hq1, hq2, ht1, ht2]
            have hsub : tEnd - tMeet =
                rectDist (gridPoint S ε w₀.1 w₀.2) (gridPoint S ε u.1 u.2) / I.speed rj := by
              dsimp [tEnd]; ring
            rw [hsub, mul_div_cancel₀ _ hvj.ne']
          · have hq1 : q' a'.castSucc.castSucc = q a'.castSucc := by simp [q']
            have hq2 : q' a'.castSucc.succ = q a'.succ := by
              have hs : a'.castSucc.succ = a'.succ.castSucc := rfl
              rw [hs]
              exact Fin.snoc_castSucc (α := fun _ ↦ Plane) (gridPoint S ε u.1 u.2) q a'.succ
            have ht1 : t' a'.castSucc.castSucc = t a'.castSucc := by
              dsimp [t']; simp [a'.isLt]; rfl
            have ht2_ge : t a'.succ ≤ t' a'.castSucc.succ := by
              dsimp [t']
              by_cases hlt : a'.val + 1 < k
              · simp only [hlt, ↓reduceDIte]; exact le_rfl
              · have heq : a'.val + 1 = k := by omega
                have hfin : a'.succ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by simp [heq])
                simp [heq, hfin, htk_le]
            simp only [c', Fin.snoc_castSucc]
            rw [hq1, hq2, ht1]
            exact le_trans (hlg a')
              (mul_le_mul_of_nonneg_left (by linarith) (I.speed_nonneg (c a')))

/-- `gridDP` is monotone non-increasing in the robot-prefix index `j`. -/
private theorem gridDP_antitone_j (B : GridBox) (S : Plane) (ε : ℝ) {n : ℕ} (I : Instance n)
    (ord : Fin n → Fin n) (uS : ℤ × ℤ) (u : ℤ × ℤ) :
    ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → gridDP B S ε I ord uS j₂ u ≤ gridDP B S ε I ord uS j₁ u := by
  intro j₁ j₂ hle
  induction j₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have hstep : gridDP B S ε I ord uS (j + 1) u ≤ gridDP B S ε I ord uS j u := by
      dsimp [gridDP]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    exact le_trans hstep ih

/-- Exact optimality of the speed-ordered finite-grid dynamic program `gridDP`:
when `ord` sorts the `n` robots in nondecreasing order of speed and the `GridBox` contains `S`, `D`,
and all starting positions, `gridDP B S ε I ord uS (n - 1) uD = optGrid S ε I` and is achieved by a
genuine `GridDeliverySchedule S ε I`. -/
theorem gridDP_eq_optGrid (B : GridBox) (S : Plane) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 0 < n) (I : Instance n)
    (ord : Fin n ≃ Fin n) (hord_mono : Monotone (fun j ↦ I.speed (ord j)))
    (hspd_pos : ∀ i, 0 < I.speed i)
    (uS uD : ℤ × ℤ) (huS_mem : uS ∈ B.vertices) (huD_mem : uD ∈ B.vertices)
    (hS_eq : I.source = gridPoint S ε uS.1 uS.2)
    (hD_eq : I.dest = gridPoint S ε uD.1 uD.2)
    (hpos_box : ∀ i, ∃ ui ∈ B.vertices, I.pos i = gridPoint S ε ui.1 ui.2) :
    (∃ g : GridDeliverySchedule S ε I,
      g.sched.totalTime = gridDP B S ε I ord uS (n - 1) uD) ∧
      gridDP B S ε I ord uS (n - 1) uD = optGrid S ε I := by
  obtain ⟨k, hk, c, q, t, hinj, _, hgrid, ht0, hmono, hq0, hqk, hlast, hst, hlg⟩ :=
    gridDP_achievable B S I ord hspd_pos uS hS_eq (n - 1) (Nat.sub_lt hn Nat.one_pos)
      uD huD_mem
  rw [← hD_eq] at hqk
  obtain ⟨g₀, hg₀⟩ := exists_grid_schedule_of_chain (S := S) (ε := ε) I hk c hinj q t hgrid
    ht0 hmono hq0 hqk hst hlg
  have hach : ∃ g : GridDeliverySchedule S ε I,
      g.sched.totalTime = gridDP B S ε I ord uS (n - 1) uD :=
    ⟨g₀, hg₀.trans hlast⟩
  refine ⟨hach, le_antisymm ?_ (by rw [← hg₀.trans hlast]; exact optGrid_le_of_schedule g₀)⟩
  refine le_optGrid ⟨g₀.sched.totalTime, g₀, rfl⟩ fun g ↦ ?_
  suffices hchain : ∀ (k : ℕ) (hk : 0 < k) (c : Fin k → Fin n) (u : Fin (k + 1) → ℤ × ℤ)
      (t : Fin (k + 1) → ℝ),
      (∀ a, u a ∈ B.vertices) →
      0 ≤ t 0 → Monotone t →
      u 0 = uS → u ⟨k, Nat.lt_succ_self k⟩ = uD →
      (∀ a : Fin k, rectDist (I.pos (c a)) (gridPoint S ε (u a.castSucc).1 (u a.castSucc).2) ≤
        I.speed (c a) * t a.castSucc) →
      (∀ a : Fin k, rectDist (gridPoint S ε (u a.castSucc).1 (u a.castSucc).2)
        (gridPoint S ε (u a.succ).1 (u a.succ).2) ≤
        I.speed (c a) * (t a.succ - t a.castSucc)) →
      gridDP B S ε I ord uS (n - 1) uD ≤ t ⟨k, Nat.lt_succ_self k⟩ by
    classical
    have hg_ex : ∀ a, ∃ ix iy : ℤ, g.sched.point a = gridPoint S ε ix iy := fun a ↦
      (isGridPoint_iff S ε _).mp (g.points_on_grid a)
    let rawU : Fin (g.sched.hops + 1) → ℤ × ℤ := fun a ↦
      (Classical.choose (hg_ex a),
        Classical.choose (Classical.choose_spec (hg_ex a)))
    have hrawU_eq : ∀ a, g.sched.point a = gridPoint S ε (rawU a).1 (rawU a).2 := fun a ↦
      Classical.choose_spec (Classical.choose_spec (hg_ex a))
    let u : Fin (g.sched.hops + 1) → ℤ × ℤ := fun a ↦ B.clamp (rawU a)
    have hgrid_inj : ∀ p q : ℤ × ℤ, gridPoint S ε p.1 p.2 = gridPoint S ε q.1 q.2 → p = q := by
      intro p q heq
      have h0 := congr_arg (fun z : Plane ↦ z 0) heq
      have h1 := congr_arg (fun z : Plane ↦ z 1) heq
      simp only [gridPoint_zero, gridPoint_one, add_right_inj] at h0 h1
      have h0' : (p.1 : ℝ) = (q.1 : ℝ) := mul_right_cancel₀ hε.ne' h0
      have h1' : (p.2 : ℝ) = (q.2 : ℝ) := mul_right_cancel₀ hε.ne' h1
      exact Prod.ext (Int.cast_injective h0') (Int.cast_injective h1')
    have hu0 : u 0 = uS := by
      have h0 : rawU 0 = uS :=
        hgrid_inj _ _ ((hrawU_eq 0).symm.trans (g.sched.point_zero.trans hS_eq))
      simp [u, h0, B.clamp_of_mem huS_mem]
    have huk : u ⟨g.sched.hops, Nat.lt_succ_self g.sched.hops⟩ = uD := by
      have hk_eq : rawU ⟨g.sched.hops, Nat.lt_succ_self g.sched.hops⟩ = uD :=
        hgrid_inj _ _ ((hrawU_eq _).symm.trans (g.sched.point_last.trans hD_eq))
      simp [u, hk_eq, B.clamp_of_mem huD_mem]
    rw [g.sched.totalTime_eq]
    exact hchain g.sched.hops g.sched.hops_pos g.sched.carriers u g.sched.times
      (fun a ↦ B.clamp_mem (rawU a)) g.sched.t0_nonneg g.sched.times_mono hu0 huk
      (fun a ↦ by
        obtain ⟨ui, hui_mem, hui_eq⟩ := hpos_box (g.sched.carriers a)
        have h1 := g.sched.dist_start_le a
        rw [hui_eq, hrawU_eq a.castSucc] at h1
        have hcl := B.rectDist_clamp_le S hε.le ui (rawU a.castSucc)
        rw [B.clamp_of_mem hui_mem] at hcl
        rw [hui_eq]
        exact le_trans hcl h1)
      (fun a ↦ by
        have h1 := g.sched.dist_leg_le a
        rw [hrawU_eq a.castSucc, hrawU_eq a.succ] at h1
        exact le_trans (B.rectDist_clamp_le S hε.le (rawU a.castSucc) (rawU a.succ)) h1)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk c u t hu_mem ht0 ht_mono hu0 huk hstart hleg
    by_cases hsm : StrictMono (fun a ↦ I.speed (c a))
    · have hord_sm : StrictMono (fun a ↦ (ord.symm (c a)).val) := by
        intro a b hab
        by_contra hge
        push Not at hge
        have hle_spd : I.speed (c b) ≤ I.speed (c a) := by
          have := hord_mono (show ord.symm (c b) ≤ ord.symm (c a) from hge)
          simpa using this
        exact not_lt.mpr hle_spd (hsm hab)
      have hdp_le : ∀ m (hm1 : 1 ≤ m) (hmk : m ≤ k),
          gridDP B S ε I ord uS (ord.symm (c ⟨m - 1, by omega⟩)).val (u ⟨m, by omega⟩) ≤
            t ⟨m, by omega⟩ := by
        intro m
        induction m with
        | zero => intro hm1; omega
        | succ m ihm =>
          intro _ hmk
          let am : Fin k := ⟨m, hmk⟩
          let rm := ord.symm (c am)
          have hcm : ord rm = c am := ord.apply_symm_apply (c am)
          have hvm : 0 < I.speed (c am) := hspd_pos (c am)
          by_cases hm0 : m = 0
          · subst hm0
            have hu_start : u am.castSucc = uS := hu0
            have hst0 := hstart am
            have hlg0 := hleg am
            rw [hu_start] at hst0 hlg0
            have hsolo : (rectDist (I.pos (c am)) (gridPoint S ε uS.1 uS.2) +
                rectDist (gridPoint S ε uS.1 uS.2)
                  (gridPoint S ε (u am.succ).1 (u am.succ).2)) /
                I.speed (c am) ≤ t am.succ := by
              rw [div_le_iff₀ hvm]
              linarith
            by_cases hrm0 : rm.val = 0
            · have hrm_eq : rm = ⟨0, hn⟩ := Fin.ext hrm0
              have hc_eq : ord ⟨0, hn⟩ = c am := by rw [← hrm_eq, hcm]
              change gridDP B S ε I ord uS rm.val (u am.succ) ≤ t am.succ
              rw [hrm0]
              simp only [gridDP, hn, ↓reduceDIte, hc_eq]
              exact hsolo
            · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hrm0
              have hr'_lt : r' + 1 < n := by have := rm.isLt; omega
              have hord_r' : ord ⟨r' + 1, hr'_lt⟩ = c am := by
                have hfin : (⟨r' + 1, hr'_lt⟩ : Fin n) = rm := Fin.ext hr'.symm
                rw [hfin, hcm]
              change gridDP B S ε I ord uS rm.val (u am.succ) ≤ t am.succ
              rw [hr']
              simp only [gridDP, hr'_lt, ↓reduceDIte, hord_r']
              refine le_trans (min_le_right _ _) ?_
              refine le_trans (Finset.inf'_le _ huS_mem) ?_
              simp only [↓reduceIte, max_eq_right (div_nonneg (rectDist_nonneg _ _) hvm.le)]
              rw [← add_div]
              exact hsolo
          · have hprev := ihm (by omega) (by omega)
            let aprev : Fin k := ⟨m - 1, by omega⟩
            have hrank_lt : (ord.symm (c aprev)).val < rm.val :=
              hord_sm (show aprev < am by simp [aprev, am]; omega)
            obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (show rm.val ≠ 0 by omega)
            have hr'_lt : r' + 1 < n := by have := rm.isLt; omega
            have hord_r' : ord ⟨r' + 1, hr'_lt⟩ = c am := by
              have hfin : (⟨r' + 1, hr'_lt⟩ : Fin n) = rm := Fin.ext hr'.symm
              rw [hfin, hcm]
            have hdp_mono : gridDP B S ε I ord uS r' (u am.castSucc) ≤
                gridDP B S ε I ord uS (ord.symm (c aprev)).val (u am.castSucc) :=
              gridDP_antitone_j B S ε I ord uS (u am.castSucc) (by omega)
            have hprev_le : gridDP B S ε I ord uS r' (u am.castSucc) ≤ t am.castSucc :=
              le_trans hdp_mono hprev
            have hst_div : rectDist (I.pos (c am))
                (gridPoint S ε (u am.castSucc).1 (u am.castSucc).2) / I.speed (c am) ≤
                t am.castSucc := (div_le_iff₀' hvm).mpr (hstart am)
            have hlg_div : rectDist (gridPoint S ε (u am.castSucc).1 (u am.castSucc).2)
                (gridPoint S ε (u am.succ).1 (u am.succ).2) / I.speed (c am) ≤
                t am.succ - t am.castSucc := (div_le_iff₀' hvm).mpr (hleg am)
            have hmax_le : max
                (if u am.castSucc = uS then 0 else gridDP B S ε I ord uS r' (u am.castSucc))
                (rectDist (I.pos (c am)) (gridPoint S ε (u am.castSucc).1 (u am.castSucc).2) /
                  I.speed (c am)) ≤ t am.castSucc := by
              refine max_le ?_ hst_div
              split_ifs
              · exact le_trans ht0 (ht_mono (Fin.zero_le _))
              · exact hprev_le
            change gridDP B S ε I ord uS rm.val (u am.succ) ≤ t am.succ
            rw [hr']
            simp only [gridDP, hr'_lt, ↓reduceDIte, hord_r']
            refine le_trans (min_le_right _ _) ?_
            refine le_trans (Finset.inf'_le _ (hu_mem am.castSucc)) ?_
            linarith
      have hfull := hdp_le k hk le_rfl
      rw [huk] at hfull
      have hrank_le : (ord.symm (c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)).val ≤ n - 1 := by
        have := (ord.symm (c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)).isLt
        omega
      exact le_trans (gridDP_antitone_j B S ε I ord uS uD hrank_le) hfull
    · have hex : ∃ (j : ℕ) (hj : j + 1 < k),
          I.speed (c ⟨j + 1, hj⟩) ≤ I.speed (c ⟨j, Nat.lt_of_succ_lt hj⟩) := by
        by_contra hall
        push Not at hall
        apply hsm
        intro a b hab
        have hstep : ∀ d (ha : a.val + d < k),
            a.val < a.val + d → I.speed (c a) < I.speed (c ⟨a.val + d, ha⟩) := by
          intro d
          induction d with
          | zero => intro _ hlt; omega
          | succ d ihd =>
            intro ha _
            by_cases hd0 : d = 0
            · subst hd0; exact hall a.val ha
            · exact lt_trans (ihd (by omega) (by omega)) (hall (a.val + d) (by omega))
        have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin k) = b := Fin.ext (by simp; omega)
        rw [← hb]
        exact hstep (b.val - a.val) (by omega) (by omega)
      obtain ⟨j₀, hj₀, hspd⟩ := hex
      let k' : ℕ := k - 1
      have hk'_pos : 0 < k' := by omega
      have hk'_lt : k' < k := by omega
      let skipC : Fin k' → Fin k := fun j ↦
        if hj : j.val ≤ j₀ then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      let skipP : Fin (k' + 1) → Fin (k + 1) := fun j ↦
        if hj : j.val ≤ j₀ then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      have hskipP_mono : Monotone skipP := fun a b hab ↦ by
        change (skipP a).val ≤ (skipP b).val
        dsimp [skipP]; split_ifs <;> simp <;> omega
      have hskipP0 : skipP 0 = 0 := by ext; simp [skipP]
      have hskipPlast : skipP ⟨k', Nat.lt_succ_self k'⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
        ext; simp [skipP, show ¬ k' ≤ j₀ by omega]; omega
      have hrec := ih k' hk'_lt hk'_pos (fun j ↦ c (skipC j)) (fun j ↦ u (skipP j))
        (fun j ↦ t (skipP j)) (fun j ↦ hu_mem (skipP j)) (by rw [hskipP0]; exact ht0)
        (ht_mono.comp hskipP_mono) (by rw [hskipP0]; exact hu0) (by rw [hskipPlast]; exact huk)
      rw [hskipPlast] at hrec
      refine hrec (fun j ↦ ?_) (fun j ↦ ?_)
      · by_cases hj : j.val ≤ j₀
        · have hc_eq : skipC j = ⟨j.val, by omega⟩ := by ext; simp [skipC, hj]
          have hp_eq : skipP j.castSucc = (⟨j.val, by omega⟩ : Fin k).castSucc := by
            ext; simp [skipP, hj]
          rw [hc_eq, hp_eq]; exact hstart ⟨j.val, by omega⟩
        · have hc_eq : skipC j = ⟨j.val + 1, by omega⟩ := by ext; simp [skipC, hj]
          have hp_eq : skipP j.castSucc = (⟨j.val + 1, by omega⟩ : Fin k).castSucc := by
            ext; simp [skipP, hj]
          rw [hc_eq, hp_eq]; exact hstart ⟨j.val + 1, by omega⟩
      · by_cases hjlt : j.val < j₀
        · have hle : j.val ≤ j₀ := le_of_lt hjlt
          have hle1 : j.val + 1 ≤ j₀ := hjlt
          have hc_eq : skipC j = ⟨j.val, by omega⟩ := by ext; simp [skipC, hle]
          have hp1 : skipP j.castSucc = (⟨j.val, by omega⟩ : Fin k).castSucc := by
            ext; simp [skipP, hle]
          have hp2 : skipP j.succ = (⟨j.val, by omega⟩ : Fin k).succ := by
            ext; simp [skipP, hle1]
          rw [hc_eq, hp1, hp2]; exact hleg ⟨j.val, by omega⟩
        · by_cases hjeq : j.val = j₀
          · have hc_eq : skipC j = ⟨j₀, Nat.lt_of_succ_lt hj₀⟩ := by ext; simp [skipC, hjeq]
            have hp1 : skipP j.castSucc = (⟨j₀, Nat.lt_of_succ_lt hj₀⟩ : Fin k).castSucc := by
              ext; simp [skipP, hjeq]
            have hp2 : skipP j.succ = (⟨j₀ + 1, hj₀⟩ : Fin k).succ := by ext; simp [skipP, hjeq]
            rw [hc_eq, hp1, hp2]
            have hleg1 := hleg ⟨j₀, Nat.lt_of_succ_lt hj₀⟩
            have hleg2 := hleg ⟨j₀ + 1, hj₀⟩
            have hmid : (⟨j₀, Nat.lt_of_succ_lt hj₀⟩ : Fin k).succ =
                (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc := by ext; simp
            rw [hmid] at hleg1
            have hdt2 : 0 ≤ t (⟨j₀ + 1, hj₀⟩ : Fin k).succ -
                t (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc :=
              sub_nonneg.mpr (ht_mono (Fin.castSucc_le_succ _))
            have hleg2' := le_trans hleg2 (mul_le_mul_of_nonneg_right hspd hdt2)
            have htri := rectDist_triangle
              (gridPoint S ε (u (⟨j₀, Nat.lt_of_succ_lt hj₀⟩ : Fin k).castSucc).1
                (u (⟨j₀, Nat.lt_of_succ_lt hj₀⟩ : Fin k).castSucc).2)
              (gridPoint S ε (u (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc).1
                (u (⟨j₀ + 1, hj₀⟩ : Fin k).castSucc).2)
              (gridPoint S ε (u (⟨j₀ + 1, hj₀⟩ : Fin k).succ).1
                (u (⟨j₀ + 1, hj₀⟩ : Fin k).succ).2)
            linarith
          · have hgt : ¬ j.val ≤ j₀ := by omega
            have hgt1 : ¬ j.val + 1 ≤ j₀ := by omega
            have hc_eq : skipC j = ⟨j.val + 1, by omega⟩ := by ext; simp [skipC, hgt]
            have hp1 : skipP j.castSucc = (⟨j.val + 1, by omega⟩ : Fin k).castSucc := by
              ext; simp [skipP, hgt]
            have hp2 : skipP j.succ = (⟨j.val + 1, by omega⟩ : Fin k).succ := by
              ext; simp [skipP, hgt1]
            rw [hc_eq, hp1, hp2]; exact hleg ⟨j.val + 1, by omega⟩

/-! ### Section 2: Theorem 3.1 (Grid Algorithm Delivery Guarantee and Complexity) -/

/-- Phase 1 + Phase 2 trajectory gluing: if every robot `i` can move from `I.pos i` to `I'.pos i`
in time `ε` (i.e. `dist (I.pos i) (I'.pos i) ≤ I.speed i * ε`) and `s'` is a valid Euclidean
delivery schedule for `I'`, then shifting `s'` by `ε` yields a valid Euclidean delivery schedule
for `I` of total time `ε + s'.totalTime`. -/
theorem exists_phase1_phase2_schedule {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (I I' : Instance n) (hS : I'.source = I.source) (hD : I'.dest = I.dest)
    (hspd : I'.speed = I.speed)
    (hphase1 : ∀ i, dist (I.pos i) (I'.pos i) ≤ I.speed i * ε)
    (s' : DeliverySchedule dist I') :
    ∃ s : DeliverySchedule dist I, s.totalTime = ε + s'.totalTime := by
  let f : Fin n → ℝ → Plane := fun i t ↦
    if t ≤ 0 then I.pos i
    else if t ≤ ε then (1 - t / ε) • I.pos i + (t / ε) • I'.pos i
    else s'.traj i (t - ε)
  have hvalid : ∀ i, IsValidTrajectory dist (I.pos i) (I.speed i) (f i) := by
    intro i
    have hv' := s'.valid_traj i
    rw [hspd] at hv'
    have hval0 : f i 0 = I.pos i := by simp [f]
    have hAtEps : dist (f i ε) (I'.pos i) = 0 := by
      by_cases hε0 : ε = 0
      · subst hε0
        have hd0 : dist (I.pos i) (I'.pos i) ≤ 0 := by simpa using hphase1 i
        simpa [f] using le_antisymm hd0 dist_nonneg
      · have hεp : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
        simp [f, not_le.mpr hεp, div_self hεp.ne']
    have hseg1 : ∀ a b, 0 ≤ a → a ≤ b → b ≤ ε →
        dist (f i a) (f i b) ≤ I.speed i * (b - a) := by
      intro a b ha hab hb
      by_cases hε0 : ε = 0
      · have hae : a = 0 := by linarith
        have hbe : b = 0 := by linarith
        subst hae; subst hbe; simp
      · have hεp : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
        have hfa : f i a = (1 - a / ε) • I.pos i + (a / ε) • I'.pos i := by
          by_cases ha0 : a ≤ 0
          · have : a = 0 := le_antisymm ha0 ha; subst this; simp [f]
          · simp [f, ha0, le_trans hab hb]
        have hfb : f i b = (1 - b / ε) • I.pos i + (b / ε) • I'.pos i := by
          by_cases hb0 : b ≤ 0
          · have : b = 0 := le_antisymm hb0 (le_trans ha hab); subst this; simp [f]
          · simp [f, hb0, hb]
        rw [hfa, hfb, dist_lineMap, ← sub_div,
          abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hεp.le)]
        calc
          (b - a) / ε * dist (I.pos i) (I'.pos i) ≤ (b - a) / ε * (I.speed i * ε) := by
            gcongr; exact hphase1 i
          _ = I.speed i * (b - a) := by field_simp [hεp.ne']
    have hseg2 : ∀ a b, ε ≤ a → a ≤ b → dist (f i a) (f i b) ≤ I.speed i * (b - a) := by
      intro a b ha hab
      have hda : dist (f i a) (s'.traj i (a - ε)) = 0 := by
        by_cases hae : a ≤ ε
        · have ha_eq : a = ε := le_antisymm hae ha
          subst ha_eq; rw [sub_self, hv'.at_zero]; exact hAtEps
        · have ha0 : ¬ a ≤ 0 := by linarith
          simp [f, ha0, hae]
      have hdb : dist (f i b) (s'.traj i (b - ε)) = 0 := by
        by_cases hbe : b ≤ ε
        · have hb_eq : b = ε := le_antisymm hbe (le_trans ha hab)
          subst hb_eq; rw [sub_self, hv'.at_zero]; exact hAtEps
        · have hb0 : ¬ b ≤ 0 := by linarith
          simp [f, hb0, hbe]
      have hd := hv'.dist_le (sub_nonneg.mpr ha) (sub_nonneg.mpr (le_trans ha hab))
      have hsub : |a - ε - (b - ε)| = b - a := by
        rw [show a - ε - (b - ε) = -(b - a) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hab)]
      rw [hsub] at hd
      have ht1 := dist_triangle (f i a) (s'.traj i (a - ε)) (f i b)
      have ht2 := dist_triangle (s'.traj i (a - ε)) (s'.traj i (b - ε)) (f i b)
      rw [dist_comm (s'.traj i (b - ε)) (f i b)] at ht2
      linarith
    refine isValidTrajectory_of_bounds hval0 fun t t' ht ht' ↦ ?_
    have hord : ∀ s t, 0 ≤ s → s ≤ t → dist (f i s) (f i t) ≤ I.speed i * (t - s) := by
      intro s t hs hst
      by_cases hsε : s ≤ ε
      · by_cases htε : t ≤ ε
        · exact hseg1 s t hs hst htε
        · have h1 := hseg1 s ε hs hsε le_rfl
          have h2 := hseg2 ε t le_rfl (le_of_not_ge htε)
          linarith [dist_triangle (f i s) (f i ε) (f i t)]
      · exact hseg2 s t (le_of_not_ge hsε) hst
    rcases le_total t t' with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord t t' ht hle
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord t' t ht' hle
  have hf_shift : ∀ i u, 0 ≤ u → f i (ε + u) = s'.traj i u := by
    intro i u hu
    by_cases hu0 : u = 0
    · subst hu0
      rw [add_zero, (s'.valid_traj i).at_zero]
      by_cases hε0 : ε = 0
      · subst hε0
        have hd0 : dist (I.pos i) (I'.pos i) ≤ 0 := by simpa using hphase1 i
        simpa [f] using dist_eq_zero.mp (le_antisymm hd0 dist_nonneg)
      · have hεp : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
        simp [f, not_le.mpr hεp, div_self hεp.ne']
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have h1 : ¬ ε + u ≤ 0 := by linarith
      have h2 : ¬ ε + u ≤ ε := by linarith
      simp [f, h1, h2]
  let sched : DeliverySchedule dist I :=
    { traj := f
      valid_traj := hvalid
      hops := s'.hops
      hops_pos := s'.hops_pos
      carriers := s'.carriers
      times := fun j ↦ ε + s'.times j
      t0_nonneg := add_nonneg hε s'.t0_nonneg
      times_mono := fun a b hab ↦ add_le_add le_rfl (s'.times_mono hab)
      pickup := by rw [hf_shift _ _ s'.t0_nonneg, s'.pickup, hS]
      handover := fun j hj ↦ by
        rw [hf_shift _ _ (s'.time_nonneg _), hf_shift _ _ (s'.time_nonneg _)]
        exact s'.handover j hj
      deliver := by rw [hf_shift _ _ (s'.time_nonneg _), s'.deliver, hD] }
  refine ⟨sched, ?_⟩
  rw [sched.totalTime_eq, s'.totalTime_eq]

/-- **Theorem 3.1 (Grid-Aligned Delivery-Time Guarantee)** (`\label{thm:grid}`,
`main.tex:1019-1024`):
For any `n ≥ 1` robots with speeds `≥ 1`, horizontal source–destination segment
`I.source 1 = I.dest 1`, and any `ε' > 0`, Algorithm 3 (`alg:grid1`) with grid spacing
`ε ≤ ε' / (2 * n)` (making both `S` and `D` grid vertices) computes via the finite-box dynamic
program `gridDP` a valid Euclidean delivery schedule of total time at most
`√2 * optEucl I + ε'`. -/
theorem thm_grid_aligned {n : ℕ} (hn : 0 < n) (I : Instance n)
    (hge1 : ∀ i, 1 ≤ I.speed i) (hhoriz : I.source 1 = I.dest 1)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ (ε : ℝ) (s : DeliverySchedule dist I),
      0 < ε ∧ ε ≤ ε' / (2 * (n : ℝ)) ∧
      IsGridPoint I.source ε I.source ∧ IsGridPoint I.source ε I.dest ∧
      s.totalTime ≤ Real.sqrt 2 * optEucl I + ε' := by
  classical
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  let M : ℕ := max 1 (Nat.ceil (2 * (n : ℝ) / ε' * |I.dest 0 - I.source 0|))
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hMr_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  let ε : ℝ := if I.dest 0 = I.source 0 then ε' / (2 * (n : ℝ))
    else |I.dest 0 - I.source 0| / (M : ℝ)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    split_ifs with h0
    · exact div_pos hε' h2n_pos
    · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr h0)) hMr_pos
  have hε_le : ε ≤ ε' / (2 * (n : ℝ)) := by
    dsimp [ε]
    split_ifs with h0
    · exact le_rfl
    · have hM_ge : 2 * (n : ℝ) / ε' * |I.dest 0 - I.source 0| ≤ (M : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
      rw [div_le_div_iff₀ hMr_pos h2n_pos]
      have hmul := (div_le_iff₀ hε').mp
        (show |I.dest 0 - I.source 0| * (2 * (n : ℝ)) / ε' ≤ M by
          linarith [show 2 * (n : ℝ) / ε' * |I.dest 0 - I.source 0| =
            |I.dest 0 - I.source 0| * (2 * (n : ℝ)) / ε' by ring])
      linarith
  have hS_grid : IsGridPoint I.source ε I.source := isGridPoint_origin I.source ε
  have hD_grid : IsGridPoint I.source ε I.dest := by
    rw [isGridPoint_iff]
    by_cases h0 : I.dest 0 = I.source 0
    · refine ⟨0, 0, plane_ext ?_ ?_⟩
      · simp [gridPoint_zero, h0]
      · simp [gridPoint_one, hhoriz]
    · rcases le_or_gt (I.source 0) (I.dest 0) with hle | hgt
      · refine ⟨(M : ℤ), 0, plane_ext ?_ ?_⟩
        · simp only [gridPoint_zero, Int.cast_natCast, ε, h0, ↓reduceIte,
            abs_of_nonneg (sub_nonneg.mpr hle)]
          field_simp [hMr_pos.ne']; ring
        · simp [gridPoint_one, hhoriz]
      · refine ⟨-(M : ℤ), 0, plane_ext ?_ ?_⟩
        · simp only [gridPoint_zero, Int.cast_neg, Int.cast_natCast, ε, h0, ↓reduceIte,
            abs_of_neg (sub_neg.mpr hgt)]
          field_simp [hMr_pos.ne']; ring
        · simp [gridPoint_one, hhoriz]
  let I' : Instance n :=
    { source := I.source
      dest := I.dest
      pos := fun i ↦ nearestGridPoint I.source ε (I.pos i)
      speed := I.speed
      speed_nonneg := I.speed_nonneg }
  obtain ⟨ixD, iyD, hDeq⟩ := (isGridPoint_iff _ _ _).mp hD_grid
  let uS : ℤ × ℤ := (0, 0)
  let uD : ℤ × ℤ := (ixD, iyD)
  let ui : Fin n → ℤ × ℤ := fun i ↦
    (nearestGridCoord (I.source 0) ε (I.pos i 0), nearestGridCoord (I.source 1) ε (I.pos i 1))
  let allPts : Finset (ℤ × ℤ) := insert uS (insert uD (Finset.univ.image ui))
  have hall_ne : allPts.Nonempty := ⟨uS, Finset.mem_insert_self _ _⟩
  let xmin : ℤ := allPts.inf' hall_ne Prod.fst
  let xmax : ℤ := allPts.sup' hall_ne Prod.fst
  let ymin : ℤ := allPts.inf' hall_ne Prod.snd
  let ymax : ℤ := allPts.sup' hall_ne Prod.snd
  let B : GridBox :=
    { xmin := xmin, xmax := xmax, ymin := ymin, ymax := ymax
      hx := le_trans (Finset.inf'_le Prod.fst (Finset.mem_insert_self uS _))
        (Finset.le_sup' Prod.fst (Finset.mem_insert_self uS _))
      hy := le_trans (Finset.inf'_le Prod.snd (Finset.mem_insert_self uS _))
        (Finset.le_sup' Prod.snd (Finset.mem_insert_self uS _)) }
  have hmem_box : ∀ p ∈ allPts, p ∈ B.vertices := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.inf'_le _ hp, Finset.le_sup' _ hp⟩,
      Finset.mem_Icc.mpr ⟨Finset.inf'_le _ hp, Finset.le_sup' _ hp⟩⟩
  let ord : Fin n ≃ Fin n := Tuple.sort I.speed
  have hord_mono : Monotone (fun j ↦ I'.speed (ord j)) := Tuple.monotone_sort I.speed
  have hspd_pos : ∀ i, 0 < I'.speed i := fun i ↦ by linarith [hge1 i]
  have hS_eq : I'.source = gridPoint I.source ε uS.1 uS.2 := by
    apply plane_ext <;> simp [I', gridPoint_zero, gridPoint_one, uS]
  have hpos_box : ∀ i, ∃ u ∈ B.vertices, I'.pos i = gridPoint I.source ε u.1 u.2 := fun i ↦
    ⟨ui i, hmem_box (ui i) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem ui (Finset.mem_univ i)))), nearestGridPoint_eq _ _ _⟩
  obtain ⟨⟨g, hg_time⟩, hdp_eq⟩ := gridDP_eq_optGrid B I.source hε_pos hn I' ord hord_mono
    hspd_pos uS uD (hmem_box uS (Finset.mem_insert_self _ _))
    (hmem_box uD (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hS_eq hDeq hpos_box
  obtain ⟨s, hs_time⟩ := exists_phase1_phase2_schedule hε_pos.le I I' rfl rfl rfl
    (fun i ↦ le_trans (dist_nearestGridPoint_le I.source hε_pos (I.pos i))
      (le_mul_of_one_le_left hε_pos.le (hge1 i)))
    g.sched.toEucl
  refine ⟨ε, s, hε_pos, hε_le, hS_grid, hD_grid, ?_⟩
  have hcl1 := claim1_repaired hn hε_pos I I' rfl rfl rfl hge1 hS_grid hD_grid
    (fun i ↦ rectDist_nearestGridPoint_le I.source hε_pos (I.pos i))
  have hsq2 := lm_sqrt2 I ⟨⟨0, hn⟩, hspd_pos ⟨0, hn⟩⟩
  have h2nε : 2 * (n : ℝ) * ε ≤ ε' := (le_div_iff₀' h2n_pos).mp hε_le
  have htotal : s.totalTime = ε + optGrid I.source ε I' := by
    rw [hs_time, DeliverySchedule.toEucl_totalTime, hg_time, hdp_eq]
  linarith

/-- **Theorem 3.1 (General WLOG-Free Delivery-Time Guarantee)** (`\label{thm:grid}`,
`main.tex:1019-1024`):
For any `n`-robot instance `I` in general position with at least one positive-speed robot and any
`ε' > 0`, rotating the coordinate frame to align `S` and `D` horizontally, normalizing the
positive speeds by their minimum, and running Algorithm 3 (`thm_grid_aligned`) produces a valid
Euclidean delivery schedule `s` for `I` with `s.totalTime ≤ √2 * optEucl I + ε'`. -/
theorem thm_grid {n : ℕ} (I : Instance n) (hpos : ∃ i, 0 < I.speed i)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ s : DeliverySchedule dist I, s.totalTime ≤ Real.sqrt 2 * optEucl I + ε' := by
  classical
  -- Degenerate case: `S = D` and some robot already starts at `S` (zero delivery time).
  by_cases htriv : I.source = I.dest ∧ ∃ i, I.pos i = I.source
  · rcases htriv with ⟨hSD, i₀, hi₀⟩
    let sched : DeliverySchedule dist I :=
      { traj := fun k _ ↦ I.pos k
        valid_traj := fun k ↦ isValidTrajectory_const dist_self (I.pos k) (I.speed_nonneg k)
        hops := 1
        hops_pos := Nat.one_pos
        carriers := fun _ ↦ i₀
        times := ![0, 0]
        t0_nonneg := le_rfl
        times_mono := fun a b _ ↦ by fin_cases a <;> fin_cases b <;> exact le_rfl
        pickup := by simp [hi₀]
        handover := fun j hj ↦ by omega
        deliver := by simp [hi₀, hSD] }
    refine ⟨sched, ?_⟩
    have h0 : sched.totalTime = 0 := by rw [sched.totalTime_eq]; rfl
    rw [h0]
    have hopt : 0 ≤ optEucl I := optEucl_nonneg I
    positivity
  -- Restrict to the nonempty set of strictly positive-speed robots.
  let posSet : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < I.speed i)
  have hposSet_ne : posSet.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let m : ℕ := posSet.card
  have hm : 0 < m := Finset.card_pos.mpr hposSet_ne
  let e : Fin m ≃ {i : Fin n // i ∈ posSet} := posSet.equivFin.symm
  let idx : Fin m → Fin n := fun a ↦ (e a).1
  have hidx_pos : ∀ a : Fin m, 0 < I.speed (idx a) := fun a ↦
    (Finset.mem_filter.mp (e a).2).2
  have hidx_inj : Function.Injective idx := fun a b hab ↦
    e.injective (Subtype.ext hab)
  have hfinm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let vmin : ℝ := Finset.univ.inf' hfinm_ne (fun a : Fin m ↦ I.speed (idx a))
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff hfinm_ne).mpr (fun a _ ↦ hidx_pos a)
  have hvmin_le : ∀ a : Fin m, vmin ≤ I.speed (idx a) := fun a ↦
    Finset.inf'_le (f := fun b : Fin m ↦ I.speed (idx b)) (Finset.mem_univ a)
  -- Construct an explicit 2D orthogonal rotation aligning `I.source` and `I.dest` horizontally.
  let c : ℝ := if I.source = I.dest then 1 else (I.dest 0 - I.source 0) / dist I.source I.dest
  let s : ℝ := if I.source = I.dest then 0 else (I.dest 1 - I.source 1) / dist I.source I.dest
  have hc2s2 : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    split_ifs with hSD
    · norm_num
    · have hd : 0 < dist I.source I.dest := dist_pos.mpr hSD
      have hsq : dist I.source I.dest ^ 2 =
          (I.dest 0 - I.source 0) ^ 2 + (I.dest 1 - I.source 1) ^ 2 := by
        rw [dist_sq_plane]; ring
      rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hd.ne')]
  let rot : Plane → Plane := fun p ↦ mkPlane (c * p 0 + s * p 1) (-s * p 0 + c * p 1)
  let rotInv : Plane → Plane := fun p ↦ mkPlane (c * p 0 - s * p 1) (s * p 0 + c * p 1)
  have hrot_inv : ∀ p : Plane, rotInv (rot p) = p := fun p ↦ by
    apply plane_ext
    · simp only [rotInv, rot, mkPlane_zero, mkPlane_one]
      have hid : c * (c * p 0 + s * p 1) - s * (-s * p 0 + c * p 1) = (c ^ 2 + s ^ 2) * p 0 := by
        ring
      rw [hid, hc2s2, one_mul]
    · simp only [rotInv, rot, mkPlane_zero, mkPlane_one]
      have hid : s * (c * p 0 + s * p 1) + c * (-s * p 0 + c * p 1) = (c ^ 2 + s ^ 2) * p 1 := by
        ring
      rw [hid, hc2s2, one_mul]
  have hrot_dist : ∀ p q : Plane, dist (rot p) (rot q) = dist p q := fun p q ↦ by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_plane, dist_sq_plane]
    simp only [rot, mkPlane_zero, mkPlane_one]
    have hid : (c * p 0 + s * p 1 - (c * q 0 + s * q 1)) ^ 2 +
        (-s * p 0 + c * p 1 - (-s * q 0 + c * q 1)) ^ 2 =
        (c ^ 2 + s ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
    rw [hid, hc2s2, one_mul]
  have hrotInv_dist : ∀ p q : Plane, dist (rotInv p) (rotInv q) = dist p q := fun p q ↦ by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_plane, dist_sq_plane]
    simp only [rotInv, mkPlane_zero, mkPlane_one]
    have hid : (c * p 0 - s * p 1 - (c * q 0 - s * q 1)) ^ 2 +
        (s * p 0 + c * p 1 - (s * q 0 + c * q 1)) ^ 2 =
        (c ^ 2 + s ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
    rw [hid, hc2s2, one_mul]
  have hhoriz : (rot I.source) 1 = (rot I.dest) 1 := by
    simp only [rot, mkPlane_one]
    by_cases hSD : I.source = I.dest
    · rw [hSD]
    · have hd : dist I.source I.dest ≠ 0 := (dist_pos.mpr hSD).ne'
      dsimp [c, s]
      simp only [hSD, ↓reduceIte]
      field_simp [hd]
      ring
  -- Build the rotated, speed-normalized positive-speed instance `J : Instance m`.
  let J : Instance m :=
    { source := rot I.source
      dest := rot I.dest
      pos := fun a ↦ rot (I.pos (idx a))
      speed := fun a ↦ I.speed (idx a) / vmin
      speed_nonneg := fun a ↦ div_nonneg (I.speed_nonneg _) hvmin_pos.le }
  have hJ_ge1 : ∀ a : Fin m, 1 ≤ J.speed a := fun a ↦
    (one_le_div hvmin_pos).mpr (hvmin_le a)
  -- Relate `optEucl J ≤ vmin * optEucl I` by dropping any zero-speed first hop and scaling.
  have hopt_le : optEucl J ≤ vmin * optEucl I := by
    rw [← div_le_iff₀' hvmin_pos]
    refine le_optEucl hpos fun sched ↦ ?_
    rw [div_le_iff₀' hvmin_pos]
    obtain ⟨k, hk, car, q, t, hsm, _, ht0, htm, hq0, hqk, htlast, hst, hlg⟩ :=
      exists_strictly_increasing_speed_chain dist_triangle sched
    have hcar_inj : Function.Injective car := fun a b hab ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd (by dsimp only; rw [hab]) (ne_of_lt (hsm hlt))
      · rfl
      · exact absurd (by dsimp only; rw [hab]) (ne_of_gt (hsm hgt))
    by_cases h0pos : 0 < I.speed (car ⟨0, hk⟩)
    · have hall_pos : ∀ j : Fin k, 0 < I.speed (car j) := fun j ↦ by
        rcases eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hjpos
        · have : j = ⟨0, hk⟩ := Fin.ext hj0.symm; rw [this]; exact h0pos
        · exact lt_trans h0pos (hsm (show (⟨0, hk⟩ : Fin k) < j from hjpos))
      let carJ : Fin k → Fin m := fun j ↦
        e.symm ⟨car j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_pos j⟩⟩
      have hcarJ_inj : Function.Injective carJ := fun a b hab ↦ by
        have hsub := e.symm.injective hab
        exact hcar_inj (congr_arg Subtype.val hsub)
      have hidx_carJ : ∀ j, idx (carJ j) = car j := fun j ↦ by
        dsimp [idx, carJ]; simp
      obtain ⟨sJ, hsJ⟩ := exists_schedule_of_chain_eucl J hk carJ hcarJ_inj
        (fun a ↦ rot (q a)) (fun a ↦ vmin * t a)
        (mul_nonneg hvmin_pos.le ht0)
        (fun a b hab ↦ mul_le_mul_of_nonneg_left (htm hab) hvmin_pos.le)
        (by rw [hq0]) (by rw [hqk])
        (fun j ↦ by
          change dist (rot (I.pos (idx (carJ j)))) (rot (q j.castSucc)) ≤
            I.speed (idx (carJ j)) / vmin * (vmin * t j.castSucc)
          rw [hrot_dist, hidx_carJ, ← mul_assoc, div_mul_cancel₀ _ hvmin_pos.ne']
          exact hst j)
        (fun j ↦ by
          change dist (rot (q j.castSucc)) (rot (q j.succ)) ≤
            I.speed (idx (carJ j)) / vmin * (vmin * t j.succ - vmin * t j.castSucc)
          rw [hrot_dist, hidx_carJ, ← mul_sub, ← mul_assoc, div_mul_cancel₀ _ hvmin_pos.ne']
          exact hlg j)
      have hle := optEucl_le_of_schedule sJ
      rw [hsJ, htlast] at hle
      exact hle
    · -- First carrier has speed `0`: either `k = 1` (contradicting `htriv`) or drop hop `0`.
      have h0eq : I.speed (car ⟨0, hk⟩) = 0 :=
        le_antisymm (not_lt.mp h0pos) (I.speed_nonneg _)
      by_cases hk1 : k = 1
      · exfalso
        have hst0 := hst ⟨0, hk⟩
        have hlg0 := hlg ⟨0, hk⟩
        have hc0 : (⟨0, hk⟩ : Fin k).castSucc = 0 := rfl
        have hs0 : (⟨0, hk⟩ : Fin k).succ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by simp [hk1])
        rw [hc0, hq0, h0eq, zero_mul] at hst0
        rw [hc0, hs0, hq0, hqk, h0eq, zero_mul] at hlg0
        have hp0 : I.pos (car ⟨0, hk⟩) = I.source :=
          dist_eq_zero.mp (le_antisymm hst0 dist_nonneg)
        have hSD : I.source = I.dest :=
          dist_eq_zero.mp (le_antisymm hlg0 dist_nonneg)
        exact htriv ⟨hSD, car ⟨0, hk⟩, hp0⟩
      · have hk2 : 1 < k := by omega
        let k' : ℕ := k - 1
        have hk' : 0 < k' := by omega
        have hk_eq : k' + 1 = k := by omega
        have hq1 : q ⟨1, by omega⟩ = I.source := by
          have hlg0 := hlg ⟨0, hk⟩
          have hc0 : (⟨0, hk⟩ : Fin k).castSucc = 0 := rfl
          have hs0 : (⟨0, hk⟩ : Fin k).succ = ⟨1, by omega⟩ := rfl
          rw [hc0, hs0, hq0, h0eq, zero_mul] at hlg0
          exact (dist_eq_zero.mp (le_antisymm hlg0 dist_nonneg)).symm
        have hshift_pos : ∀ j : Fin k', 0 < I.speed (car ⟨j.val + 1, by omega⟩) := fun j ↦ by
          have hlt : (⟨0, hk⟩ : Fin k) < ⟨j.val + 1, by omega⟩ := by
            change 0 < j.val + 1; omega
          have := hsm hlt
          linarith
        let carJ : Fin k' → Fin m := fun j ↦
          e.symm ⟨car ⟨j.val + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hshift_pos j⟩⟩
        have hcarJ_inj : Function.Injective carJ := fun a b hab ↦ by
          have hsub := e.symm.injective hab
          have heq := hcar_inj (congr_arg Subtype.val hsub)
          exact Fin.ext (by
            have := congr_arg Fin.val heq
            dsimp at this; omega)
        have hidx_carJ : ∀ j, idx (carJ j) = car ⟨j.val + 1, by omega⟩ := fun j ↦ by
          dsimp [idx, carJ]; simp
        obtain ⟨sJ, hsJ⟩ := exists_schedule_of_chain_eucl J hk' carJ hcarJ_inj
          (fun a ↦ rot (q ⟨a.val + 1, by omega⟩))
          (fun a ↦ vmin * t ⟨a.val + 1, by omega⟩)
          (mul_nonneg hvmin_pos.le (le_trans ht0 (htm (Nat.zero_le _))))
          (fun a b hab ↦ mul_le_mul_of_nonneg_left
            (htm (show (⟨a.val + 1, by omega⟩ : Fin (k + 1)) ≤ ⟨b.val + 1, by omega⟩ by
              change a.val + 1 ≤ b.val + 1; exact Nat.add_le_add_right hab 1))
            hvmin_pos.le)
          (by change rot (q ⟨1, by omega⟩) = rot I.source; rw [hq1])
          (by
            have hlast : (⟨k' + 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
              Fin.ext hk_eq
            change rot (q ⟨k' + 1, by omega⟩) = rot I.dest
            rw [hlast, hqk])
          (fun j ↦ by
            change dist (rot (I.pos (idx (carJ j)))) (rot (q ⟨j.val + 1, by omega⟩)) ≤
              I.speed (idx (carJ j)) / vmin * (vmin * t ⟨j.val + 1, by omega⟩)
            rw [hrot_dist, hidx_carJ, ← mul_assoc, div_mul_cancel₀ _ hvmin_pos.ne']
            exact hst ⟨j.val + 1, by omega⟩)
          (fun j ↦ by
            change dist (rot (q ⟨j.val + 1, by omega⟩)) (rot (q ⟨j.val + 2, by omega⟩)) ≤
              I.speed (idx (carJ j)) / vmin *
                (vmin * t ⟨j.val + 2, by omega⟩ - vmin * t ⟨j.val + 1, by omega⟩)
            rw [hrot_dist, hidx_carJ, ← mul_sub, ← mul_assoc, div_mul_cancel₀ _ hvmin_pos.ne']
            exact hlg ⟨j.val + 1, by omega⟩)
        have hle := optEucl_le_of_schedule sJ
        have hlast_t : t ⟨k' + 1, by omega⟩ = sched.totalTime := by
          have hlast : (⟨k' + 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
            Fin.ext hk_eq
          rw [hlast, htlast]
        rw [hsJ, hlast_t] at hle
        exact hle
  -- Apply `thm_grid_aligned` to `J` with scaled tolerance `vmin * ε'`, then pull back to `I`.
  obtain ⟨_, sJ, _, _, _, _, hsJ_le⟩ :=
    thm_grid_aligned hm J hJ_ge1 hhoriz (mul_pos hvmin_pos hε')
  let schedI : DeliverySchedule dist I :=
    { traj := fun i t ↦
        if hi : i ∈ posSet then rotInv (sJ.traj (e.symm ⟨i, hi⟩) (vmin * t))
        else I.pos i
      valid_traj := fun i ↦ by
        by_cases hi : i ∈ posSet
        · refine isValidTrajectory_of_bounds ?_ ?_
          · simp only [hi, ↓reduceDIte, mul_zero]
            rw [(sJ.valid_traj _).at_zero]
            change rotInv (rot (I.pos (idx (e.symm ⟨i, hi⟩)))) = I.pos i
            rw [hrot_inv]
            dsimp [idx]; simp
          · intro t₁ t₂ ht₁ ht₂
            simp only [hi, ↓reduceDIte]
            rw [hrotInv_dist]
            have hbd := (sJ.valid_traj (e.symm ⟨i, hi⟩)).dist_le
              (mul_nonneg hvmin_pos.le ht₁) (mul_nonneg hvmin_pos.le ht₂)
            have hspd : J.speed (e.symm ⟨i, hi⟩) = I.speed i / vmin := by
              change I.speed (idx (e.symm ⟨i, hi⟩)) / vmin = I.speed i / vmin
              dsimp [idx]; simp
            rw [hspd, ← mul_sub, abs_mul, abs_of_pos hvmin_pos] at hbd
            have hcancel : I.speed i / vmin * (vmin * |t₁ - t₂|) = I.speed i * |t₁ - t₂| := by
              field_simp [hvmin_pos.ne']
            linarith
        · simp only [hi, ↓reduceDIte]
          exact isValidTrajectory_const dist_self (I.pos i) (I.speed_nonneg i)
      hops := sJ.hops
      hops_pos := sJ.hops_pos
      carriers := fun j ↦ idx (sJ.carriers j)
      times := fun j ↦ sJ.times j / vmin
      t0_nonneg := div_nonneg sJ.t0_nonneg hvmin_pos.le
      times_mono := fun a b hab ↦ div_le_div_of_nonneg_right (sJ.times_mono hab) hvmin_pos.le
      pickup := by
        have hmem : idx (sJ.carriers ⟨0, sJ.hops_pos⟩) ∈ posSet := (e _).2
        simp only [hmem, ↓reduceDIte]
        have heq : e.symm ⟨idx (sJ.carriers ⟨0, sJ.hops_pos⟩), hmem⟩ =
            sJ.carriers ⟨0, sJ.hops_pos⟩ := by
          apply e.injective; simp [idx]
        rw [heq, mul_div_cancel₀ _ hvmin_pos.ne', sJ.pickup]
        exact hrot_inv I.source
      handover := fun j hj ↦ by
        have hmem1 : idx (sJ.carriers ⟨j, by omega⟩) ∈ posSet := (e _).2
        have hmem2 : idx (sJ.carriers ⟨j + 1, hj⟩) ∈ posSet := (e _).2
        simp only [hmem1, hmem2, ↓reduceDIte]
        have heq1 : e.symm ⟨idx (sJ.carriers ⟨j, by omega⟩), hmem1⟩ =
            sJ.carriers ⟨j, by omega⟩ := by apply e.injective; simp [idx]
        have heq2 : e.symm ⟨idx (sJ.carriers ⟨j + 1, hj⟩), hmem2⟩ =
            sJ.carriers ⟨j + 1, hj⟩ := by apply e.injective; simp [idx]
        rw [heq1, heq2, mul_div_cancel₀ _ hvmin_pos.ne', sJ.handover j hj]
      deliver := by
        have hmem : idx (sJ.carriers ⟨sJ.hops - 1, Nat.sub_lt sJ.hops_pos Nat.one_pos⟩) ∈ posSet :=
          (e _).2
        simp only [hmem, ↓reduceDIte]
        have heq : e.symm ⟨idx (sJ.carriers ⟨sJ.hops - 1,
            Nat.sub_lt sJ.hops_pos Nat.one_pos⟩), hmem⟩ =
            sJ.carriers ⟨sJ.hops - 1, Nat.sub_lt sJ.hops_pos Nat.one_pos⟩ := by
          apply e.injective; simp [idx]
        rw [heq, mul_div_cancel₀ _ hvmin_pos.ne', sJ.deliver]
        exact hrot_inv I.dest }
  refine ⟨schedI, ?_⟩
  have htime : schedI.totalTime = sJ.totalTime / vmin := by
    rw [schedI.totalTime_eq, sJ.totalTime_eq]
  rw [htime, div_le_iff₀' hvmin_pos]
  have hsq2_nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- **Theorem 3.1 (Asymptotic Grid-DP Complexity Bound)** (`main.tex:1021, 1068`):
With grid spacing `ε = Θ(ε' / n)` over a bounding square of side `Δ`, the grid has side count
`G ≤ 2 * n * (Δ / ε') + 2`, so `|V| = G²` vertices and `|E| ≤ 2 G²` edges; running `2n` rounds of
Dijkstra's algorithm (`O(n (|V| log |V| + |E|))` per Carvalho et al., 2019) uses
`O(n³ (Δ / ε')² log (n Δ / ε'))` operations. -/
theorem thm_grid_complexity :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Δ ε' : ℝ),
      1 ≤ n → 0 < Δ → 0 < ε' → 2 ≤ (n : ℝ) * (Δ / ε') →
      let G : ℝ := 2 * (n : ℝ) * (Δ / ε') + 2
      let V : ℝ := G ^ 2
      let E : ℝ := 2 * V
      (2 * (n : ℝ)) * (V * Real.log V + E) ≤
        C * (n : ℝ) ^ 3 * (Δ / ε') ^ 2 * Real.log ((n : ℝ) * (Δ / ε')) := by
  refine ⟨2000, by norm_num, fun n Δ ε' hn hΔ hε' hbig ↦ ?_⟩
  let x : ℝ := (n : ℝ) * (Δ / ε')
  have hx2 : 2 ≤ x := hbig
  have hx_pos : 0 < x := by linarith
  have hG_le : 2 * x + 2 ≤ 3 * x := by linarith
  have hG_pos : 0 < 2 * x + 2 := by linarith
  have hV_le : (2 * x + 2) ^ 2 ≤ 9 * x ^ 2 := by nlinarith
  have hV_pos : 0 < (2 * x + 2) ^ 2 := sq_pos_of_pos hG_pos
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogx : (1 / 2 : ℝ) ≤ Real.log x :=
    le_trans hlog2 (Real.log_le_log (by norm_num) hx2)
  have hlogV : Real.log ((2 * x + 2) ^ 2) ≤ 6 * Real.log x := by
    have h1 : Real.log ((2 * x + 2) ^ 2) ≤ Real.log (9 * x ^ 2) :=
      Real.log_le_log hV_pos hV_le
    have h9 : (9 : ℝ) * x ^ 2 ≤ x ^ 6 := by
      have hx4 : (16 : ℝ) ≤ x ^ 4 := by nlinarith
      nlinarith [sq_nonneg x]
    have h2 : Real.log (9 * x ^ 2) ≤ Real.log (x ^ 6) :=
      Real.log_le_log (by positivity) h9
    rw [Real.log_pow] at h2
    norm_num at h2
    linarith
  have hterm : (2 * x + 2) ^ 2 * Real.log ((2 * x + 2) ^ 2) + 2 * (2 * x + 2) ^ 2 ≤
      90 * x ^ 2 * Real.log x := by
    have hA : (2 * x + 2) ^ 2 * Real.log ((2 * x + 2) ^ 2) ≤ (9 * x ^ 2) * (6 * Real.log x) :=
      mul_le_mul hV_le hlogV (Real.log_nonneg (by nlinarith)) (by positivity)
    have hB : 2 * (2 * x + 2) ^ 2 ≤ 36 * x ^ 2 * Real.log x := by nlinarith
    nlinarith
  have hmul : (2 * (n : ℝ)) * ((2 * x + 2) ^ 2 * Real.log ((2 * x + 2) ^ 2) +
      2 * (2 * x + 2) ^ 2) ≤ (2 * (n : ℝ)) * (90 * x ^ 2 * Real.log x) :=
    mul_le_mul_of_nonneg_left hterm (by positivity)
  have hid : (2 * (n : ℝ)) * (90 * x ^ 2 * Real.log x) =
      180 * (n : ℝ) ^ 3 * (Δ / ε') ^ 2 * Real.log x := by dsimp [x]; ring
  have hrhs_nn : 0 ≤ (n : ℝ) ^ 3 * (Δ / ε') ^ 2 * Real.log x := by positivity
  dsimp only [x] at hmul hid hrhs_nn
  rw [← mul_assoc (2 : ℝ) (n : ℝ) (Δ / ε')] at hmul
  linarith

end Papers.arxiv_2109_12185

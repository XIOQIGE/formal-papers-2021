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

public import Papers.arxiv_2107_10454.EuclideanStructure

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid Quantization & Bottom-Up Quadtree Dynamic Program (`main.tex:501-510`)

This module provides the grid quantization, walk-reconstruction, and bottom-up quadtree dynamic
programming layers used by `EuclideanPTAS.lean` to prove `Lemma \ref{segTSP}` and
`Corollary \ref{thm:PTAS}` on the Euclidean plane:

* **Grid quantization & walk reconstruction**: `affineMap`, `gxCoord`/`gyCoord`,
  `exists_detour_walk`, `exists_filtered_walk`, `euclidSegPrev`, `joinOpenPrefix`, and
  `visitTime_shortcutWalk_le_of_split`.
* **Bottom-up quadtree DP (`EuclidDPState`, `euclidDPValid`)**: finite state space with explicit
  polynomial cardinality `card_euclidDPState`, proved sound (`euclidDPValid_sound`, via
  `gluesTo_sound`) and complete (`euclidDPValid_complete`, via `AroraCellDecomp`).
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators

/-! ### Affine Grid Scaling, Snapping, Detour Insertion & Segment Concatenation -/

section GridQuantization

/-- Affine map from shifted integer-grid coordinates `(x, y)` back to the Euclidean plane:
`p ↦ (x₀ + (ptX p - a) * g, y₀ + (ptY p - b) * g)`. -/
def affineMap (g x₀ y₀ : ℝ) (a b : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mkPt (x₀ + (ptX p - (a : ℝ)) * g) (y₀ + (ptY p - (b : ℝ)) * g)

theorem dist_affineMap {g : ℝ} (hg : 0 ≤ g) (x₀ y₀ : ℝ) (a b : ℕ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (affineMap g x₀ y₀ a b p) (affineMap g x₀ y₀ a b q) = g * dist p q := by
  rw [dist_eq_sqrt, dist_eq_sqrt]
  have hsq :
      (ptX (affineMap g x₀ y₀ a b p) - ptX (affineMap g x₀ y₀ a b q)) ^ 2 +
      (ptY (affineMap g x₀ y₀ a b p) - ptY (affineMap g x₀ y₀ a b q)) ^ 2 =
      g ^ 2 * ((ptX p - ptX q) ^ 2 + (ptY p - ptY q) ^ 2) := by
    unfold affineMap
    simp only [ptX_mkPt, ptY_mkPt]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg]

theorem walkLen_map_affineMap {g : ℝ} (hg : 0 ≤ g) (x₀ y₀ : ℝ) (a b : ℕ) :
    ∀ w : List (EuclideanSpace ℝ (Fin 2)),
      walkLen (w.map (affineMap g x₀ y₀ a b)) = g * walkLen w
  | [] => by simp
  | [_] => by simp
  | p :: q :: tl => by
    simp only [List.map_cons, walkLen_cons_cons]
    have hih := walkLen_map_affineMap hg x₀ y₀ a b (q :: tl)
    simp only [List.map_cons] at hih
    rw [dist_affineMap hg, hih, mul_add]

/-- Integer `x`-grid coordinate `⌊(ptX p - x₀) / g⌋₊`. -/
noncomputable def gxCoord (g x₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  ⌊(ptX p - x₀) / g⌋₊

/-- Integer `y`-grid coordinate `⌊(ptY p - y₀) / g⌋₊`. -/
noncomputable def gyCoord (g y₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  ⌊(ptY p - y₀) / g⌋₊

theorem gxCoord_lt {g Tmax : ℝ} (hg : 0 < g) {s p : EuclideanSpace ℝ (Fin 2)}
    (hx : |ptX p - ptX s| ≤ Tmax) :
    gxCoord g (ptX s - Tmax) p < 2 ^ (Nat.clog 2 (⌊2 * Tmax / g⌋₊ + 2)) := by
  have hle : (ptX p - (ptX s - Tmax)) / g ≤ 2 * Tmax / g := by
    have h1 := (abs_le.mp hx).2
    exact div_le_div_of_nonneg_right (by linarith) hg.le
  have hfl : gxCoord g (ptX s - Tmax) p ≤ ⌊2 * Tmax / g⌋₊ :=
    Nat.floor_mono hle
  have hpow : ⌊2 * Tmax / g⌋₊ + 2 ≤ 2 ^ (Nat.clog 2 (⌊2 * Tmax / g⌋₊ + 2)) :=
    Nat.le_pow_clog (by omega : 1 < 2) _
  omega

theorem gyCoord_lt {g Tmax : ℝ} (hg : 0 < g) {s p : EuclideanSpace ℝ (Fin 2)}
    (hy : |ptY p - ptY s| ≤ Tmax) :
    gyCoord g (ptY s - Tmax) p < 2 ^ (Nat.clog 2 (⌊2 * Tmax / g⌋₊ + 2)) := by
  have hle : (ptY p - (ptY s - Tmax)) / g ≤ 2 * Tmax / g := by
    have h1 := (abs_le.mp hy).2
    exact div_le_div_of_nonneg_right (by linarith) hg.le
  have hfl : gyCoord g (ptY s - Tmax) p ≤ ⌊2 * Tmax / g⌋₊ :=
    Nat.floor_mono hle
  have hpow : ⌊2 * Tmax / g⌋₊ + 2 ≤ 2 ^ (Nat.clog 2 (⌊2 * Tmax / g⌋₊ + 2)) :=
    Nat.le_pow_clog (by omega : 1 < 2) _
  omega

theorem dist_snap_grid_le {g Tmax : ℝ} (hg : 0 < g) {s p : EuclideanSpace ℝ (Fin 2)}
    (hx : |ptX p - ptX s| ≤ Tmax) (hy : |ptY p - ptY s| ≤ Tmax) (a b : ℕ) :
    dist p (affineMap g (ptX s - Tmax) (ptY s - Tmax) a b
      (mkPt ((gxCoord g (ptX s - Tmax) p + a : ℕ) : ℝ)
            ((gyCoord g (ptY s - Tmax) p + b : ℕ) : ℝ))) ≤ 2 * g := by
  set x₀ := ptX s - Tmax
  set y₀ := ptY s - Tmax
  have hx0 : 0 ≤ (ptX p - x₀) / g := div_nonneg (by linarith [(abs_le.mp hx).1]) hg.le
  have hy0 : 0 ≤ (ptY p - y₀) / g := div_nonneg (by linarith [(abs_le.mp hy).1]) hg.le
  have hgx_lo : (gxCoord g x₀ p : ℝ) * g ≤ ptX p - x₀ :=
    (le_div_iff₀ hg).mp (Nat.floor_le hx0)
  have hgx_hi : ptX p - x₀ < ((gxCoord g x₀ p : ℝ) + 1) * g :=
    (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)
  have hgy_lo : (gyCoord g y₀ p : ℝ) * g ≤ ptY p - y₀ :=
    (le_div_iff₀ hg).mp (Nat.floor_le hy0)
  have hgy_hi : ptY p - y₀ < ((gyCoord g y₀ p : ℝ) + 1) * g :=
    (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)
  have hdx : |ptX p - ptX (affineMap g x₀ y₀ a b
      (mkPt ((gxCoord g x₀ p + a : ℕ) : ℝ) ((gyCoord g y₀ p + b : ℕ) : ℝ)))| ≤ g := by
    unfold affineMap
    simp only [ptX_mkPt, Nat.cast_add, add_sub_cancel_right]
    rw [abs_le]
    constructor <;> linarith
  have hdy : |ptY p - ptY (affineMap g x₀ y₀ a b
      (mkPt ((gxCoord g x₀ p + a : ℕ) : ℝ) ((gyCoord g y₀ p + b : ℕ) : ℝ)))| ≤ g := by
    unfold affineMap
    simp only [ptY_mkPt, Nat.cast_add, add_sub_cancel_right]
    rw [abs_le]
    constructor <;> linarith
  exact (dist_le_abs_sub_add _ _).trans (by linarith)

/-- Inserting round-trip detours `[x, v, x]` for each target `v ∈ L` near some vertex `x ∈ w`
preserves endpoints, visits every `v ∈ L`, and adds at most `2 * L.length * δ` to `walkLen w`. -/
theorem exists_detour_walk {X : Type*} [PseudoMetricSpace X] {a₀ b₀ : X} {δ : ℝ}
    (hδ : 0 ≤ δ) (w : List X) (hhd : w.head? = some a₀) (hgl : w.getLast? = some b₀) :
    ∀ L : List X, (∀ v ∈ L, ∃ x ∈ w, dist v x ≤ δ) →
      ∃ w' : List X, w'.head? = some a₀ ∧ w'.getLast? = some b₀ ∧
        (∀ x ∈ w, x ∈ w') ∧ (∀ v ∈ L, v ∈ w') ∧
        walkLen w' ≤ walkLen w + 2 * (L.length : ℝ) * δ
  | [], _ => ⟨w, hhd, hgl, fun _ h ↦ h, fun _ h ↦ absurd h (List.not_mem_nil), by simp⟩
  | v :: tl, hL => by
    obtain ⟨w₁, h1hd, h1gl, h1w, h1tl, h1len⟩ :=
      exists_detour_walk hδ w hhd hgl tl fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)
    obtain ⟨x, hxw, hdx⟩ := hL v List.mem_cons_self
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem (h1w x hxw)
    let w' := pre ++ x :: v :: x :: suf
    refine ⟨w', ?_, ?_, ?_, ?_, ?_⟩
    · cases pre with
      | nil => simpa [w'] using h1hd
      | cons p pt => simpa [w'] using h1hd
    · dsimp only [w']
      have hne1 : x :: v :: x :: suf ≠ [] := List.cons_ne_nil _ _
      have hne2 : x :: suf ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_append_of_ne_nil _ hne1]
      rw [List.getLast?_append_of_ne_nil _ hne2] at h1gl
      cases suf with
      | nil => simpa using h1gl
      | cons s st => simpa using h1gl
    · intro y hy
      have hy1 := h1w y hy
      rcases List.mem_append.mp hy1 with hpre | hsuf
      · exact List.mem_append_left _ hpre
      · rcases List.mem_cons.mp hsuf with rfl | hst
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hst)))
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hutl
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · have hu1 := h1tl u hutl
        rcases List.mem_append.mp hu1 with hpre | hsuf
        · exact List.mem_append_left _ hpre
        · rcases List.mem_cons.mp hsuf with rfl | hst
          · exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hst)))
    · have hlen' : walkLen w' = walkLen (pre ++ x :: suf) + 2 * dist v x := by
        dsimp only [w']
        rw [walkLen_append_cons pre x (v :: x :: suf), walkLen_append_cons pre x suf,
          walkLen_cons_cons x v (x :: suf), walkLen_cons_cons v x suf, dist_comm x v]
        ring
      rw [hlen', List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- Filter a walk `w` in `X` to an isometric embedded subspace `ι : V ↪ X`, preserving endpoints
and all covered vertices in `A` while never increasing `walkLen`. -/
theorem exists_filtered_walk {V X : Type*} [PseudoMetricSpace V] [PseudoMetricSpace X]
    (ι : V → X) (hinj : Function.Injective ι) (hiso : ∀ u v : V, dist (ι u) (ι v) = dist u v)
    {u₀ u₁ : V} {A : Finset V} (w : List X) (hhd : w.head? = some (ι u₀))
    (hgl : w.getLast? = some (ι u₁)) (hcov : ∀ v ∈ A, ι v ∈ w) :
    ∃ u : List V, u.head? = some u₀ ∧ u.getLast? = some u₁ ∧
      (∀ v ∈ A, v ∈ u) ∧ walkLen u ≤ walkLen w := by
  classical
  let f : X → Option V := fun x ↦ if h : ∃ v : V, ι v = x then some (Classical.choose h) else none
  have hf_img : ∀ v : V, f (ι v) = some v := fun v ↦ by
    have hex : ∃ y : V, ι y = ι v := ⟨v, rfl⟩
    dsimp only [f]
    split_ifs
    exact congrArg some (hinj (Classical.choose_spec hex))
  have hsub : ∀ l : List X, ((l.filterMap f).map ι).Sublist l := by
    intro l; induction l with
    | nil => simp
    | cons x tl ih =>
      rw [List.filterMap_cons]
      dsimp only [f]
      split_ifs with h
      · rw [List.map_cons, Classical.choose_spec h]
        exact List.Sublist.cons_cons x ih
      · exact List.Sublist.cons x ih
  have hwalk_iso : ∀ l : List V, walkLen (l.map ι) = walkLen l := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih =>
      cases tl with
      | nil => simp
      | cons b tl' =>
        simp only [List.map_cons, walkLen_cons_cons] at ih ⊢
        rw [hiso, ih]
  let u := w.filterMap f
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · cases w with
    | nil => simp at hhd
    | cons x tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst x
      simp [u, hf_img u₀]
  · have hne : w ≠ [] := fun h ↦ by rw [h] at hhd; simp at hhd
    have hsp : w = w.dropLast ++ [ι u₁] := by
      have h1 := (List.dropLast_append_getLast hne).symm
      rw [List.getLast?_eq_some_getLast hne] at hgl
      rwa [Option.some.inj hgl] at h1
    have hu_eq : u = w.dropLast.filterMap f ++ [u₁] := by
      dsimp only [u]; conv_lhs => rw [hsp]
      rw [List.filterMap_append]; simp [hf_img u₁]
    rw [hu_eq]; simp
  · intro v hv
    exact List.mem_filterMap.mpr ⟨ι v, hcov v hv, hf_img v⟩
  · rw [← hwalk_iso u]
    exact walkLen_sublist_le (hsub w)

/-- Previous segment endpoint on `V` (`s` for segment `0`, `ep (q - 1)` for `q > 0`). -/
@[expose] def euclidSegPrev {V : Type*} {k : ℕ} (s : V) (ep : Fin k → V) (q : Fin k) : V :=
  if h : q.val = 0 then s else ep ⟨q.val - 1, by omega⟩

theorem euclidSegPrev_eq_ite {V : Type*} {k : ℕ} (s : V) (ep : Fin k → V) (q : Fin k) :
    euclidSegPrev s ep q = if _h : q.val = 0 then s else ep ⟨q.val - 1, by omega⟩ := rfl

/-- Concatenate `m ≤ k` endpoint-matched segment walks `u : Fin k → List V` into a single open
walk starting at `s`. -/
def joinOpenPrefix {V : Type*} {k : ℕ} (s : V) (u : Fin k → List V) :
    ∀ m : ℕ, m ≤ k → List V
  | 0, _ => [s]
  | m + 1, hm => (joinOpenPrefix s u m (by omega)).dropLast ++ u ⟨m, hm⟩

theorem joinOpenPrefix_spec {V : Type*} [PseudoMetricSpace V] {k : ℕ}
    (s : V) (ep : Fin k → V) (u : Fin k → List V)
    (hhd : ∀ q : Fin k, (u q).head? = some (euclidSegPrev s ep q))
    (hgl : ∀ q : Fin k, (u q).getLast? = some (ep q)) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (joinOpenPrefix s u m hm).head? = some s ∧
      (joinOpenPrefix s u m hm).getLast? =
        some (if h : m = 0 then s else ep ⟨m - 1, by omega⟩) ∧
      (∀ (j : Fin k), j.val < m → ∀ v ∈ u j, v ∈ joinOpenPrefix s u m hm) ∧
      walkLen (joinOpenPrefix s u m hm) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < m), walkLen (u j)
  | 0, _ => by
    refine ⟨rfl, rfl, fun j hj ↦ by omega, ?_⟩
    have hem : (Finset.univ.filter fun j : Fin k ↦ j.val < 0) = ∅ := by ext j; simp
    rw [hem, Finset.sum_empty]; simp [joinOpenPrefix]
  | m + 1, hm => by
    obtain ⟨ih_hd, ih_gl, ih_mem, ih_len⟩ :=
      joinOpenPrefix_spec s ep u hhd hgl m (by omega)
    set prev := joinOpenPrefix s u m (by omega)
    set q : Fin k := ⟨m, hm⟩
    have hprev_ne : prev ≠ [] := fun h ↦ by rw [h] at ih_hd; simp at ih_hd
    have hmatch : euclidSegPrev s ep q = if h : m = 0 then s else ep ⟨m - 1, by omega⟩ := by
      unfold euclidSegPrev; split_ifs <;> rfl
    have hprev_last : prev.getLast hprev_ne = euclidSegPrev s ep q := by
      rw [List.getLast?_eq_some_getLast hprev_ne] at ih_gl
      rw [hmatch]
      exact Option.some.inj ih_gl
    have hprev_sp : prev = prev.dropLast ++ [euclidSegPrev s ep q] := by
      have h1 := (List.dropLast_append_getLast hprev_ne).symm; rwa [hprev_last] at h1
    have hu_hd := hhd q
    have hu_ne : u q ≠ [] := fun h ↦ by rw [h] at hu_hd; simp at hu_hd
    cases hu_eq : u q with
    | nil => exact absurd hu_eq hu_ne
    | cons b tl =>
      have hb : b = euclidSegPrev s ep q := by
        rw [hu_eq, List.head?_cons] at hu_hd; exact Option.some.inj hu_hd
      subst b
      have hjoin_def : joinOpenPrefix s u (m + 1) hm = prev.dropLast ++ u q := by
        unfold joinOpenPrefix; rfl
      have hjoin_eq : joinOpenPrefix s u (m + 1) hm = prev ++ tl := by
        rw [hjoin_def, hu_eq, ← List.singleton_append, ← List.append_assoc, ← hprev_sp]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hjoin_eq, List.head?_append_of_ne_nil _ hprev_ne]; exact ih_hd
      · rw [hjoin_def, List.getLast?_append_of_ne_nil _ hu_ne]; exact hgl q
      · intro j hj v hv
        by_cases hjm : j.val < m
        · rw [hjoin_eq]; exact List.mem_append_left _ (ih_mem j hjm v hv)
        · have hjeq : j = q := Fin.ext (by dsimp [q]; omega)
          subst hjeq
          rw [hjoin_def]
          exact List.mem_append_right _ hv
      · have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < m + 1) =
            insert q (Finset.univ.filter fun j : Fin k ↦ j.val < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, q]; omega
        have hnot : q ∉ Finset.univ.filter fun j : Fin k ↦ j.val < m := by simp [q]
        rw [hfilt, Finset.sum_insert hnot, ← ih_len, hjoin_def,
          walkLen_dropLast_append (hmatch ▸ ih_gl) (hhd q), add_comm]

theorem joinOpenPrefix_prefix {V : Type*} [PseudoMetricSpace V] {k : ℕ} (s : V) (ep : Fin k → V)
    (u : Fin k → List V) (hhd : ∀ q : Fin k, (u q).head? = some (euclidSegPrev s ep q))
    (hgl : ∀ q : Fin k, (u q).getLast? = some (ep q)) :
    ∀ {m₁ m₂ : ℕ} (_hle : m₁ ≤ m₂) (hm₂ : m₂ ≤ k),
      ∃ suf : List V, joinOpenPrefix s u m₂ hm₂ = joinOpenPrefix s u m₁ (by omega) ++ suf
  | m₁, m₂, hle, hm₂ => by
    induction m₂ with
    | zero =>
      have h0 : m₁ = 0 := by omega
      subst h0; exact ⟨[], by simp⟩
    | succ m ih =>
      by_cases heq : m₁ = m + 1
      · subst heq; exact ⟨[], by simp⟩
      · obtain ⟨suf₁, hsuf₁⟩ := ih (by omega) (by omega)
        set prev := joinOpenPrefix s u m (by omega)
        have hgl_prev : prev.getLast? =
            some (if h : m = 0 then s else ep ⟨m - 1, by omega⟩) :=
          (joinOpenPrefix_spec s ep u hhd hgl m (by omega)).2.1
        have hprev_ne : prev ≠ [] := fun h ↦ by rw [h] at hgl_prev; simp at hgl_prev
        have hmatch : euclidSegPrev s ep ⟨m, hm₂⟩ =
            if h : m = 0 then s else ep ⟨m - 1, by omega⟩ := by
          unfold euclidSegPrev; split_ifs <;> rfl
        have hprev_last : prev.getLast hprev_ne = euclidSegPrev s ep ⟨m, hm₂⟩ := by
          rw [List.getLast?_eq_some_getLast hprev_ne] at hgl_prev
          rw [hmatch]; exact Option.some.inj hgl_prev
        have hprev_sp : prev = prev.dropLast ++ [euclidSegPrev s ep ⟨m, hm₂⟩] := by
          have h1 := (List.dropLast_append_getLast hprev_ne).symm; rwa [hprev_last] at h1
        have hu_hd := hhd ⟨m, hm₂⟩
        cases hu_eq : u ⟨m, hm₂⟩ with
        | nil => rw [hu_eq] at hu_hd; simp at hu_hd
        | cons b tl =>
          have hb : b = euclidSegPrev s ep ⟨m, hm₂⟩ := by
            rw [hu_eq, List.head?_cons] at hu_hd; exact Option.some.inj hu_hd
          subst b
          refine ⟨suf₁ ++ tl, ?_⟩
          have hjoin_def : joinOpenPrefix s u (m + 1) hm₂ = prev.dropLast ++ u ⟨m, hm₂⟩ := by
            unfold joinOpenPrefix; rfl
          rw [hjoin_def, hu_eq, ← List.singleton_append, ← List.append_assoc, ← hprev_sp, hsuf₁,
            List.append_assoc]

theorem visitTime_shortcutWalk_le_of_split {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {s : V} {w pre suf : List V} (hw : w.head? = some s) (hsp : w = pre ++ suf)
    {v : V} (hv : v ∈ pre) :
    visitTime (shortcutWalk w hw) v ≤ walkLen pre := by
  have hex : ∀ (l : List V) (x : V), x ∈ l → ∃ p q, l = p ++ x :: q ∧ x ∉ p := by
    classical
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons a tl ih =>
      intro x hx
      by_cases hxa : x = a
      · exact ⟨[], tl, by simp [hxa], by simp⟩
      · obtain ⟨p, q, rfl, hxp⟩ := ih x ((List.mem_cons.mp hx).resolve_left hxa)
        exact ⟨a :: p, q, rfl, by simp [hxa, hxp]⟩
  obtain ⟨p, q, hpre, hvp⟩ := hex pre v hv
  have hw_sp : w = p ++ v :: (q ++ suf) := by rw [hsp, hpre, List.append_assoc, List.cons_append]
  calc visitTime (shortcutWalk w hw) v
      ≤ walkLen (p ++ [v]) := visitTime_shortcutWalk_le_of_prefix hw hw_sp hvp
    _ ≤ walkLen (p ++ v :: q) := by
        conv_rhs => rw [walkLen_append_cons]
        linarith [walkLen_nonneg (v :: q)]
    _ = walkLen pre := by rw [← hpre]

end GridQuantization

/-! ### Bottom-Up Quadtree Dynamic Program (`EuclidDPState`, Soundness & Completeness) -/

section QuadtreeDP

/-- Bounded-length tag list stored in a quadtree DP cell state (`≤ R_cap` endpoint pairs). -/
abbrev BoundedTagList (m R_cap : ℕ) :=
  Σ r : Fin (R_cap + 1), Fin r.val → EndpointTag m × EndpointTag m

/-- Convert a `BoundedTagList` to a `List (EndpointTag m × EndpointTag m)`. -/
def tagListOf {m R_cap : ℕ} (t : BoundedTagList m R_cap) :
    List (EndpointTag m × EndpointTag m) :=
  List.ofFn t.2

/-- Pack any tag list of length `≤ R_cap` into a `BoundedTagList m R_cap`. -/
def toBoundedTagList {m R_cap : ℕ} (L : List (EndpointTag m × EndpointTag m))
    (hL : L.length ≤ R_cap) : BoundedTagList m R_cap :=
  ⟨⟨L.length, Nat.lt_succ_of_le hL⟩, fun i ↦ L[i.val]'i.isLt⟩

theorem tagListOf_toBoundedTagList {m R_cap : ℕ}
    (L : List (EndpointTag m × EndpointTag m)) (hL : L.length ≤ R_cap) :
    tagListOf (toBoundedTagList L hL) = L := by
  unfold tagListOf toBoundedTagList
  exact List.ofFn_getElem

/-- DP state at a quadtree cell `(ℓ, cx, cy)` tracking all `k` segments simultaneously:
per-segment bounded portal-tag pairing lists, quantized length budgets, and first-visit counts. -/
@[ext]
structure EuclidDPState (k m R_cap n B : ℕ) where
  /-- Portal-tag pairing list (at most `R_cap` pairs) for each segment `q : Fin k`. -/
  tags : Fin k → BoundedTagList m R_cap
  /-- Quantized grid-unit length budget inside the cell for each segment `q : Fin k`. -/
  budget : Fin k → Fin (B + 1)
  /-- Number of planar points in the cell first covered by segment `q : Fin k`. -/
  firstCnt : Fin k → Fin (n + 1)
deriving DecidableEq

instance instFintypeEuclidDPState (k m R_cap n B : ℕ) :
    Fintype (EuclidDPState k m R_cap n B) :=
  Fintype.ofEquiv
    ((Fin k → BoundedTagList m R_cap) × (Fin k → Fin (B + 1)) × (Fin k → Fin (n + 1)))
    { toFun := fun ⟨t, b, f⟩ ↦ ⟨t, b, f⟩
      invFun := fun st ↦ ⟨st.tags, st.budget, st.firstCnt⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Exact polynomial state-space size of `EuclidDPState k m R_cap n B`. -/
theorem card_euclidDPState (k m R_cap n B : ℕ) :
    Fintype.card (EuclidDPState k m R_cap n B) =
      (∑ r : Fin (R_cap + 1), ((4 * m + 6) ^ 2) ^ r.val) ^ k * (B + 1) ^ k * (n + 1) ^ k := by
  have h1 : Fintype.card (EuclidDPState k m R_cap n B) =
      Fintype.card ((Fin k → BoundedTagList m R_cap) ×
        (Fin k → Fin (B + 1)) × (Fin k → Fin (n + 1))) :=
    Fintype.card_congr
      { toFun := fun st ↦ ⟨st.tags, st.budget, st.firstCnt⟩
        invFun := fun ⟨t, b, f⟩ ↦ ⟨t, b, f⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have htag : Fintype.card (BoundedTagList m R_cap) =
      ∑ r : Fin (R_cap + 1), ((4 * m + 6) ^ 2) ^ r.val := by
    unfold BoundedTagList
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_prod, card_endpointTag, sq]
  rw [h1, Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi,
    Fintype.card_pi, Finset.prod_const, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, htag, Fintype.card_fin, Fintype.card_fin, mul_assoc]

/-- Geometric endpoint pairs of a cell's tag list for segment `q`. -/
noncomputable def cellTagPts (D ℓ cx cy m R_cap : ℕ)
    (pS pE : EuclideanSpace ℝ (Fin 2)) (t : BoundedTagList m R_cap) :
    List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (tagListOf t).map fun e ↦ (tagPt D ℓ cx cy m pS pE e.1, tagPt D ℓ cx cy m pS pE e.2)

/-- When a cell's tag list is the singleton `[(segStart, segEnd)]`, `cellTagPts` evaluates to
`[(pS, pE)]`. -/
theorem cellTagPts_singleton_seg {D ℓ cx cy m R_cap : ℕ}
    {pS pE : EuclideanSpace ℝ (Fin 2)} {t : BoundedTagList m R_cap}
    (ht : tagListOf t = [(EndpointTag.segStart, EndpointTag.segEnd)]) :
    cellTagPts D ℓ cx cy m R_cap pS pE t = [(pS, pE)] := by
  simp [cellTagPts, ht, tagPt_segStart, tagPt_segEnd]

/-- Bottom-up quadtree DP validity predicate at cell `(ℓ, cx, cy)` indexed by height `rem = D - ℓ`
above the leaf level (`rem = 0` is a leaf cell; `rem = D` is the root cell `(0, 0, 0)`). -/
def euclidDPValid (D k m R_cap n B : ℕ)
    (pS pE : Fin k → EuclideanSpace ℝ (Fin 2)) (Δ : ℝ)
    (leafCount : Fin (2 ^ D) → Fin (2 ^ D) → ℕ) :
    (rem cx cy : ℕ) → EuclidDPState k m R_cap n B → Prop
  | 0, cx, cy, st =>
    ∃ (hcx : cx < 2 ^ D) (hcy : cy < 2 ^ D) (vis : Fin k → Bool),
      (∀ q : Fin k,
        let pts := cellTagPts D D cx cy m R_cap (pS q) (pE q) (st.tags q)
        if vis q then
          ∃ i0 : Fin pts.length,
            ∑ j : Fin pts.length,
              (if j = i0 then
                dist (pts[j.val]'j.isLt).1 (leafCenter ⟨cx, hcx⟩ ⟨cy, hcy⟩) +
                  dist (leafCenter ⟨cx, hcx⟩ ⟨cy, hcy⟩) (pts[j.val]'j.isLt).2
              else dist (pts[j.val]'j.isLt).1 (pts[j.val]'j.isLt).2) ≤
              ((st.budget q).val : ℝ) * Δ
        else
          ∑ j : Fin pts.length, dist (pts[j.val]'j.isLt).1 (pts[j.val]'j.isLt).2 ≤
            ((st.budget q).val : ℝ) * Δ) ∧
      (∀ q : Fin k,
        (st.firstCnt q).val =
          if vis q = true ∧ ∀ q' : Fin k, q' < q → vis q' = false then
            leafCount ⟨cx, hcx⟩ ⟨cy, hcy⟩
          else 0)
  | rem + 1, cx, cy, st =>
    let ℓ := D - (rem + 1)
    ∃ st00 st10 st01 st11 : EuclidDPState k m R_cap n B,
      euclidDPValid D k m R_cap n B pS pE Δ leafCount rem (2 * cx) (2 * cy) st00 ∧
      euclidDPValid D k m R_cap n B pS pE Δ leafCount rem (2 * cx + 1) (2 * cy) st10 ∧
      euclidDPValid D k m R_cap n B pS pE Δ leafCount rem (2 * cx) (2 * cy + 1) st01 ∧
      euclidDPValid D k m R_cap n B pS pE Δ leafCount rem (2 * cx + 1) (2 * cy + 1) st11 ∧
      (∀ q : Fin k,
        GluesTo
          (cellTagPts D (ℓ + 1) (2 * cx) (2 * cy) m R_cap (pS q) (pE q) (st00.tags q) ++
           cellTagPts D (ℓ + 1) (2 * cx + 1) (2 * cy) m R_cap (pS q) (pE q) (st10.tags q) ++
           cellTagPts D (ℓ + 1) (2 * cx) (2 * cy + 1) m R_cap (pS q) (pE q) (st01.tags q) ++
           cellTagPts D (ℓ + 1) (2 * cx + 1) (2 * cy + 1) m R_cap (pS q) (pE q) (st11.tags q))
          (cellTagPts D ℓ cx cy m R_cap (pS q) (pE q) (st.tags q))) ∧
      (∀ q : Fin k,
        (st.budget q).val = (st00.budget q).val + (st10.budget q).val +
          (st01.budget q).val + (st11.budget q).val) ∧
      (∀ q : Fin k,
        (st.firstCnt q).val = (st00.firstCnt q).val + (st10.firstCnt q).val +
          (st01.firstCnt q).val + (st11.firstCnt q).val)

private theorem list_ofFn_sum {n : ℕ} (f : Fin n → ℝ) :
    (List.ofFn f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- **Soundness of the quadtree DP**: any state satisfying `euclidDPValid` at `(D - rem, cx, cy)`
realizes grid walks matching `cellTagPts`, with total length `≤ budget * Δ`, visiting
pairwise-disjoint leaf sets `claimed q` inside the cell whose `leafCount` sum is `firstCnt q`. -/
theorem euclidDPValid_sound {D k m R_cap n B : ℕ}
    {pS pE : Fin k → EuclideanSpace ℝ (Fin 2)} {Δ : ℝ}
    {leafCount : Fin (2 ^ D) → Fin (2 ^ D) → ℕ} :
    ∀ (rem : ℕ), rem ≤ D → ∀ (cx cy : ℕ) (st : EuclidDPState k m R_cap n B),
      euclidDPValid D k m R_cap n B pS pE Δ leafCount rem cx cy st →
      ∃ (ws : Fin k → List (List (EuclideanSpace ℝ (Fin 2))))
        (claimed : Fin k → Finset (Fin (2 ^ D) × Fin (2 ^ D))),
        (∀ q : Fin k,
          ∃ hlen : (ws q).length =
            (cellTagPts D (D - rem) cx cy m R_cap (pS q) (pE q) (st.tags q)).length,
          ∀ (i : ℕ)
            (hi : i < (cellTagPts D (D - rem) cx cy m R_cap (pS q) (pE q) (st.tags q)).length),
            WalkMatches ((ws q)[i]'(hlen ▸ hi))
              ((cellTagPts D (D - rem) cx cy m R_cap (pS q) (pE q) (st.tags q))[i]'hi)) ∧
        (∀ q : Fin k, ((ws q).map walkLen).sum ≤ ((st.budget q).val : ℝ) * Δ) ∧
        (∀ q : Fin k, ∀ p ∈ claimed q, p.1.val / 2 ^ rem = cx ∧ p.2.val / 2 ^ rem = cy) ∧
        (Pairwise fun q₁ q₂ : Fin k ↦ Disjoint (claimed q₁) (claimed q₂)) ∧
        (∀ q : Fin k, ∀ p ∈ claimed q, ∃ w ∈ ws q, leafCenter p.1 p.2 ∈ w) ∧
        (∀ q : Fin k, ∑ p ∈ claimed q, leafCount p.1 p.2 = (st.firstCnt q).val) := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro _ cx cy st hval
    obtain ⟨hcx, hcy, vis, hbd, hfc⟩ := hval
    let lx : Fin (2 ^ D) := ⟨cx, hcx⟩
    let ly : Fin (2 ^ D) := ⟨cy, hcy⟩
    have hws_q : ∀ q : Fin k,
        let pts := cellTagPts D D cx cy m R_cap (pS q) (pE q) (st.tags q)
        ∃ (wL : List (List (EuclideanSpace ℝ (Fin 2)))) (hlen : wL.length = pts.length),
          (∀ (i : ℕ) (hi : i < pts.length), WalkMatches (wL[i]'(hlen ▸ hi)) (pts[i]'hi)) ∧
          (wL.map walkLen).sum ≤ ((st.budget q).val : ℝ) * Δ ∧
          (vis q = true → ∃ w ∈ wL, leafCenter lx ly ∈ w) := by
      intro q
      set pts := cellTagPts D D cx cy m R_cap (pS q) (pE q) (st.tags q)
      have hq := hbd q
      dsimp only at hq
      by_cases hv : vis q = true
      · simp only [hv, ↓reduceIte] at hq
        obtain ⟨i0, hi0⟩ := hq
        let wL : List (List (EuclideanSpace ℝ (Fin 2))) :=
          List.ofFn fun j : Fin pts.length ↦
            if j = i0 then [(pts[j.val]'j.isLt).1, leafCenter lx ly, (pts[j.val]'j.isLt).2]
            else [(pts[j.val]'j.isLt).1, (pts[j.val]'j.isLt).2]
        refine ⟨wL, by simp [wL], fun i hi ↦ ?_, ?_, fun _ ↦ ?_⟩
        · dsimp only [wL]
          rw [List.getElem_ofFn]
          split_ifs <;> exact walkMatches_of_endpoints rfl rfl
        · have hmap : wL.map walkLen = List.ofFn fun j : Fin pts.length ↦
              if j = i0 then
                dist (pts[j.val]'j.isLt).1 (leafCenter lx ly) +
                  dist (leafCenter lx ly) (pts[j.val]'j.isLt).2
              else dist (pts[j.val]'j.isLt).1 (pts[j.val]'j.isLt).2 := by
            dsimp only [wL]
            rw [List.map_ofFn]
            congr 1; funext j
            dsimp only [Function.comp_def]
            split_ifs <;> simp
          rw [hmap, list_ofFn_sum]
          exact hi0
        · refine ⟨[(pts[i0.val]'i0.isLt).1, leafCenter lx ly, (pts[i0.val]'i0.isLt).2], ?_,
            by simp⟩
          dsimp only [wL]
          rw [List.mem_ofFn]
          exact ⟨i0, by simp⟩
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hq
        let wL : List (List (EuclideanSpace ℝ (Fin 2))) :=
          List.ofFn fun j : Fin pts.length ↦ [(pts[j.val]'j.isLt).1, (pts[j.val]'j.isLt).2]
        refine ⟨wL, by simp [wL], fun i hi ↦ ?_, ?_, fun h ↦ absurd h hv⟩
        · dsimp only [wL]; rw [List.getElem_ofFn]; exact walkMatches_of_endpoints rfl rfl
        · have hmap : wL.map walkLen = List.ofFn fun j : Fin pts.length ↦
              dist (pts[j.val]'j.isLt).1 (pts[j.val]'j.isLt).2 := by
            dsimp only [wL]; rw [List.map_ofFn]; congr 1; funext j; simp
          rw [hmap, list_ofFn_sum]
          exact hq
    let claimed : Fin k → Finset (Fin (2 ^ D) × Fin (2 ^ D)) := fun q ↦
      if vis q = true ∧ ∀ q' : Fin k, q' < q → vis q' = false then {(lx, ly)} else ∅
    refine ⟨fun q ↦ Classical.choose (hws_q q), claimed,
      fun q ↦ ⟨(Classical.choose_spec (hws_q q)).1, (Classical.choose_spec (hws_q q)).2.1⟩,
      fun q ↦ (Classical.choose_spec (hws_q q)).2.2.1,
      fun q p hp ↦ ?_, ?_, fun q p hp ↦ ?_, fun q ↦ ?_⟩
    · dsimp only [claimed] at hp
      split_ifs at hp with h
      · simp only [Finset.mem_singleton] at hp; subst hp; simp [lx, ly]
      · simp at hp
    · intro q₁ q₂ hne
      dsimp only [claimed]
      split_ifs with h1 h2
      · exfalso
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Bool.false_ne_true ((h2.2 q₁ hlt).symm.trans h1.1)
        · exact Bool.false_ne_true ((h1.2 q₂ hgt).symm.trans h2.1)
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    · dsimp only [claimed] at hp
      split_ifs at hp with h
      · simp only [Finset.mem_singleton] at hp; subst hp
        exact (Classical.choose_spec (hws_q q)).2.2.2 h.1
      · simp at hp
    · rw [hfc q]; dsimp only [claimed]
      split_ifs <;> simp [lx, ly]
  | succ rem ih =>
    intro hremD cx cy st hval
    set ℓ := D - (rem + 1)
    have hℓ_succ : D - rem = ℓ + 1 := by omega
    obtain ⟨st00, st10, st01, st11, hv00, hv10, hv01, hv11, hglue, hbud, hfc⟩ := hval
    obtain ⟨ws00, cl00, hmat00, hlen00, hin00, hdisj00, hvis00, hsum00⟩ :=
      ih (by omega) (2 * cx) (2 * cy) st00 hv00
    obtain ⟨ws10, cl10, hmat10, hlen10, hin10, hdisj10, hvis10, hsum10⟩ :=
      ih (by omega) (2 * cx + 1) (2 * cy) st10 hv10
    obtain ⟨ws01, cl01, hmat01, hlen01, hin01, hdisj01, hvis01, hsum01⟩ :=
      ih (by omega) (2 * cx) (2 * cy + 1) st01 hv01
    obtain ⟨ws11, cl11, hmat11, hlen11, hin11, hdisj11, hvis11, hsum11⟩ :=
      ih (by omega) (2 * cx + 1) (2 * cy + 1) st11 hv11
    have hrew : ∀ {a b : ℕ} (_h : a = b) (cx' cy' : ℕ)
        (ws' : Fin k → List (List (EuclideanSpace ℝ (Fin 2))))
        (st' : EuclidDPState k m R_cap n B),
        (∀ q : Fin k, ∃ hlen : (ws' q).length =
          (cellTagPts D a cx' cy' m R_cap (pS q) (pE q) (st'.tags q)).length,
          ∀ (i : ℕ) (hi : i < (cellTagPts D a cx' cy' m R_cap (pS q) (pE q) (st'.tags q)).length),
            WalkMatches ((ws' q)[i]'(hlen ▸ hi))
              ((cellTagPts D a cx' cy' m R_cap (pS q) (pE q) (st'.tags q))[i]'hi)) →
        (∀ q : Fin k, ∃ hlen : (ws' q).length =
          (cellTagPts D b cx' cy' m R_cap (pS q) (pE q) (st'.tags q)).length,
          ∀ (i : ℕ) (hi : i < (cellTagPts D b cx' cy' m R_cap (pS q) (pE q) (st'.tags q)).length),
            WalkMatches ((ws' q)[i]'(hlen ▸ hi))
              ((cellTagPts D b cx' cy' m R_cap (pS q) (pE q) (st'.tags q))[i]'hi)) := by
      intro a b h; subst h; exact fun _ _ _ _ hm ↦ hm
    have hm00 := hrew hℓ_succ (2 * cx) (2 * cy) ws00 st00 hmat00
    have hm10 := hrew hℓ_succ (2 * cx + 1) (2 * cy) ws10 st10 hmat10
    have hm01 := hrew hℓ_succ (2 * cx) (2 * cy + 1) ws01 st01 hmat01
    have hm11 := hrew hℓ_succ (2 * cx + 1) (2 * cy + 1) ws11 st11 hmat11
    -- Glue the 4 child walk families for each segment `q`.
    have hgl_q : ∀ q : Fin k,
        let pts := cellTagPts D ℓ cx cy m R_cap (pS q) (pE q) (st.tags q)
        ∃ (wP : List (List (EuclideanSpace ℝ (Fin 2)))) (hlen : wP.length = pts.length),
          (∀ (i : ℕ) (hi : i < pts.length), WalkMatches (wP[i]'(hlen ▸ hi)) (pts[i]'hi)) ∧
          (wP.map walkLen).sum =
            ((ws00 q).map walkLen).sum + ((ws10 q).map walkLen).sum +
            ((ws01 q).map walkLen).sum + ((ws11 q).map walkLen).sum ∧
          ∀ x, (∃ w ∈ ws00 q ++ ws10 q ++ ws01 q ++ ws11 q, x ∈ w) → ∃ w ∈ wP, x ∈ w := by
      intro q
      set L00 := cellTagPts D (ℓ + 1) (2 * cx) (2 * cy) m R_cap (pS q) (pE q) (st00.tags q)
      set L10 := cellTagPts D (ℓ + 1) (2 * cx + 1) (2 * cy) m R_cap (pS q) (pE q) (st10.tags q)
      set L01 := cellTagPts D (ℓ + 1) (2 * cx) (2 * cy + 1) m R_cap (pS q) (pE q) (st01.tags q)
      set L11 := cellTagPts D (ℓ + 1) (2 * cx + 1) (2 * cy + 1) m R_cap (pS q) (pE q) (st11.tags q)
      obtain ⟨hL00, hM00⟩ := hm00 q
      obtain ⟨hL10, hM10⟩ := hm10 q
      obtain ⟨hL01, hM01⟩ := hm01 q
      obtain ⟨hL11, hM11⟩ := hm11 q
      have hcat_len : (ws00 q ++ ws10 q ++ ws01 q ++ ws11 q).length =
          (L00 ++ L10 ++ L01 ++ L11).length := by
        simp [hL00, hL10, hL01, hL11, L00, L10, L01, L11]
      have hcat_mat : ∀ (i : ℕ) (hi : i < (L00 ++ L10 ++ L01 ++ L11).length),
          WalkMatches ((ws00 q ++ ws10 q ++ ws01 q ++ ws11 q)[i]'(hcat_len ▸ hi))
            ((L00 ++ L10 ++ L01 ++ L11)[i]'hi) := by
        have h2 : ∀ (A B : List (List (EuclideanSpace ℝ (Fin 2))))
            (LA LB : List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
            (hA : A.length = LA.length) (hB : B.length = LB.length),
            (∀ (i : ℕ) (hi : i < LA.length), WalkMatches (A[i]'(hA ▸ hi)) (LA[i]'hi)) →
            (∀ (i : ℕ) (hi : i < LB.length), WalkMatches (B[i]'(hB ▸ hi)) (LB[i]'hi)) →
            ∀ (i : ℕ) (hi : i < (LA ++ LB).length),
              WalkMatches ((A ++ B)[i]'(by
                rw [List.length_append, hA, hB, ← List.length_append]; exact hi))
                ((LA ++ LB)[i]'hi) := by
          intro A B LA LB hA hB hmA hmB i hi
          by_cases hlt : i < LA.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hmA i hlt
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hidx : i - A.length = i - LA.length := by omega
            have hltB : i - LA.length < LB.length := by rw [List.length_append] at hi; omega
            simpa only [hidx] using hmB (i - LA.length) hltB
        exact h2 _ _ _ _ (by simp [hL00, hL10, hL01, L00, L10, L01]) hL11
          (h2 _ _ _ _ (by simp [hL00, hL10, L00, L10]) hL01
            (h2 _ _ _ _ hL00 hL10 hM00 hM10) hM01) hM11
      obtain ⟨wP, hwP_len, hwP_mat, hwP_sum, hwP_cov⟩ :=
        gluesTo_sound (hglue q) (ws00 q ++ ws10 q ++ ws01 q ++ ws11 q) hcat_len hcat_mat
      refine ⟨wP, hwP_len, hwP_mat, ?_, hwP_cov⟩
      rw [List.map_append, List.map_append, List.map_append,
        List.sum_append, List.sum_append, List.sum_append] at hwP_sum
      linarith
    -- Pairwise disjointness across the 4 child quadrants.
    have hq_disj01 : ∀ q₁ q₂, Disjoint (cl00 q₁) (cl10 q₂) := fun q₁ q₂ ↦ by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (hin00 q₁ p h1).1; have := (hin10 q₂ p h2).1; omega
    have hq_disj02 : ∀ q₁ q₂, Disjoint (cl00 q₁) (cl01 q₂) := fun q₁ q₂ ↦ by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (hin00 q₁ p h1).2; have := (hin01 q₂ p h2).2; omega
    have hq_disj03 : ∀ q₁ q₂, Disjoint (cl00 q₁) (cl11 q₂) := fun q₁ q₂ ↦ by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (hin00 q₁ p h1).1; have := (hin11 q₂ p h2).1; omega
    have hq_disj12 : ∀ q₁ q₂, Disjoint (cl10 q₁) (cl01 q₂) := fun q₁ q₂ ↦ by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (hin10 q₁ p h1).1; have := (hin01 q₂ p h2).1; omega
    have hq_disj13 : ∀ q₁ q₂, Disjoint (cl10 q₁) (cl11 q₂) := fun q₁ q₂ ↦ by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (hin10 q₁ p h1).2; have := (hin11 q₂ p h2).2; omega
    have hq_disj23 : ∀ q₁ q₂, Disjoint (cl01 q₁) (cl11 q₂) := fun q₁ q₂ ↦ by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (hin01 q₁ p h1).1; have := (hin11 q₂ p h2).1; omega
    let claimed : Fin k → Finset (Fin (2 ^ D) × Fin (2 ^ D)) :=
      fun q ↦ cl00 q ∪ cl10 q ∪ cl01 q ∪ cl11 q
    refine ⟨fun q ↦ Classical.choose (hgl_q q), claimed,
      fun q ↦ ⟨(Classical.choose_spec (hgl_q q)).1, (Classical.choose_spec (hgl_q q)).2.1⟩,
      fun q ↦ ?_, fun q p hp ↦ ?_, ?_, fun q p hp ↦ ?_, fun q ↦ ?_⟩
    · rw [(Classical.choose_spec (hgl_q q)).2.2.1, hbud q]
      push_cast
      linarith [hlen00 q, hlen10 q, hlen01 q, hlen11 q]
    · have hdiv : ∀ a : ℕ, a / 2 ^ (rem + 1) = (a / 2 ^ rem) / 2 := fun a ↦ by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv, hdiv]
      simp only [claimed, Finset.mem_union] at hp
      rcases hp with ((h | h) | h) | h
      · obtain ⟨hx, hy⟩ := hin00 q p h; omega
      · obtain ⟨hx, hy⟩ := hin10 q p h; omega
      · obtain ⟨hx, hy⟩ := hin01 q p h; omega
      · obtain ⟨hx, hy⟩ := hin11 q p h; omega
    · intro q₁ q₂ hne
      dsimp only [claimed]
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hdisj00 hne, hq_disj01 q₁ q₂⟩, hq_disj02 q₁ q₂⟩,
          hq_disj03 q₁ q₂⟩
      · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨(hq_disj01 q₂ q₁).symm, hdisj10 hne⟩, hq_disj12 q₁ q₂⟩,
          hq_disj13 q₁ q₂⟩
      · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨(hq_disj02 q₂ q₁).symm, (hq_disj12 q₂ q₁).symm⟩,
            hdisj01 hne⟩, hq_disj23 q₁ q₂⟩
      · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨(hq_disj03 q₂ q₁).symm, (hq_disj13 q₂ q₁).symm⟩,
            (hq_disj23 q₂ q₁).symm⟩, hdisj11 hne⟩
    · refine (Classical.choose_spec (hgl_q q)).2.2.2 (leafCenter p.1 p.2) ?_
      simp only [claimed, Finset.mem_union] at hp
      rcases hp with ((h | h) | h) | h
      · obtain ⟨w, hw, hxw⟩ := hvis00 q p h
        exact ⟨w, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw)), hxw⟩
      · obtain ⟨w, hw, hxw⟩ := hvis10 q p h
        exact ⟨w, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw)), hxw⟩
      · obtain ⟨w, hw, hxw⟩ := hvis01 q p h
        exact ⟨w, List.mem_append_left _ (List.mem_append_right _ hw), hxw⟩
      · obtain ⟨w, hw, hxw⟩ := hvis11 q p h
        exact ⟨w, List.mem_append_right _ hw, hxw⟩
    · dsimp only [claimed]
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨hq_disj03 q q, hq_disj13 q q⟩, hq_disj23 q q⟩),
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hq_disj02 q q, hq_disj12 q q⟩),
        Finset.sum_union (hq_disj01 q q), hsum00 q, hsum10 q, hsum01 q, hsum11 q, hfc q]

/-- Finset of all leaf cells `(lx, ly)` belonging to quadtree cell `(D - rem, cx, cy)`. -/
def cellLeafFinset (D rem cx cy : ℕ) : Finset (Fin (2 ^ D) × Fin (2 ^ D)) :=
  Finset.univ.filter fun p ↦ p.1.val / 2 ^ rem = cx ∧ p.2.val / 2 ^ rem = cy

theorem cellLeafFinset_zero {D cx cy : ℕ} (hcx : cx < 2 ^ D) (hcy : cy < 2 ^ D) :
    cellLeafFinset D 0 cx cy = {(⟨cx, hcx⟩, ⟨cy, hcy⟩)} := by
  ext ⟨lx, ly⟩
  simp [cellLeafFinset, Fin.ext_iff]

theorem cellLeafFinset_root (D : ℕ) : cellLeafFinset D D 0 0 = Finset.univ := by
  ext ⟨lx, ly⟩
  simp [cellLeafFinset]

theorem cellLeafFinset_succ (D rem cx cy : ℕ) :
    cellLeafFinset D (rem + 1) cx cy =
      cellLeafFinset D rem (2 * cx) (2 * cy) ∪
      cellLeafFinset D rem (2 * cx + 1) (2 * cy) ∪
      cellLeafFinset D rem (2 * cx) (2 * cy + 1) ∪
      cellLeafFinset D rem (2 * cx + 1) (2 * cy + 1) := by
  ext ⟨lx, ly⟩
  have hdiv : ∀ a : ℕ, a / 2 ^ (rem + 1) = (a / 2 ^ rem) / 2 := fun a ↦ by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  simp only [cellLeafFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hdiv]
  omega

/-- Total sum of `AroraCellDecomp.len` over all leaves in cell `(D - rem, cx, cy)`. -/
theorem sum_leaves_decomp_len {D m R_cap : ℕ} {pS pE : EuclideanSpace ℝ (Fin 2)}
    (dec : AroraCellDecomp D m R_cap pS pE) :
    ∀ (rem : ℕ), rem ≤ D → ∀ (cx cy : ℕ), cx < 2 ^ (D - rem) → cy < 2 ^ (D - rem) →
      ∑ p ∈ cellLeafFinset D rem cx cy, dec.len D p.1.val p.2.val =
        dec.len (D - rem) cx cy
  | 0, _, cx, cy, hcx, hcy => by
    have hcxD : cx < 2 ^ D := by simpa using hcx
    have hcyD : cy < 2 ^ D := by simpa using hcy
    rw [cellLeafFinset_zero hcxD hcyD, Finset.sum_singleton]; simp
  | rem + 1, hremD, cx, cy, hcx, hcy => by
    set ℓ := D - (rem + 1)
    have hℓ_succ : D - rem = ℓ + 1 := by omega
    have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
    have hc0 : 2 * cx < 2 ^ (D - rem) := by rw [hℓ_succ, hpow]; omega
    have hc1 : 2 * cx + 1 < 2 ^ (D - rem) := by rw [hℓ_succ, hpow]; omega
    have hd0 : 2 * cy < 2 ^ (D - rem) := by rw [hℓ_succ, hpow]; omega
    have hd1 : 2 * cy + 1 < 2 ^ (D - rem) := by rw [hℓ_succ, hpow]; omega
    have hd01 : Disjoint (cellLeafFinset D rem (2 * cx) (2 * cy))
        (cellLeafFinset D rem (2 * cx + 1) (2 * cy)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    have hd02 : Disjoint (cellLeafFinset D rem (2 * cx) (2 * cy))
        (cellLeafFinset D rem (2 * cx) (2 * cy + 1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    have hd03 : Disjoint (cellLeafFinset D rem (2 * cx) (2 * cy))
        (cellLeafFinset D rem (2 * cx + 1) (2 * cy + 1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    have hd12 : Disjoint (cellLeafFinset D rem (2 * cx + 1) (2 * cy))
        (cellLeafFinset D rem (2 * cx) (2 * cy + 1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    have hd13 : Disjoint (cellLeafFinset D rem (2 * cx + 1) (2 * cy))
        (cellLeafFinset D rem (2 * cx + 1) (2 * cy + 1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    have hd23 : Disjoint (cellLeafFinset D rem (2 * cx) (2 * cy + 1))
        (cellLeafFinset D rem (2 * cx + 1) (2 * cy + 1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    rw [cellLeafFinset_succ,
      Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.sum_union hd01,
      sum_leaves_decomp_len dec rem (by omega) (2 * cx) (2 * cy) hc0 hd0,
      sum_leaves_decomp_len dec rem (by omega) (2 * cx + 1) (2 * cy) hc1 hd0,
      sum_leaves_decomp_len dec rem (by omega) (2 * cx) (2 * cy + 1) hc0 hd1,
      sum_leaves_decomp_len dec rem (by omega) (2 * cx + 1) (2 * cy + 1) hc1 hd1,
      hℓ_succ, dec.internal_len ℓ (by omega) cx hcx cy hcy]

/-- **Completeness of the quadtree DP**: any family of `k` `AroraCellDecomp`s with leaf budgets
`bLeaf` summing to `≤ B` and total `leafCount ≤ n` induces a valid DP state at every quadtree
cell `(D - rem, cx, cy)`. -/
theorem euclidDPValid_complete {D k m R_cap n B : ℕ} (hR1 : 1 ≤ R_cap)
    {pS pE : Fin k → EuclideanSpace ℝ (Fin 2)} {Δ : ℝ}
    {leafCount : Fin (2 ^ D) → Fin (2 ^ D) → ℕ}
    (decomp : ∀ q : Fin k, AroraCellDecomp D m R_cap (pS q) (pE q))
    (bLeaf : Fin k → Fin (2 ^ D) → Fin (2 ^ D) → ℕ)
    (hb_leaf : ∀ q lx ly, (decomp q).len D lx.val ly.val ≤ (bLeaf q lx ly : ℝ) * Δ)
    (hb_tot : ∀ q : Fin k, ∑ p : Fin (2 ^ D) × Fin (2 ^ D), bLeaf q p.1 p.2 ≤ B)
    (hcnt_tot : ∑ p : Fin (2 ^ D) × Fin (2 ^ D), leafCount p.1 p.2 ≤ n) :
    ∀ (rem : ℕ) (_hrem : rem ≤ D) (cx cy : ℕ), cx < 2 ^ (D - rem) → cy < 2 ^ (D - rem) →
      ∃ st : EuclidDPState k m R_cap n B,
        euclidDPValid D k m R_cap n B pS pE Δ leafCount rem cx cy st ∧
        (∀ q : Fin k, tagListOf (st.tags q) = (decomp q).tags (D - rem) cx cy) ∧
        (∀ q : Fin k, (st.budget q).val = ∑ p ∈ cellLeafFinset D rem cx cy, bLeaf q p.1 p.2) ∧
        (∀ q : Fin k, (st.firstCnt q).val =
          ∑ p ∈ cellLeafFinset D rem cx cy,
            if (decomp q).visitsLeaf p.1 p.2 = true ∧
                ∀ q' : Fin k, q' < q → (decomp q').visitsLeaf p.1 p.2 = false then
              leafCount p.1 p.2
            else 0) := by
  classical
  have htag_le : ∀ (ℓ : ℕ) (hℓD : ℓ ≤ D) (cx cy : ℕ) (hcx : cx < 2 ^ ℓ) (hcy : cy < 2 ^ ℓ)
      (q : Fin k), ((decomp q).tags ℓ cx cy).length ≤ R_cap := by
    intro ℓ hℓD cx cy hcx hcy q
    by_cases h0 : ℓ = 0
    · subst h0
      have hcx0 : cx = 0 := by simp at hcx; omega
      have hcy0 : cy = 0 := by simp at hcy; omega
      subst hcx0; subst hcy0
      rw [(decomp q).root_tags]; simpa using hR1
    · exact (decomp q).card_le ℓ (by omega) hℓD cx hcx cy hcy
  intro rem
  induction rem with
  | zero =>
    intro _ cx cy hcx hcy
    have hcxD : cx < 2 ^ D := by simpa using hcx
    have hcyD : cy < 2 ^ D := by simpa using hcy
    let lx : Fin (2 ^ D) := ⟨cx, hcxD⟩
    let ly : Fin (2 ^ D) := ⟨cy, hcyD⟩
    have hb_le : ∀ q, bLeaf q lx ly ≤ B := fun q ↦
      (Finset.single_le_sum (f := fun p : Fin (2 ^ D) × Fin (2 ^ D) ↦ bLeaf q p.1 p.2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (lx, ly))).trans (hb_tot q)
    have hfc_le : ∀ q,
        (if (decomp q).visitsLeaf lx ly = true ∧
            ∀ q' : Fin k, q' < q → (decomp q').visitsLeaf lx ly = false then
          leafCount lx ly else 0) ≤ n := fun q ↦ by
      split_ifs
      · exact (Finset.single_le_sum (f := fun p : Fin (2 ^ D) × Fin (2 ^ D) ↦ leafCount p.1 p.2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (lx, ly))).trans hcnt_tot
      · exact Nat.zero_le n
    let st : EuclidDPState k m R_cap n B :=
      { tags := fun q ↦ toBoundedTagList ((decomp q).tags D cx cy)
          (htag_le D le_rfl cx cy hcxD hcyD q)
        budget := fun q ↦ ⟨bLeaf q lx ly, Nat.lt_succ_of_le (hb_le q)⟩
        firstCnt := fun q ↦
          ⟨if (decomp q).visitsLeaf lx ly = true ∧
              ∀ q' : Fin k, q' < q → (decomp q').visitsLeaf lx ly = false then
            leafCount lx ly else 0, Nat.lt_succ_of_le (hfc_le q)⟩ }
    refine ⟨st, ⟨hcxD, hcyD, fun q ↦ (decomp q).visitsLeaf lx ly, fun q ↦ ?_, fun _ ↦ rfl⟩,
      fun q ↦ tagListOf_toBoundedTagList _ (htag_le D le_rfl cx cy hcxD hcyD q),
      fun q ↦ by rw [cellLeafFinset_zero hcxD hcyD, Finset.sum_singleton],
      fun q ↦ by rw [cellLeafFinset_zero hcxD hcyD, Finset.sum_singleton]⟩
    have hpts_eq : cellTagPts D D cx cy m R_cap (pS q) (pE q) (st.tags q) =
        ((decomp q).tags D lx.val ly.val).map fun e ↦
          (tagPt D D lx.val ly.val m (pS q) (pE q) e.1,
           tagPt D D lx.val ly.val m (pS q) (pE q) e.2) := by
      unfold cellTagPts; dsimp only [st]; rw [tagListOf_toBoundedTagList]
    have hlb := (decomp q).leaf_lower_bound lx ly
    dsimp only at hlb ⊢
    have htr : ∀ (L₁ L₂ : List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
        L₁ = L₂ →
        (if (decomp q).visitsLeaf lx ly = true then
          ∃ i0 : Fin L₂.length,
            ∑ j : Fin L₂.length,
              (if j = i0 then
                dist (L₂[j.val]'j.isLt).1 (leafCenter lx ly) +
                  dist (leafCenter lx ly) (L₂[j.val]'j.isLt).2
              else dist (L₂[j.val]'j.isLt).1 (L₂[j.val]'j.isLt).2) ≤
              (decomp q).len D lx.val ly.val
        else ∑ j : Fin L₂.length, dist (L₂[j.val]'j.isLt).1 (L₂[j.val]'j.isLt).2 ≤
              (decomp q).len D lx.val ly.val) →
        (if (decomp q).visitsLeaf lx ly = true then
          ∃ i0 : Fin L₁.length,
            ∑ j : Fin L₁.length,
              (if j = i0 then
                dist (L₁[j.val]'j.isLt).1 (leafCenter lx ly) +
                  dist (leafCenter lx ly) (L₁[j.val]'j.isLt).2
              else dist (L₁[j.val]'j.isLt).1 (L₁[j.val]'j.isLt).2) ≤
              ((st.budget q).val : ℝ) * Δ
        else ∑ j : Fin L₁.length, dist (L₁[j.val]'j.isLt).1 (L₁[j.val]'j.isLt).2 ≤
              ((st.budget q).val : ℝ) * Δ) := by
      intro L₁ L₂ heq h2
      subst heq
      by_cases hv : (decomp q).visitsLeaf lx ly = true
      · simp only [hv, ↓reduceIte] at h2 ⊢
        obtain ⟨i0, hi0⟩ := h2
        exact ⟨i0, hi0.trans (hb_leaf q lx ly)⟩
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        exact h2.trans (hb_leaf q lx ly)
    exact htr _ _ hpts_eq hlb
  | succ rem ih =>
    intro hremD cx cy hcx hcy
    set ℓ := D - (rem + 1)
    have hℓ_succ : D - rem = ℓ + 1 := by omega
    have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
    have hc0 : 2 * cx < 2 ^ (D - rem) := by rw [hℓ_succ, hpow]; omega
    have hc1 : 2 * cx + 1 < 2 ^ (D - rem) := by rw [hℓ_succ, hpow]; omega
    have hd0 : 2 * cy < 2 ^ (D - rem) := by rw [hℓ_succ, hpow]; omega
    have hd1 : 2 * cy + 1 < 2 ^ (D - rem) := by rw [hℓ_succ, hpow]; omega
    obtain ⟨st00, hv00, ht00, hb00, hf00⟩ := ih (by omega) (2 * cx) (2 * cy) hc0 hd0
    obtain ⟨st10, hv10, ht10, hb10, hf10⟩ := ih (by omega) (2 * cx + 1) (2 * cy) hc1 hd0
    obtain ⟨st01, hv01, ht01, hb01, hf01⟩ := ih (by omega) (2 * cx) (2 * cy + 1) hc0 hd1
    obtain ⟨st11, hv11, ht11, hb11, hf11⟩ := ih (by omega) (2 * cx + 1) (2 * cy + 1) hc1 hd1
    have hd01 : Disjoint (cellLeafFinset D rem (2 * cx) (2 * cy))
        (cellLeafFinset D rem (2 * cx + 1) (2 * cy)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    have hd02 : Disjoint (cellLeafFinset D rem (2 * cx) (2 * cy))
        (cellLeafFinset D rem (2 * cx) (2 * cy + 1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    have hd03 : Disjoint (cellLeafFinset D rem (2 * cx) (2 * cy))
        (cellLeafFinset D rem (2 * cx + 1) (2 * cy + 1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    have hd12 : Disjoint (cellLeafFinset D rem (2 * cx + 1) (2 * cy))
        (cellLeafFinset D rem (2 * cx) (2 * cy + 1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    have hd13 : Disjoint (cellLeafFinset D rem (2 * cx + 1) (2 * cy))
        (cellLeafFinset D rem (2 * cx + 1) (2 * cy + 1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    have hd23 : Disjoint (cellLeafFinset D rem (2 * cx) (2 * cy + 1))
        (cellLeafFinset D rem (2 * cx + 1) (2 * cy + 1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [cellLeafFinset, Finset.mem_filter] at h1 h2; omega
    have hsum_part : ∀ (f : Fin (2 ^ D) × Fin (2 ^ D) → ℕ),
        ∑ p ∈ cellLeafFinset D (rem + 1) cx cy, f p =
        ∑ p ∈ cellLeafFinset D rem (2 * cx) (2 * cy), f p +
        ∑ p ∈ cellLeafFinset D rem (2 * cx + 1) (2 * cy), f p +
        ∑ p ∈ cellLeafFinset D rem (2 * cx) (2 * cy + 1), f p +
        ∑ p ∈ cellLeafFinset D rem (2 * cx + 1) (2 * cy + 1), f p := fun f ↦ by
      rw [cellLeafFinset_succ,
        Finset.sum_union (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩),
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
        Finset.sum_union hd01]
    have hb_le : ∀ q, ∑ p ∈ cellLeafFinset D (rem + 1) cx cy, bLeaf q p.1 p.2 ≤ B := fun q ↦
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans (hb_tot q)
    have hf_le : ∀ q,
        (∑ p ∈ cellLeafFinset D (rem + 1) cx cy,
          if (decomp q).visitsLeaf p.1 p.2 = true ∧
              ∀ q' : Fin k, q' < q → (decomp q').visitsLeaf p.1 p.2 = false then
            leafCount p.1 p.2 else 0) ≤ n := fun q ↦
      ((Finset.sum_le_sum fun p _ ↦ by split_ifs <;> omega).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)).trans hcnt_tot
    let st : EuclidDPState k m R_cap n B :=
      { tags := fun q ↦ toBoundedTagList ((decomp q).tags ℓ cx cy)
          (htag_le ℓ (by omega) cx cy hcx hcy q)
        budget := fun q ↦
          ⟨∑ p ∈ cellLeafFinset D (rem + 1) cx cy, bLeaf q p.1 p.2, Nat.lt_succ_of_le (hb_le q)⟩
        firstCnt := fun q ↦
          ⟨∑ p ∈ cellLeafFinset D (rem + 1) cx cy,
            if (decomp q).visitsLeaf p.1 p.2 = true ∧
                ∀ q' : Fin k, q' < q → (decomp q').visitsLeaf p.1 p.2 = false then
              leafCount p.1 p.2 else 0,
            Nat.lt_succ_of_le (hf_le q)⟩ }
    refine ⟨st, ⟨st00, st10, st01, st11, hv00, hv10, hv01, hv11, fun q ↦ ?_, fun q ↦ ?_,
      fun q ↦ ?_⟩, fun q ↦ tagListOf_toBoundedTagList _ (htag_le ℓ (by omega) cx cy hcx hcy q),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    · unfold cellTagPts
      dsimp only [st]
      rw [tagListOf_toBoundedTagList, ht00 q, ht10 q, ht01 q, ht11 q, hℓ_succ]
      exact (decomp q).internal_glue ℓ (by omega) cx hcx cy hcy
    · dsimp only [st]; rw [hb00 q, hb10 q, hb01 q, hb11 q]; exact hsum_part _
    · dsimp only [st]; rw [hf00 q, hf10 q, hf01 q, hf11 q]; exact hsum_part _

end QuadtreeDP

end Papers.arxiv_2107_10454

end

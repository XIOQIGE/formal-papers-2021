module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Rafail Ostrovsky, Yuval
   Rabani, Leonard J. Schulman, Rakesh Venkat, "A Refined Approximation for Euclidean k-Means",
   arXiv:2107.07358, https://arxiv.org/abs/2107.07358. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07358.Defs
public import Papers.arxiv_2107_07358.LMPAnalysis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Euclidean Geometry & Discretization Primitives

Defines computable rational point representations (`RatPoint := List ℚ`), well-formed rational
`k`-Means instances (`RatKMeansInstance`), exact rational squared distances, centroids, subset
enumeration, and `[DKKR03]` candidate sets, together with exact correspondence theorems linking
them to the real `EuclideanSpace ℝ (Fin dim)` definitions in `Defs.lean` and `LMPAnalysis.lean`.

## Main definitions

* `Papers.arxiv_2107_07358.RatPoint`, `RatKMeansInstance`, `RatKMeansInstance.WellFormed`:
  computable rational `k`-Means instances.
* `Papers.arxiv_2107_07358.toEuclidean`: embedding `RatPoint → EuclideanSpace ℝ (Fin dim)`.
* `Papers.arxiv_2107_07358.ratSqDist`, `ratSqDistToSet`, `ratKMeansCost`, `ratCentroid`:
  exact rational squared distance, cluster assignment cost, and center of mass.
* `Papers.arxiv_2107_07358.tuplesOfLen`, `tuplesUpTo`, `dkkrCandidates`: computable constant-depth
  tuple enumeration and `[DKKR03]` candidate centers.

## Main results

* `Papers.arxiv_2107_07358.ratSqDist_eq_sqDist`,
  `Papers.arxiv_2107_07358.ratKMeansCost_eq_indexedKMeansCost`: exact equality between rational
  and Euclidean squared distances and `k`-Means costs.
* `Papers.arxiv_2107_07358.toEuclidean_ratCentroid`: exact equality of rational and Euclidean
  centroids.
* `Papers.arxiv_2107_07358.dkkrCentroids_subset_dkkrCandidates`: every `[DKKR03]` sample mean
  appears in `dkkrCandidates`.
-/

public section

namespace Papers.arxiv_2107_07358

/-! ### Rational Points and Instances -/

/-- A point in `ℚ^ℓ` represented as a list of rational coordinates. -/
public abbrev RatPoint : Type := List ℚ

/-- A computable rational Euclidean `k`-Means instance `(dim, demands, k)`. -/
@[ext]
public structure RatKMeansInstance where
  /-- Ambient Euclidean dimension `ℓ`. -/
  dim : ℕ
  /-- Finite demand list `D ⊆ ℚ^ℓ`. -/
  demands : List RatPoint
  /-- Number of centers `k`. -/
  k : ℕ
  deriving DecidableEq

/-- Well-formedness predicate for a rational Euclidean `k`-Means instance: `D` is nonempty,
every demand point has dimension `dim`, and `1 ≤ k ≤ |D|`. -/
@[expose] public def RatKMeansInstance.WellFormed (inst : RatKMeansInstance) : Prop :=
  inst.demands ≠ [] ∧
  (∀ x ∈ inst.demands, x.length = inst.dim) ∧
  1 ≤ inst.k ∧
  inst.k ≤ inst.demands.length

/-- Embed a rational coordinate list into `EuclideanSpace ℝ (Fin dim)` (padding missing entries
with `0`). -/
@[expose] noncomputable def toEuclidean (dim : ℕ) (x : RatPoint) :
    EuclideanSpace ℝ (Fin dim) :=
  WithLp.toLp 2 (fun i : Fin dim => ((x.getD i.val 0 : ℚ) : ℝ))

/-- Coordinate formula for `toEuclidean`. -/
public theorem toEuclidean_apply (dim : ℕ) (x : RatPoint) (i : Fin dim) :
    (toEuclidean dim x).ofLp i = ((x.getD i.val 0 : ℚ) : ℝ) := rfl

/-! ### Rational Squared Distance and Costs -/

/-- Exact rational squared Euclidean distance `∑_r (x_r - y_r)²`. -/
@[expose] public def ratSqDist (x y : RatPoint) : ℚ :=
  (x.zip y).foldl (fun acc p => acc + (p.1 - p.2) * (p.1 - p.2)) 0

/-- Foldl formula for `ratSqDist`. -/
public theorem ratSqDist_eq_foldl (x y : RatPoint) :
    ratSqDist x y = (x.zip y).foldl (fun acc p => acc + (p.1 - p.2) * (p.1 - p.2)) 0 := rfl

private theorem foldl_add_init {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc a => acc + f a) init = init + l.foldl (fun acc a => acc + f a) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f a), ih (f a), add_assoc]

private theorem foldl_add_nonneg {α : Type*} (l : List α) (f : α → ℚ)
    (hf : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ l.foldl (fun acc a => acc + f a) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_init]
    exact add_nonneg (hf a List.mem_cons_self)
      (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

private theorem foldl_add_eq_sum_fin {α : Type*} (l : List α) (f : α → ℚ) :
    ((l.foldl (fun acc a => acc + f a) 0 : ℚ) : ℝ) = ∑ i : Fin l.length, (f l[i] : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_init, Rat.cast_add, ih]
    exact (Fin.sum_univ_succ fun i : Fin (a :: t).length => (f (a :: t)[i] : ℝ)).symm

/-- Nonnegativity of `ratSqDist`. -/
public theorem ratSqDist_nonneg (x y : RatPoint) : 0 ≤ ratSqDist x y := by
  unfold ratSqDist
  refine foldl_add_nonneg _ _ fun p _ => mul_self_nonneg (p.1 - p.2)

/-- `ratSqDist x x = 0`. -/
public theorem ratSqDist_self (x : RatPoint) : ratSqDist x x = 0 := by
  unfold ratSqDist
  have hzip : x.zip x = x.map (fun a => (a, a)) := by
    induction x with
    | nil => rfl
    | cons a t ih => simp [List.zip_cons_cons, ih]
  rw [hzip]
  suffices ∀ (l : List ℚ) (init : ℚ),
      (l.map (fun a => (a, a))).foldl (fun acc p => acc + (p.1 - p.2) * (p.1 - p.2)) init = init by
    exact this x 0
  intro l
  induction l with
  | nil => intro init; rfl
  | cons a t ih =>
    intro init
    simp only [List.map_cons, List.foldl_cons, sub_self, mul_zero, add_zero]
    exact ih init

/-- Symmetry of `ratSqDist`. -/
public theorem ratSqDist_comm (x y : RatPoint) : ratSqDist x y = ratSqDist y x := by
  unfold ratSqDist
  suffices ∀ (xs ys : List ℚ) (init : ℚ),
      (xs.zip ys).foldl (fun acc p => acc + (p.1 - p.2) * (p.1 - p.2)) init =
        (ys.zip xs).foldl (fun acc p => acc + (p.1 - p.2) * (p.1 - p.2)) init by
    exact this x y 0
  intro xs
  induction xs with
  | nil => intro ys init; cases ys <;> rfl
  | cons a xs ih =>
    intro ys init
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      have hsq : (a - b) * (a - b) = (b - a) * (b - a) := by ring
      rw [hsq]
      exact ih ys _

/-- Exact correspondence between rational `ratSqDist` and Euclidean `sqDist` when both points have
length `dim`. -/
public theorem ratSqDist_eq_sqDist {dim : ℕ} {x y : RatPoint}
    (hx : x.length = dim) (hy : y.length = dim) :
    (ratSqDist x y : ℝ) = sqDist (toEuclidean dim x) (toEuclidean dim y) := by
  unfold ratSqDist toEuclidean
  rw [sqDist_eq_norm_sq, EuclideanSpace.norm_sq_eq, foldl_add_eq_sum_fin]
  have hlen : (x.zip y).length = dim := by simp [hx, hy]
  refine Finset.sum_bij (fun (i : Fin (x.zip y).length) _ => ⟨i.val, hlen ▸ i.isLt⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin dim → ℕ) h))
    (fun b _ => ⟨⟨b.val, hlen.symm ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => ?_)
  have hi_x : i.val < x.length := by omega
  have hi_y : i.val < y.length := by omega
  simp only [Fin.getElem_fin, List.getElem_zip, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi_x, List.getElem?_eq_getElem hi_y, Option.getD_some,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

/-- Minimum rational squared distance from `x` to a center list `S` (`0` if `S = []`). -/
@[expose] public def ratSqDistToSet (x : RatPoint) (S : List RatPoint) : ℚ :=
  match S with
  | [] => 0
  | s :: rest => rest.foldl (fun acc t => min acc (ratSqDist x t)) (ratSqDist x s)

/-- `ratSqDistToSet` on the empty list is `0`. -/
public theorem ratSqDistToSet_nil (x : RatPoint) : ratSqDistToSet x [] = 0 := rfl

/-- `ratSqDistToSet` on a nonempty list `s :: rest`. -/
public theorem ratSqDistToSet_cons (x s : RatPoint) (rest : List RatPoint) :
    ratSqDistToSet x (s :: rest) =
      rest.foldl (fun acc t => min acc (ratSqDist x t)) (ratSqDist x s) := rfl

private theorem foldl_min_le_init {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc a => min acc (f a)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact (ih (min init (f a))).trans (min_le_left _ _)

private theorem foldl_min_le_mem {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ)
    {a : α} (ha : a ∈ l) :
    l.foldl (fun acc b => min acc (f b)) init ≤ f a := by
  induction l generalizing init with
  | nil => cases ha
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · exact (foldl_min_le_init t f _).trans (min_le_right _ _)
    · exact ih (min init (f b)) ht

private theorem le_foldl_min {α : Type*} (l : List α) (f : α → ℚ) (init r : ℚ)
    (h0 : r ≤ init) (hl : ∀ a ∈ l, r ≤ f a) :
    r ≤ l.foldl (fun acc a => min acc (f a)) init := by
  induction l generalizing init with
  | nil => exact h0
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (min init (f a)) (le_min h0 (hl a List.mem_cons_self))
      fun b hb => hl b (List.mem_cons_of_mem a hb)

/-- Nonnegativity of `ratSqDistToSet`. -/
public theorem ratSqDistToSet_nonneg (x : RatPoint) (S : List RatPoint) :
    0 ≤ ratSqDistToSet x S := by
  cases S with
  | nil => exact le_rfl
  | cons s rest =>
    exact le_foldl_min rest (ratSqDist x) (ratSqDist x s) 0
      (ratSqDist_nonneg x s) fun t _ => ratSqDist_nonneg x t

/-- `ratSqDistToSet x S ≤ ratSqDist x s` for every `s ∈ S`. -/
public theorem ratSqDistToSet_le_mem (x : RatPoint) {S : List RatPoint} {s : RatPoint}
    (hs : s ∈ S) : ratSqDistToSet x S ≤ ratSqDist x s := by
  cases S with
  | nil => cases hs
  | cons s₀ rest =>
    simp only [ratSqDistToSet]
    rcases List.mem_cons.mp hs with rfl | hrest
    · exact foldl_min_le_init rest (ratSqDist x) _
    · exact foldl_min_le_mem rest (ratSqDist x) _ hrest

/-- Exact correspondence between `ratSqDistToSet` and `sqDistToSet` on nonempty center lists of
length-`dim` rational points. -/
public theorem ratSqDistToSet_eq_sqDistToSet {dim : ℕ} {x : RatPoint} {S : List RatPoint}
    (hx : x.length = dim) (hSne : S ≠ []) (hSlen : ∀ s ∈ S, s.length = dim) :
    (ratSqDistToSet x S : ℝ) =
      sqDistToSet (toEuclidean dim x) (S.map (toEuclidean dim)).toFinset := by
  have hFne : (S.map (toEuclidean dim)).toFinset.Nonempty := by
    cases S with
    | nil => exact absurd rfl hSne
    | cons s₀ _ => exact ⟨toEuclidean dim s₀, by simp⟩
  apply le_antisymm
  · obtain ⟨y, hy, heq⟩ := exists_mem_sqDistToSet_eq (toEuclidean dim x) hFne
    rw [heq]
    simp only [List.mem_toFinset, List.mem_map] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    rw [← ratSqDist_eq_sqDist hx (hSlen s hs)]
    exact_mod_cast ratSqDistToSet_le_mem x hs
  · cases S with
    | nil => exact absurd rfl hSne
    | cons s₀ rest =>
      have hatt : ∃ t ∈ s₀ :: rest, ratSqDistToSet x (s₀ :: rest) = ratSqDist x t := by
        suffices ∀ (l : List RatPoint) (s_init : RatPoint),
            ∃ t ∈ s_init :: l,
              l.foldl (fun acc u => min acc (ratSqDist x u)) (ratSqDist x s_init) =
                ratSqDist x t by
          exact this rest s₀
        intro l
        induction l with
        | nil => intro s_init; exact ⟨s_init, List.mem_cons_self, rfl⟩
        | cons u t ih =>
          intro s_init
          simp only [List.foldl_cons]
          by_cases hle : ratSqDist x s_init ≤ ratSqDist x u
          · rw [min_eq_left hle]
            obtain ⟨w, hw, heq⟩ := ih s_init
            rcases List.mem_cons.mp hw with rfl | hwt
            · exact ⟨w, List.mem_cons_self, heq⟩
            · exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hwt), heq⟩
          · rw [min_eq_right (le_of_not_ge hle)]
            obtain ⟨w, hw, heq⟩ := ih u
            exact ⟨w, List.mem_cons_of_mem _ hw, heq⟩
      obtain ⟨t, ht, hteq⟩ := hatt
      rw [hteq, ratSqDist_eq_sqDist hx (hSlen t ht)]
      exact sqDistToSet_le _ (List.mem_toFinset.mpr (List.mem_map_of_mem ht))

/-- Total rational `k`-Means cost `∑_{x ∈ D} ratSqDistToSet x S`. -/
@[expose] public def ratKMeansCost (D S : List RatPoint) : ℚ :=
  D.foldl (fun acc x => acc + ratSqDistToSet x S) 0

/-- Foldl formula for `ratKMeansCost`. -/
public theorem ratKMeansCost_eq_foldl (D S : List RatPoint) :
    ratKMeansCost D S = D.foldl (fun acc x => acc + ratSqDistToSet x S) 0 := rfl

/-- If every demand `x ∈ D` lies in `S`, then `ratKMeansCost D S = 0`. -/
public theorem ratKMeansCost_eq_zero_of_subset {D S : List RatPoint} (hsub : ∀ x ∈ D, x ∈ S) :
    ratKMeansCost D S = 0 := by
  unfold ratKMeansCost
  induction D with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    have ha0 : ratSqDistToSet a S = 0 :=
      le_antisymm ((ratSqDistToSet_le_mem a (hsub a List.mem_cons_self)).trans_eq
        (ratSqDist_self a)) (ratSqDistToSet_nonneg a S)
    rw [ha0]
    exact ih fun x hx => hsub x (List.mem_cons_of_mem a hx)

/-- If `ratSqDistToSet x S ≤ R` for all `x ∈ D`, then `ratKMeansCost D S ≤ |D| * R`. -/
public theorem ratKMeansCost_le_mul_of_forall_le {D S : List RatPoint} {R : ℚ}
    (hall : ∀ x ∈ D, ratSqDistToSet x S ≤ R) :
    ratKMeansCost D S ≤ (D.length : ℚ) * R := by
  unfold ratKMeansCost
  suffices ∀ (l : List RatPoint) (init : ℚ), (∀ x ∈ l, ratSqDistToSet x S ≤ R) →
      l.foldl (fun acc x => acc + ratSqDistToSet x S) init ≤ init + (l.length : ℚ) * R by
    simpa using this D 0 hall
  intro l
  induction l with
  | nil => intro init _; simp
  | cons a t ih =>
    intro init hle
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := hle a List.mem_cons_self
    have hstep := ih (init + ratSqDistToSet a S) (fun x hx => hle x (List.mem_cons_of_mem a hx))
    linarith

/-- Exact correspondence between `ratKMeansCost` and `indexedKMeansCost` on `Fin D.length`. -/
public theorem ratKMeansCost_eq_indexedKMeansCost {dim : ℕ} {D S : List RatPoint}
    (hDlen : ∀ x ∈ D, x.length = dim) (hSne : S ≠ []) (hSlen : ∀ s ∈ S, s.length = dim) :
    (ratKMeansCost D S : ℝ) =
      indexedKMeansCost (Finset.univ : Finset (Fin D.length))
        (fun j => toEuclidean dim D[j]) (S.map (toEuclidean dim)).toFinset := by
  unfold ratKMeansCost
  rw [indexedKMeansCost_eq_sum, foldl_add_eq_sum_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ratSqDistToSet_eq_sqDistToSet (hDlen D[j] (List.getElem_mem j.isLt)) hSne hSlen

/-! ### Rational Centroids and Constant-Depth Tuple Enumeration -/

/-- Exact rational centroid of a list of points `C` in dimension `dim`. -/
@[expose] public def ratCentroid (C : List RatPoint) (dim : ℕ) : RatPoint :=
  (List.range dim).map fun r =>
    (C.foldl (fun acc x => acc + x.getD r 0) 0) / (C.length : ℚ)

/-- Map formula for `ratCentroid`. -/
public theorem ratCentroid_eq_map (C : List RatPoint) (dim : ℕ) :
    ratCentroid C dim = (List.range dim).map fun r =>
      (C.foldl (fun acc x => acc + x.getD r 0) 0) / (C.length : ℚ) := rfl

/-- `ratCentroid C dim` always has length `dim`. -/
public theorem ratCentroid_length (C : List RatPoint) (dim : ℕ) :
    (ratCentroid C dim).length = dim := by
  simp [ratCentroid]

/-- Exact correspondence between `toEuclidean dim (ratCentroid C dim)` and `indexedCentroid`. -/
public theorem toEuclidean_ratCentroid (dim : ℕ) (C : List RatPoint) :
    toEuclidean dim (ratCentroid C dim) =
      indexedCentroid (Finset.univ : Finset (Fin C.length)) (fun j => toEuclidean dim C[j]) := by
  ext r
  rw [indexedCentroid_eq_inv_smul]
  simp only [toEuclidean, ratCentroid, PiLp.smul_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hr : r.val < ((List.range dim).map fun r =>
      (C.foldl (fun acc x => acc + x.getD r 0) 0) / (C.length : ℚ)).length := by
    simp [r.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some,
    List.getElem_map, List.getElem_range]
  rw [Rat.cast_div, Rat.cast_natCast, foldl_add_eq_sum_fin, div_eq_inv_mul]

/-- All `m`-tuples (lists of exact length `m`) drawn from `D`, defined by structural recursion on
the constant `m`. -/
@[expose] public def tuplesOfLen {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | m + 1, xs => xs.flatMap fun x => (tuplesOfLen m xs).map (fun t => x :: t)

/-- Every tuple in `tuplesOfLen m xs` has length `m` and entries in `xs`. -/
public theorem mem_tuplesOfLen {α : Type*} {m : ℕ} {xs t : List α} :
    t ∈ tuplesOfLen m xs ↔ t.length = m ∧ ∀ x ∈ t, x ∈ xs := by
  induction m generalizing t with
  | zero =>
    simp only [tuplesOfLen, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => nomatch h⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ m ih =>
    simp only [tuplesOfLen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, u, hu, rfl⟩
      obtain ⟨hlen, hmem⟩ := ih.mp hu
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact hx
      · exact hmem y hyt
    · rintro ⟨hlen, hmem⟩
      cases t with
      | nil => simp at hlen
      | cons x u =>
        refine ⟨x, hmem x List.mem_cons_self, u, ?_, rfl⟩
        exact ih.mpr ⟨by simpa using hlen, fun y hy => hmem y (List.mem_cons_of_mem x hy)⟩

/-- All lists of length at most `r` drawn from `xs`, defined by structural recursion on `r`. -/
@[expose] public def tuplesUpTo {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | r + 1, xs =>
      let prev := tuplesUpTo r xs
      prev ++ xs.flatMap fun x => prev.map (fun t => x :: t)

/-- Characterization of `tuplesUpTo r xs`: lists of length `≤ r` with entries in `xs`. -/
public theorem mem_tuplesUpTo {α : Type*} {r : ℕ} {xs t : List α} :
    t ∈ tuplesUpTo r xs ↔ t.length ≤ r ∧ ∀ x ∈ t, x ∈ xs := by
  induction r generalizing t with
  | zero =>
    simp only [tuplesUpTo, List.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => nomatch h⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ r ih =>
    simp only [tuplesUpTo, List.mem_append, List.mem_flatMap, List.mem_map]
    constructor
    · rintro (hprev | ⟨x, hx, u, hu, rfl⟩)
      · obtain ⟨hle, hmem⟩ := ih.mp hprev
        exact ⟨Nat.le_succ_of_le hle, hmem⟩
      · obtain ⟨hle, hmem⟩ := ih.mp hu
        refine ⟨by simp; omega, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyu
        · exact hx
        · exact hmem y hyu
    · rintro ⟨hle, hmem⟩
      by_cases hle' : t.length ≤ r
      · exact Or.inl (ih.mpr ⟨hle', hmem⟩)
      · right
        cases t with
        | nil => simp at hle'
        | cons x u =>
          refine ⟨x, hmem x List.mem_cons_self, u, ?_, rfl⟩
          exact ih.mpr ⟨by simp at hle; omega, fun y hy => hmem y (List.mem_cons_of_mem x hy)⟩

/-- Computable `[DKKR03]` candidate center list: the demands `D` together with the centroids of all
`m`-tuples from `D`. -/
@[expose] public def dkkrCandidates (m : ℕ) (D : List RatPoint) (dim : ℕ) : List RatPoint :=
  D ++ (tuplesOfLen m D).map (fun t => ratCentroid t dim)

/-- Every demand point in `D` belongs to `dkkrCandidates m D dim`. -/
public theorem mem_dkkrCandidates_of_mem {m dim : ℕ} {D : List RatPoint} {x : RatPoint}
    (hx : x ∈ D) : x ∈ dkkrCandidates m D dim :=
  List.mem_append_left _ hx

/-- Every point in `dkkrCandidates m D dim` has length `dim` when every point in `D` has length
`dim`. -/
public theorem dkkrCandidates_length_eq {m dim : ℕ} {D : List RatPoint}
    (hDlen : ∀ x ∈ D, x.length = dim) :
    ∀ f ∈ dkkrCandidates m D dim, f.length = dim := by
  intro f hf
  rcases List.mem_append.mp hf with hfD | hfC
  · exact hDlen f hfD
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hfC
    exact ratCentroid_length t dim

/-- Every `[DKKR03]` centroid in `dkkrCentroids ((D.map (toEuclidean dim)).toFinset) m` belongs to
the Euclidean image of `dkkrCandidates m D dim`. -/
public theorem dkkrCentroids_subset_dkkrCandidates {m dim : ℕ} {D : List RatPoint} :
    dkkrCentroids (D.map (toEuclidean dim)).toFinset m ⊆
      ((dkkrCandidates m D dim).map (toEuclidean dim)).toFinset := by
  intro y hy
  classical
  obtain ⟨g, hg, rfl⟩ := mem_dkkrCentroids.mp hy
  have hg_mem : ∀ t : Fin m, ∃ x ∈ D, toEuclidean dim x = g t := by
    intro t
    have hgt := hg t
    simpa [List.mem_toFinset, List.mem_map] using hgt
  let xList : List RatPoint := (List.finRange m).map fun t => (hg_mem t).choose
  have hxList_len : xList.length = m := by simp [xList]
  have hxList_mem : ∀ x ∈ xList, x ∈ D := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact (hg_mem t).choose_spec.1
  have hcand : ratCentroid xList dim ∈ dkkrCandidates m D dim := by
    apply List.mem_append_right
    exact List.mem_map_of_mem (mem_tuplesOfLen.mpr ⟨hxList_len, hxList_mem⟩)
  rw [List.mem_toFinset, List.mem_map]
  refine ⟨ratCentroid xList dim, hcand, ?_⟩
  rw [toEuclidean_ratCentroid dim xList, indexedCentroid_eq_inv_smul]
  simp only [Finset.card_univ, Fintype.card_fin, hxList_len]
  congr 1
  refine Finset.sum_bij (fun (i : Fin xList.length) _ => ⟨i.val, hxList_len ▸ i.isLt⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun b _ => ⟨⟨b.val, hxList_len.symm ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => ?_)
  have hi : i.val < m := hxList_len ▸ i.isLt
  have hget : xList[i] = (hg_mem ⟨i.val, hi⟩).choose := by
    simp [xList]
  rw [hget]
  exact (hg_mem ⟨i.val, hi⟩).choose_spec.2

/-- Deduplication of a list of rational points (preserving membership and nonemptiness). -/
@[expose] public def dedupRatPoints (xs : List RatPoint) : List RatPoint :=
  xs.foldl (fun acc x => if acc.any (fun y => decide (y = x)) then acc else acc ++ [x]) []

/-- `dedupRatPoints` preserves element membership. -/
public theorem mem_dedupRatPoints {xs : List RatPoint} {x : RatPoint} :
    x ∈ dedupRatPoints xs ↔ x ∈ xs := by
  unfold dedupRatPoints
  suffices ∀ (l acc : List RatPoint),
      x ∈ l.foldl (fun a y => if a.any (fun z => decide (z = y)) then a else a ++ [y]) acc ↔
        x ∈ acc ∨ x ∈ l by
    simpa using this xs []
  intro l
  induction l with
  | nil => intro acc; simp
  | cons y t ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hany : acc.any (fun z => decide (z = y)) = true
    · simp only [hany, ↓reduceIte]
      have hy : y ∈ acc := by
        obtain ⟨z, hz, heq⟩ := List.any_eq_true.mp hany
        exact (of_decide_eq_true heq) ▸ hz
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem y h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | ht
          · exact Or.inl hy
          · exact Or.inr ht
    · simp only [hany, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons]
      tauto

/-- `dedupRatPoints xs` has no duplicates (`List.Nodup`). -/
public theorem nodup_dedupRatPoints (xs : List RatPoint) : (dedupRatPoints xs).Nodup := by
  unfold dedupRatPoints
  suffices ∀ (l acc : List RatPoint), acc.Nodup →
      (l.foldl (fun a y => if a.any (fun z => decide (z = y)) then a else a ++ [y]) acc).Nodup by
    exact this xs [] List.nodup_nil
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons y t ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    by_cases hany : acc.any (fun z => decide (z = y)) = true
    · simp only [hany, ↓reduceIte]
      exact ih acc hacc
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      apply ih
      have hnot : y ∉ acc := by
        intro hy
        apply hany
        exact List.any_eq_true.mpr ⟨y, hy, decide_eq_true rfl⟩
      exact List.nodup_append.mpr ⟨hacc, List.nodup_singleton y,
        fun a ha b hb => by
          rw [List.mem_singleton.mp hb]
          intro heq
          exact hnot (heq ▸ ha)⟩

/-- `dedupRatPoints xs` has length at most `xs.length`. -/
public theorem length_dedupRatPoints_le (xs : List RatPoint) :
    (dedupRatPoints xs).length ≤ xs.length := by
  unfold dedupRatPoints
  suffices ∀ (l acc : List RatPoint),
      (l.foldl (fun a y => if a.any (fun z => decide (z = y)) then a else a ++ [y]) acc).length ≤
        acc.length + l.length by
    simpa using this xs []
  intro l
  induction l with
  | nil => intro acc; simp
  | cons y t ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    split_ifs
    · have := ih acc; omega
    · have := ih (acc ++ [y])
      simp only [List.length_append, List.length_singleton] at this
      omega

/-- If `xs ≠ []`, then `dedupRatPoints xs ≠ []`. -/
public theorem dedupRatPoints_ne_nil {xs : List RatPoint} (h : xs ≠ []) :
    dedupRatPoints xs ≠ [] := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x t =>
    intro heq
    have hmem : x ∈ dedupRatPoints (x :: t) := mem_dedupRatPoints.mpr List.mem_cons_self
    rw [heq] at hmem
    cases hmem

end Papers.arxiv_2107_07358

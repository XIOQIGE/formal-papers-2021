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

public import Papers.arxiv_2107_10454.AllNorm
public import Papers.arxiv_2107_10454.FirefighterAnalytic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traveling Firefighter Problem ($L_2$-TSP) in General Metrics (`main.tex:460-462, 714-778`)

This module formalizes Section 4 (Theorems `thm:TFP` and `thm:TFP2`) of Farhadi–Toriello–Tetali
(`arXiv:2107.10454`), building on the reversal bounds and analytic constants in
`Papers.«arxiv-2107.10454».FirefighterAnalytic`:

* `orientedSubtour`, `tfpRoute`, `bestTfpOrientation`, `tfp_perShift_sq_bounds`: per-shift
  quadratic bound for both uniform random subtour reversal and deterministic greedy orientation.
* `tfp_randomized_of_goodKTrees`, `theorem_TFP_randomized`: randomized `Geometric-Covering` with
  base $c = e$, continuous log-uniform shift $b(u) = d_{\min} e^u$ ($u \sim \mathrm{Unif}[0, 1]$),
  and uniform random subtour reversals, achieving expected squared cost
  $\le 18.16 \|\ell^{\mathrm{Opt}}\|_2^2 < 31.82 \|\ell^{\mathrm{Opt}}\|_2^2$ and expected $L_2$
  cost $\le 4.262 \|\ell^{\mathrm{Opt}}\|_2 < 5.641 \|\ell^{\mathrm{Opt}}\|_2$.
* `tfpDerandomizedRoute`, `tfp_derandomized_of_goodKTrees`, `theorem_TFP_derandomized`:
  deterministic 4-grid derandomization ($b_r = d_{\min} e^{r/4}$, $r \in \mathrm{Fin}\, 4$) with
  per-subtour orientation choice, achieving deterministic factor $4.81 < 5.641 < 5.65$.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

/-! ### Randomized and 4-Grid Derandomized TFP Algorithms (`thm:TFP`, `thm:TFP2`) -/

section TFPAlgorithm

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

/-- Reversed or forward DFS subtour of the maximal good tree within `budget`. -/
noncomputable def orientedSubtour {s : V} (trees : GoodKTreeFamily V s) (budget : ℝ)
    (rev : Bool) : List V :=
  if rev then (geometricSubtour trees budget).reverse else geometricSubtour trees budget

private theorem orientedSubtour_spec {s : V} (trees : GoodKTreeFamily V s)
    {budget : ℝ} (hb : 0 ≤ budget) (rev : Bool) :
    let w := orientedSubtour trees budget rev
    w.head? = some s ∧ w.getLast? = some s ∧
    walkLen w = walkLen (geometricSubtour trees budget) ∧
    walkLen w ≤ 2 * budget ∧
    (∀ v : V, v ∈ w ↔ v ∈ geometricSubtour trees budget) := by
  classical
  have hspec := geometricSubtour_spec trees hb
  cases rev
  · unfold orientedSubtour
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hspec.1, hspec.2.1, trivial, hspec.2.2.1, fun _ ↦ trivial⟩
  · unfold orientedSubtour
    simp only [↓reduceIte, List.head?_reverse, List.getLast?_reverse, walkLen_reverse,
      List.mem_reverse]
    exact ⟨hspec.2.1, hspec.1, trivial, hspec.2.2.1, fun _ ↦ trivial⟩

/-- Parameterized `Geometric-Covering` route for TFP with geometric base `c > 1`, shift `b > 0`,
stage count `L + 1`, and per-subtour orientation bitstring `rev : Fin (L + 1) → Bool`. -/
noncomputable def tfpRoute {s : V} (trees : GoodKTreeFamily V s) {c b : ℝ}
    (hc : 0 < c) (hb : 0 < b) (L : ℕ) (rev : Fin (L + 1) → Bool) : Route V s := by
  classical
  let subtours : List (List V) :=
    (List.finRange (L + 1)).map fun j ↦ orientedSubtour trees (b * c ^ j.val) (rev j)
  let ws : List (List V) := zeroClusterWalk s :: subtours
  exact shortcutWalk (joinClosedWalks s ws) (joinClosedWalks_head s ws fun u hu ↦ by
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact (zeroClusterWalk_spec s).1
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
      exact (orientedSubtour_spec trees (budget := b * c ^ j.val) (by positivity) (rev j)).1)

/-- Prefix sum of lengths of subtours strictly before stage `j`, independent of orientations. -/
private noncomputable def subtourPrefixLen {s : V} (trees : GoodKTreeFamily V s)
    (c b : ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin j, walkLen (geometricSubtour trees (b * c ^ i.val))

private theorem subtourPrefixLen_le {s : V} (trees : GoodKTreeFamily V s)
    {c b : ℝ} (hc : 1 < c) (hb : 0 < b) (j : ℕ) :
    subtourPrefixLen trees c b j ≤ 2 * b * (c ^ j - 1) / (c - 1) := by
  classical
  have hc0 : 0 < c := by linarith
  have hsub_pos : 0 < c - 1 := by linarith
  unfold subtourPrefixLen
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : walkLen (geometricSubtour trees (b * c ^ j)) ≤ 2 * (b * c ^ j) :=
      (geometricSubtour_spec trees (by positivity)).2.2.1
    have halg : 2 * b * (c ^ j - 1) / (c - 1) + 2 * (b * c ^ j) =
        2 * b * (c ^ (j + 1) - 1) / (c - 1) := by
      rw [pow_succ]
      field_simp
      ring
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

/-- Helper: first-occurrence decomposition of any `v ∈ l`. -/
private theorem exists_first_split {α : Type*} (l : List α) {v : α} (hv : v ∈ l) :
    ∃ p q : List α, l = p ++ v :: q ∧ v ∉ p := by
  induction l with
  | nil => cases hv
  | cons a tl ih =>
    by_cases hva : v = a
    · exact ⟨[], tl, by simp [hva], by simp⟩
    · obtain ⟨p, q, rfl, hvp⟩ := ih ((List.mem_cons.mp hv).resolve_left hva)
      exact ⟨a :: p, q, rfl, by simp [hva, hvp]⟩

/-- First-visit walk distance to `v` within `w` (using `exists_first_split`). -/
private noncomputable def posInWalk (w : List V) (v : V) : ℝ := by
  classical
  exact if hv : v ∈ w then walkLen ((exists_first_split w hv).choose ++ [v]) else walkLen w

omit [Fintype V] in
private theorem posInWalk_nonneg (w : List V) (v : V) : 0 ≤ posInWalk w v := by
  classical
  unfold posInWalk
  split_ifs <;> exact walkLen_nonneg _

omit [Fintype V] in
private theorem posInWalk_le_walkLen (w : List V) (v : V) : posInWalk w v ≤ walkLen w := by
  classical
  unfold posInWalk
  split_ifs with hv
  · have hsp := (exists_first_split w hv).choose_spec
    obtain ⟨q, hEq, _⟩ := hsp
    calc walkLen ((exists_first_split w hv).choose ++ [v])
        ≤ walkLen ((exists_first_split w hv).choose ++ v :: q) := by
          rw [walkLen_append_cons _ v q]
          linarith [walkLen_nonneg (v :: q)]
      _ = walkLen w := by rw [← hEq]
  · exact le_rfl

omit [Fintype V] in
private theorem posInWalk_add_reverse_le {w : List V} {v : V} (hv : v ∈ w) :
    posInWalk w v + posInWalk w.reverse v ≤ walkLen w := by
  classical
  have hv_rev : v ∈ w.reverse := List.mem_reverse.mpr hv
  unfold posInWalk
  simp only [hv, hv_rev, ↓reduceDIte]
  obtain ⟨q₁, hEq₁, _⟩ := (exists_first_split w hv).choose_spec
  obtain ⟨q₂, hEq₂, hnp₂⟩ := (exists_first_split w.reverse hv_rev).choose_spec
  exact firstVisit_reverse_sum_le hEq₁ hEq₂ hnp₂

/-- Visit time of `v` in `tfpRoute trees c b L rev` when `v` appears in subtour `j`. -/
private theorem visitTime_tfpRoute_le_of_mem {s : V} (trees : GoodKTreeFamily V s)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (L : ℕ) (rev : Fin (L + 1) → Bool)
    (j : Fin (L + 1)) {v : V} (hv : v ∈ geometricSubtour trees (b * c ^ j.val)) :
    visitTime (tfpRoute trees hc hb L rev) v ≤
      subtourPrefixLen trees c b j.val +
        posInWalk (orientedSubtour trees (b * c ^ j.val) (rev j)) v := by
  classical
  set subtours : List (List V) :=
    (List.finRange (L + 1)).map fun i ↦ orientedSubtour trees (b * c ^ i.val) (rev i)
  set ws : List (List V) := zeroClusterWalk s :: subtours
  set w : List V := joinClosedWalks s ws
  have hall : ∀ u ∈ ws, u.head? = some s ∧ u.getLast? = some s := fun u hu ↦ by
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact ⟨(zeroClusterWalk_spec s).1, (zeroClusterWalk_spec s).2.1⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
      have hs := orientedSubtour_spec trees (budget := b * c ^ i.val) (by positivity) (rev i)
      exact ⟨hs.1, hs.2.1⟩
  have hroute : tfpRoute trees hc hb L rev =
      shortcutWalk w (joinClosedWalks_head s ws fun u hu ↦ (hall u hu).1) := rfl
  rw [hroute]
  set wj := orientedSubtour trees (b * c ^ j.val) (rev j)
  have hv_wj : v ∈ wj :=
    ((orientedSubtour_spec trees (budget := b * c ^ j.val)
      (by positivity) (rev j)).2.2.2.2 v).mpr hv
  -- Split `ws = wsPref ++ [wj] ++ wsSuf`.
  set wsPref : List (List V) := zeroClusterWalk s :: subtours.take j.val
  set wsSuf : List (List V) := subtours.drop (j.val + 1)
  have hws_split : ws = (wsPref ++ [wj]) ++ wsSuf := by
    have hsub_len : subtours.length = L + 1 := by simp [subtours]
    have hget : subtours[j.val]'(by omega) = wj := by simp [subtours, wj]
    have hsub_split : subtours = subtours.take j.val ++ wj :: subtours.drop (j.val + 1) := by
      have h1 := List.take_append_drop j.val subtours
      have h2 : subtours.drop j.val = subtours[j.val]'(by omega) :: subtours.drop (j.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [h2, hget] at h1
      exact h1.symm
    simp only [ws, wsPref, wsSuf, List.cons_append, List.append_assoc]
    congr 1
  have h1 : ∀ u ∈ wsPref, u.head? = some s ∧ u.getLast? = some s := fun u hu ↦
    hall u (hws_split ▸ List.mem_append_left _ (List.mem_append_left _ hu))
  have h2 : ∀ u ∈ wj :: wsSuf, u.head? = some s ∧ u.getLast? = some s := fun u hu ↦ by
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact hall wj
        (hws_split ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    · exact hall u (hws_split ▸ List.mem_append_right _ hmem)
  -- Express `w = joinClosedWalks s wsPref ++ (wj ++ suf').tail`.
  have hws_split2 : ws = wsPref ++ (wj :: wsSuf) := by
    simpa [List.append_assoc] using hws_split
  obtain ⟨suf1, hsuf1, hlenPref⟩ := walkLen_joinClosedWalks_take_prefix s wsPref (wj :: wsSuf) h1 h2
  -- Compute `(wsPref.map walkLen).sum = subtourPrefixLen trees c b j.val`.
  have hpref_sum : (wsPref.map walkLen).sum = subtourPrefixLen trees c b j.val := by
    rw [List.map_cons, List.sum_cons, (zeroClusterWalk_spec s).2.2.2, zero_add]
    have htake : subtours.take j.val =
        (List.ofFn fun i : Fin j.val ↦
          orientedSubtour trees (b * c ^ i.val) (rev ⟨i.val, by omega⟩)) := by
      refine List.ext_getElem (by simp [subtours]) fun i hi1 hi2 ↦ ?_
      simp [subtours]
    rw [htake, List.map_ofFn]
    have hcongr : (List.ofFn (walkLen ∘ fun i : Fin j.val ↦
        orientedSubtour trees (b * c ^ i.val) (rev ⟨i.val, by omega⟩))) =
        (List.ofFn fun i : Fin j.val ↦ walkLen (geometricSubtour trees (b * c ^ i.val))) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_ofFn, Function.comp_apply]
      exact (orientedSubtour_spec trees (budget := b * c ^ i) (by positivity) _).2.2.1
    rw [hcongr, List.sum_ofFn]
    rfl
  -- Decompose `wj = p ++ v :: q` at the first occurrence of `v` in `wj`.
  let hsp := exists_first_split wj hv_wj
  let p := hsp.choose
  have hpq_spec : ∃ q, wj = p ++ v :: q ∧ v ∉ p := hsp.choose_spec
  obtain ⟨q, hpq, hvp⟩ := hpq_spec
  have hpos_eq : posInWalk wj v = walkLen (p ++ [v]) := by
    unfold posInWalk; simp only [hv_wj, ↓reduceDIte]; rfl
  -- Also `w = joinClosedWalks s wsPref ++ (wj.tail ++ suf2)`.
  have hw_pref_head_tail :
      ∃ preRest sufRest : List V,
        w = preRest ++ p ++ v :: sufRest ∧
        walkLen (preRest ++ p ++ [v]) = subtourPrefixLen trees c b j.val + walkLen (p ++ [v]) := by
    have hw_eq : w = joinClosedWalks s (wsPref ++ wj :: wsSuf) := by rw [← hws_split2]
    have hmid := joinClosedWalks_append_cons s wsPref wj wsSuf h1
      (h2 wj List.mem_cons_self) (fun u hu ↦ h2 u (List.mem_cons_of_mem _ hu))
    rw [← hw_eq] at hmid
    have hpre_ne : joinClosedWalks s wsPref ≠ [] := by
      intro hnil
      have := joinClosedWalks_head s wsPref (fun u hu ↦ (h1 u hu).1)
      rw [hnil] at this; simp at this
    have hpre_last : (joinClosedWalks s wsPref).getLast hpre_ne = s := by
      have := joinClosedWalks_getLast? s wsPref h1
      rw [List.getLast?_eq_some_getLast hpre_ne] at this
      exact Option.some.inj this
    have hpre_split : joinClosedWalks s wsPref = (joinClosedWalks s wsPref).dropLast ++ [s] := by
      have h := (List.dropLast_append_getLast hpre_ne).symm
      rw [hpre_last] at h
      exact h
    refine ⟨(joinClosedWalks s wsPref).dropLast, q ++ (joinClosedWalks s wsSuf).tail, ?_, ?_⟩
    · rw [hmid, hpq]; simp [List.append_assoc]
    · have hpv_hd : (p ++ [v]).head? = some s := by
        have hwj_hd : wj.head? = some s := (h2 wj List.mem_cons_self).1
        cases hp0 : p with
        | nil =>
          rw [hp0] at hpq; simp only [List.nil_append] at hpq ⊢
          rw [hpq] at hwj_hd; simpa using hwj_hd
        | cons a pt =>
          rw [hp0] at hpq; simp only [List.cons_append] at hpq ⊢
          rw [hpq] at hwj_hd; simpa using hwj_hd
      cases hpv : p ++ [v] with
      | nil => simp at hpv
      | cons a tl =>
        rw [hpv] at hpv_hd
        have ha_s : a = s := by simpa using hpv_hd
        subst a
        rw [List.append_assoc, hpv, walkLen_append_cons, ← hpre_split, hlenPref, hpref_sum]
  obtain ⟨preRest, sufRest, hw_form, hlen_form⟩ := hw_pref_head_tail
  -- Take the first occurrence of `v` in `preRest ++ p ++ [v]` (which is a prefix of `w`).
  have hv_in : v ∈ preRest ++ p ++ [v] := by simp
  obtain ⟨p0, q0, hpq0, hvp0⟩ := exists_first_split (preRest ++ p ++ [v]) hv_in
  have hw_p0 : w = p0 ++ v :: (q0 ++ sufRest) := by
    have h1 : w = (preRest ++ p ++ [v]) ++ sufRest := by
      rw [hw_form]; simp [List.append_assoc]
    rw [h1, hpq0]; simp [List.append_assoc]
  calc visitTime (shortcutWalk w (joinClosedWalks_head s ws fun u hu ↦ (hall u hu).1)) v
      ≤ walkLen (p0 ++ [v]) := visitTime_shortcutWalk_le_of_prefix _ hw_p0 hvp0
    _ ≤ walkLen (p0 ++ v :: q0) := by
        rw [walkLen_append_cons p0 v q0]
        linarith [walkLen_nonneg (v :: q0)]
    _ = walkLen (preRest ++ p ++ [v]) := by rw [← hpq0]
    _ = subtourPrefixLen trees c b j.val + walkLen (p ++ [v]) := hlen_form
    _ = subtourPrefixLen trees c b j.val + posInWalk wj v := by rw [hpos_eq]

/-- Visit time of a distance-`0` vertex in `tfpRoute` is `0`. -/
private theorem visitTime_tfpRoute_zero {s : V} (trees : GoodKTreeFamily V s)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (L : ℕ) (rev : Fin (L + 1) → Bool)
    {v : V} (hv0 : dist s v = 0) :
    visitTime (tfpRoute trees hc hb L rev) v = 0 := by
  classical
  set subtours : List (List V) :=
    (List.finRange (L + 1)).map fun i ↦ orientedSubtour trees (b * c ^ i.val) (rev i)
  set ws : List (List V) := zeroClusterWalk s :: subtours
  set w : List V := joinClosedWalks s ws
  have hall : ∀ u ∈ ws, u.head? = some s ∧ u.getLast? = some s := fun u hu ↦ by
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact ⟨(zeroClusterWalk_spec s).1, (zeroClusterWalk_spec s).2.1⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
      have hs := orientedSubtour_spec trees (budget := b * c ^ i.val) (by positivity) (rev i)
      exact ⟨hs.1, hs.2.1⟩
  have hroute : tfpRoute trees hc hb L rev =
      shortcutWalk w (joinClosedWalks_head s ws fun u hu ↦ (hall u hu).1) := rfl
  rw [hroute]
  have hzc_all : ∀ u ∈ [zeroClusterWalk s], u.head? = some s ∧ u.getLast? = some s := fun u hu ↦ by
    simp only [List.mem_singleton] at hu; subst hu
    exact ⟨(zeroClusterWalk_spec s).1, (zeroClusterWalk_spec s).2.1⟩
  obtain ⟨suf, hsuf, hlen0⟩ := walkLen_joinClosedWalks_take_prefix s [zeroClusterWalk s] subtours
    hzc_all (fun u hu ↦ hall u (List.mem_cons_of_mem _ hu))
  have hv_zc : v ∈ joinClosedWalks s [zeroClusterWalk s] :=
    mem_joinClosedWalks_of_mem s [zeroClusterWalk s] hzc_all
      List.mem_cons_self ((zeroClusterWalk_spec s).2.2.1 v hv0)
  obtain ⟨p, q, hpq, hvp⟩ := exists_first_split _ hv_zc
  have hw_split : w = p ++ v :: (q ++ suf) := by
    have : w = joinClosedWalks s [zeroClusterWalk s] ++ suf := hsuf
    rw [this, hpq]; simp [List.append_assoc]
  have hle :
      visitTime (shortcutWalk w (joinClosedWalks_head s ws fun u hu ↦ (hall u hu).1)) v ≤ 0 := by
    calc _ ≤ walkLen (p ++ [v]) := visitTime_shortcutWalk_le_of_prefix _ hw_split hvp
      _ ≤ walkLen (p ++ v :: q) := by
          rw [walkLen_append_cons p v q]; linarith [walkLen_nonneg (v :: q)]
      _ = walkLen (joinClosedWalks s [zeroClusterWalk s]) := by rw [← hpq]
      _ = ([zeroClusterWalk s].map walkLen).sum := hlen0
      _ = 0 := by simp [(zeroClusterWalk_spec s).2.2.2]
  have hnn := visitTime_nonneg
    (shortcutWalk w (joinClosedWalks_head s ws fun u hu ↦ (hall u hu).1)) v
  linarith

/-- First stage (`0` for distance-`0` cluster, else `j + 1` for least `j ≤ L` containing `v`). -/
private noncomputable def firstStage {s : V} (trees : GoodKTreeFamily V s)
    (c b : ℝ) (L : ℕ) (v : V) : ℕ := by
  classical
  exact if dist s v = 0 then 0
  else if h : ∃ j : ℕ, j ≤ L ∧ v ∈ geometricSubtour trees (b * c ^ j) then
    Nat.find h + 1
  else L + 2

/-- Deterministic greedy orientation choice: for each stage `j`, orient subtour `j` in whichever
direction minimizes squared arrival bounds over vertices with `firstStage = j + 1`. -/
noncomputable def bestTfpOrientation {s : V} (trees : GoodKTreeFamily V s)
    (c b : ℝ) (L : ℕ) : Fin (L + 1) → Bool := by
  classical
  exact fun j ↦
    let S := subtourPrefixLen trees c b j.val
    let wj := geometricSubtour trees (b * c ^ j.val)
    let Aj := Finset.univ.filter fun v : V ↦ firstStage trees c b L v = j.val + 1
    let fwd := ∑ v ∈ Aj, (S + posInWalk wj v) ^ 2
    let bwd := ∑ v ∈ Aj, (S + posInWalk wj.reverse v) ^ 2
    decide (bwd < fwd)

/-- Core per-shift bound (holds BOTH for the uniform average over all `2^(L+1)` orientation
bitstrings `rev` AND for the single deterministic orientation `bestTfpOrientation`):
given `c > 1`, `b > 0`, and `L` large enough that `2 * n * R ≤ b * c ^ L`, for ANY route `σopt`
and ANY stage upper bounds `r : Fin n → ℕ` with `r k ≤ L` and
`stepTime σopt k > 0 → stepTime σopt k ≤ b * c ^ (r k)`, both the reversal-averaged squared TFP
cost and the deterministic `bestTfpOrientation` squared TFP cost are at most
`(2 * (1 + c^2) / (c - 1)^2) * ∑ k, if stepTime σopt k = 0 then 0 else (b * c ^ (r k))^2`. -/
theorem tfp_perShift_sq_bounds {s : V} (trees : GoodKTreeFamily V s)
    {c b : ℝ} (hc : 1 < c) (hb : 0 < b) (L : ℕ)
    (hL_cov : ∀ v : V, 2 * (Fintype.card V : ℝ) * dist s v ≤ b * c ^ L)
    (σopt : Route V s) (r : Fin (Fintype.card V) → ℕ)
    (hr_le : ∀ k, r k ≤ L)
    (hr_ge : ∀ k, 0 < stepTime σopt k → stepTime σopt k ≤ b * c ^ (r k)) :
    let hc0 : 0 < c := by linarith
    let target :=
      (2 * (1 + c ^ 2) / (c - 1) ^ 2) *
        ∑ k : Fin (Fintype.card V),
          if stepTime σopt k = 0 then 0 else (b * c ^ (r k)) ^ 2
    ((∑ rev : Fin (L + 1) → Bool, (tfpCost (tfpRoute trees hc0 hb L rev)) ^ 2) /
        (2 : ℝ) ^ (L + 1) ≤ target) ∧
    ((tfpCost (tfpRoute trees hc0 hb L (bestTfpOrientation trees c b L))) ^ 2 ≤ target) := by
  classical
  have hc0 : 0 < c := by linarith
  have hc1_pos : 0 < c - 1 := by linarith
  let n := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨s⟩
  -- Every vertex is covered by stage `L`.
  have hcov_L : ∀ v : V, v ∈ geometricSubtour trees (b * c ^ L) := by
    have hopt_n : optKPath s n ≤ b * c ^ L := by
      have ⟨σ0⟩ := nonempty_route s
      have h1 := optKPath_le_stepTime σ0 hn_pos le_rfl
      have hR_ex : ∃ vstar : V, ∀ v : V, dist s v ≤ dist s vstar := by
        have : Nonempty V := ⟨s⟩
        exact Finite.exists_max (fun v : V ↦ dist s v)
      obtain ⟨vstar, hvstar⟩ := hR_ex
      have h2 : stepTime σ0 ⟨n - 1, by omega⟩ ≤ 2 * (n : ℝ) * dist s vstar := by
        rw [stepTime_eq_sum]
        have hterm : ∀ j : Fin (n - 1),
            dist (σ0.order ⟨j.val, by omega⟩) (σ0.order ⟨j.val + 1, by omega⟩) ≤
              2 * dist s vstar := fun j ↦ by
          have htri := dist_triangle (σ0.order ⟨j.val, by omega⟩) s
            (σ0.order ⟨j.val + 1, by omega⟩)
          rw [dist_comm _ s] at htri
          linarith [hvstar (σ0.order ⟨j.val, by omega⟩), hvstar (σ0.order ⟨j.val + 1, by omega⟩)]
        calc ∑ j : Fin (n - 1),
                dist (σ0.order ⟨j.val, by omega⟩) (σ0.order ⟨j.val + 1, by omega⟩)
            ≤ ∑ _j : Fin (n - 1), (2 * dist s vstar) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = ((n - 1 : ℕ) : ℝ) * (2 * dist s vstar) := by simp
          _ ≤ (n : ℝ) * (2 * dist s vstar) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - 1 ≤ n)) (by positivity)
          _ = 2 * (n : ℝ) * dist s vstar := by ring
      exact (h1.trans h2).trans (hL_cov vstar)
    have hcard_L : n ≤ (geometricSubtour trees (b * c ^ L)).toFinset.card :=
      (geometricSubtour_spec trees (by positivity)).2.2.2 n hn_pos le_rfl
        ((trees n hn_pos le_rfl).weight_le.trans hopt_n)
    have huniv : (geometricSubtour trees (b * c ^ L)).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard_L)
    intro v
    exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ v)
  -- Properties of `firstStage`: every vertex has `firstStage ≤ L + 1` and belongs to its stage.
  have hfs_spec : ∀ v : V,
      (firstStage trees c b L v = 0 → dist s v = 0) ∧
      (∀ j : ℕ, firstStage trees c b L v = j + 1 →
        j ≤ L ∧ v ∈ geometricSubtour trees (b * c ^ j)) := by
    intro v
    unfold firstStage
    by_cases hd0 : dist s v = 0
    · simp [hd0]
    · have hex : ∃ j : ℕ, j ≤ L ∧ v ∈ geometricSubtour trees (b * c ^ j) := ⟨L, le_rfl, hcov_L v⟩
      simp only [hd0, hex, ↓reduceIte, ↓reduceDIte]
      refine ⟨fun h ↦ by omega, fun j hj ↦ ?_⟩
      have hfind : Nat.find hex = j := by omega
      rw [← hfind]
      exact Nat.find_spec hex
  have hfs_le_of_mem : ∀ (j : ℕ), j ≤ L → ∀ v : V,
      v ∈ geometricSubtour trees (b * c ^ j) → firstStage trees c b L v ≤ j + 1 := by
    intro j hj v hv
    unfold firstStage
    by_cases hd0 : dist s v = 0
    · simp [hd0]
    · have hex : ∃ i : ℕ, i ≤ L ∧ v ∈ geometricSubtour trees (b * c ^ i) := ⟨j, hj, hv⟩
      simp only [hd0, hex, ↓reduceIte, ↓reduceDIte]
      have hmin := Nat.find_min' hex ⟨hj, hv⟩
      omega
  -- Per-vertex geometric stage constant bound.
  have hstage_const : ∀ j : ℕ,
      let S := subtourPrefixLen trees c b j
      let L_j := walkLen (geometricSubtour trees (b * c ^ j))
      (S ^ 2 + (S + L_j) ^ 2) / 2 ≤ (2 * (1 + c ^ 2) / (c - 1) ^ 2) * (b * c ^ j) ^ 2 := by
    intro j S L_j
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ walkLen_nonneg _
    have hL_nn : 0 ≤ L_j := walkLen_nonneg _
    have hS_le : S ≤ 2 * b * c ^ j / (c - 1) := by
      have h1 := subtourPrefixLen_le trees hc hb j
      have h2 : 2 * b * (c ^ j - 1) / (c - 1) ≤ 2 * b * c ^ j / (c - 1) :=
        div_le_div_of_nonneg_right (by nlinarith) hc1_pos.le
      exact h1.trans h2
    have hSL_le : S + L_j ≤ 2 * b * c ^ (j + 1) / (c - 1) := by
      have h1 := subtourPrefixLen_le trees hc hb j
      have h2 : L_j ≤ 2 * (b * c ^ j) := (geometricSubtour_spec trees (by positivity)).2.2.1
      have h3 : 2 * b * (c ^ j - 1) / (c - 1) + 2 * (b * c ^ j) =
          2 * b * (c ^ (j + 1) - 1) / (c - 1) := by
        rw [pow_succ]; field_simp; ring
      have h4 : 2 * b * (c ^ (j + 1) - 1) / (c - 1) ≤ 2 * b * c ^ (j + 1) / (c - 1) :=
        div_le_div_of_nonneg_right (by nlinarith) hc1_pos.le
      linarith
    have hsq1 : S ^ 2 ≤ (2 * b * c ^ j / (c - 1)) ^ 2 := by nlinarith
    have hsq2 : (S + L_j) ^ 2 ≤ (2 * b * c ^ (j + 1) / (c - 1)) ^ 2 := by nlinarith
    have halg : ((2 * b * c ^ j / (c - 1)) ^ 2 + (2 * b * c ^ (j + 1) / (c - 1)) ^ 2) / 2 =
        (2 * (1 + c ^ 2) / (c - 1) ^ 2) * (b * c ^ j) ^ 2 := by
      rw [pow_succ]; field_simp; ring
    linarith
  -- Step 1: Bound the sum over vertices by `firstStage`.
  let stageCost : V → ℝ := fun v ↦
    if firstStage trees c b L v = 0 then 0
    else (2 * (1 + c ^ 2) / (c - 1) ^ 2) * (b * c ^ (firstStage trees c b L v - 1)) ^ 2
  -- Step 2: Sort `V` by `firstStage` and show `∑ v, stageCost v ≤ target`.
  have hsum_stageCost_le : ∑ v : V, stageCost v ≤
      (2 * (1 + c ^ 2) / (c - 1) ^ 2) *
        ∑ k : Fin n, if stepTime σopt k = 0 then 0 else (b * c ^ (r k)) ^ 2 := by
    let eV : V ≃ Fin n := Fintype.equivFin V
    let fsFin : Fin n → ℕ := fun i ↦ firstStage trees c b L (eV.symm i)
    let perm : Equiv.Perm (Fin n) := Tuple.sort fsFin
    let π : Fin n ≃ V := perm.trans eV.symm
    have hπ_mono : Monotone (fun k : Fin n ↦ firstStage trees c b L (π k)) :=
      Tuple.monotone_sort fsFin
    rw [← Equiv.sum_comp π, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    set kk := k.val + 1
    have hkk1 : 0 < kk := Nat.succ_pos _
    have hkk2 : kk ≤ n := k.isLt
    rcases (stepTime_nonneg σopt k).eq_or_lt with hst0 | hst_pos
    · -- All first `kk` vertices of `σopt` have `dist s v = 0`, hence `firstStage = 0`.
      have hzero_set : (Finset.univ.image fun j : Fin kk ↦ σopt.order ⟨j.val, by omega⟩) ⊆
          Finset.univ.filter (fun v : V ↦ firstStage trees c b L v = 0) := by
        intro v hv
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hd0 : dist s (σopt.order ⟨j.val, by omega⟩) = 0 := by
          have h1 := dist_start_le_stepTime σopt ⟨j.val, by omega⟩
          have h2 := stepTime_mono σopt
            (Fin.le_def.mpr (show (⟨j.val, by omega⟩ : Fin n).val ≤ k.val by dsimp; omega))
          linarith [dist_nonneg (x := s) (y := σopt.order ⟨j.val, by omega⟩)]
        simp [firstStage, hd0]
      have hcard0 : kk ≤ (Finset.univ.filter fun v : V ↦ firstStage trees c b L v = 0).card := by
        have hinj : Function.Injective (fun j : Fin kk ↦ σopt.order ⟨j.val, by omega⟩) :=
          fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val (σopt.order.injective hab))
        calc kk = (Finset.univ.image fun j : Fin kk ↦ σopt.order ⟨j.val, by omega⟩).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          _ ≤ _ := Finset.card_le_card hzero_set
      have hfs_k0 : firstStage trees c b L (π k) = 0 := by
        by_contra hne0
        have hsub : (Finset.univ.filter fun v : V ↦ firstStage trees c b L v = 0) ⊆
            Finset.univ.image (fun j : Fin k.val ↦ π ⟨j.val, by omega⟩) := by
          intro v hv
          have hv0 : firstStage trees c b L v = 0 := (Finset.mem_filter.mp hv).2
          have hidx : (π.symm v).val < k.val := by
            by_contra hge
            push Not at hge
            have hle := hπ_mono (Fin.le_def.mpr hge)
            simp only [Equiv.apply_symm_apply, hv0] at hle
            exact hne0 (Nat.eq_zero_of_le_zero hle)
          exact Finset.mem_image.mpr ⟨⟨(π.symm v).val, hidx⟩, Finset.mem_univ _, by simp⟩
        have hc1 := Finset.card_le_card hsub
        have hc2 : (Finset.univ.image fun j : Fin k.val ↦ π ⟨j.val, by omega⟩).card ≤ k.val :=
          Finset.card_image_le.trans (by simp)
        omega
      simp [stageCost, hfs_k0, ← hst0]
    · -- `stepTime σopt k > 0`, so stage `r k` covers `≥ kk` vertices.
      have hst_ne : stepTime σopt k ≠ 0 := hst_pos.ne'
      have hwt_le : treeWeight (trees kk hkk1 hkk2).tree ≤ b * c ^ (r k) := by
        have h1 := (trees kk hkk1 hkk2).weight_le
        have h2 := optKPath_le_stepTime σopt hkk1 hkk2
        have hk_eq : (⟨kk - 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp [kk])
        rw [hk_eq] at h2
        exact (h1.trans h2).trans (hr_ge k hst_pos)
      have hcard_rk : kk ≤ (geometricSubtour trees (b * c ^ (r k))).toFinset.card :=
        (geometricSubtour_spec trees (by positivity)).2.2.2 kk hkk1 hkk2 hwt_le
      have hsub_fs : (geometricSubtour trees (b * c ^ (r k))).toFinset ⊆
          Finset.univ.filter (fun v : V ↦ firstStage trees c b L v ≤ r k + 1) := by
        intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hfs_le_of_mem (r k) (hr_le k) v (List.mem_toFinset.mp hv)⟩
      have hfs_k_le : firstStage trees c b L (π k) ≤ r k + 1 := by
        by_contra hgt
        push Not at hgt
        have hsub : (Finset.univ.filter fun v : V ↦ firstStage trees c b L v ≤ r k + 1) ⊆
            Finset.univ.image (fun j : Fin k.val ↦ π ⟨j.val, by omega⟩) := by
          intro v hv
          have hvle : firstStage trees c b L v ≤ r k + 1 := (Finset.mem_filter.mp hv).2
          have hidx : (π.symm v).val < k.val := by
            by_contra hge
            push Not at hge
            have hle := hπ_mono (Fin.le_def.mpr hge)
            simp only [Equiv.apply_symm_apply] at hle
            omega
          exact Finset.mem_image.mpr ⟨⟨(π.symm v).val, hidx⟩, Finset.mem_univ _, by simp⟩
        have hc1 := hcard_rk.trans ((Finset.card_le_card hsub_fs).trans (Finset.card_le_card hsub))
        have hc2 : (Finset.univ.image fun j : Fin k.val ↦ π ⟨j.val, by omega⟩).card ≤ k.val :=
          Finset.card_image_le.trans (by simp)
        omega
      dsimp only [stageCost]
      simp only [hst_ne, ↓reduceIte]
      split_ifs with h0
      · positivity
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hexp : firstStage trees c b L (π k) - 1 ≤ r k := by omega
        have hpow : c ^ (firstStage trees c b L (π k) - 1) ≤ c ^ (r k) :=
          pow_le_pow_right₀ hc.le hexp
        have hmul : b * c ^ (firstStage trees c b L (π k) - 1) ≤ b * c ^ (r k) :=
          mul_le_mul_of_nonneg_left hpow hb.le
        nlinarith [mul_nonneg hb.le (pow_nonneg hc0.le (firstStage trees c b L (π k) - 1))]
  -- Step 3: Prove both bounds (average over `rev` and `bestTfpOrientation`) ≤ `∑ v, stageCost v`.
  constructor
  · -- Part A: Uniform average over all `rev : Fin (L + 1) → Bool`.
    have hcard_rev : (Fintype.card (Fin (L + 1) → Bool) : ℝ) = (2 : ℝ) ^ (L + 1) := by
      simp [Fintype.card_pi]
    have hswap : ∑ rev : Fin (L + 1) → Bool, (tfpCost (tfpRoute trees hc0 hb L rev)) ^ 2 =
        ∑ v : V, ∑ rev : Fin (L + 1) → Bool, (visitTime (tfpRoute trees hc0 hb L rev) v) ^ 2 := by
      simp_rw [tfpCost_sq_eq_sum]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_div]
    refine (Finset.sum_le_sum fun v _ ↦ ?_).trans hsum_stageCost_le
    dsimp only [stageCost]
    split_ifs with hfs0
    · have hd0 : dist s v = 0 := (hfs_spec v).1 hfs0
      have h0sum :
          ∑ rev : Fin (L + 1) → Bool, (visitTime (tfpRoute trees hc0 hb L rev) v) ^ 2 = 0 :=
        Finset.sum_eq_zero fun rev _ ↦ by
          rw [visitTime_tfpRoute_zero trees hc0 hb L rev hd0]; norm_num
      rw [h0sum, zero_div]
    · set j := firstStage trees c b L v - 1
      have hfj : firstStage trees c b L v = j + 1 := by omega
      obtain ⟨hjL, hvj⟩ := (hfs_spec v).2 j hfj
      let jFin : Fin (L + 1) := ⟨j, by omega⟩
      let flip : Equiv.Perm (Fin (L + 1) → Bool) :=
        { toFun := fun rev ↦ Function.update rev jFin (!rev jFin)
          invFun := fun rev ↦ Function.update rev jFin (!rev jFin)
          left_inv := fun rev ↦ by ext i; by_cases h : i = jFin <;> simp [h]
          right_inv := fun rev ↦ by ext i; by_cases h : i = jFin <;> simp [h] }
      have hpair : ∀ rev : Fin (L + 1) → Bool,
          ((visitTime (tfpRoute trees hc0 hb L rev) v) ^ 2 +
            (visitTime (tfpRoute trees hc0 hb L (flip rev)) v) ^ 2) / 2 ≤
            (2 * (1 + c ^ 2) / (c - 1) ^ 2) * (b * c ^ j) ^ 2 := by
        intro rev
        have hle1 := visitTime_tfpRoute_le_of_mem trees hc0 hb L rev jFin hvj
        have hle2 := visitTime_tfpRoute_le_of_mem trees hc0 hb L (flip rev) jFin hvj
        set S := subtourPrefixLen trees c b j
        set wj := geometricSubtour trees (b * c ^ j)
        set L_j := walkLen wj
        have hsum_pos : posInWalk (orientedSubtour trees (b * c ^ j) (rev jFin)) v +
            posInWalk (orientedSubtour trees (b * c ^ j) (flip rev jFin)) v ≤ L_j := by
          have hfl : flip rev jFin = !rev jFin := by simp [flip]
          rw [hfl]
          cases hr : rev jFin
          · simpa [orientedSubtour, wj, L_j] using posInWalk_add_reverse_le hvj
          · rw [add_comm]
            simpa [orientedSubtour, wj, L_j] using posInWalk_add_reverse_le hvj
        set p := posInWalk (orientedSubtour trees (b * c ^ j) (rev jFin)) v
        have hp0 : 0 ≤ p := posInWalk_nonneg _ _
        have hpL : p ≤ L_j := by
          have h1 := posInWalk_le_walkLen (orientedSubtour trees (b * c ^ j) (rev jFin)) v
          have h2 := (orientedSubtour_spec trees (budget := b * c ^ j) (by positivity)
            (rev jFin)).2.2.1
          linarith
        have hq_le : posInWalk (orientedSubtour trees (b * c ^ j) (flip rev jFin)) v ≤ L_j - p := by
          linarith
        have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ walkLen_nonneg _
        have hvt1_nn : 0 ≤ visitTime (tfpRoute trees hc0 hb L rev) v := visitTime_nonneg _ _
        have hvt2_nn : 0 ≤ visitTime (tfpRoute trees hc0 hb L (flip rev)) v := visitTime_nonneg _ _
        have hsq1 : (visitTime (tfpRoute trees hc0 hb L rev) v) ^ 2 ≤ (S + p) ^ 2 := by nlinarith
        have hsq2 : (visitTime (tfpRoute trees hc0 hb L (flip rev)) v) ^ 2 ≤
            (S + (L_j - p)) ^ 2 := by nlinarith
        have hconv := sq_reversal_bound (S := S) hp0 hpL
        have hst := hstage_const j
        linarith
      have hdouble : ∑ rev : Fin (L + 1) → Bool, (visitTime (tfpRoute trees hc0 hb L rev) v) ^ 2 =
          ∑ rev : Fin (L + 1) → Bool,
            ((visitTime (tfpRoute trees hc0 hb L rev) v) ^ 2 +
              (visitTime (tfpRoute trees hc0 hb L (flip rev)) v) ^ 2) / 2 := by
        have heq := Equiv.sum_comp flip (fun rev ↦ (visitTime (tfpRoute trees hc0 hb L rev) v) ^ 2)
        have hadd : ∑ rev : Fin (L + 1) → Bool,
            ((visitTime (tfpRoute trees hc0 hb L rev) v) ^ 2 +
              (visitTime (tfpRoute trees hc0 hb L (flip rev)) v) ^ 2) =
            2 * ∑ rev : Fin (L + 1) → Bool, (visitTime (tfpRoute trees hc0 hb L rev) v) ^ 2 := by
          rw [Finset.sum_add_distrib, heq]; ring
        rw [← Finset.sum_div, hadd]
        ring
      rw [hdouble, div_le_iff₀ (by positivity)]
      calc ∑ rev : Fin (L + 1) → Bool,
              ((visitTime (tfpRoute trees hc0 hb L rev) v) ^ 2 +
                (visitTime (tfpRoute trees hc0 hb L (flip rev)) v) ^ 2) / 2
          ≤ ∑ _rev : Fin (L + 1) → Bool,
              (2 * (1 + c ^ 2) / (c - 1) ^ 2) * (b * c ^ j) ^ 2 :=
            Finset.sum_le_sum fun rev _ ↦ hpair rev
        _ = (2 * (1 + c ^ 2) / (c - 1) ^ 2) * (b * c ^ j) ^ 2 * (2 : ℝ) ^ (L + 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_rev]; ring
  · -- Part B: Deterministic `bestTfpOrientation`.
    set revDet := bestTfpOrientation trees c b L
    rw [tfpCost_sq_eq_sum]
    refine le_trans ?_ hsum_stageCost_le
    -- Partition `V` by `firstStage ∈ {0, 1, ..., L + 1}`.
    have hpart_lhs : ∑ v : V, (visitTime (tfpRoute trees hc0 hb L revDet) v) ^ 2 =
        (∑ v ∈ Finset.univ.filter (fun v : V ↦ firstStage trees c b L v = 0),
          (visitTime (tfpRoute trees hc0 hb L revDet) v) ^ 2) +
        ∑ j : Fin (L + 1),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ firstStage trees c b L v = j.val + 1),
            (visitTime (tfpRoute trees hc0 hb L revDet) v) ^ 2 := by
      have hmaps : ∀ v : V, firstStage trees c b L v ∈ Finset.range (L + 2) := fun v ↦ by
        rw [Finset.mem_range]
        have := hfs_le_of_mem L le_rfl v (hcov_L v)
        omega
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.range (L + 2)) (g := firstStage trees c b L)
        (f := fun v ↦ (visitTime (tfpRoute trees hc0 hb L revDet) v) ^ 2)
        (fun v _ ↦ hmaps v)).symm
      rw [hfib, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
    have hpart_rhs : ∑ v : V, stageCost v =
        (∑ v ∈ Finset.univ.filter (fun v : V ↦ firstStage trees c b L v = 0), stageCost v) +
        ∑ j : Fin (L + 1),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ firstStage trees c b L v = j.val + 1),
            stageCost v := by
      have hmaps : ∀ v : V, firstStage trees c b L v ∈ Finset.range (L + 2) := fun v ↦ by
        rw [Finset.mem_range]; have := hfs_le_of_mem L le_rfl v (hcov_L v); omega
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.range (L + 2)) (g := firstStage trees c b L) (f := stageCost)
        (fun v _ ↦ hmaps v)).symm
      rw [hfib, Finset.sum_range_succ', add_comm]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hpart_lhs, hpart_rhs]
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_)
    · refine Finset.sum_le_sum fun v hv ↦ ?_
      have hv0 := (Finset.mem_filter.mp hv).2
      rw [visitTime_tfpRoute_zero trees hc0 hb L revDet ((hfs_spec v).1 hv0)]
      simp [stageCost, hv0]
    · set Aj := Finset.univ.filter fun v : V ↦ firstStage trees c b L v = j.val + 1
      set S := subtourPrefixLen trees c b j.val
      set wj := geometricSubtour trees (b * c ^ j.val)
      set fwd := ∑ v ∈ Aj, (S + posInWalk wj v) ^ 2
      set bwd := ∑ v ∈ Aj, (S + posInWalk wj.reverse v) ^ 2
      have hchoice : ∑ v ∈ Aj, (visitTime (tfpRoute trees hc0 hb L revDet) v) ^ 2 ≤
          min fwd bwd := by
        have hstep_le : ∑ v ∈ Aj, (visitTime (tfpRoute trees hc0 hb L revDet) v) ^ 2 ≤
            ∑ v ∈ Aj, (S + posInWalk (orientedSubtour trees (b * c ^ j.val) (revDet j)) v) ^ 2 := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hvj := ((hfs_spec v).2 j.val (Finset.mem_filter.mp hv).2).2
          have hvt := visitTime_tfpRoute_le_of_mem trees hc0 hb L revDet j hvj
          have hnn := visitTime_nonneg (tfpRoute trees hc0 hb L revDet) v
          nlinarith
        refine hstep_le.trans ?_
        have hrev_def : revDet j = decide (bwd < fwd) := rfl
        rw [hrev_def]
        by_cases hlt : bwd < fwd
        · simp only [decide_eq_true hlt, orientedSubtour, ↓reduceIte]
          exact le_min hlt.le le_rfl
        · simp only [decide_eq_false hlt, orientedSubtour, Bool.false_eq_true, ↓reduceIte]
          exact le_min le_rfl (not_lt.mp hlt)
      have havg : min fwd bwd ≤ (fwd + bwd) / 2 := by
        have h1 : min fwd bwd ≤ fwd := min_le_left _ _
        have h2 : min fwd bwd ≤ bwd := min_le_right _ _
        linarith
      have hsum_avg : (fwd + bwd) / 2 ≤ ∑ v ∈ Aj, stageCost v := by
        dsimp only [fwd, bwd]
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hfs_v : firstStage trees c b L v = j.val + 1 := (Finset.mem_filter.mp hv).2
        have hvj := ((hfs_spec v).2 j.val hfs_v).2
        have hp0 : 0 ≤ posInWalk wj v := posInWalk_nonneg _ _
        have hpL : posInWalk wj v ≤ walkLen wj := posInWalk_le_walkLen _ _
        have hrev_le : posInWalk wj.reverse v ≤ walkLen wj - posInWalk wj v := by
          linarith [posInWalk_add_reverse_le hvj]
        have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ walkLen_nonneg _
        have hq_nn : 0 ≤ posInWalk wj.reverse v := posInWalk_nonneg _ _
        have hsq_rev : (S + posInWalk wj.reverse v) ^ 2 ≤
            (S + (walkLen wj - posInWalk wj v)) ^ 2 := by nlinarith
        have hconv := sq_reversal_bound (S := S) hp0 hpL
        have hst := hstage_const j.val
        simp only [stageCost, hfs_v, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        linarith
      exact hchoice.trans (havg.trans hsum_avg)

/-- Factored per-shift exponential bound shared by both the continuous-shift randomized theorem
and the 4-grid derandomized theorem. -/
private theorem tfp_exp_shift_sq_bounds {s : V} (trees : GoodKTreeFamily V s)
    {dmin R : ℝ} (hdmin_pos : 0 < dmin) (hR_pos : 0 < R)
    (hdmin_le : ∀ v : V, 0 < dist s v → dmin ≤ dist s v)
    (hR_ge : ∀ v : V, dist s v ≤ R)
    (σopt : Route V s) {u : ℝ} (hu0 : 0 ≤ u) :
    let n := Fintype.card V
    let L := ⌈Real.log (2 * (n : ℝ) * R / dmin)⌉₊ + 2
    let b := dmin * Real.exp u
    let hb : 0 < b := mul_pos hdmin_pos (Real.exp_pos u)
    let logVal : Fin n → ℝ := fun k ↦ Real.log (stepTime σopt k / dmin)
    let ik : Fin n → ℕ := fun k ↦ ⌊logVal k⌋₊
    let αk : Fin n → ℝ := fun k ↦ logVal k - (ik k : ℝ)
    let target :=
      (2 * (1 + Real.exp 1 ^ 2) / (Real.exp 1 - 1) ^ 2) *
        ∑ k : Fin n,
          if stepTime σopt k = 0 then 0
          else (stepTime σopt k) ^ 2 *
            (if u < αk k then Real.exp (2 * (1 + u - αk k)) else Real.exp (2 * (u - αk k)))
    (∀ k : Fin n, 0 < stepTime σopt k → 0 ≤ αk k ∧ αk k ≤ 1) ∧
    ((∑ rev : Fin (L + 1) → Bool,
      (tfpCost (tfpRoute trees (Real.exp_pos 1) hb L rev)) ^ 2) / (2 : ℝ) ^ (L + 1) ≤ target) ∧
    ((tfpCost (tfpRoute trees (Real.exp_pos 1) hb L
      (bestTfpOrientation trees (Real.exp 1) b L))) ^ 2 ≤ target) := by
  classical
  have he_gt1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  set n := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨s⟩
  set L := ⌈Real.log (2 * (n : ℝ) * R / dmin)⌉₊ + 2
  set b := dmin * Real.exp u
  have hb : 0 < b := mul_pos hdmin_pos (Real.exp_pos u)
  let logVal : Fin n → ℝ := fun k ↦ Real.log (stepTime σopt k / dmin)
  let ik : Fin n → ℕ := fun k ↦ ⌊logVal k⌋₊
  let αk : Fin n → ℝ := fun k ↦ logVal k - (ik k : ℝ)
  have hstep_ge_dmin : ∀ k : Fin n, 0 < stepTime σopt k → dmin ≤ stepTime σopt k := by
    intro k hst
    by_contra hlt
    push Not at hlt
    have hall0 : ∀ j : Fin (k.val + 1), dist s (σopt.order ⟨j.val, by omega⟩) = 0 := fun j ↦ by
      have h1 := dist_start_le_stepTime σopt ⟨j.val, by omega⟩
      have h2 := stepTime_mono σopt
        (Fin.le_def.mpr (show (⟨j.val, by omega⟩ : Fin n).val ≤ k.val by dsimp; omega))
      by_contra hne0
      have hgt0 : 0 < dist s (σopt.order ⟨j.val, by omega⟩) :=
        lt_of_le_of_ne dist_nonneg (Ne.symm hne0)
      linarith [hdmin_le _ hgt0]
    have hst0 : stepTime σopt k = 0 := by
      rw [stepTime_eq_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h1 := hall0 ⟨j.val, by omega⟩
      have h2 := hall0 ⟨j.val + 1, by omega⟩
      have htri := dist_triangle (σopt.order ⟨j.val, by omega⟩) s
        (σopt.order ⟨j.val + 1, by omega⟩)
      rw [dist_comm _ s] at htri
      linarith [dist_nonneg (x := σopt.order ⟨j.val, by omega⟩)
        (y := σopt.order ⟨j.val + 1, by omega⟩)]
    linarith
  have hstep_le_2nR : ∀ k : Fin n, stepTime σopt k ≤ 2 * (n : ℝ) * R := fun k ↦ by
    rw [stepTime_eq_sum]
    have hterm : ∀ j : Fin k.val,
        dist (σopt.order ⟨j.val, by omega⟩) (σopt.order ⟨j.val + 1, by omega⟩) ≤ 2 * R := fun j ↦ by
      have htri := dist_triangle (σopt.order ⟨j.val, by omega⟩) s
        (σopt.order ⟨j.val + 1, by omega⟩)
      rw [dist_comm _ s] at htri
      linarith [hR_ge (σopt.order ⟨j.val, by omega⟩), hR_ge (σopt.order ⟨j.val + 1, by omega⟩)]
    calc ∑ j : Fin k.val,
            dist (σopt.order ⟨j.val, by omega⟩) (σopt.order ⟨j.val + 1, by omega⟩)
        ≤ ∑ _j : Fin k.val, (2 * R) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (k.val : ℝ) * (2 * R) := by simp
      _ ≤ (n : ℝ) * (2 * R) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) (by positivity)
      _ = 2 * (n : ℝ) * R := by ring
  have hα_mem : ∀ k : Fin n, 0 < stepTime σopt k → 0 ≤ αk k ∧ αk k ≤ 1 := fun k hst ↦ by
    have hlog_nn : 0 ≤ logVal k :=
      Real.log_nonneg ((one_le_div hdmin_pos).mpr (hstep_ge_dmin k hst))
    have h1 := Nat.floor_le hlog_nn
    have h2 := Nat.lt_floor_add_one (logVal k)
    exact ⟨by dsimp [αk, ik]; linarith, by dsimp [αk, ik]; linarith⟩
  have hL_cov : ∀ v : V, 2 * (n : ℝ) * dist s v ≤ b * Real.exp 1 ^ L := fun v ↦ by
    have hexpL : 2 * (n : ℝ) * R / dmin ≤ Real.exp 1 ^ (L - 1) := by
      have hceil : Real.log (2 * (n : ℝ) * R / dmin) ≤ ((L - 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil (Real.log (2 * (n : ℝ) * R / dmin))
        have hL1 : ⌈Real.log (2 * (n : ℝ) * R / dmin)⌉₊ ≤ L - 1 := by dsimp [L]; omega
        exact this.trans (by exact_mod_cast hL1)
      have h := Real.exp_le_exp.mpr hceil
      rw [Real.exp_log (by positivity)] at h
      rw [← Real.exp_nat_mul, mul_one]
      exact h
    have hexpL' : Real.exp 1 ^ (L - 1) ≤ Real.exp 1 ^ L :=
      pow_le_pow_right₀ he_gt1.le (by omega)
    have heu : 1 ≤ Real.exp u := Real.one_le_exp hu0
    have h1 : 2 * (n : ℝ) * dist s v ≤ 2 * (n : ℝ) * R :=
      mul_le_mul_of_nonneg_left (hR_ge v) (by positivity)
    have h2 : 2 * (n : ℝ) * R ≤ dmin * Real.exp 1 ^ L := by
      have := (div_le_iff₀ hdmin_pos).mp (hexpL.trans hexpL')
      linarith
    have h3 : dmin * Real.exp 1 ^ L ≤ b * Real.exp 1 ^ L := by
      dsimp only [b]
      have hdp : 0 < dmin * Real.exp 1 ^ L := mul_pos hdmin_pos (pow_pos he_pos L)
      nlinarith
    linarith
  let rk : Fin n → ℕ := fun k ↦ if u < αk k then ik k + 1 else ik k
  have hrk_le : ∀ k : Fin n, rk k ≤ L := fun k ↦ by
    dsimp only [rk, ik, logVal]
    have hfl_le : ⌊Real.log (stepTime σopt k / dmin)⌋₊ ≤
        ⌈Real.log (2 * (n : ℝ) * R / dmin)⌉₊ := by
      rcases (stepTime_nonneg σopt k).eq_or_lt with h0 | hst
      · rw [← h0, zero_div, Real.log_zero, Nat.floor_zero]; exact Nat.zero_le _
      · have h1 : Real.log (stepTime σopt k / dmin) ≤ Real.log (2 * (n : ℝ) * R / dmin) :=
          Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_right (hstep_le_2nR k) hdmin_pos.le)
        exact Nat.floor_le_of_le (by exact_mod_cast h1.trans (Nat.le_ceil _))
    split_ifs <;> (dsimp [L]; omega)
  have hrk_ge : ∀ k : Fin n, 0 < stepTime σopt k →
      stepTime σopt k ≤ b * Real.exp 1 ^ (rk k) := fun k hst ↦ by
    have hlog_eq : stepTime σopt k = dmin * Real.exp (logVal k) := by
      dsimp only [logVal]; rw [Real.exp_log (by positivity)]; field_simp
    rw [hlog_eq]
    dsimp only [b, rk]
    rw [← Real.exp_nat_mul, mul_one, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hdmin_pos.le
    split_ifs with hlt
    · push_cast; dsimp only [αk] at hlt; linarith [(hα_mem k hst).2, hu0]
    · dsimp only [αk] at hlt; linarith
  have hsum_eq :
      (∑ k : Fin n, if stepTime σopt k = 0 then 0 else (b * Real.exp 1 ^ (rk k)) ^ 2) =
      ∑ k : Fin n,
        if stepTime σopt k = 0 then 0
        else (stepTime σopt k) ^ 2 *
          (if u < αk k then Real.exp (2 * (1 + u - αk k)) else Real.exp (2 * (u - αk k))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hst0 : stepTime σopt k = 0
    · simp [hst0]
    · simp only [hst0, ↓reduceIte]
      have hst_pos : 0 < stepTime σopt k :=
        lt_of_le_of_ne (stepTime_nonneg σopt k) (Ne.symm hst0)
      have hlog_eq : stepTime σopt k = dmin * Real.exp (logVal k) := by
        dsimp only [logVal]; rw [Real.exp_log (by positivity)]; field_simp
      dsimp only [b, rk]
      rw [hlog_eq, ← Real.exp_nat_mul, mul_one, mul_assoc, ← Real.exp_add, mul_pow, mul_pow,
        mul_assoc]
      congr 1
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      split_ifs with hlt
      · rw [← Real.exp_add]; congr 1; push_cast; dsimp only [αk]; ring
      · rw [← Real.exp_add]; congr 1; dsimp only [αk]; ring
  have hboth := tfp_perShift_sq_bounds trees he_gt1 hb L hL_cov σopt rk hrk_le hrk_ge
  rw [hsum_eq] at hboth
  exact ⟨hα_mem, hboth.1, hboth.2⟩

/-- **Randomized TFP expectation (`thm:TFP`, `thm:TFP2`, `main.tex:460-462, 723-778`)** given any
family of good $k$-trees: with base $c = e$, continuous log-uniform shift $b(u) = d_{\min} e^u$
($u \sim \mathrm{Unif}[0, 1]$), and uniform random subtour reversals,
$\mathbb{E}[\|\ell^{\mathrm{Alg}}\|_2^2] \le 18.16 \|\ell^{\mathrm{Opt}}\|_2^2$ and
$\mathbb{E}[\|\ell^{\mathrm{Alg}}\|_2] \le 4.262 \|\ell^{\mathrm{Opt}}\|_2$. -/
theorem tfp_randomized_of_goodKTrees {s : V} (trees : GoodKTreeFamily V s) :
    ∃ (L : ℕ) (b : ℝ → ℝ) (hb : ∀ u, 0 < b u),
      let expSq : ℝ → ℝ := fun u ↦
        (∑ rev : Fin (L + 1) → Bool,
          (tfpCost (tfpRoute trees (Real.exp_pos 1) (hb u) L rev)) ^ 2) / (2 : ℝ) ^ (L + 1)
      let expNorm : ℝ → ℝ := fun u ↦
        (∑ rev : Fin (L + 1) → Bool,
          tfpCost (tfpRoute trees (Real.exp_pos 1) (hb u) L rev)) / (2 : ℝ) ^ (L + 1)
      IntervalIntegrable expSq MeasureTheory.volume 0 1 ∧
      IntervalIntegrable expNorm MeasureTheory.volume 0 1 ∧
      (∫ u in (0 : ℝ)..1, expSq u) ≤ 18.16 * (optLp 2 s) ^ 2 ∧
      (∫ u in (0 : ℝ)..1, expSq u) ≤ 31.82 * (optLp 2 s) ^ 2 ∧
      (∫ u in (0 : ℝ)..1, expNorm u) ≤ 4.262 * optLp 2 s ∧
      (∫ u in (0 : ℝ)..1, expNorm u) ≤ 5.641 * optLp 2 s ∧
      (∫ u in (0 : ℝ)..1, expNorm u) ≤ 5.65 * optLp 2 s := by
  classical
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  obtain ⟨σopt, hopt_eq, _⟩ := exists_optLp 2 s
  have hopt_sq : (optLp 2 s) ^ 2 = ∑ k : Fin (Fintype.card V), (stepTime σopt k) ^ 2 := by
    rw [← hopt_eq, ← tfpCost_eq_lpCost, tfpCost_sq_eq_sum,
      sum_visitTime_eq_sum_stepTime σopt (fun x ↦ x ^ 2)]
  by_cases hpos : ∃ v : V, 0 < dist s v
  · set posSet := Finset.univ.filter fun v : V ↦ 0 < dist s v
    have hne : posSet.Nonempty :=
      let ⟨v, hv⟩ := hpos; ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    set img := posSet.image fun v : V ↦ dist s v
    set dmin := img.min' (hne.image _)
    set R := img.max' (hne.image _)
    have hdmin_pos : 0 < dmin := by
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (Finset.min'_mem img (hne.image _))
      change 0 < img.min' (hne.image _)
      rw [← heq]
      exact (Finset.mem_filter.mp hv).2
    have hdmin_le : ∀ v : V, 0 < dist s v → dmin ≤ dist s v := fun v hv ↦
      Finset.min'_le img _
        (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
    have hR_ge : ∀ v : V, dist s v ≤ R := fun v ↦ by
      rcases (dist_nonneg (x := s) (y := v)).eq_or_lt with h0 | hlt
      · rw [← h0]
        exact (hdmin_pos.trans_le (Finset.min'_le img _ (Finset.max'_mem img (hne.image _)))).le
      · exact Finset.le_max' img _
          (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
    have hR_pos : 0 < R :=
      hdmin_pos.trans_le (Finset.min'_le img _ (Finset.max'_mem img (hne.image _)))
    let n := Fintype.card V
    set L := ⌈Real.log (2 * (n : ℝ) * R / dmin)⌉₊ + 2
    let b : ℝ → ℝ := fun u ↦ dmin * Real.exp u
    have hb : ∀ u, 0 < b u := fun u ↦ by dsimp only [b]; positivity
    refine ⟨L, b, hb, ?_⟩
    dsimp only
    set expSq : ℝ → ℝ := fun u ↦
      (∑ rev : Fin (L + 1) → Bool,
        (tfpCost (tfpRoute trees he_pos (hb u) L rev)) ^ 2) / (2 : ℝ) ^ (L + 1)
    set expNorm : ℝ → ℝ := fun u ↦
      (∑ rev : Fin (L + 1) → Bool,
        tfpCost (tfpRoute trees he_pos (hb u) L rev)) / (2 : ℝ) ^ (L + 1)
    let logVal : Fin n → ℝ := fun k ↦ Real.log (stepTime σopt k / dmin)
    let ik : Fin n → ℕ := fun k ↦ ⌊logVal k⌋₊
    let αk : Fin n → ℝ := fun k ↦ logVal k - (ik k : ℝ)
    let upperFun : ℝ → ℝ := fun u ↦
      (2 * (1 + Real.exp 1 ^ 2) / (Real.exp 1 - 1) ^ 2) *
        ∑ k : Fin n,
          if stepTime σopt k = 0 then 0
          else (stepTime σopt k) ^ 2 *
            (if u < αk k then Real.exp (2 * (1 + u - αk k)) else Real.exp (2 * (u - αk k)))
    have hα_mem : ∀ k : Fin n, 0 < stepTime σopt k → 0 ≤ αk k ∧ αk k ≤ 1 :=
      (tfp_exp_shift_sq_bounds trees hdmin_pos hR_pos hdmin_le hR_ge σopt le_rfl).1
    have hexpSq_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, expSq u ≤ upperFun u := fun u ⟨hu0, _⟩ ↦
      (tfp_exp_shift_sq_bounds trees hdmin_pos hR_pos hdmin_le hR_ge σopt hu0).2.1
    -- Measurability and `IntervalIntegrable` of `expSq` and `expNorm` via `Monotone.measurable`.
    have hmeas_sizes : Measurable (fun u : ℝ ↦
        (fun j : Fin (L + 1) ↦ maxCoveredSize trees (b u * Real.exp 1 ^ j.val))) := by
      refine Measurable.of_eval fun j ↦ ?_
      have hmono : Monotone (fun u : ℝ ↦ maxCoveredSize trees (b u * Real.exp 1 ^ j.val)) :=
        fun u₁ u₂ hu ↦ monotone_maxCoveredSize trees
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) hdmin_pos.le) (by positivity))
      exact hmono.measurable
    have hmeas_of_route : ∀ F : ℝ → ℝ,
        (∀ u₁ u₂ : ℝ, (∀ rev : Fin (L + 1) → Bool,
          tfpRoute trees he_pos (hb u₁) L rev = tfpRoute trees he_pos (hb u₂) L rev) →
          F u₁ = F u₂) →
        Measurable F := by
      intro F hF
      let szFn : ℝ → (Fin (L + 1) → ℕ) := fun u j ↦
        maxCoveredSize trees (b u * Real.exp 1 ^ j.val)
      let g : (Fin (L + 1) → ℕ) → ℝ := fun sz ↦
        if h : ∃ u : ℝ, szFn u = sz then F h.choose else 0
      have hEq : F = g ∘ szFn := by
        ext u
        have hex : ∃ u' : ℝ, szFn u' = szFn u := ⟨u, rfl⟩
        simp only [Function.comp_apply, g, hex, ↓reduceDIte]
        refine hF u hex.choose fun rev ↦ ?_
        have hlist_eq :
            ((List.finRange (L + 1)).map fun j ↦
              orientedSubtour trees (b u * Real.exp 1 ^ j.val) (rev j)) =
            ((List.finRange (L + 1)).map fun j ↦
              orientedSubtour trees (b hex.choose * Real.exp 1 ^ j.val) (rev j)) := by
          refine List.map_congr_left fun j _ ↦ ?_
          unfold orientedSubtour
          rw [geometricSubtour_eq_of_maxCoveredSize_eq trees
            (b₁ := b u * Real.exp 1 ^ j.val) (b₂ := b hex.choose * Real.exp 1 ^ j.val)
            (by positivity) (by positivity) (congrFun hex.choose_spec j).symm]
        unfold tfpRoute
        dsimp only
        have hjoin_eq :
            joinClosedWalks s (zeroClusterWalk s ::
              (List.finRange (L + 1)).map fun j ↦
                orientedSubtour trees (b u * Real.exp 1 ^ j.val) (rev j)) =
            joinClosedWalks s (zeroClusterWalk s ::
              (List.finRange (L + 1)).map fun j ↦
                orientedSubtour trees (b hex.choose * Real.exp 1 ^ j.val) (rev j)) := by
          rw [hlist_eq]
        congr 1
      rw [hEq]
      exact (measurable_of_countable g).comp hmeas_sizes
    have hmeas_sq : Measurable expSq := hmeas_of_route expSq fun u₁ u₂ hr ↦ by
      dsimp only [expSq]; congr 1
      exact Finset.sum_congr rfl fun rev _ ↦ by rw [hr rev]
    have hmeas_norm : Measurable expNorm := hmeas_of_route expNorm fun u₁ u₂ hr ↦ by
      dsimp only [expNorm]; congr 1
      exact Finset.sum_congr rfl fun rev _ ↦ by rw [hr rev]
    -- Uniform upper bound on `[0, 1]` for `expSq` and `expNorm`.
    set Csq : ℝ := (2 * (1 + Real.exp 1 ^ 2) / (Real.exp 1 - 1) ^ 2) *
      (Real.exp 2 * (optLp 2 s) ^ 2)
    have hupper_le_Csq : ∀ u ∈ Set.Icc (0 : ℝ) 1, upperFun u ≤ Csq := fun u ⟨hu0, hu1⟩ ↦ by
      dsimp only [upperFun, Csq]
      rw [hopt_sq]
      conv_rhs => rw [Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
        (by positivity : (0 : ℝ) ≤ 2 * (1 + Real.exp 1 ^ 2) / (Real.exp 1 - 1) ^ 2)
      by_cases h0 : stepTime σopt k = 0
      · simp only [h0, ↓reduceIte]; positivity
      · simp only [h0, ↓reduceIte]
        have hst_pos : 0 < stepTime σopt k := lt_of_le_of_ne (stepTime_nonneg σopt k) (Ne.symm h0)
        obtain ⟨hα0, hα1⟩ := hα_mem k hst_pos
        have hexp_le : (if u < αk k then Real.exp (2 * (1 + u - αk k))
            else Real.exp (2 * (u - αk k))) ≤ Real.exp 2 := by
          split_ifs with hlt <;> exact Real.exp_le_exp.mpr (by linarith)
        nlinarith [sq_nonneg (stepTime σopt k), hexp_le]
    have hexpSq_nn : ∀ u : ℝ, 0 ≤ expSq u := fun u ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    have hexpNorm_nn : ∀ u : ℝ, 0 ≤ expNorm u := fun u ↦
      div_nonneg (Finset.sum_nonneg fun rev _ ↦ by
        rw [tfpCost_eq_lpCost]; exact lpCost_nonneg 2 _) (by positivity)
    -- Pointwise Cauchy–Schwarz over `rev`: `(expNorm u)^2 ≤ expSq u`.
    have hexpNorm_sq_le : ∀ u : ℝ, (expNorm u) ^ 2 ≤ expSq u := fun u ↦ by
      dsimp only [expNorm, expSq]
      set M : ℝ := (2 : ℝ) ^ (L + 1)
      have hM_pos : 0 < M := by positivity
      have hcard_rev : (Fintype.card (Fin (L + 1) → Bool) : ℝ) = M := by
        dsimp only [M]; simp [Fintype.card_pi]
      set μ := (∑ rev : Fin (L + 1) → Bool,
        tfpCost (tfpRoute trees he_pos (hb u) L rev)) / M
      have hvar : 0 ≤ ∑ rev : Fin (L + 1) → Bool,
          (tfpCost (tfpRoute trees he_pos (hb u) L rev) - μ) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ rev : Fin (L + 1) → Bool,
          (tfpCost (tfpRoute trees he_pos (hb u) L rev) - μ) ^ 2 =
          (∑ rev : Fin (L + 1) → Bool,
            (tfpCost (tfpRoute trees he_pos (hb u) L rev)) ^ 2) - M * μ ^ 2 := by
        have h1 : ∀ rev : Fin (L + 1) → Bool,
            (tfpCost (tfpRoute trees he_pos (hb u) L rev) - μ) ^ 2 =
              (tfpCost (tfpRoute trees he_pos (hb u) L rev)) ^ 2 -
              2 * μ * tfpCost (tfpRoute trees he_pos (hb u) L rev) + μ ^ 2 := fun _ ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_rev]
        have hsum_eq : ∑ rev : Fin (L + 1) → Bool,
            tfpCost (tfpRoute trees he_pos (hb u) L rev) = M * μ := by
          dsimp only [μ]; field_simp
        rw [hsum_eq]; ring
      rw [hexp] at hvar
      have hleM : μ ^ 2 * M ≤ ∑ rev : Fin (L + 1) → Bool,
          (tfpCost (tfpRoute trees he_pos (hb u) L rev)) ^ 2 := by linarith
      exact (le_div_iff₀ hM_pos).mpr hleM
    have hint_sq : IntervalIntegrable expSq MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine MeasureTheory.Integrable.of_bound hmeas_sq.aestronglyMeasurable Csq ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (hexpSq_nn u)]
      exact (hexpSq_le u ⟨hu.1.le, hu.2⟩).trans (hupper_le_Csq u ⟨hu.1.le, hu.2⟩)
    have hint_norm : IntervalIntegrable expNorm MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine MeasureTheory.Integrable.of_bound hmeas_norm.aestronglyMeasurable (Csq + 1) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (hexpNorm_nn u)]
      have hsq := (hexpNorm_sq_le u).trans
        ((hexpSq_le u ⟨hu.1.le, hu.2⟩).trans (hupper_le_Csq u ⟨hu.1.le, hu.2⟩))
      nlinarith [hexpNorm_nn u]
    have hint_norm_sq : IntervalIntegrable (fun u ↦ (expNorm u) ^ 2) MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine MeasureTheory.Integrable.of_bound (hmeas_norm.pow_const 2).aestronglyMeasurable Csq ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (hexpNorm_sq_le u).trans
        ((hexpSq_le u ⟨hu.1.le, hu.2⟩).trans (hupper_le_Csq u ⟨hu.1.le, hu.2⟩))
    have hint_term : ∀ k : Fin n, IntervalIntegrable
        (fun u : ℝ ↦ if stepTime σopt k = 0 then 0
          else (stepTime σopt k) ^ 2 *
            (if u < αk k then Real.exp (2 * (1 + u - αk k)) else Real.exp (2 * (u - αk k))))
        MeasureTheory.volume 0 1 := fun k ↦ by
      by_cases h0 : stepTime σopt k = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hst_pos : 0 < stepTime σopt k := lt_of_le_of_ne (stepTime_nonneg σopt k) (Ne.symm h0)
        obtain ⟨hα0, hα1⟩ := hα_mem k hst_pos
        refine IntervalIntegrable.const_mul ?_ _
        have h1 : IntervalIntegrable
            (fun u : ℝ ↦ if u < αk k then Real.exp (2 * (1 + u - αk k))
              else Real.exp (2 * (u - αk k))) MeasureTheory.volume 0 (αk k) := by
          refine (Continuous.intervalIntegrable
            (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (2 * (1 + u - αk k))) 0 (αk k)).congr_ae
              ?_
          rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
          have hne : ∀ᵐ u ∂MeasureTheory.volume, u ≠ αk k :=
            MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
          filter_upwards [hne] with u hne hu
          rw [Set.uIoc_of_le hα0] at hu
          simp [lt_of_le_of_ne hu.2 hne]
        have h2 : IntervalIntegrable
            (fun u : ℝ ↦ if u < αk k then Real.exp (2 * (1 + u - αk k))
              else Real.exp (2 * (u - αk k))) MeasureTheory.volume (αk k) 1 := by
          refine (Continuous.intervalIntegrable
            (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (2 * (u - αk k))) (αk k) 1).congr_ae ?_
          rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
          filter_upwards with u hu
          rw [Set.uIoc_of_le hα1] at hu
          simp [not_lt.mpr hu.1.le]
        exact h1.trans h2
    let termFn : Fin n → ℝ → ℝ := fun k u ↦
      if stepTime σopt k = 0 then (0 : ℝ)
      else (stepTime σopt k) ^ 2 *
        (if u < αk k then Real.exp (2 * (1 + u - αk k)) else Real.exp (2 * (u - αk k)))
    have hsum_int_set : ∀ S : Finset (Fin n),
        IntervalIntegrable (fun u : ℝ ↦ ∑ k ∈ S, termFn k u) MeasureTheory.volume 0 1 ∧
        (∫ u in (0 : ℝ)..1, ∑ k ∈ S, termFn k u) = ∑ k ∈ S, ∫ u in (0 : ℝ)..1, termFn k u := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨by simp, ?_⟩
        simp [intervalIntegral.integral_zero]
      | insert a S ha ih =>
        have hfun : (fun u : ℝ ↦ ∑ k ∈ insert a S, termFn k u) =
            (fun u : ℝ ↦ termFn a u + ∑ k ∈ S, termFn k u) := by
          ext u; exact Finset.sum_insert ha
        rw [hfun]
        refine ⟨(hint_term a).add ih.1, ?_⟩
        rw [intervalIntegral.integral_add (hint_term a) ih.1, ih.2, Finset.sum_insert ha]
    have hint_upper : IntervalIntegrable upperFun MeasureTheory.volume 0 1 :=
      (hsum_int_set Finset.univ).1.const_mul _
    -- Evaluate `∫ u in 0..1, upperFun u = ((1 + e^2)(e + 1)/(e - 1)) * (optLp 2 s)^2`.
    have hint_upper_eq : ∫ u in (0 : ℝ)..1, upperFun u =
        ((1 + Real.exp 1 ^ 2) * (Real.exp 1 + 1) / (Real.exp 1 - 1)) * (optLp 2 s) ^ 2 := by
      dsimp only [upperFun]
      rw [intervalIntegral.integral_const_mul]
      change (2 * (1 + Real.exp 1 ^ 2) / (Real.exp 1 - 1) ^ 2) *
        (∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.univ, termFn k u) = _
      rw [(hsum_int_set Finset.univ).2]
      have hterm_eq : ∀ k : Fin n,
          ∫ u in (0 : ℝ)..1, termFn k u =
          (stepTime σopt k) ^ 2 * ((Real.exp 1 ^ 2 - 1) / 2) := fun k ↦ by
        dsimp only [termFn]
        by_cases h0 : stepTime σopt k = 0
        · simp [h0, intervalIntegral.integral_zero]
        · simp only [h0, ↓reduceIte, intervalIntegral.integral_const_mul]
          have hst_pos : 0 < stepTime σopt k := lt_of_le_of_ne (stepTime_nonneg σopt k) (Ne.symm h0)
          obtain ⟨hα0, hα1⟩ := hα_mem k hst_pos
          rw [tfp_shift_integral hα0 hα1]
      simp_rw [hterm_eq]
      rw [← Finset.sum_mul, ← hopt_sq]
      have hne : Real.exp 1 - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
      field_simp
      ring
    have hI_sq_le : ∫ u in (0 : ℝ)..1, expSq u ≤ 18.16 * (optLp 2 s) ^ 2 := by
      have h1 : ∫ u in (0 : ℝ)..1, expSq u ≤ ∫ u in (0 : ℝ)..1, upperFun u :=
        intervalIntegral.integral_mono_on zero_le_one hint_sq hint_upper hexpSq_le
      rw [hint_upper_eq] at h1
      have hconst := tfp_continuous_const_lt
      nlinarith [sq_nonneg (optLp 2 s)]
    -- Jensen/Cauchy–Schwarz for `∫ u in 0..1, expNorm u`.
    have hI_norm_sq : (∫ u in (0 : ℝ)..1, expNorm u) ^ 2 ≤ ∫ u in (0 : ℝ)..1, expSq u := by
      set μ := ∫ u in (0 : ℝ)..1, expNorm u
      have hvar_nn : 0 ≤ ∫ u in (0 : ℝ)..1, (expNorm u - μ) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ sq_nonneg _
      have hexp : ∫ u in (0 : ℝ)..1, (expNorm u - μ) ^ 2 =
          (∫ u in (0 : ℝ)..1, (expNorm u) ^ 2) - μ ^ 2 := by
        have heq_fn : (fun u ↦ (expNorm u - μ) ^ 2) =
            (fun u ↦ ((expNorm u) ^ 2 - 2 * μ * expNorm u) + μ ^ 2) := by ext u; ring
        rw [heq_fn,
          intervalIntegral.integral_add (hint_norm_sq.sub (hint_norm.const_mul _))
            intervalIntegrable_const,
          intervalIntegral.integral_sub hint_norm_sq (hint_norm.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [sub_zero, one_smul, μ]
        ring
      rw [hexp] at hvar_nn
      have hmono : ∫ u in (0 : ℝ)..1, (expNorm u) ^ 2 ≤ ∫ u in (0 : ℝ)..1, expSq u :=
        intervalIntegral.integral_mono_on zero_le_one hint_norm_sq hint_sq
          fun u _ ↦ hexpNorm_sq_le u
      linarith
    have hI_norm_le : ∫ u in (0 : ℝ)..1, expNorm u ≤ 4.262 * optLp 2 s := by
      have hnn_opt : 0 ≤ optLp 2 s := optLp_nonneg 2 s
      have hsq : (∫ u in (0 : ℝ)..1, expNorm u) ^ 2 ≤ (4.262 * optLp 2 s) ^ 2 := by
        nlinarith [hI_norm_sq, hI_sq_le, sq_nonneg (optLp 2 s)]
      nlinarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) zero_le_one
        fun u _ ↦ hexpNorm_nn u]
    refine ⟨hint_sq, hint_norm, hI_sq_le, by nlinarith [sq_nonneg (optLp 2 s)], hI_norm_le,
      by nlinarith [optLp_nonneg 2 s], by nlinarith [optLp_nonneg 2 s]⟩
  · -- Degenerate case: all distances from `s` are `0`, so every `tfpRoute` has cost `0`.
    refine ⟨0, fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
    dsimp only
    have hzero : ∀ v : V, dist s v = 0 := fun v ↦ by
      by_contra hne
      exact hpos ⟨v, lt_of_le_of_ne dist_nonneg (Ne.symm hne)⟩
    have hcost0 : ∀ rev : Fin 1 → Bool,
        tfpCost (tfpRoute trees (Real.exp_pos 1) zero_lt_one 0 rev) = 0 := fun rev ↦ by
      have hsq : (tfpCost (tfpRoute trees (Real.exp_pos 1) zero_lt_one 0 rev)) ^ 2 = 0 := by
        rw [tfpCost_sq_eq_sum]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [visitTime_tfpRoute_zero trees (Real.exp_pos 1) zero_lt_one 0 rev (hzero v)]
        norm_num
      exact sq_eq_zero_iff.mp hsq
    simp_rw [hcost0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      zero_div]
    have hopt_nn : 0 ≤ optLp 2 s := optLp_nonneg 2 s
    refine ⟨intervalIntegrable_const, intervalIntegrable_const, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [intervalIntegral.integral_zero]
        positivity

private noncomputable def tfpDerandCand {s : V} (trees : GoodKTreeFamily V s)
    (dmin R : ℝ) (hdmin_pos : 0 < dmin) (r : Fin 4) : Route V s :=
  let L := ⌈Real.log (2 * (Fintype.card V : ℝ) * R / dmin)⌉₊ + 2
  let b := dmin * Real.exp ((r.val : ℝ) / 4)
  tfpRoute trees (c := Real.exp 1) (b := b) (Real.exp_pos 1) (by positivity) L
    (bestTfpOrientation trees (Real.exp 1) b L)

/-- **Deterministic 4-grid derandomized TFP route (`thm:TFP2`, `main.tex:723-778`)**: evaluates the
4 grid shifts `b_r = d_min * exp(r / 4)` (`r ∈ Fin 4`) with deterministic `bestTfpOrientation` and
returns the minimum-cost route. -/
noncomputable def tfpDerandomizedRoute {s : V} (trees : GoodKTreeFamily V s) : Route V s := by
  classical
  exact if hpos : ∃ v : V, 0 < dist s v then
    let posSet := Finset.univ.filter fun v : V ↦ 0 < dist s v
    have hne : posSet.Nonempty :=
      let ⟨v, hv⟩ := hpos; ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    let img := posSet.image fun v : V ↦ dist s v
    let dmin := img.min' (hne.image _)
    let R := img.max' (hne.image _)
    have hdmin_pos : 0 < dmin := by
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (Finset.min'_mem img (hne.image _))
      change 0 < img.min' (hne.image _)
      rw [← heq]
      exact (Finset.mem_filter.mp hv).2
    let rBest :=
      (Finite.exists_min fun r : Fin 4 ↦ tfpCost (tfpDerandCand trees dmin R hdmin_pos r)).choose
    tfpDerandCand trees dmin R hdmin_pos rBest
  else
    shortcutWalk (zeroClusterWalk s) (zeroClusterWalk_spec s).1

/-- **Theorem `thm:TFP2` (constructive deterministic 4-grid derandomization, `main.tex:723-778`)**:
Given any family of good $k$-trees, `tfpDerandomizedRoute trees` deterministically achieves
`tfpCost ≤ 4.81 * optLp 2 s ≤ 5.641 * optLp 2 s ≤ 5.65 * optLp 2 s`. -/
theorem tfp_derandomized_of_goodKTrees {s : V} (trees : GoodKTreeFamily V s) :
    tfpCost (tfpDerandomizedRoute trees) ≤ 4.81 * optLp 2 s ∧
    tfpCost (tfpDerandomizedRoute trees) ≤ 5.641 * optLp 2 s ∧
    tfpCost (tfpDerandomizedRoute trees) ≤ 5.65 * optLp 2 s := by
  classical
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  obtain ⟨σopt, hopt_eq, _⟩ := exists_optLp 2 s
  have hopt_sq : (optLp 2 s) ^ 2 = ∑ k : Fin (Fintype.card V), (stepTime σopt k) ^ 2 := by
    rw [← hopt_eq, ← tfpCost_eq_lpCost, tfpCost_sq_eq_sum,
      sum_visitTime_eq_sum_stepTime σopt (fun x ↦ x ^ 2)]
  by_cases hpos : ∃ v : V, 0 < dist s v
  · let posSet := Finset.univ.filter fun v : V ↦ 0 < dist s v
    have hne : posSet.Nonempty :=
      let ⟨v, hv⟩ := hpos; ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    let img := posSet.image fun v : V ↦ dist s v
    let dmin := img.min' (hne.image _)
    let R := img.max' (hne.image _)
    have hdmin_pos : 0 < dmin := by
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (Finset.min'_mem img (hne.image _))
      change 0 < img.min' (hne.image _)
      rw [← heq]
      exact (Finset.mem_filter.mp hv).2
    have hdmin_le : ∀ v : V, 0 < dist s v → dmin ≤ dist s v := fun v hv ↦
      Finset.min'_le img _
        (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
    have hR_ge : ∀ v : V, dist s v ≤ R := fun v ↦ by
      rcases (dist_nonneg (x := s) (y := v)).eq_or_lt with h0 | hlt
      · rw [← h0]
        exact (hdmin_pos.trans_le (Finset.min'_le img _ (Finset.max'_mem img (hne.image _)))).le
      · exact Finset.le_max' img _
          (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
    have hR_pos : 0 < R :=
      hdmin_pos.trans_le (Finset.min'_le img _ (Finset.max'_mem img (hne.image _)))
    let n := Fintype.card V
    let cand : Fin 4 → Route V s := tfpDerandCand trees dmin R hdmin_pos
    have hbest_le : ∀ r : Fin 4, tfpCost (tfpDerandomizedRoute trees) ≤ tfpCost (cand r) := by
      intro r
      unfold tfpDerandomizedRoute
      simp only [hpos, ↓reduceDIte]
      exact (Finite.exists_min fun r' : Fin 4 ↦
        tfpCost (tfpDerandCand trees dmin R hdmin_pos r')).choose_spec r
    let logVal : Fin n → ℝ := fun k ↦ Real.log (stepTime σopt k / dmin)
    let ik : Fin n → ℕ := fun k ↦ ⌊logVal k⌋₊
    let αk : Fin n → ℝ := fun k ↦ logVal k - (ik k : ℝ)
    have hα_mem : ∀ k : Fin n, 0 < stepTime σopt k → 0 ≤ αk k ∧ αk k ≤ 1 :=
      (tfp_exp_shift_sq_bounds trees hdmin_pos hR_pos hdmin_le hR_ge σopt le_rfl).1
    have hcand_sq : ∀ r : Fin 4,
        (tfpCost (cand r)) ^ 2 ≤
          (2 * (1 + Real.exp 1 ^ 2) / (Real.exp 1 - 1) ^ 2) *
            ∑ k : Fin n,
              if stepTime σopt k = 0 then 0
              else (stepTime σopt k) ^ 2 *
                (if ((r.val : ℝ) / 4) < αk k then Real.exp (2 * (1 + (r.val : ℝ) / 4 - αk k))
                else Real.exp (2 * ((r.val : ℝ) / 4 - αk k))) := fun r ↦ by
      dsimp only [cand, tfpDerandCand]
      exact (tfp_exp_shift_sq_bounds trees hdmin_pos hR_pos hdmin_le hR_ge σopt
        (u := (r.val : ℝ) / 4) (by positivity)).2.2
    -- Average over `r : Fin 4` and apply `tfp_shift_grid4_avg` + `tfp_grid4_const_lt`.
    have hdet_nn : 0 ≤ tfpCost (tfpDerandomizedRoute trees) := by
      rw [tfpCost_eq_lpCost]; exact lpCost_nonneg 2 _
    have hbest_sq : (tfpCost (tfpDerandomizedRoute trees)) ^ 2 ≤
        (∑ r : Fin 4, (tfpCost (cand r)) ^ 2) / 4 := by
      have h1 : ∀ r : Fin 4, (tfpCost (tfpDerandomizedRoute trees)) ^ 2 ≤ (tfpCost (cand r)) ^ 2 :=
        fun r ↦ by nlinarith [hbest_le r, hdet_nn]
      have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ h1 r
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hsum
      linarith
    have havg_le : (∑ r : Fin 4, (tfpCost (cand r)) ^ 2) / 4 ≤ 23.1 * (optLp 2 s) ^ 2 := by
      set q := Real.exp (1 / 2)
      set e := Real.exp 1
      have h1 : (∑ r : Fin 4, (tfpCost (cand r)) ^ 2) / 4 ≤
          (2 * (1 + e ^ 2) / (e - 1) ^ 2) *
            ∑ k : Fin n,
              (∑ r : Fin 4,
                if stepTime σopt k = 0 then 0
                else (stepTime σopt k) ^ 2 *
                  (if ((r.val : ℝ) / 4) < αk k then Real.exp (2 * (1 + (r.val : ℝ) / 4 - αk k))
                  else Real.exp (2 * ((r.val : ℝ) / 4 - αk k)))) / 4 := by
        have hs := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hcand_sq r
        rw [← Finset.mul_sum, Finset.sum_comm] at hs
        calc (∑ r : Fin 4, (tfpCost (cand r)) ^ 2) / 4
            ≤ ((2 * (1 + e ^ 2) / (e - 1) ^ 2) *
                ∑ k : Fin n, ∑ r : Fin 4,
                  if stepTime σopt k = 0 then 0
                  else (stepTime σopt k) ^ 2 *
                    (if ((r.val : ℝ) / 4) < αk k then Real.exp (2 * (1 + (r.val : ℝ) / 4 - αk k))
                    else Real.exp (2 * ((r.val : ℝ) / 4 - αk k)))) / 4 :=
              div_le_div_of_nonneg_right hs (by norm_num)
          _ = _ := by rw [mul_div_assoc, Finset.sum_div]
      have h2 : ∑ k : Fin n,
          (∑ r : Fin 4,
            if stepTime σopt k = 0 then 0
            else (stepTime σopt k) ^ 2 *
              (if ((r.val : ℝ) / 4) < αk k then Real.exp (2 * (1 + (r.val : ℝ) / 4 - αk k))
              else Real.exp (2 * ((r.val : ℝ) / 4 - αk k)))) / 4 ≤
          (optLp 2 s) ^ 2 * (q * (e ^ 2 - 1) / (4 * (q - 1))) := by
        rw [hopt_sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases h0 : stepTime σopt k = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          conv_lhs => rw [← Finset.mul_sum, mul_div_assoc]
          have hst_pos : 0 < stepTime σopt k := lt_of_le_of_ne (stepTime_nonneg σopt k) (Ne.symm h0)
          obtain ⟨hα0, hα1⟩ := hα_mem k hst_pos
          exact mul_le_mul_of_nonneg_left (tfp_shift_grid4_avg hα0 hα1) (sq_nonneg _)
      have hprod : (2 * (1 + e ^ 2) / (e - 1) ^ 2) * (q * (e ^ 2 - 1) / (4 * (q - 1))) =
          q * (1 + e ^ 2) * (e + 1) / (2 * (q - 1) * (e - 1)) := by
        have hq_gt : 1 < q := Real.one_lt_exp_iff.mpr (by norm_num)
        have he_gt : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
        have he_ne : e - 1 ≠ 0 := by linarith
        have hq_ne : q - 1 ≠ 0 := by linarith
        field_simp
        ring
      have h3 : (2 * (1 + e ^ 2) / (e - 1) ^ 2) *
          ((optLp 2 s) ^ 2 * (q * (e ^ 2 - 1) / (4 * (q - 1)))) =
          (q * (1 + e ^ 2) * (e + 1) / (2 * (q - 1) * (e - 1))) * (optLp 2 s) ^ 2 := by
        rw [← hprod]; ring
      have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (by positivity) (sq_nonneg _)))
      rw [h3] at h4
      have hconst := tfp_grid4_const_lt
      nlinarith [sq_nonneg (optLp 2 s)]
    have h481 : tfpCost (tfpDerandomizedRoute trees) ≤ 4.81 * optLp 2 s := by
      have hsq : (tfpCost (tfpDerandomizedRoute trees)) ^ 2 ≤ (4.81 * optLp 2 s) ^ 2 := by
        nlinarith [hbest_sq, havg_le, sq_nonneg (optLp 2 s)]
      nlinarith [hdet_nn, optLp_nonneg 2 s]
    exact ⟨h481, by nlinarith [optLp_nonneg 2 s], by nlinarith [optLp_nonneg 2 s]⟩
  · -- Degenerate case: all distances from `s` are `0`.
    have hzero : ∀ v : V, dist s v = 0 := fun v ↦ by
      by_contra hne
      exact hpos ⟨v, lt_of_le_of_ne dist_nonneg (Ne.symm hne)⟩
    have hcost0 : tfpCost (tfpDerandomizedRoute trees) = 0 := by
      unfold tfpDerandomizedRoute
      simp only [hpos, ↓reduceDIte]
      have hsq :
          (tfpCost (shortcutWalk (zeroClusterWalk s) (zeroClusterWalk_spec s).1)) ^ 2 = 0 := by
        rw [tfpCost_sq_eq_sum]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hle := (visitTime_shortcutWalk_le (zeroClusterWalk_spec s).1
          ((zeroClusterWalk_spec s).2.2.1 v (hzero v))).trans (zeroClusterWalk_spec s).2.2.2.le
        have h0 : visitTime (shortcutWalk (zeroClusterWalk s) (zeroClusterWalk_spec s).1) v = 0 :=
          le_antisymm hle (visitTime_nonneg _ _)
        rw [h0]; norm_num
      exact sq_eq_zero_iff.mp hsq
    rw [hcost0]
    have hopt_nn : 0 ≤ optLp 2 s := optLp_nonneg 2 s
    exact ⟨by positivity, by positivity, by positivity⟩

/-- **Theorem `thm:TFP` / `thm:TFP2` (unconditional deterministic TFP approximation,
`main.tex:460-462, 723-778`)**: On every finite pseudometric space `(V, s)`, there exists a route
achieving TFP ($L_2$-TSP) approximation factor `4.81 < 5.641 < 5.65`. -/
theorem theorem_TFP_derandomized (s : V) :
    ∃ σ : Route V s,
      tfpCost σ ≤ 4.81 * optLp 2 s ∧
      tfpCost σ ≤ 5.641 * optLp 2 s ∧
      tfpCost σ ≤ 5.65 * optLp 2 s := by
  have trees : GoodKTreeFamily V s := fun k hk1 hk2 ↦ (exists_goodKTree s hk1 hk2).some
  exact ⟨tfpDerandomizedRoute trees, tfp_derandomized_of_goodKTrees trees⟩

/-- **Theorem `thm:TFP` / `thm:TFP2` (unconditional randomized TFP approximation,
`main.tex:460-462, 723-778`)**: On every finite pseudometric space `(V, s)`, the continuous-shift
randomized Geometric-Covering algorithm achieves expected squared $L_2$ cost at most
`18.16 * (optLp 2 s)^2 ≤ 31.82 * (optLp 2 s)^2` and expected $L_2$ cost at most
`4.262 * optLp 2 s ≤ 5.641 * optLp 2 s ≤ 5.65 * optLp 2 s`. -/
theorem theorem_TFP_randomized (s : V) :
    ∃ (trees : GoodKTreeFamily V s) (L : ℕ) (b : ℝ → ℝ) (hb : ∀ u, 0 < b u),
      let expSq : ℝ → ℝ := fun u ↦
        (∑ rev : Fin (L + 1) → Bool,
          (tfpCost (tfpRoute trees (Real.exp_pos 1) (hb u) L rev)) ^ 2) / (2 : ℝ) ^ (L + 1)
      let expNorm : ℝ → ℝ := fun u ↦
        (∑ rev : Fin (L + 1) → Bool,
          tfpCost (tfpRoute trees (Real.exp_pos 1) (hb u) L rev)) / (2 : ℝ) ^ (L + 1)
      IntervalIntegrable expSq MeasureTheory.volume 0 1 ∧
      IntervalIntegrable expNorm MeasureTheory.volume 0 1 ∧
      (∫ u in (0 : ℝ)..1, expSq u) ≤ 18.16 * (optLp 2 s) ^ 2 ∧
      (∫ u in (0 : ℝ)..1, expSq u) ≤ 31.82 * (optLp 2 s) ^ 2 ∧
      (∫ u in (0 : ℝ)..1, expNorm u) ≤ 4.262 * optLp 2 s ∧
      (∫ u in (0 : ℝ)..1, expNorm u) ≤ 5.641 * optLp 2 s ∧
      (∫ u in (0 : ℝ)..1, expNorm u) ≤ 5.65 * optLp 2 s := by
  have trees : GoodKTreeFamily V s := fun k hk1 hk2 ↦ (exists_goodKTree s hk1 hk2).some
  exact ⟨trees, tfp_randomized_of_goodKTrees trees⟩

end TFPAlgorithm

end Papers.arxiv_2107_10454

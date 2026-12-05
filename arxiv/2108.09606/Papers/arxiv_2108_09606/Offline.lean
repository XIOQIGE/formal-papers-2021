module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songhua Li, Minming Li, Lingjie Duan,
   Victor C. S. Lee, "Online Ride-Hitching in UAV Travelling", arXiv:2108.09606,
   https://arxiv.org/abs/2108.09606. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09606.Defs
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online Ride-Hitching in UAV Travelling: Offline Algorithm and Optimality

Formalizes Section 3 (`Offline Problem And Algorithm Design`, `main.tex:193-248`) and
Algorithm 1 (`OptimalHitching`, `main.tex:560-584`) from `arXiv:2108.09606`.

## Main definitions

* `Papers.arxiv_2108_09606.IsOptimalFor`: Optimality of a feasible ride selection `U` for a
  finite set of rides `S`.
* `Papers.arxiv_2108_09606.optimalHitching`: Dynamic-programming / DAG shortest-path offline
  algorithm `OptimalHitching` (`main.tex:230-243, 560-584`).
* `Papers.arxiv_2108_09606.optArrivalTime`: Optimal offline arrival time `ξ_OPT(S)`.
* `Papers.arxiv_2108_09606.optimalHitchingWork`: Exact DP compatibility-check and final-scan
  operation count of `OptimalHitching`.

## Main results

* `Papers.arxiv_2108_09606.exists_strictlyIncreasing_sublist_le`: Every feasible ride sequence
  admits a feasible sublist with strictly increasing start locations and no greater arrival time.
* `isMinimalOptimal_strictlyIncreasing` (Theorem 1, `main.tex:221-223`, sharp repair): Every
  minimum-cardinality optimal
  solution takes rides in strictly increasing order of start locations, and adjacent rides are
  sequentially-taken.
* `Papers.arxiv_2108_09606.exists_optimal_strictlyIncreasing`: Every offline instance admits an
  optimal solution taking rides in strictly increasing order of start locations.
* `Papers.arxiv_2108_09606.optimal_not_strictlyIncreasing_counterexample`: Concrete witness
  showing that without minimality, an optimal solution with terminal power surplus can take a
  redundant ride out of origin order (see `## Formalization Notes`).
* `Papers.arxiv_2108_09606.optimalHitching_optimal` (Theorem 2,
  `main.tex:246-248`): `OptimalHitching` outputs a feasible optimal offline solution.
* `Papers.arxiv_2108_09606.optimalHitchingWork_isBigO`: `OptimalHitching` runs in `O(n²)`
  operations (`≤ n * (n + 1) / 2 + (n + 1)` DP evaluations plus sorting).
-/

public section

namespace Papers.arxiv_2108_09606

/-- `U` is an optimal offline solution for ride pool `S`. -/
public structure IsOptimalFor (I : Instance) (S U : List Ride) : Prop where
  /-- `U` is a feasible selection from `S`. -/
  feasibleFor : IsFeasibleFor I S U
  /-- `U` achieves the minimum arrival time among all feasible selections from `S`. -/
  le_all : ∀ U', IsFeasibleFor I S U' → arrivalTime I U ≤ arrivalTime I U'

/-- `U` is a minimum-cardinality optimal offline solution for ride pool `S`. -/
public structure IsMinimalOptimalFor (I : Instance) (S U : List Ride) : Prop where
  /-- `U` is an optimal offline solution. -/
  optimal : IsOptimalFor I S U
  /-- No optimal offline solution uses strictly fewer rides. -/
  min_length : ∀ U', IsOptimalFor I S U' → U.length ≤ U'.length

/-! ### Theorem 1 (`\label{takensequence}`, `main.tex:221-223`): Subsequence Pruning -/

/-- Dropping a ride `V₁` immediately followed by `V₂` with `V₂.o ≤ V₁.o` preserves feasibility
and does not increase flying distance or arrival time. -/
private theorem drop_inversion {I : Instance} {pref suf : List Ride} {V₁ V₂ : Ride}
    (hU : IsFeasible I (pref ++ V₁ :: V₂ :: suf)) (hinv : V₂.o ≤ V₁.o) :
    IsFeasible I (pref ++ V₂ :: suf) ∧
      arrivalTime I (pref ++ V₂ :: suf) ≤ arrivalTime I (pref ++ V₁ :: V₂ :: suf) := by
  rcases (isFeasible_append_iff I pref (V₁ :: V₂ :: suf)).mp hU with ⟨hpref, htail⟩
  rcases (isFeasibleAux_cons_iff I _ _ V₁ (V₂ :: suf)).mp htail with ⟨hV₁, hstep₁, htail₂⟩
  rcases (isFeasibleAux_cons_iff I _ _ V₂ suf).mp htail₂ with ⟨hV₂, hstep₂, hsuf⟩
  set prev := lastRide I pref
  set P := powerAt I pref
  -- Triangle inequality: `|V₂.o - prev.d| ≤ |V₁.o - prev.d| + |V₂.o - V₁.d|`.
  have htri : |V₂.o - prev.d| ≤ |V₁.o - prev.d| + |V₂.o - V₁.d| := by
    have h1 : |V₂.o - prev.d| ≤ |V₂.o - V₁.o| + |V₁.o - prev.d| := abs_sub_le _ _ _
    have h2 : |V₂.o - V₁.o| = V₁.o - V₂.o := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hinv)]
    have h3 : |V₂.o - V₁.d| = V₁.d - V₂.o := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_trans hinv hV₁.hod))]
    linarith [hV₁.hod]
  -- Time compatibility from `prev` directly to `V₂`.
  have htc : timeCompat I prev V₂ := by
    have htc₁ := (timeCompat_iff I prev V₁).mp hstep₁.time
    have htc₂ := (timeCompat_iff I V₁ V₂).mp hstep₂.time
    rw [timeCompat_iff]
    have hdur : 0 ≤ (V₁.d - V₁.o) / V₁.v := by
      rw [← Ride.duration_eq]
      exact Ride.duration_nonneg hV₁
    have hdiv : |V₂.o - prev.d| / I.v₀ ≤ |V₁.o - prev.d| / I.v₀ + |V₂.o - V₁.d| / I.v₀ := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right htri (le_of_lt I.hv₀)
    linarith
  -- Power comparison at `V₂`: skipping `V₁` yields at least as much power.
  have hptf_le : ptf I (ptf I P prev V₁) V₁ V₂ ≤ ptf I P prev V₂ := by
    rw [ptf_eq, ptf_eq, ptf_eq]
    have hmul : |V₂.o - prev.d| * I.β / I.v₀ ≤
        |V₁.o - prev.d| * I.β / I.v₀ + |V₂.o - V₁.d| * I.β / I.v₀ := by
      rw [← add_div, ← add_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right htri (le_of_lt I.hβ)) (le_of_lt I.hv₀)
    linarith
  have hpc : powerCompat I P prev V₂ := by
    rw [powerCompat_iff]
    exact le_trans ((powerCompat_iff I _ V₁ V₂).mp hstep₂.power) hptf_le
  have hsuf' : IsFeasibleAux I V₂ (ptf I P prev V₂) suf :=
    isFeasibleAux_mono I hptf_le hsuf
  have hfeas' : IsFeasible I (pref ++ V₂ :: suf) := by
    rw [isFeasible_append_iff, isFeasibleAux_cons_iff]
    exact ⟨hpref, hV₂, ⟨htc, hpc⟩, hsuf'⟩
  refine ⟨hfeas', ?_⟩
  -- Last ride is identical because `V₂ :: suf` is nonempty.
  have hlast : lastRide I (pref ++ V₂ :: suf) = lastRide I (pref ++ V₁ :: V₂ :: suf) := by
    have h1 : lastRide I (pref ++ V₂ :: suf) = lastRide I (V₂ :: suf) :=
      lastRide_append_of_ne_nil I pref (List.cons_ne_nil V₂ suf)
    have h2 : lastRide I (pref ++ V₁ :: V₂ :: suf) = lastRide I (V₂ :: suf) := by
      have heq : pref ++ V₁ :: V₂ :: suf = (pref ++ [V₁]) ++ V₂ :: suf := by
        simp [List.append_assoc]
      rw [heq]
      exact lastRide_append_of_ne_nil I (pref ++ [V₁]) (List.cons_ne_nil V₂ suf)
    rw [h1, h2]
  -- Flying distance is non-increasing.
  have hpf : prefixFlyDist I (pref ++ V₂ :: suf) ≤ prefixFlyDist I (pref ++ V₁ :: V₂ :: suf) := by
    rw [prefixFlyDist_append, prefixFlyDist_append, prefixFlyDistAux_cons, prefixFlyDistAux_cons,
      prefixFlyDistAux_cons]
    linarith
  have hfd : flyingDist I (pref ++ V₂ :: suf) ≤ flyingDist I (pref ++ V₁ :: V₂ :: suf) := by
    rw [flyingDist_eq, flyingDist_eq, hlast]
    linarith
  rw [arrivalTime_eq_max, arrivalTime_eq_max, hlast]
  apply max_le_max_right
  have hc : 0 ≤ I.β / (I.α * I.v₀) := by
    rw [← moveUnitTime_eq]
    exact le_of_lt I.moveUnitTime_pos
  have hmul := mul_le_mul_of_nonneg_right hfd hc
  linarith

/-- If a list is not pairwise strictly increasing in `o`, it has an adjacent non-increasing
pair `V₁, V₂` with `V₂.o ≤ V₁.o`. -/
private theorem exists_adjacent_inversion_of_not_pairwise {U : List Ride}
    (h : ¬ U.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o)) :
    ∃ (pref suf : List Ride) (V₁ V₂ : Ride),
      U = pref ++ V₁ :: V₂ :: suf ∧ V₂.o ≤ V₁.o := by
  induction U with
  | nil => exact absurd List.Pairwise.nil h
  | cons V rest ih =>
    cases rest with
    | nil => exact absurd (List.pairwise_singleton _ _) h
    | cons W tail =>
      by_cases hVW : V.o < W.o
      · have hrest : ¬ (W :: tail).Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) := by
          intro hpw
          apply h
          refine List.pairwise_cons.mpr ⟨?_, hpw⟩
          intro X hX
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact hVW
          · exact lt_trans hVW ((List.pairwise_cons.mp hpw).1 X hX')
        rcases ih hrest with ⟨pref, suf, V₁, V₂, heq, hle⟩
        exact ⟨V :: pref, suf, V₁, V₂, by simp [heq], hle⟩
      · push Not at hVW
        exact ⟨[], tail, V, W, rfl, hVW⟩

/-- Every feasible ride sequence `U` admits a feasible sublist `U'` with strictly increasing
start locations and arrival time `≤ arrivalTime I U`. -/
public theorem exists_strictlyIncreasing_sublist_le {I : Instance} {U : List Ride}
    (hU : IsFeasible I U) :
    ∃ U', U'.Sublist U ∧ IsFeasible I U' ∧ U'.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) ∧
      arrivalTime I U' ≤ arrivalTime I U := by
  suffices ∀ n (L : List Ride), L.length ≤ n → IsFeasible I L →
      ∃ L', L'.Sublist L ∧ IsFeasible I L' ∧ L'.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) ∧
        arrivalTime I L' ≤ arrivalTime I L from
    this U.length U le_rfl hU
  intro n
  induction n with
  | zero =>
    intro L hlen hL
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨[], List.Sublist.slnil, hL, List.Pairwise.nil, le_rfl⟩
  | succ k ih =>
    intro L hlen hL
    by_cases hpw : L.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o)
    · exact ⟨L, List.Sublist.refl L, hL, hpw, le_rfl⟩
    · rcases exists_adjacent_inversion_of_not_pairwise hpw with ⟨pref, suf, V₁, V₂, rfl, hinv⟩
      rcases drop_inversion hL hinv with ⟨hL', hle'⟩
      have hlen' : (pref ++ V₂ :: suf).length ≤ k := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      rcases ih (pref ++ V₂ :: suf) hlen' hL' with ⟨L'', hsub, hfeas, hpw'', hle''⟩
      have hsub1 : (pref ++ V₂ :: suf).Sublist (pref ++ V₁ :: V₂ :: suf) :=
        List.Sublist.append (List.Sublist.refl pref)
          (List.Sublist.cons V₁ (List.Sublist.refl (V₂ :: suf)))
      exact ⟨L'', hsub.trans hsub1, hfeas, hpw'', le_trans hle'' hle'⟩

/-- Sharp Theorem 1 (`\label{takensequence}`, `main.tex:221-223`): every minimum-cardinality
optimal offline solution takes rides in strictly increasing order of start locations, and
adjacent rides are precisely the sequentially-taken pairs. -/
public theorem isMinimalOptimal_strictlyIncreasing {I : Instance} {S U : List Ride}
    (hU : IsMinimalOptimalFor I S U) :
    U.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) ∧
      ∀ V₁ V₂, IsPriorAdjacent U V₁ V₂ ↔ IsSequentiallyTaken U V₁ V₂ := by
  have hpw : U.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) := by
    by_contra hnot
    rcases exists_adjacent_inversion_of_not_pairwise hnot with ⟨pref, suf, V₁, V₂, heq, hinv⟩
    have hfeas : IsFeasible I (pref ++ V₁ :: V₂ :: suf) := heq ▸ hU.optimal.feasibleFor.feasible
    rcases drop_inversion hfeas hinv with ⟨hfeas', hle'⟩
    have hsub : (pref ++ V₂ :: suf).Sublist U := by
      rw [heq]
      exact List.Sublist.append (List.Sublist.refl pref)
        (List.Sublist.cons V₁ (List.Sublist.refl (V₂ :: suf)))
    have hopt' : IsOptimalFor I S (pref ++ V₂ :: suf) := by
      refine ⟨⟨hfeas', hsub.subperm.trans hU.optimal.feasibleFor.subperm⟩, ?_⟩
      intro U' hU'
      exact le_trans hle' (heq ▸ hU.optimal.le_all U' hU')
    have hlen_le := hU.min_length (pref ++ V₂ :: suf) hopt'
    rw [heq] at hlen_le
    simp only [List.length_append, List.length_cons] at hlen_le
    omega
  exact ⟨hpw, fun _ _ ↦ isPriorAdjacent_iff_isSequentiallyTaken_of_pairwise_lt hpw⟩

/-- Counterexample to the literal universal reading of Theorem 1 (`\label{takensequence}`,
`main.tex:221-223`): under all standing assumptions (including `v_i < v₀`), an optimal solution
with terminal power surplus can take two rides in decreasing order of origin (`o₁ > o₂`), while
reordering them into `[V₂, V₁]` is infeasible. See `## Formalization Notes`. -/
public theorem optimal_not_strictlyIncreasing_counterexample :
    ∃ (I : Instance) (V₁ V₂ : Ride),
      V₁.IsValid I ∧ V₂.IsValid I ∧ V₁.v < I.v₀ ∧ V₂.v < I.v₀ ∧
      V₂.o < V₁.o ∧
      IsOptimalFor I [V₁, V₂] [V₁, V₂] ∧
      ¬ IsFeasible I [V₂, V₁] := by
  let I : Instance := {
    a := 10
    v₀ := 1
    α := 1
    β := 10
    P₀ := 5
    ha := by norm_num
    hv₀ := by norm_num
    hα := by norm_num
    hαβ := by norm_num
    hP₀_nonneg := by norm_num
    hP₀_lt := by norm_num
  }
  let V₁ : Ride := ⟨0, 20, 2, 3, 1 / 2⟩
  let V₂ : Ride := ⟨0, 40, 1, 10, 1 / 2⟩
  have hV₁ : V₁.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hV₂ : V₂.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hfeas12 : IsFeasible I [V₁, V₂] := by
    have h1 : IsFeasible I [V₁] := by
      rw [isFeasible_singleton_iff]
      refine ⟨hV₁, by norm_num [I, V₁], by norm_num [I, V₁]⟩
    have h12 : IsFeasible I ([V₁] ++ [V₂]) := by
      rw [isFeasible_append_singleton_iff]
      refine ⟨h1, hV₂, ?_, ?_⟩
      · rw [timeCompat_iff, lastRide_singleton]
        norm_num [I, V₁, V₂]
      · rw [powerCompat_iff, lastRide_singleton, powerAt_singleton I hV₁.ho, ptf_eq]
        norm_num [I, V₁, V₂]
    simpa using h12
  have harr12 : arrivalTime I [V₁, V₂] = 58 := by
    rw [arrivalTime_pair I hV₁.ho]
    norm_num [I, V₁, V₂]
  have hnot21 : ¬ IsFeasible I [V₂, V₁] := by
    intro h21
    have h21' : IsFeasible I ([V₂] ++ [V₁]) := by simpa using h21
    have hstep := ((isFeasible_append_singleton_iff I [V₂] V₁).mp h21').2.2.time
    rw [timeCompat_iff, lastRide_singleton] at hstep
    norm_num [I, V₁, V₂] at hstep
  have hopt12 : IsOptimalFor I [V₁, V₂] [V₁, V₂] := by
    refine ⟨⟨hfeas12, List.Subperm.refl _⟩, ?_⟩
    intro U' hU'
    rw [harr12]
    rcases exists_strictlyIncreasing_sublist_le hU'.feasible with ⟨U, hUsub, hUf, hUpw, hUle⟩
    have hUsp : U.Subperm [V₁, V₂] := hUsub.subperm.trans hU'.subperm
    suffices 58 ≤ arrivalTime I U by linarith
    have hlen : U.length ≤ 2 := hUsp.length_le
    match U with
    | [] =>
      rw [arrivalTime_nil, noRideArrivalTime_eq]
      norm_num [I]
    | [W] =>
      have hWmem : W ∈ [V₁, V₂] := hUsp.subset List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hWmem
      rcases hWmem with rfl | rfl
      · rw [arrivalTime_singleton I hV₁.ho]
        norm_num [I, V₁]
      · rw [arrivalTime_singleton I hV₂.ho]
        norm_num [I, V₂]
    | [W₁, W₂] =>
      have h1 : W₁ ∈ [V₁, V₂] := hUsp.subset List.mem_cons_self
      have h2 : W₂ ∈ [V₁, V₂] := hUsp.subset (List.mem_cons_of_mem _ List.mem_cons_self)
      have hlt : W₁.o < W₂.o := (List.pairwise_cons.mp hUpw).1 W₂ List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd hlt (lt_irrefl _)
      · norm_num [V₁, V₂] at hlt
      · exact absurd hUf hnot21
      · exact absurd hlt (lt_irrefl _)
    | W₁ :: W₂ :: W₃ :: rest =>
      simp at hlen
  exact ⟨I, V₁, V₂, hV₁, hV₂, by norm_num [I, V₁], by norm_num [I, V₂], by norm_num [V₁, V₂],
    hopt12, hnot21⟩

/-! ### Algorithm 1 (`OptimalHitching`, `main.tex:225-243, 560-584`) and Theorem 2 -/

/-- Auxiliary selector: among paths `U ∈ dp` satisfying `stepCompat`, returns one maximizing
`ptf I (powerAt I U) (lastRide I U) V` (`V_*(i)` in Algorithm 1). -/
private noncomputable def bestPred (I : Instance) (V : Ride) : List (List Ride) → Option (List Ride)
  | [] => none
  | U :: rest =>
    let tailBest := bestPred I V rest
    @ite _ (stepCompat I (powerAt I U) (lastRide I U) V) (Classical.propDecidable _)
      (match tailBest with
       | none => some U
       | some W =>
         @ite _ (ptf I (powerAt I W) (lastRide I W) V ≤ ptf I (powerAt I U) (lastRide I U) V)
           (Classical.propDecidable _) (some U) (some W))
      tailBest

private theorem bestPred_mem {I : Instance} {V : Ride} {dp : List (List Ride)} {U : List Ride}
    (h : bestPred I V dp = some U) :
    U ∈ dp ∧ stepCompat I (powerAt I U) (lastRide I U) V := by
  induction dp generalizing U with
  | nil => simp [bestPred] at h
  | cons X rest ih =>
    simp only [bestPred] at h
    split_ifs at h with hX
    · cases htail : bestPred I V rest with
      | none =>
        rw [htail] at h
        dsimp only at h
        injection h with hEq
        subst hEq
        exact ⟨List.mem_cons_self, hX⟩
      | some W =>
        rw [htail] at h
        dsimp only at h
        split_ifs at h with hle
        · injection h with hEq
          subst hEq
          exact ⟨List.mem_cons_self, hX⟩
        · injection h with hEq
          subst hEq
          rcases ih htail with ⟨hWmem, hWcompat⟩
          exact ⟨List.mem_cons_of_mem _ hWmem, hWcompat⟩
    · rcases ih h with ⟨hUmem, hUcompat⟩
      exact ⟨List.mem_cons_of_mem _ hUmem, hUcompat⟩

private theorem bestPred_max {I : Instance} {V : Ride} {dp : List (List Ride)} {W : List Ride}
    (hWmem : W ∈ dp) (hWcompat : stepCompat I (powerAt I W) (lastRide I W) V) :
    ∃ U, bestPred I V dp = some U ∧
      ptf I (powerAt I W) (lastRide I W) V ≤ ptf I (powerAt I U) (lastRide I U) V := by
  classical
  induction dp with
  | nil => cases hWmem
  | cons X rest ih =>
    simp only [bestPred]
    rcases List.mem_cons.mp hWmem with rfl | hWrest
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hWcompat h]
      cases htail : bestPred I V rest with
      | none => exact ⟨W, rfl, le_rfl⟩
      | some Z =>
        dsimp only
        by_cases hle : ptf I (powerAt I Z) (lastRide I Z) V ≤
            ptf I (powerAt I W) (lastRide I W) V
        · exact ⟨W, by rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h], le_rfl⟩
        · push Not at hle
          exact ⟨Z, by rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hle)],
            le_of_lt hle⟩
    · rcases ih hWrest with ⟨U, hUeq, hUle⟩
      rw [hUeq]
      dsimp only
      by_cases hX : stepCompat I (powerAt I X) (lastRide I X) V
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hX h]
        by_cases hle : ptf I (powerAt I U) (lastRide I U) V ≤
            ptf I (powerAt I X) (lastRide I X) V
        · exact ⟨X, by rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h], le_trans hUle hle⟩
        · exact ⟨U, by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle], hUle⟩
      · exact ⟨U, by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hX], hUle⟩

/-- Single DP step of `OptimalHitching` processing ride `V` (`main.tex:234-238, 569-576`). -/
private noncomputable def dpStep (I : Instance) (dp : List (List Ride)) (V : Ride) :
    List (List Ride) :=
  @ite _ (V.IsValid I) (Classical.propDecidable _)
    (match bestPred I V dp with
     | none => dp
     | some U => dp ++ [U ++ [V]])
    dp

/-- Iterative graph / DP construction over a list of rides (`main.tex:233-239, 568-577`). -/
private noncomputable def buildDP (I : Instance) (sorted : List Ride) : List (List Ride) :=
  sorted.foldl (dpStep I) [[]]

/-- Selects a path `U ∈ dp` minimizing `arrivalTimeFromLast I (lastRide I U) (powerAt I U)`
(`main.tex:239-242, 579-582`). -/
private noncomputable def argminArrival (I : Instance) : List (List Ride) → List Ride
  | [] => []
  | [U] => U
  | U :: V :: rest =>
    let bestRest := argminArrival I (V :: rest)
    @ite _ (arrivalTimeFromLast I (lastRide I U) (powerAt I U) ≤
        arrivalTimeFromLast I (lastRide I bestRest) (powerAt I bestRest))
      (Classical.propDecidable _) U bestRest

private theorem argminArrival_mem {I : Instance} {dp : List (List Ride)} (hne : dp ≠ []) :
    argminArrival I dp ∈ dp := by
  induction dp with
  | nil => exact absurd rfl hne
  | cons U rest ih =>
    cases rest with
    | nil => simp [argminArrival]
    | cons V tail =>
      simp only [argminArrival]
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem U (ih (List.cons_ne_nil V tail))

private theorem argminArrival_le {I : Instance} {dp : List (List Ride)} {U : List Ride}
    (hU : U ∈ dp) :
    arrivalTimeFromLast I (lastRide I (argminArrival I dp)) (powerAt I (argminArrival I dp)) ≤
      arrivalTimeFromLast I (lastRide I U) (powerAt I U) := by
  induction dp with
  | nil => cases hU
  | cons X rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hU
      subst hU
      exact le_rfl
    | cons Y tail =>
      simp only [argminArrival]
      rcases List.mem_cons.mp hU with rfl | hUrest
      · by_cases hle : arrivalTimeFromLast I (lastRide I U) (powerAt I U) ≤
            arrivalTimeFromLast I (lastRide I (argminArrival I (Y :: tail)))
              (powerAt I (argminArrival I (Y :: tail)))
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        · push Not at hle
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hle)]
          exact le_of_lt hle
      · have hih := ih hUrest
        by_cases hle : arrivalTimeFromLast I (lastRide I X) (powerAt I X) ≤
            arrivalTimeFromLast I (lastRide I (argminArrival I (Y :: tail)))
              (powerAt I (argminArrival I (Y :: tail)))
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
          exact le_trans hle hih
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
          exact hih

/-- Rides sorted in non-decreasing order of origin (`main.tex:231, 567`). -/
public noncomputable def sortByOrigin (S : List Ride) : List Ride :=
  S.mergeSort (fun V₁ V₂ ↦ @decide (V₁.o ≤ V₂.o) (Classical.propDecidable _))

/-- Algorithm 1 (`OptimalHitching`, `main.tex:230-243, 560-584`): sorts rides by origin,
constructs the maximum-power DAG via `buildDP`, and returns the minimum-arrival-time path. -/
public noncomputable def optimalHitching (I : Instance) (S : List Ride) : List Ride :=
  argminArrival I (buildDP I (sortByOrigin S))

/-- Optimal offline arrival time `ξ_OPT(S)` achieved by `OptimalHitching`. -/
public noncomputable def optArrivalTime (I : Instance) (S : List Ride) : ℝ :=
  arrivalTime I (optimalHitching I S)

public theorem optArrivalTime_eq (I : Instance) (S : List Ride) :
    optArrivalTime I S = arrivalTime I (optimalHitching I S) := by
  simp [optArrivalTime]

private theorem sortByOrigin_perm (S : List Ride) : (sortByOrigin S).Perm S :=
  List.mergeSort_perm S _

private theorem sortByOrigin_pairwise (S : List Ride) :
    (sortByOrigin S).Pairwise (fun V₁ V₂ ↦ V₁.o ≤ V₂.o) := by
  have hpw := List.pairwise_mergeSort (le := fun V₁ V₂ : Ride ↦
      @decide (V₁.o ≤ V₂.o) (Classical.propDecidable _))
    (by
      intro a b c hab hbc
      have hab' : a.o ≤ b.o := of_decide_eq_true hab
      have hbc' : b.o ≤ c.o := of_decide_eq_true hbc
      exact decide_eq_true (le_trans hab' hbc'))
    (by
      intro a b
      rw [Bool.or_eq_true]
      rcases le_total a.o b.o with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h))
    S
  exact hpw.imp fun h ↦ of_decide_eq_true h

/-- A strictly origin-increasing subpermutation of a non-decreasing origin-sorted list is a
sublist of that sorted list. -/
private theorem sublist_of_subperm_of_pairwise_lt {U L : List Ride}
    (hsp : U.Subperm L) (hinc : U.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o))
    (hsort : L.Pairwise (fun V₁ V₂ ↦ V₁.o ≤ V₂.o)) :
    U.Sublist L := by
  induction L generalizing U with
  | nil =>
    have hnil : U = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hsp.length_le)
    subst hnil
    exact List.Sublist.slnil
  | cons x xs ih =>
    have hxs_sort : xs.Pairwise (fun V₁ V₂ ↦ V₁.o ≤ V₂.o) := (List.pairwise_cons.mp hsort).2
    cases U with
    | nil => exact List.nil_sublist _
    | cons y ys =>
      have hy_mem : y ∈ x :: xs := hsp.subset List.mem_cons_self
      by_cases hyx : y = x
      · subst hyx
        have hys_sp : ys.Subperm xs := (List.subperm_cons y).mp hsp
        have hys_inc : ys.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) := (List.pairwise_cons.mp hinc).2
        exact List.Sublist.cons_cons y (ih hys_sp hys_inc hxs_sort)
      · have hy_xs : y ∈ xs := (List.mem_cons.mp hy_mem).resolve_left hyx
        have hx_le_y : x.o ≤ y.o := (List.pairwise_cons.mp hsort).1 y hy_xs
        have hx_not_mem : x ∉ y :: ys := by
          intro hxmem
          rcases List.mem_cons.mp hxmem with hxy | hx_ys
          · exact hyx hxy.symm
          · have hy_lt_x : y.o < x.o := (List.pairwise_cons.mp hinc).1 x hx_ys
            linarith
        have hsp_xs : (y :: ys).Subperm xs := by
          rcases hsp with ⟨l, hperm, hsub⟩
          have hx_not_l : x ∉ l := fun hxl ↦ hx_not_mem (hperm.mem_iff.mp hxl)
          have hsub_xs : l.Sublist xs := by
            cases hsub with
            | cons _ h => exact h
            | cons_cons _ _ => exact absurd List.mem_cons_self hx_not_l
          exact ⟨l, hperm, hsub_xs⟩
        exact List.Sublist.cons x (ih hsp_xs hinc hxs_sort)

/-- Main loop invariants of `buildDP`:
1. `[] ∈ dp`;
2. every `W ∈ dp` is feasible and a sublist of `L`;
3. every feasible sublist `U` of `L` is dominated in arrival power by some `W ∈ dp` with the
   same last ride;
4. `dp.length ≤ L.length + 1`. -/
private theorem buildDP_invariants (I : Instance) (L : List Ride) :
    [] ∈ buildDP I L ∧
    (∀ W ∈ buildDP I L, IsFeasible I W ∧ W.Sublist L) ∧
    (∀ U, IsFeasible I U → U.Sublist L →
      ∃ W ∈ buildDP I L, lastRide I W = lastRide I U ∧ powerAt I U ≤ powerAt I W) ∧
    (buildDP I L).length ≤ L.length + 1 := by
  classical
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨List.mem_singleton_self _, ?_, ?_, by simp [buildDP]⟩
    · intro W hW
      simp only [buildDP, List.foldl_nil, List.mem_singleton] at hW
      subst hW
      exact ⟨isFeasible_nil I, List.Sublist.slnil⟩
    · intro U _ hsub
      have hnil : U = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hsub.length_le)
      subst hnil
      exact ⟨[], List.mem_singleton_self _, rfl, le_rfl⟩
  | append_singleton pref V ih =>
    rcases ih with ⟨hnil_mem, hmem_inv, hdom_inv, hlen_inv⟩
    have hfold : buildDP I (pref ++ [V]) = dpStep I (buildDP I pref) V := by
      simp [buildDP, List.foldl_append]
    rw [hfold]
    set dp := buildDP I pref
    have hdp_sub : ∀ W ∈ dp, W ∈ dpStep I dp V := by
      intro W hW
      simp only [dpStep]
      split_ifs
      · cases bestPred I V dp with
        | none => exact hW
        | some U => exact List.mem_append_left _ hW
      · exact hW
    refine ⟨hdp_sub [] hnil_mem, ?_, ?_, ?_⟩
    · intro W hW
      simp only [dpStep] at hW
      split_ifs at hW with hV
      · cases hbp : bestPred I V dp with
        | none =>
          rw [hbp] at hW
          rcases hmem_inv W hW with ⟨hf, hsub⟩
          exact ⟨hf, hsub.trans (List.sublist_append_left pref [V])⟩
        | some U =>
          rw [hbp] at hW
          rcases List.mem_append.mp hW with hWdp | hWnew
          · rcases hmem_inv W hWdp with ⟨hf, hsub⟩
            exact ⟨hf, hsub.trans (List.sublist_append_left pref [V])⟩
          · simp only [List.mem_singleton] at hWnew
            subst hWnew
            rcases bestPred_mem hbp with ⟨hUmem, hUcompat⟩
            rcases hmem_inv U hUmem with ⟨hUf, hUsub⟩
            exact ⟨(isFeasible_append_singleton_iff I U V).mpr ⟨hUf, hV, hUcompat⟩,
              List.Sublist.append hUsub (List.Sublist.refl [V])⟩
      · rcases hmem_inv W hW with ⟨hf, hsub⟩
        exact ⟨hf, hsub.trans (List.sublist_append_left pref [V])⟩
    · intro U hUf hUsub
      have hsub_cases : U.Sublist pref ∨ ∃ U₀, U = U₀ ++ [V] ∧ U₀.Sublist pref := by
        cases hrev : U.reverse with
        | nil =>
          left
          have hnil : U = [] := List.reverse_eq_nil_iff.mp hrev
          subst hnil
          exact List.nil_sublist pref
        | cons X revInit =>
          have hUeq : U = revInit.reverse ++ [X] := by
            simpa using congrArg List.reverse hrev
          have hsub_rev : (X :: revInit).Sublist (V :: pref.reverse) := by
            have := hUsub.reverse
            simpa [hrev] using this
          cases hsub_rev with
          | cons _ hrest =>
            left
            have := hrest.reverse
            simpa [hUeq] using this
          | cons_cons _ hrest =>
            right
            refine ⟨revInit.reverse, hUeq, ?_⟩
            simpa using hrest.reverse
      rcases hsub_cases with hUpref | ⟨U₀, rfl, hU₀pref⟩
      · rcases hdom_inv U hUf hUpref with ⟨W, hWmem, hWlast, hWpow⟩
        exact ⟨W, hdp_sub W hWmem, hWlast, hWpow⟩
      · rcases (isFeasible_append_singleton_iff I U₀ V).mp hUf with ⟨hU₀f, hV, hU₀compat⟩
        rcases hdom_inv U₀ hU₀f hU₀pref with ⟨W₀, hW₀mem, hW₀last, hW₀pow⟩
        have hW₀compat : stepCompat I (powerAt I W₀) (lastRide I W₀) V := by
          rw [hW₀last]
          exact stepCompat_mono hW₀pow hU₀compat
        rcases bestPred_max hW₀mem hW₀compat with ⟨U_star, hbp, hmax⟩
        refine ⟨U_star ++ [V], ?_, by simp, ?_⟩
        · simp only [dpStep, ite_eq_left_iff.mpr fun h ↦ absurd hV h, hbp]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · rw [powerAt_append_singleton, powerAt_append_singleton]
          have hstep_le : ptf I (powerAt I U₀) (lastRide I U₀) V ≤
              ptf I (powerAt I W₀) (lastRide I W₀) V := by
            rw [hW₀last]
            exact ptf_mono_left hW₀pow
          exact le_trans hstep_le hmax
    · simp only [dpStep, List.length_append, List.length_singleton]
      split_ifs
      · cases hbp : bestPred I V dp with
        | none =>
          dsimp only
          omega
        | some U =>
          dsimp only
          simp only [List.length_append, List.length_singleton]
          omega
      · omega

/-- `OptimalHitching` outputs a feasible selection from `S`. -/
public theorem optimalHitching_isFeasibleFor (I : Instance) (S : List Ride) :
    IsFeasibleFor I S (optimalHitching I S) := by
  have hinv := buildDP_invariants I (sortByOrigin S)
  have hne : buildDP I (sortByOrigin S) ≠ [] := List.ne_nil_of_mem hinv.1
  have hmem : optimalHitching I S ∈ buildDP I (sortByOrigin S) := argminArrival_mem hne
  rcases hinv.2.1 _ hmem with ⟨hfeas, hsub⟩
  exact ⟨hfeas, hsub.subperm.trans (sortByOrigin_perm S).subperm⟩

/-- Theorem 2 (`\label{model2offlinethm1}`, `main.tex:246-248`, optimality):
`OptimalHitching` outputs an optimal offline solution for every finite set of rides `S`. -/
public theorem optimalHitching_optimal (I : Instance) (S : List Ride) :
    IsOptimalFor I S (optimalHitching I S) := by
  refine ⟨optimalHitching_isFeasibleFor I S, ?_⟩
  intro U hU
  rcases exists_strictlyIncreasing_sublist_le hU.feasible with ⟨U', hU'sub, hU'f, hU'pw, hU'le⟩
  have hU'sp : U'.Subperm (sortByOrigin S) :=
    (hU'sub.subperm.trans hU.subperm).trans (sortByOrigin_perm S).symm.subperm
  have hU'sub_sort : U'.Sublist (sortByOrigin S) :=
    sublist_of_subperm_of_pairwise_lt hU'sp hU'pw (sortByOrigin_pairwise S)
  have hinv := buildDP_invariants I (sortByOrigin S)
  rcases hinv.2.2.1 U' hU'f hU'sub_sort with ⟨W, hWmem, hWlast, hWpow⟩
  have hmin : arrivalTimeFromLast I (lastRide I (optimalHitching I S))
        (powerAt I (optimalHitching I S)) ≤
      arrivalTimeFromLast I (lastRide I W) (powerAt I W) := argminArrival_le (I := I) hWmem
  have h1 : arrivalTime I (optimalHitching I S) =
      arrivalTimeFromLast I (lastRide I (optimalHitching I S))
        (powerAt I (optimalHitching I S)) := arrivalTime_eq_fromLast I _
  have h2 : arrivalTimeFromLast I (lastRide I W) (powerAt I W) ≤
      arrivalTimeFromLast I (lastRide I U') (powerAt I U') := by
    rw [hWlast]
    exact arrivalTimeFromLast_anti hWpow
  have h3 : arrivalTime I U' =
      arrivalTimeFromLast I (lastRide I U') (powerAt I U') := arrivalTime_eq_fromLast I U'
  linarith

/-- `optArrivalTime I S` is a lower bound on the arrival time of every feasible selection. -/
public theorem optArrivalTime_le {I : Instance} {S U : List Ride} (hU : IsFeasibleFor I S U) :
    optArrivalTime I S ≤ arrivalTime I U :=
  (optimalHitching_optimal I S).le_all U hU

/-- `optArrivalTime I S` is strictly positive. -/
public theorem optArrivalTime_pos (I : Instance) (S : List Ride) : 0 < optArrivalTime I S :=
  arrivalTime_pos (optimalHitching_isFeasibleFor I S).feasible

/-- `optArrivalTime I S ≤ ξ(∅)`. -/
public theorem optArrivalTime_le_noRide (I : Instance) (S : List Ride) :
    optArrivalTime I S ≤ I.noRideArrivalTime := by
  simpa [arrivalTime_nil] using optArrivalTime_le (isFeasibleFor_nil I S)

/-- Existence form of Theorem 1 (`\label{takensequence}`, `main.tex:221-223`):
every offline ride set `S` admits an optimal solution taking rides in strictly increasing order
of start locations (where adjacent rides are sequentially-taken). -/
public theorem exists_optimal_strictlyIncreasing (I : Instance) (S : List Ride) :
    ∃ U, IsOptimalFor I S U ∧ U.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) ∧
      ∀ V₁ V₂, IsPriorAdjacent U V₁ V₂ ↔ IsSequentiallyTaken U V₁ V₂ := by
  have hopt := optimalHitching_optimal I S
  rcases exists_strictlyIncreasing_sublist_le hopt.feasibleFor.feasible with
    ⟨U, hsub, hfeas, hpw, hle⟩
  refine ⟨U, ⟨⟨hfeas, hsub.subperm.trans hopt.feasibleFor.subperm⟩,
      fun U' hU' ↦ le_trans hle (hopt.le_all U' hU')⟩,
    hpw, fun _ _ ↦ isPriorAdjacent_iff_isSequentiallyTaken_of_pairwise_lt hpw⟩

/-! ### Theorem 2 (`\label{model2offlinethm1}`, `main.tex:246-248`): `O(n²)` Time Complexity -/

/-- Exact DP operation count of `OptimalHitching` on `S`: `buildDP` compatibility checks
(over `|N|` at each step `0 ≤ k < n`) plus the final `|N|` scan for `V_{n+1}`. -/
public noncomputable def optimalHitchingWork (I : Instance) (S : List Ride) : ℕ :=
  (List.range S.length).foldl
      (fun acc k ↦ acc + (buildDP I ((sortByOrigin S).take k)).length) 0 +
    (buildDP I (sortByOrigin S)).length

private theorem foldl_add_le_sum (n : ℕ) (f : ℕ → ℕ) (hf : ∀ k < n, f k ≤ k + 1) :
    (List.range n).foldl (fun acc k ↦ acc + f k) 0 ≤ n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 := ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
    have h2 : f m ≤ m + 1 := hf m (Nat.lt_succ_self m)
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    have h3 : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 1 + 1) / 2 := by
      rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
    omega

/-- Explicit quadratic upper bound on `optimalHitchingWork`:
at most `n * (n + 1) / 2` compatibility checks plus `n + 1` final-edge evaluations. -/
public theorem optimalHitchingWork_le (I : Instance) (S : List Ride) :
    optimalHitchingWork I S ≤ S.length * (S.length + 1) / 2 + (S.length + 1) := by
  simp only [optimalHitchingWork]
  have hlen : (sortByOrigin S).length = S.length := (sortByOrigin_perm S).length_eq
  have h1 : (List.range S.length).foldl
      (fun acc k ↦ acc + (buildDP I ((sortByOrigin S).take k)).length) 0 ≤
      S.length * (S.length + 1) / 2 := by
    apply foldl_add_le_sum
    intro k hk
    have hinv := (buildDP_invariants I ((sortByOrigin S).take k)).2.2.2
    have htk : ((sortByOrigin S).take k).length = k := by
      rw [List.length_take, hlen]
      exact Nat.min_eq_left (le_of_lt hk)
    omega
  have h2 : (buildDP I (sortByOrigin S)).length ≤ S.length + 1 := by
    have hinv := (buildDP_invariants I (sortByOrigin S)).2.2.2
    omega
  omega

/-- Coarse quadratic bound `optimalHitchingWork I S ≤ 2 * n² + 2` for `n = S.length`. -/
public theorem optimalHitchingWork_le_two_sq (I : Instance) (S : List Ride) :
    optimalHitchingWork I S ≤ 2 * S.length ^ 2 + 2 := by
  have h := optimalHitchingWork_le I S
  have hdiv : S.length * (S.length + 1) / 2 ≤ S.length ^ 2 + 1 :=
    Nat.div_le_of_le_mul (by nlinarith)
  have hlin : S.length ≤ S.length ^ 2 := by
    rcases Nat.eq_zero_or_pos S.length with h0 | hpos
    · simp [h0]
    · nlinarith
  omega

/-- Theorem 2 (`\label{model2offlinethm1}`, `main.tex:246-248`, asymptotic `O(n²)` bound):
the worst-case DP work of `OptimalHitching` over instances of size `n` is `O(n²)`. -/
public theorem optimalHitchingWork_isBigO :
    (fun n : ℕ ↦ ((n * (n + 1) / 2 + (n + 1) : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hnat : n * (n + 1) / 2 + (n + 1) ≤ 3 * n ^ 2 := by
    have h2 : n * (n + 1) / 2 ≤ n * n := Nat.div_le_of_le_mul (by nlinarith)
    have h3 : n + 1 ≤ 2 * n * n := by nlinarith
    nlinarith
  exact_mod_cast hnat

end Papers.arxiv_2108_09606

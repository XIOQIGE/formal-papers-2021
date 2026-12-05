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

public import Papers.arxiv_2108_09606.LowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Online Ride-Hitching in UAV Travelling: Online Algorithms and Competitive Analysis

Formalizes Section 5 (`Online Algorithms with Competitive Analysis`, `main.tex:300-371`),
Appendix E (`main.tex:530-556`), and Algorithm 2 (`MyopicHitching`, `main.tex:594-621`) from
`arXiv:2108.09606`.

## Main definitions

* `Papers.arxiv_2108_09606.FixedGapStream`: Valid online ride stream with fixed time gap `Δt`.
* `Papers.arxiv_2108_09606.myopicHitching`: Algorithm 2 (`MyopicHitching`,
  `main.tex:303-329, 595-621`).
* `Papers.arxiv_2108_09606.defaultPos`, `Papers.arxiv_2108_09606.conditionalStart`,
  `Papers.arxiv_2108_09606.adaptiveHitching`: `Δt`-`Adaptive` algorithm (`main.tex:350-361`).
* `Papers.arxiv_2108_09606.theorem4Bound`, `Papers.arxiv_2108_09606.theorem4TightBound`,
  `Papers.arxiv_2108_09606.theorem5Bound`: Competitive-ratio upper-bound expressions from
  Theorems 4 and 5 (`main.tex:343, 366`).

## Main results

* `Papers.arxiv_2108_09606.fixedGap_release_le_iff_depart_le` (Observation 1, `main.tex:330-332`).
* `Papers.arxiv_2108_09606.myopicHitching_strictlyIncreasing_origin` (Lemma 2,
  `main.tex:333-335`): `MyopicHitching` takes rides in strictly increasing order of origins.
* `Papers.arxiv_2108_09606.myopicHitching_theorem4_counterexample_heterogeneous` and
  `Papers.arxiv_2108_09606.myopicHitching_theorem4_counterexample_nonpos_denom`: Counterexamples
  to the unconditioned literal statement of Theorem 4 (`main.tex:340-348`).
* `Papers.arxiv_2108_09606.myopicHitching_competitiveRatio_tight`,
  `Papers.arxiv_2108_09606.myopicHitching_competitiveRatio`, and
  `myopicHitching_competitiveRatio_zero_power` (Theorem 4, sharp repairs under `v_i ≤ v < v₀`).
* `Papers.arxiv_2108_09606.adaptive_theorem5_refuted`,
  `Papers.arxiv_2108_09606.adaptive_theorem5_refuted_small_gap`,
  `Papers.arxiv_2108_09606.adaptive_theorem5_refuted_zero_power`, and
  `adaptive_theorem5_refuted_heterogeneous` (Theorem 5, `main.tex:363-368`): Public refutations
  under standard Lean axioms
  covering Appendix E Case 1 (`Δt/2 > T_f0`, `β = 3α`, uniform `v`), Case 2 (`Δt/2 ≤ T_f0`,
  `β = 4α`, uniform `v`), `P₀ = 0` with `β < 2α`, and `P₀ = 0, β = 2α` with varying speeds.
* `Papers.arxiv_2108_09606.adaptive_competitiveRatio_sharp` and
  `Papers.arxiv_2108_09606.adaptive_competitiveRatio_of_large_gap`: Exact positive
  characterization showing `Δt`-`Adaptive` achieves the `T_min = max((1 - α/β)(Δt - T_f0), 0)`
  bound under `v_i ≤ v < v₀`, recovering Theorem 5's formula precisely when `2 P₀ ≤ (β - 2α) Δt`.
* `Papers.arxiv_2108_09606.nontrivial_joint_witness`: Non-degenerate multi-ride intended-domain
  witness inhabiting all standing hypotheses with `P₀ > 0` and `2` sequentially taken rides.
-/

public section

namespace Papers.arxiv_2108_09606

/-! ### Fixed Time Gap and Observation 1 (`\label{earlyreleaseearlydepart}`, `main.tex:330-332`) -/

/-- A valid online ride stream with a fixed time gap `Δt ≥ 0` between release and departure. -/
public structure FixedGapStream (I : Instance) (Δt : ℝ) (S : List Ride) : Prop where
  /-- Underlying valid online stream. -/
  stream : ValidOnlineStream I S
  /-- Every ride satisfies `t_i - r_i = Δt`. -/
  gap_eq : ∀ V ∈ S, V.timeGap = Δt

/-- Observation 1 (`\label{earlyreleaseearlydepart}`, `main.tex:330-332`, non-strict):
under fixed `Δt`, earlier release is equivalent to earlier departure. -/
public theorem fixedGap_release_le_iff_depart_le {Δt : ℝ} {V₁ V₂ : Ride}
    (h₁ : V₁.timeGap = Δt) (h₂ : V₂.timeGap = Δt) :
    V₁.r ≤ V₂.r ↔ V₁.t ≤ V₂.t := by
  rw [Ride.timeGap_eq] at h₁ h₂
  constructor <;> intro h <;> linarith

/-- Observation 1 (`\label{earlyreleaseearlydepart}`, `main.tex:330-332`, strict):
under fixed `Δt`, strictly earlier release is equivalent to strictly earlier departure. -/
public theorem fixedGap_release_lt_iff_depart_lt {Δt : ℝ} {V₁ V₂ : Ride}
    (h₁ : V₁.timeGap = Δt) (h₂ : V₂.timeGap = Δt) :
    V₁.r < V₂.r ↔ V₁.t < V₂.t := by
  rw [Ride.timeGap_eq] at h₁ h₂
  constructor <;> intro h <;> linarith

/-- In a fixed-`Δt` online stream, departure times are non-decreasing. -/
public theorem fixedGapStream_depart_mono {I : Instance} {Δt : ℝ} {S : List Ride}
    (hS : FixedGapStream I Δt S) :
    S.Pairwise (fun V₁ V₂ ↦ V₁.t ≤ V₂.t) := by
  have hrel := hS.stream.release_mono
  have hmem : ∀ V ∈ S, V.timeGap = Δt := hS.gap_eq
  clear hS
  induction S with
  | nil => exact List.Pairwise.nil
  | cons V rest ih =>
    rcases List.pairwise_cons.mp hrel with ⟨hhead, htail⟩
    refine List.pairwise_cons.mpr ⟨?_, ih htail (fun W hW ↦ hmem W (List.mem_cons_of_mem _ hW))⟩
    intro W hW
    exact (fixedGap_release_le_iff_depart_le (hmem V List.mem_cons_self)
      (hmem W (List.mem_cons_of_mem _ hW))).mp (hhead W hW)

/-! ### Algorithm 2 (`MyopicHitching`, `main.tex:303-329, 595-621`) and Lemma 2 -/

/-- Stopping condition (Eq. (11), `main.tex:321-328`): the UAV stops accepting further rides once
it already has sufficient power to fly directly to `A` after its accepted rides `U`. -/
public def powerEnough (I : Instance) (U : List Ride) (uTime : ℝ) : Prop :=
  match U with
  | [] => I.minRechargeTime + I.initFlyTime ≤ uTime
  | _ :: _ =>
      arrivalTime I U - (I.a - (lastRide I U).d) / I.v₀ ≤ uTime ∨
        ((I.a - (lastRide I U).d) / I.v₀ * (I.β - I.α) ≤
          powerOnExit I (lastRide I U) (powerAt I U) ∧ uTime < (lastRide I U).endTime)

/-- Condition (i) (`ride-compatible`, `main.tex:305-311`) under fixed `Δt`:
`V` is valid, compatible with the last accepted ride `lastRide I U` at `powerAt I U`, and
strictly increases start location when `U ≠ []` (Proposition 2). -/
public def myopicRideCompat (I : Instance) (U : List Ride) (V : Ride) : Prop :=
  V.IsValid I ∧ stepCompat I (powerAt I U) (lastRide I U) V ∧
    (U ≠ [] → (lastRide I U).o < V.o)

/-- Condition (ii) (`arrival-ahead`, `main.tex:313-318`): accepting `V` does not increase arrival
time (`ξ(U ∪ {V}) ≤ ξ(U)`). -/
public def arrivalAhead (I : Instance) (U : List Ride) (V : Ride) : Prop :=
  arrivalTime I (U ++ [V]) ≤ arrivalTime I U

/-- Generic greedy online step parameterized by an extra acceptance predicate `extraAccept`. -/
private noncomputable def onlineGreedyStep (I : Instance) (extraAccept : Ride → Prop)
    (state : List Ride × Bool) (V : Ride) : List Ride × Bool :=
  let U := state.1
  let stopped := state.2
  @ite _ (stopped = true ∨ powerEnough I U V.r) (Classical.propDecidable _)
    (U, true)
    (@ite _ (myopicRideCompat I U V ∧ arrivalAhead I U V ∧ extraAccept V)
      (Classical.propDecidable _) (U ++ [V], false) (U, false))

/-- Generic greedy online run starting from `([], false)`. -/
private noncomputable def onlineGreedyRun (I : Instance) (extraAccept : Ride → Prop)
    (S : List Ride) : List Ride :=
  (S.foldl (onlineGreedyStep I extraAccept) ([], false)).1

/-- Algorithm 2 (`MyopicHitching`, `main.tex:303-329, 595-621`). -/
public noncomputable def myopicHitching (I : Instance) (S : List Ride) : List Ride :=
  onlineGreedyRun I (fun _ ↦ True) S

/-- Shared invariants of `onlineGreedyStep` (covers both `MyopicHitching` and `Δt`-`Adaptive`):
1. output is feasible;
2. output is a sublist of `S`;
3. output has strictly increasing start locations;
4. arrival time is at most `ξ(∅)`. -/
private theorem onlineGreedyRun_invariants (I : Instance) (extraAccept : Ride → Prop)
    (S : List Ride) :
    let U := onlineGreedyRun I extraAccept S
    IsFeasible I U ∧ U.Sublist S ∧ U.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) ∧
      arrivalTime I U ≤ I.noRideArrivalTime := by
  dsimp only [onlineGreedyRun]
  induction S using List.reverseRecOn with
  | nil =>
    simp [arrivalTime_nil]
  | append_singleton pref V ih =>
    rcases ih with ⟨hfeas, hsub, hpw, harr⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := pref.foldl (onlineGreedyStep I extraAccept) ([], false)
    simp only [onlineGreedyStep]
    split_ifs with hstop hacc
    · exact ⟨hfeas, hsub.trans (List.sublist_append_left pref [V]), hpw, harr⟩
    · rcases hacc with ⟨⟨hV, hstep, hinc⟩, haa, _⟩
      have hfeas' : IsFeasible I (st.1 ++ [V]) :=
        (isFeasible_append_singleton_iff I st.1 V).mpr ⟨hfeas, hV, hstep⟩
      have hsub' : (st.1 ++ [V]).Sublist (pref ++ [V]) :=
        List.Sublist.append hsub (List.Sublist.refl [V])
      have hpw' : (st.1 ++ [V]).Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) := by
        rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
        intro W hW X hX
        simp only [List.mem_singleton] at hX
        subst hX
        have hne : st.1 ≠ [] := List.ne_nil_of_mem hW
        have hlt_last : (lastRide I st.1).o < X.o := hinc hne
        -- Show `W.o ≤ (lastRide I st.1).o` from `hpw`.
        have hle_last : ∀ L : List Ride, L.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) →
            ∀ Z ∈ L, Z.o ≤ (lastRide I L).o := by
          intro L hL Z hZ
          induction L with
          | nil => cases hZ
          | cons A as iha =>
            cases as with
            | nil =>
              simp only [List.mem_singleton] at hZ
              subst hZ
              rw [lastRide_singleton]
            | cons B bs =>
              have hlast_eq : lastRide I (A :: B :: bs) = lastRide I (B :: bs) := by
                rw [lastRide_eq_getLastD, lastRide_eq_getLastD]
                simp [List.getLastD]
              rw [hlast_eq]
              rcases List.mem_cons.mp hZ with rfl | hZ'
              · have hBmem : lastRide I (B :: bs) ∈ B :: bs := by
                  rw [lastRide_eq_getLastD]
                  have aux : ∀ (a : Ride) (l : List Ride) (d : Ride),
                      (a :: l).getLastD d ∈ a :: l := by
                    intro a l
                    induction l generalizing a with
                    | nil => intro _; simp [List.getLastD]
                    | cons c cs ihc =>
                      intro d
                      have : (a :: c :: cs).getLastD d = (c :: cs).getLastD a := by
                        simp [List.getLastD]
                      rw [this]
                      exact List.mem_cons_of_mem a (ihc c a)
                  exact aux B bs I.originRide
                exact le_of_lt ((List.pairwise_cons.mp hL).1 _ hBmem)
              · exact iha (List.pairwise_cons.mp hL).2 hZ'
        exact lt_of_le_of_lt (hle_last st.1 hpw W hW) hlt_last
      have harr' : arrivalTime I (st.1 ++ [V]) ≤ I.noRideArrivalTime := le_trans haa harr
      exact ⟨hfeas', hsub', hpw', harr'⟩
    · exact ⟨hfeas, hsub.trans (List.sublist_append_left pref [V]), hpw, harr⟩

/-- Irrevocability of `onlineGreedyRun` on streams with strictly increasing or distinct rides
— in fact, for EVERY prefix `S₁` and suffix `S₂`, `onlineGreedyRun` only appends elements from
`S₂` after processing `S₁`! -/
private theorem onlineGreedyRun_append_exists_suffix (I : Instance) (extraAccept : Ride → Prop)
    (S₁ S₂ : List Ride) :
    ∃ suf, suf.Sublist S₂ ∧
      onlineGreedyRun I extraAccept (S₁ ++ S₂) = onlineGreedyRun I extraAccept S₁ ++ suf := by
  dsimp only [onlineGreedyRun]
  induction S₂ using List.reverseRecOn with
  | nil => exact ⟨[], List.Sublist.slnil, by simp⟩
  | append_singleton pref V ih =>
    rcases ih with ⟨suf, hsuf_sub, heq⟩
    have hfold : (S₁ ++ (pref ++ [V])).foldl (onlineGreedyStep I extraAccept) ([], false) =
        onlineGreedyStep I extraAccept
          ((S₁ ++ pref).foldl (onlineGreedyStep I extraAccept) ([], false)) V := by
      rw [← List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    simp only [onlineGreedyStep]
    split_ifs
    · exact ⟨suf, hsuf_sub.trans (List.sublist_append_left pref [V]), heq⟩
    · refine ⟨suf ++ [V], List.Sublist.append hsuf_sub (List.Sublist.refl [V]), ?_⟩
      rw [heq, List.append_assoc]
    · exact ⟨suf, hsuf_sub.trans (List.sublist_append_left pref [V]), heq⟩

/-- Lemma 2 (`main.tex:333-335`): `MyopicHitching` always takes rides in strictly increasing order
of their start locations. -/
public theorem myopicHitching_strictlyIncreasing_origin (I : Instance) (S : List Ride) :
    (myopicHitching I S).Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) :=
  (onlineGreedyRun_invariants I _ S).2.2.1

/-- `MyopicHitching` always produces a feasible selection from `S`. -/
public theorem myopicHitching_isFeasibleFor (I : Instance) (S : List Ride) :
    IsFeasibleFor I S (myopicHitching I S) :=
  ⟨(onlineGreedyRun_invariants I _ S).1, (onlineGreedyRun_invariants I _ S).2.1.subperm⟩

/-- `MyopicHitching` never arrives later than `ξ(∅)`. -/
public theorem myopicHitching_arrivalTime_le_noRide (I : Instance) (S : List Ride) :
    arrivalTime I (myopicHitching I S) ≤ I.noRideArrivalTime :=
  (onlineGreedyRun_invariants I _ S).2.2.2

/-- Causal prefix-extension property of `MyopicHitching`: processing `S₁ ++ S₂` extends the
accepted rides from `S₁` only by a sublist of `S₂`. -/
public theorem myopicHitching_prefix_extension (I : Instance) (S₁ S₂ : List Ride) :
    ∃ suf, suf.Sublist S₂ ∧ myopicHitching I (S₁ ++ S₂) = myopicHitching I S₁ ++ suf :=
  onlineGreedyRun_append_exists_suffix I _ S₁ S₂

/-- Exact 2-ride step evaluation lemma for `onlineGreedyRun` when `V₁` is accepted and `V₂` is
rejected due to time incompatibility. -/
private theorem onlineGreedyRun_pair_eq_singleton {I : Instance} {extraAccept : Ride → Prop}
    {V₁ V₂ : Ride}
    (hnotstop₁ : ¬ powerEnough I [] V₁.r)
    (hV₁ : V₁.IsValid I) (hstep₁ : stepCompat I I.P₀ I.originRide V₁)
    (haa₁ : arrivalTime I [V₁] ≤ I.noRideArrivalTime)
    (hext₁ : extraAccept V₁)
    (hnotcompat₂ : ¬ timeCompat I V₁ V₂) :
    onlineGreedyRun I extraAccept [V₁, V₂] = [V₁] := by
  classical
  have h1 : onlineGreedyStep I extraAccept ([], false) V₁ = ([V₁], false) := by
    simp only [onlineGreedyStep]
    have hstop : ¬ (false = true ∨ powerEnough I [] V₁.r) := by simp [hnotstop₁]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hstop]
    have hacc : myopicRideCompat I [] V₁ ∧ arrivalAhead I [] V₁ ∧ extraAccept V₁ := by
      refine ⟨⟨hV₁, ?_, fun h ↦ absurd rfl h⟩, ?_, hext₁⟩
      · simpa [powerAt_nil, lastRide_nil] using hstep₁
      · simpa [arrivalAhead, arrivalTime_nil] using haa₁
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hacc h]
    rfl
  have h2 : (onlineGreedyStep I extraAccept ([V₁], false) V₂).1 = [V₁] := by
    simp only [onlineGreedyStep]
    by_cases hstop : false = true ∨ powerEnough I [V₁] V₂.r
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hstop h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hstop]
      have hnotacc : ¬ (myopicRideCompat I [V₁] V₂ ∧ arrivalAhead I [V₁] V₂ ∧ extraAccept V₂) := by
        intro hacc
        have htc : timeCompat I V₁ V₂ := by
          simpa [lastRide_singleton] using hacc.1.2.1.time
        exact hnotcompat₂ htc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotacc]
  simpa [onlineGreedyRun, List.foldl_cons, List.foldl_nil, h1] using h2

/-! ### Theorem 4 (`\label{competitveratio1}`, `main.tex:340-348`): Repairs & Counterexamples -/

/-- Paper's Theorem 4 bound formula (`\label{onlinealgorithm1ratio}`, `main.tex:343`):
`ξ(∅) / ((a - ⌈L_min⌉) * T_mu - P₀ / α)`. -/
public noncomputable def theorem4Bound (I : Instance) (v : ℝ) : ℝ :=
  I.noRideArrivalTime /
    ((I.a - ((⌈I.minSavedLength v⌉ : ℤ) : ℝ)) * I.moveUnitTime - I.P₀ / I.α)

/-- Tightened ceiling-free Theorem 4 bound (`ξ(∅) / ((a - L_min) * T_mu - P₀ / α)`), whose
denominator equals `L_min / v + (a - L_min) / v₀ > 0` unconditionally. -/
public noncomputable def theorem4TightBound (I : Instance) (v : ℝ) : ℝ :=
  I.noRideArrivalTime /
    ((I.a - I.minSavedLength v) * I.moveUnitTime - I.P₀ / I.α)

/-- Theorem 4 (tight ceiling-free repair): for any instance `I`, ride velocity upper bound
`0 < v < v₀`, and any stream `S` whose rides all have velocity `≤ v`, `MyopicHitching` achieves
competitive ratio at most `theorem4TightBound I v`. -/
public theorem myopicHitching_competitiveRatio_tight (I : Instance) {v : ℝ}
    (hv : 0 < v) (hv_lt : v < I.v₀) {S : List Ride} (hvel : ∀ V ∈ S, V.v ≤ v) :
    arrivalTime I (myopicHitching I S) / optArrivalTime I S ≤ theorem4TightBound I v := by
  have hopt_feas := optimalHitching_isFeasibleFor I S
  have hopt_vel : ∀ V ∈ optimalHitching I S, V.v ≤ v :=
    fun V hV ↦ hvel V (hopt_feas.subperm.subset hV)
  have hopt_ge : (I.a - I.minSavedLength v) * I.moveUnitTime - I.P₀ / I.α ≤
      optArrivalTime I S := by
    rw [optArrivalTime_eq]
    exact arrivalTime_ge_minSavedLength_bound hopt_feas.feasible hv hv_lt hopt_vel
  have hdenom_pos : 0 < (I.a - I.minSavedLength v) * I.moveUnitTime - I.P₀ / I.α := by
    rw [I.minSavedLength_arrival_eq hv]
    exact add_pos (div_pos (I.minSavedLength_pos hv) hv)
      (div_pos (sub_pos.mpr (I.minSavedLength_lt_a hv)) I.hv₀)
  have hopt_pos : 0 < optArrivalTime I S := optArrivalTime_pos I S
  have halg_le : arrivalTime I (myopicHitching I S) ≤ I.noRideArrivalTime :=
    myopicHitching_arrivalTime_le_noRide I S
  simp only [theorem4TightBound]
  calc arrivalTime I (myopicHitching I S) / optArrivalTime I S
      ≤ I.noRideArrivalTime / optArrivalTime I S :=
        div_le_div_of_nonneg_right halg_le (le_of_lt hopt_pos)
    _ ≤ I.noRideArrivalTime / ((I.a - I.minSavedLength v) * I.moveUnitTime - I.P₀ / I.α) :=
        div_le_div_of_nonneg_left (le_of_lt I.noRideArrivalTime_pos) hdenom_pos hopt_ge

/-- Theorem 4 (`\label{competitveratio1}`, `main.tex:340-347`, sharp repair):
when all rides satisfy `v_i ≤ v < v₀` and the denominator `(a - ⌈L_min⌉) * T_mu - P₀ / α` is
strictly positive, `MyopicHitching` achieves the exact competitive ratio `theorem4Bound I v`. -/
public theorem myopicHitching_competitiveRatio (I : Instance) {v : ℝ}
    (hv : 0 < v) (hv_lt : v < I.v₀)
    (hdenom : 0 < (I.a - ((⌈I.minSavedLength v⌉ : ℤ) : ℝ)) * I.moveUnitTime - I.P₀ / I.α)
    {S : List Ride} (hvel : ∀ V ∈ S, V.v ≤ v) :
    arrivalTime I (myopicHitching I S) / optArrivalTime I S ≤ theorem4Bound I v := by
  have htight := myopicHitching_competitiveRatio_tight I hv hv_lt hvel
  have hceil : I.minSavedLength v ≤ ((⌈I.minSavedLength v⌉ : ℤ) : ℝ) := Int.le_ceil _
  have hden_le :
      (I.a - ((⌈I.minSavedLength v⌉ : ℤ) : ℝ)) * I.moveUnitTime - I.P₀ / I.α ≤
        (I.a - I.minSavedLength v) * I.moveUnitTime - I.P₀ / I.α := by
    have := mul_le_mul_of_nonneg_right (show I.a - ((⌈I.minSavedLength v⌉ : ℤ) : ℝ) ≤
        I.a - I.minSavedLength v by linarith) (le_of_lt I.moveUnitTime_pos)
    linarith
  have hle : theorem4TightBound I v ≤ theorem4Bound I v :=
    div_le_div_of_nonneg_left (le_of_lt I.noRideArrivalTime_pos) hdenom hden_le
  exact le_trans htight hle

/-- Theorem 4 `P₀ = 0` corollary (`main.tex:348`):
when `P₀ = 0`, all rides have velocity `≤ v < v₀`, and `⌈L_min⌉ < a`, `MyopicHitching` achieves
competitive ratio at most `a / (a - ⌈L_min⌉)`. -/
public theorem myopicHitching_competitiveRatio_zero_power (I : Instance) {v : ℝ}
    (hP₀ : I.P₀ = 0) (hv : 0 < v) (hv_lt : v < I.v₀)
    (hceil_lt : ((⌈I.minSavedLength v⌉ : ℤ) : ℝ) < I.a)
    {S : List Ride} (hvel : ∀ V ∈ S, V.v ≤ v) :
    arrivalTime I (myopicHitching I S) / optArrivalTime I S ≤
      I.a / (I.a - ((⌈I.minSavedLength v⌉ : ℤ) : ℝ)) := by
  have hdenom : 0 < (I.a - ((⌈I.minSavedLength v⌉ : ℤ) : ℝ)) * I.moveUnitTime - I.P₀ / I.α := by
    rw [hP₀, zero_div, sub_zero]
    exact mul_pos (sub_pos.mpr hceil_lt) I.moveUnitTime_pos
  have h := myopicHitching_competitiveRatio I hv hv_lt hdenom hvel
  have hsimp : theorem4Bound I v = I.a / (I.a - ((⌈I.minSavedLength v⌉ : ℤ) : ℝ)) := by
    simp only [theorem4Bound]
    rw [I.noRideArrivalTime_eq_mul, hP₀, zero_div, sub_zero, sub_zero,
      mul_div_mul_right _ _ (ne_of_gt I.moveUnitTime_pos)]
  rwa [hsimp] at h

/-- Helper constructing a 2-ride `FixedGapStream` from validity, release order, and time gaps. -/
private theorem fixedGapStream_pair {I : Instance} (Δt : ℝ) {V₁ V₂ : Ride}
    (hV₁ : V₁.IsValid I) (hV₂ : V₂.IsValid I) (hrel : V₁.r ≤ V₂.r)
    (hg₁ : V₁.timeGap = Δt) (hg₂ : V₂.timeGap = Δt) :
    FixedGapStream I Δt [V₁, V₂] := {
  stream := {
    nonempty := List.cons_ne_nil _ _
    valid := fun W hW ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
      rcases hW with rfl | rfl <;> assumption
    release_mono := List.pairwise_cons.mpr ⟨fun W hW ↦ by
      simp only [List.mem_singleton] at hW; subst hW; exact hrel, List.pairwise_singleton _ _⟩
  }
  gap_eq := fun W hW ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl <;> assumption
}

/-- Helper proving `bound < arrivalTime / optArrivalTime` on a 2-ride stream when `V₁` is
accepted, `V₂` is time-incompatible with `V₁` yet feasible alone, and `bound < a₁ / a₂`. -/
private theorem onlineGreedyRun_pair_ratio_gt {I : Instance} {extraAccept : Ride → Prop}
    {V₁ V₂ : Ride} {bound : ℝ} (a₁ a₂ : ℝ)
    (hV₁ : V₁.IsValid I) (hV₂ : V₂.IsValid I)
    (hnotstop₁ : ¬ powerEnough I [] V₁.r)
    (htc₁ : V₁.o / I.v₀ ≤ V₁.t) (hpc₁ : 0 ≤ I.P₀ + V₁.t * I.α - V₁.o * I.β / I.v₀)
    (haa₁ : arrivalTime I [V₁] ≤ I.noRideArrivalTime)
    (hext₁ : extraAccept V₁)
    (hnotcompat₂ : ¬ timeCompat I V₁ V₂)
    (htc₂ : V₂.o / I.v₀ ≤ V₂.t) (hpc₂ : 0 ≤ I.P₀ + V₂.t * I.α - V₂.o * I.β / I.v₀)
    (ha₁ : arrivalTime I [V₁] = a₁) (ha₁_nn : 0 ≤ a₁)
    (ha₂ : arrivalTime I [V₂] ≤ a₂)
    (hgt : bound < a₁ / a₂) :
    bound < arrivalTime I (onlineGreedyRun I extraAccept [V₁, V₂]) / optArrivalTime I [V₁, V₂] := by
  have hstep₁ : stepCompat I I.P₀ I.originRide V₁ :=
    ⟨(timeCompat_origin_iff I hV₁.ho).mpr htc₁,
      by rw [powerCompat_iff, ptf_origin I V₁ hV₁.ho]; exact hpc₁⟩
  have halg_eq : onlineGreedyRun I extraAccept [V₁, V₂] = [V₁] :=
    onlineGreedyRun_pair_eq_singleton hnotstop₁ hV₁ hstep₁ haa₁ hext₁ hnotcompat₂
  have hV₂_feas : IsFeasible I [V₂] := (isFeasible_singleton_iff I V₂).mpr ⟨hV₂, htc₂, hpc₂⟩
  have hopt_le : optArrivalTime I [V₁, V₂] ≤ a₂ :=
    le_trans (optArrivalTime_le ⟨hV₂_feas, (List.Sublist.cons V₁ (List.Sublist.refl [V₂])).subperm⟩)
      ha₂
  have hopt_pos : 0 < optArrivalTime I [V₁, V₂] := optArrivalTime_pos I [V₁, V₂]
  rw [halg_eq, ha₁]
  have hdiv : a₁ / a₂ ≤ a₁ / optArrivalTime I [V₁, V₂] :=
    div_le_div_of_nonneg_left ha₁_nn hopt_pos hopt_le
  linarith

/-- Counterexample 1 to the unconditioned literal statement of Theorem 4 (`main.tex:340-348`):
with `P₀ = 0`, fixed `Δt = 0`, and varying truck speeds `v₁ = 1/10 < v₂ = 4/5 < v₀ = 1`
(so `v = min v_i = 1/10`), `MyopicHitching` achieves ratio `132/85 > 10/9 = a / (a - ⌈L_min⌉)`. -/
public theorem myopicHitching_theorem4_counterexample_heterogeneous :
    ∃ (I : Instance) (S : List Ride) (v : ℝ),
      I.P₀ = 0 ∧ 0 < v ∧ v < I.v₀ ∧
      FixedGapStream I 0 S ∧
      (∀ V ∈ S, v ≤ V.v ∧ V.v < I.v₀) ∧
      (∃ V ∈ S, V.v = v) ∧
      theorem4Bound I v < arrivalTime I (myopicHitching I S) / optArrivalTime I S := by
  let I : Instance := ⟨10, 1, 1, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  let V₁ : Ride := ⟨1 / 4, 1 / 4, 1 / 10, 1 / 5, 1 / 10⟩
  let V₂ : Ride := ⟨1 / 2, 1 / 2, 1 / 5, 10, 4 / 5⟩
  have hV₁ : V₁.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hV₂ : V₂.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hstream := fixedGapStream_pair 0 hV₁ hV₂ (by norm_num [V₁, V₂])
    (by rw [Ride.timeGap_eq]; norm_num [V₁]) (by rw [Ride.timeGap_eq]; norm_num [V₂])
  refine ⟨I, [V₁, V₂], 1 / 10, rfl, by norm_num, by norm_num [I], hstream, ?_,
    ⟨V₁, List.mem_cons_self, rfl⟩, ?_⟩
  · intro W hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl <;> norm_num [I, V₁, V₂]
  · have hbound : theorem4Bound I (1 / 10) = 10 / 9 := by
      have hLmin : I.minSavedLength (1 / 10) = 10 / 11 := by rw [minSavedLength_eq]; norm_num [I]
      have hceil : (⌈I.minSavedLength (1 / 10)⌉ : ℤ) = 1 := by
        rw [hLmin, Int.ceil_eq_iff]; norm_num
      simp only [theorem4Bound]
      rw [hceil, noRideArrivalTime_eq, moveUnitTime_eq]; norm_num [I]
    rw [hbound]
    exact onlineGreedyRun_pair_ratio_gt (99 / 5) (51 / 4) hV₁ hV₂
      (by simp only [powerEnough]; rw [minRechargeTime_eq, initFlyTime_eq]; norm_num [I, V₁])
      (by norm_num [I, V₁]) (by norm_num [I, V₁])
      (by rw [arrivalTime_singleton I hV₁.ho, noRideArrivalTime_eq]; norm_num [I, V₁])
      trivial (by rw [timeCompat_iff]; norm_num [I, V₁, V₂])
      (by norm_num [I, V₂]) (by norm_num [I, V₂])
      (by rw [arrivalTime_singleton I hV₁.ho]; norm_num [I, V₁]) (by norm_num)
      (by rw [arrivalTime_singleton I hV₂.ho]; norm_num [I, V₂]) (by norm_num)

/-- Counterexample 2 to the unconditioned literal statement of Theorem 4 (`main.tex:343`):
even with uniform velocity `v_i = v < v₀`, the printed denominator `(a - ⌈L_min⌉) * T_mu - P₀ / α`
can be strictly negative. -/
public theorem myopicHitching_theorem4_counterexample_nonpos_denom :
    ∃ (I : Instance) (v : ℝ), 0 < v ∧ v < I.v₀ ∧
      (I.a - ((⌈I.minSavedLength v⌉ : ℤ) : ℝ)) * I.moveUnitTime - I.P₀ / I.α < 0 := by
  let I : Instance := ⟨7 / 5, 1, 1, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  refine ⟨I, 9 / 10, by norm_num, by norm_num [I], ?_⟩
  have hLmin : I.minSavedLength (9 / 10) = 342 / 455 := by rw [minSavedLength_eq]; norm_num [I]
  have hceil : (⌈I.minSavedLength (9 / 10)⌉ : ℤ) = 1 := by rw [hLmin, Int.ceil_eq_iff]; norm_num
  rw [hceil, moveUnitTime_eq]
  norm_num [I]

/-! ### Algorithm 3 (`Δt`-`Adaptive`, `main.tex:350-361`) and Theorem 5 (`main.tex:363-370`) -/

/-- Default UAV position `l(u_time)` before any ride is taken (`main.tex:357-358, 602`):
flies at speed `v₀` for `u_time ∈ [0, l_f / v₀]`, then stops at `l_f` to recharge. -/
public noncomputable def defaultPos (I : Instance) (uTime : ℝ) : ℝ :=
  @ite _ (uTime ≤ I.initFlyTime) (Classical.propDecidable _) (I.v₀ * uTime) I.initFlyDist

/-- Condition (iii) (`conditional-start`, `main.tex:354-361`):
`o_i ≥ Δt * v₀ / 2 + l(r_i)` for `r_i ∈ [0, l_f / v₀]`, and `o_i ≥ l_f + Δt * v₀ / 2` for
`r_i > l_f / v₀`. -/
public def conditionalStart (I : Instance) (Δt : ℝ) (V : Ride) : Prop :=
  defaultPos I V.r + Δt * I.v₀ / 2 ≤ V.o

/-- `Δt`-`Adaptive` algorithm (`main.tex:350-361`): identical to `MyopicHitching` except it
conjoins the `conditional-start` condition `conditionalStart I Δt V` on acceptance. -/
public noncomputable def adaptiveHitching (I : Instance) (Δt : ℝ) (S : List Ride) : List Ride :=
  onlineGreedyRun I (conditionalStart I Δt) S

/-- `Δt`-`Adaptive` always produces a feasible selection from `S`. -/
public theorem adaptiveHitching_isFeasibleFor (I : Instance) (Δt : ℝ) (S : List Ride) :
    IsFeasibleFor I S (adaptiveHitching I Δt S) :=
  ⟨(onlineGreedyRun_invariants I _ S).1, (onlineGreedyRun_invariants I _ S).2.1.subperm⟩

/-- `Δt`-`Adaptive` always takes rides in strictly increasing order of start locations. -/
public theorem adaptiveHitching_strictlyIncreasing_origin (I : Instance) (Δt : ℝ) (S : List Ride) :
    (adaptiveHitching I Δt S).Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o) :=
  (onlineGreedyRun_invariants I _ S).2.2.1

/-- `Δt`-`Adaptive` never arrives later than `ξ(∅)`. -/
public theorem adaptiveHitching_arrivalTime_le_noRide (I : Instance) (Δt : ℝ) (S : List Ride) :
    arrivalTime I (adaptiveHitching I Δt S) ≤ I.noRideArrivalTime :=
  (onlineGreedyRun_invariants I _ S).2.2.2

/-- Causal prefix-extension property of `Δt`-`Adaptive`. -/
public theorem adaptiveHitching_prefix_extension (I : Instance) (Δt : ℝ) (S₁ S₂ : List Ride) :
    ∃ suf, suf.Sublist S₂ ∧
      adaptiveHitching I Δt (S₁ ++ S₂) = adaptiveHitching I Δt S₁ ++ suf :=
  onlineGreedyRun_append_exists_suffix I _ S₁ S₂

/-- Claimed competitive ratio upper bound of Theorem 5 (`\label{upperboundforalg3}`,
`main.tex:366`): `ξ(∅) / (Δt / 2 + (a - Len(Δt / 2)) / v₀ + Len(Δt / 2) / v)`. -/
public noncomputable def theorem5Bound (I : Instance) (v Δt : ℝ) : ℝ :=
  I.noRideArrivalTime /
    (Δt / 2 + (I.a - I.minSavedLengthAfter v (Δt / 2)) / I.v₀ +
      I.minSavedLengthAfter v (Δt / 2) / v)

private theorem conditionalStart_of_r_zero {I : Instance} {Δt : ℝ} {V : Ride}
    (hr : V.r = 0) (ho : Δt * I.v₀ / 2 ≤ V.o) : conditionalStart I Δt V := by
  simp only [conditionalStart, defaultPos, hr]
  have hle : (0 : ℝ) ≤ I.initFlyTime := I.initFlyTime_nonneg
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  linarith

private theorem adaptive_r0_pair_ratio_gt {I : Instance} {v Δt a₁ a₂ b : ℝ} {V₁ V₂ : Ride}
    (hV₁ : V₁.IsValid I) (hV₂ : V₂.IsValid I)
    (hr₁ : V₁.r = 0) (ho₁ : Δt * I.v₀ / 2 ≤ V₁.o)
    (htc₁ : V₁.o / I.v₀ ≤ V₁.t) (hpc₁ : 0 ≤ I.P₀ + V₁.t * I.α - V₁.o * I.β / I.v₀)
    (hnotcompat₂ : V₂.t < V₁.t + (V₁.d - V₁.o) / V₁.v + |V₂.o - V₁.d| / I.v₀)
    (htc₂ : V₂.o / I.v₀ ≤ V₂.t) (hpc₂ : 0 ≤ I.P₀ + V₂.t * I.α - V₂.o * I.β / I.v₀)
    (ha₁ : max ((V₁.o + (I.a - V₁.d)) * (I.β / (I.α * I.v₀)) - I.P₀ / I.α)
        (V₁.t + (V₁.d - V₁.o) / V₁.v + (I.a - V₁.d) / I.v₀) = a₁)
    (ha₁_le : a₁ ≤ I.noRideArrivalTime) (ha₁_nn : 0 ≤ a₁)
    (ha₂ : max ((V₂.o + (I.a - V₂.d)) * (I.β / (I.α * I.v₀)) - I.P₀ / I.α)
        (V₂.t + (V₂.d - V₂.o) / V₂.v + (I.a - V₂.d) / I.v₀) ≤ a₂)
    (hb : (I.β / I.α * (I.a / I.v₀) - I.P₀ / I.α) /
        (Δt / 2 + (I.a - max ((I.a * I.β - I.a * I.α - I.P₀ * I.v₀ - I.v₀ * (Δt / 2) * I.α) * v /
          (I.v₀ * I.α - v * I.α + v * I.β)) 0) / I.v₀ +
          max ((I.a * I.β - I.a * I.α - I.P₀ * I.v₀ - I.v₀ * (Δt / 2) * I.α) * v /
            (I.v₀ * I.α - v * I.α + v * I.β)) 0 / v) = b)
    (hgt : b < a₁ / a₂) :
    theorem5Bound I v Δt <
      arrivalTime I (adaptiveHitching I Δt [V₁, V₂]) / optArrivalTime I [V₁, V₂] := by
  have hnotstop₁ : ¬ powerEnough I [] V₁.r := by
    simp only [powerEnough, hr₁]
    linarith [I.minRechargeTime_pos, I.initFlyTime_nonneg]
  have ha₁' : arrivalTime I [V₁] = a₁ := by rw [arrivalTime_singleton I hV₁.ho]; exact ha₁
  have ha₂' : arrivalTime I [V₂] ≤ a₂ := by rw [arrivalTime_singleton I hV₂.ho]; exact ha₂
  have hb' : theorem5Bound I v Δt = b := by
    simp only [theorem5Bound]
    rw [noRideArrivalTime_eq, minSavedLengthAfter_eq]
    exact hb
  rw [hb']
  exact onlineGreedyRun_pair_ratio_gt a₁ a₂ hV₁ hV₂ hnotstop₁ htc₁ hpc₁
    (ha₁'.symm ▸ ha₁_le) (conditionalStart_of_r_zero hr₁ ho₁)
    (by rw [timeCompat_iff]; linarith) htc₂ hpc₂ ha₁' ha₁_nn ha₂' hgt

/-! #### Refutation of Theorem 5 (`\label{ratioforalgorithm3}`, `main.tex:363-368`, Case 2) -/

/-- Main refutation of Theorem 5 (`\label{ratioforalgorithm3}`, `main.tex:363-368`):
even under ALL standing assumptions PLUS uniform truck velocity `v_i = v < v₀`, PLUS `2α < β`
(`β = 3α`), PLUS Appendix E Case 1 (`Δt / 2 > l_f / v₀`) with `0 < Δt < T_ra + T_f0`,
`Δt`-`Adaptive` strictly violates Theorem 5's claimed competitive-ratio bound
(`259.97 / 155.01 > 260 / 158.75`). -/
public theorem adaptive_theorem5_refuted :
    ∃ (I : Instance) (v Δt : ℝ) (S : List Ride),
      0 < v ∧ v < I.v₀ ∧
      2 * I.α < I.β ∧
      0 < Δt ∧ Δt < I.minRechargeTime + I.initFlyTime ∧
      I.initFlyTime < Δt / 2 ∧
      FixedGapStream I Δt S ∧
      (∀ V ∈ S, V.v = v) ∧
      theorem5Bound I v Δt < arrivalTime I (adaptiveHitching I Δt S) / optArrivalTime I S := by
  let I : Instance := ⟨100, 1, 1, 3, 40, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  let V₁ : Ride := ⟨0, 50, 26, 26 + 1 / 100, 1 / 2⟩
  let V₂ : Ride := ⟨1 / 100, 50 + 1 / 100, 30, 65, 1 / 2⟩
  have hV₁ : V₁.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hV₂ : V₂.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  refine ⟨I, 1 / 2, 50, [V₁, V₂], by norm_num, by norm_num [I], by norm_num [I], by norm_num,
    by rw [minRechargeTime_eq, initFlyTime_eq]; norm_num [I],
    by rw [initFlyTime_eq]; norm_num [I],
    fixedGapStream_pair 50 hV₁ hV₂ (by norm_num [V₁, V₂])
      (by rw [Ride.timeGap_eq]; norm_num [V₁]) (by rw [Ride.timeGap_eq]; norm_num [V₂]),
    fun W hW ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
                  rcases hW with rfl | rfl <;> rfl,
    adaptive_r0_pair_ratio_gt (a₁ := 25997 / 100) (a₂ := 15501 / 100) (b := 1040 / 635)
      hV₁ hV₂ rfl (by norm_num [I, V₁]) (by norm_num [I, V₁]) (by norm_num [I, V₁])
      (by norm_num [I, V₁, V₂]) (by norm_num [I, V₂]) (by norm_num [I, V₂])
      (by norm_num [I, V₁]) (by rw [noRideArrivalTime_eq]; norm_num [I]) (by norm_num)
      (by norm_num [I, V₂]) (by norm_num [I]) (by norm_num)⟩

/-- Second refutation of Theorem 5 (Appendix E Case 2: `Δt / 2 ≤ T_f0`):
with `a = 100, v₀ = 1, α = 1, β = 4, P₀ = 60, v = 1/2, Δt = 10`, `Δt`-`Adaptive` achieves ratio
`8499 / 3700 > 85 / 38 = theorem5Bound`, matching `MyopicHitching` because OPT pays zero waiting
time. -/
public theorem adaptive_theorem5_refuted_small_gap :
    ∃ (I : Instance) (v Δt : ℝ) (S : List Ride),
      0 < v ∧ v < I.v₀ ∧
      2 * I.α < I.β ∧
      0 < Δt ∧ Δt / 2 ≤ I.initFlyTime ∧
      FixedGapStream I Δt S ∧
      (∀ V ∈ S, V.v = v) ∧
      theorem5Bound I v Δt < arrivalTime I (adaptiveHitching I Δt S) / optArrivalTime I S := by
  let I : Instance := ⟨100, 1, 1, 4, 60, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  let V₁ : Ride := ⟨0, 10, 6, 6 + 1 / 100, 1 / 2⟩
  let V₂ : Ride := ⟨1 / 100, 10 + 1 / 100, 10 + 1 / 100, 58 + 1 / 100, 1 / 2⟩
  have hV₁ : V₁.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hV₂ : V₂.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  refine ⟨I, 1 / 2, 10, [V₁, V₂], by norm_num, by norm_num [I], by norm_num [I], by norm_num,
    by rw [initFlyTime_eq]; norm_num [I],
    fixedGapStream_pair 10 hV₁ hV₂ (by norm_num [V₁, V₂])
      (by rw [Ride.timeGap_eq]; norm_num [V₁]) (by rw [Ride.timeGap_eq]; norm_num [V₂]),
    fun W hW ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
                  rcases hW with rfl | rfl <;> rfl,
    adaptive_r0_pair_ratio_gt (a₁ := 33996 / 100) (a₂ := 148) (b := 85 / 38)
      hV₁ hV₂ rfl (by norm_num [I, V₁]) (by norm_num [I, V₁]) (by norm_num [I, V₁])
      (by norm_num [I, V₁, V₂]) (by norm_num [I, V₂]) (by norm_num [I, V₂])
      (by norm_num [I, V₁]) (by rw [noRideArrivalTime_eq]; norm_num [I]) (by norm_num)
      (by norm_num [I, V₂]) (by norm_num [I]) (by norm_num)⟩

/-- Third refutation of Theorem 5 (`P₀ = 0`, uniform velocity `v_i = v < v₀`, `α < β < 2α`):
Theorem 5 also fails at `P₀ = 0` when the unstated condition `β ≥ 2α` of Appendix E is not
assumed (`149.985 / 129.01 > 25 / 22`). -/
public theorem adaptive_theorem5_refuted_zero_power :
    ∃ (I : Instance) (v Δt : ℝ) (S : List Ride),
      I.P₀ = 0 ∧ 0 < v ∧ v < I.v₀ ∧
      0 < Δt ∧ Δt < I.minRechargeTime + I.initFlyTime ∧
      FixedGapStream I Δt S ∧
      (∀ V ∈ S, V.v = v) ∧
      theorem5Bound I v Δt < arrivalTime I (adaptiveHitching I Δt S) / optArrivalTime I S := by
  let I : Instance := ⟨100, 1, 1, 3 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  let V₁ : Ride := ⟨0, 40, 21, 21 + 1 / 100, 1 / 2⟩
  let V₂ : Ride := ⟨1 / 100, 40 + 1 / 100, 26, 41, 1 / 2⟩
  have hV₁ : V₁.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hV₂ : V₂.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  refine ⟨I, 1 / 2, 40, [V₁, V₂], rfl, by norm_num, by norm_num [I], by norm_num,
    by rw [minRechargeTime_eq, initFlyTime_eq]; norm_num [I],
    fixedGapStream_pair 40 hV₁ hV₂ (by norm_num [V₁, V₂])
      (by rw [Ride.timeGap_eq]; norm_num [V₁]) (by rw [Ride.timeGap_eq]; norm_num [V₂]),
    fun W hW ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
                  rcases hW with rfl | rfl <;> rfl,
    adaptive_r0_pair_ratio_gt (a₁ := 29997 / 200) (a₂ := 12901 / 100) (b := 25 / 22)
      hV₁ hV₂ rfl (by norm_num [I, V₁]) (by norm_num [I, V₁]) (by norm_num [I, V₁])
      (by norm_num [I, V₁, V₂]) (by norm_num [I, V₂]) (by norm_num [I, V₂])
      (by norm_num [I, V₁]) (by rw [noRideArrivalTime_eq]; norm_num [I]) (by norm_num)
      (by norm_num [I, V₂]) (by norm_num [I]) (by norm_num)⟩

/-- Fourth refutation of Theorem 5 (`P₀ = 0`, `β = 2α`, heterogeneous speeds `v₁ < v₂ < v₀`):
illustrates the reversed inequality in Appendix E (`main.tex:544`) when `v = min v_i < v_2`. -/
public theorem adaptive_theorem5_refuted_heterogeneous :
    ∃ (I : Instance) (v Δt : ℝ) (S : List Ride),
      I.P₀ = 0 ∧ I.β = 2 * I.α ∧ 0 < v ∧ v < I.v₀ ∧
      0 < Δt ∧ Δt < I.minRechargeTime + I.initFlyTime ∧
      FixedGapStream I Δt S ∧
      (∀ V ∈ S, v ≤ V.v ∧ V.v < I.v₀) ∧
      (∃ V ∈ S, V.v = v) ∧
      theorem5Bound I v Δt < arrivalTime I (adaptiveHitching I Δt S) / optArrivalTime I S := by
  let I : Instance := ⟨100, 1, 1, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  let V₁ : Ride := ⟨0, 80, 40, 40 + 1 / 10, 1 / 10⟩
  let V₂ : Ride := ⟨1 / 2, 80 + 1 / 2, 40 + 1 / 4, 100, 4 / 5⟩
  have hV₁ : V₁.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hV₂ : V₂.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  refine ⟨I, 1 / 10, 80, [V₁, V₂], rfl, by norm_num [I], by norm_num, by norm_num [I],
    by norm_num, by rw [minRechargeTime_eq, initFlyTime_eq]; norm_num [I],
    fixedGapStream_pair 80 hV₁ hV₂ (by norm_num [V₁, V₂])
      (by rw [Ride.timeGap_eq]; norm_num [V₁]) (by rw [Ride.timeGap_eq]; norm_num [V₂]),
    fun W hW ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
                  rcases hW with rfl | rfl <;> norm_num [I, V₁, V₂],
    ⟨V₁, List.mem_cons_self, rfl⟩,
    adaptive_r0_pair_ratio_gt (a₁ := 999 / 5) (a₂ := 2483 / 16) (b := 55 / 52)
      hV₁ hV₂ rfl (by norm_num [I, V₁]) (by norm_num [I, V₁]) (by norm_num [I, V₁])
      (by norm_num [I, V₁, V₂]) (by norm_num [I, V₂]) (by norm_num [I, V₂])
      (by norm_num [I, V₁]) (by rw [noRideArrivalTime_eq]; norm_num [I]) (by norm_num)
      (by norm_num [I, V₂]) (by norm_num [I]) (by norm_num)⟩

/-! #### Exact Positive Characterization for `Δt`-`Adaptive` -/

/-- Exact unavoidable waiting time before the first ride of any nonempty feasible fixed-`Δt`
sequence: `T_min(Δt) = max ((1 - α / β) * (Δt - T_f0)) 0`. -/
public noncomputable def minForcedWait (I : Instance) (Δt : ℝ) : ℝ :=
  max ((1 - I.α / I.β) * (Δt - I.initFlyTime)) 0

/-- Any nonempty feasible sequence starting with a ride `V` of time gap `Δt` must incur total
waiting time at least `minForcedWait I Δt`. -/
public theorem totalWaitTime_ge_minForcedWait {I : Instance} {V : Ride} {rest : List Ride}
    {Δt : ℝ} (hU : IsFeasible I (V :: rest)) (hgap : V.timeGap = Δt) :
    minForcedWait I Δt ≤ totalWaitTime I (V :: rest) := by
  simp only [minForcedWait, max_le_iff]
  refine ⟨?_, totalWaitTime_nonneg hU⟩
  -- First show `V.t - V.o / v₀ ≤ totalWaitTime I (V :: rest)`.
  have hfirst_wait : V.t - V.o / I.v₀ ≤ totalWaitTime I (V :: rest) := by
    have haux := (isFeasible_iff_aux I (V :: rest)).mp hU
    rcases (isFeasibleAux_cons_iff I I.originRide I.P₀ V rest).mp haux with ⟨hV, _, hrest⟩
    have hsuf : ∀ (p : Ride) (Q : ℝ) (L : List Ride), IsFeasibleAux I p Q L →
        p.endTime + prefixFlyDistAux p L / I.v₀ + totalRideTime L ≤ (L.getLastD p).endTime := by
      intro p Q L hL
      induction L generalizing p Q with
      | nil => simp [prefixFlyDistAux_nil]
      | cons X xs ih =>
        rcases (isFeasibleAux_cons_iff I p Q X xs).mp hL with ⟨hX, hst, hxs⟩
        have hrec := ih X (ptf I Q p X) hxs
        have hget : (X :: xs).getLastD p = xs.getLastD X := by
          cases xs <;> simp [List.getLastD]
        rw [hget, prefixFlyDistAux_cons, add_div, totalRideTime_cons]
        have htc := (timeCompat_iff I p X).mp hst.time
        have hstep : p.endTime + |X.o - p.d| / I.v₀ + X.duration ≤ X.endTime := by
          rw [Ride.endTime_eq, Ride.endTime_eq, Ride.duration_eq]
          linarith
        linarith
    have hrec := hsuf V (ptf I I.P₀ I.originRide V) rest hrest
    have hlast_eq : lastRide I (V :: rest) = rest.getLastD V := by
      rw [lastRide_eq_getLastD]
      cases rest <;> simp [List.getLastD]
    have hpf_eq : prefixFlyDist I (V :: rest) = V.o + prefixFlyDistAux V rest := by
      have h1 : V :: rest = [V] ++ rest := rfl
      rw [h1, prefixFlyDist_append, lastRide_singleton]
      have hpf1 : prefixFlyDist I [V] = V.o := by
        have h2 : [V] = [] ++ [V] := rfl
        rw [h2, prefixFlyDist_append_singleton, prefixFlyDist_nil, lastRide_nil,
          Instance.originRide_d, sub_zero, zero_add, abs_of_nonneg hV.ho]
      rw [hpf1]
    have hmax : (lastRide I (V :: rest)).endTime + (I.a - (lastRide I (V :: rest)).d) / I.v₀ ≤
        arrivalTime I (V :: rest) := by
      rw [arrivalTime_eq_max]
      exact le_max_right _ _
    have hdecomp := arrivalTime_eq_wait_add_ride_add_fly I (V :: rest)
    rw [flyingDist_eq, hpf_eq, hlast_eq, totalRideTime_cons, add_div, add_div] at hdecomp
    rw [hlast_eq] at hmax
    have hVend : V.endTime = V.t + V.duration := by
      rw [Ride.endTime_eq, Ride.duration_eq]
    linarith
  -- Second, use power compatibility at `V`: `0 ≤ P₀ + V.t * α - V.o * β / v₀`.
  have h1feas : IsFeasible I [V] := isFeasible_take hU 1
  rcases (isFeasible_singleton_iff I V).mp h1feas with ⟨hV, _, hpow⟩
  have hVt_ge : Δt ≤ V.t := by
    rw [Ride.timeGap_eq] at hgap
    linarith [hV.hr]
  have hβpos : 0 < I.β := I.hβ
  have hβne : I.β ≠ 0 := ne_of_gt hβpos
  have hβαne : I.β - I.α ≠ 0 := ne_of_gt I.β_sub_α_pos
  have hstep1 : (1 - I.α / I.β) * (V.t - I.initFlyTime) ≤ V.t - V.o / I.v₀ := by
    rw [initFlyTime_eq I]
    have hmul : (V.t - V.o / I.v₀ - (1 - I.α / I.β) * (V.t - I.P₀ / (I.β - I.α))) * I.β =
        I.P₀ + V.t * I.α - V.o * I.β / I.v₀ := by
      have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
      field_simp [hβne, hβαne, hv₀]
      ring
    have hnn : 0 ≤ (V.t - V.o / I.v₀ - (1 - I.α / I.β) * (V.t - I.P₀ / (I.β - I.α))) * I.β := by
      linarith
    have := nonneg_of_mul_nonneg_left hnn hβpos
    linarith
  have hcoef : 0 ≤ 1 - I.α / I.β := by
    have : I.α / I.β < 1 := (div_lt_one hβpos).mpr I.hαβ
    linarith
  have hstep2 : (1 - I.α / I.β) * (Δt - I.initFlyTime) ≤
      (1 - I.α / I.β) * (V.t - I.initFlyTime) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef
  linarith

/-- Helper: whenever `0 ≤ T ≤ T_ra`, `T + (a - Len(T)) / v₀ + Len(T) / v ≤ ξ(∅)`. -/
private theorem adaptiveDenom_le_noRide (I : Instance) {v T : ℝ}
    (hv : 0 < v) (hT_le : T ≤ I.minRechargeTime) :
    T + (I.a - I.minSavedLengthAfter v T) / I.v₀ + I.minSavedLengthAfter v T / v ≤
      I.noRideArrivalTime := by
  by_cases hpos : 0 < I.minSavedLengthAfter v T
  · rw [← I.minSavedLengthAfter_arrival_eq hv hpos, I.noRideArrivalTime_eq_mul]
    have hmul : (I.a - I.minSavedLengthAfter v T) * I.moveUnitTime ≤ I.a * I.moveUnitTime :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt I.moveUnitTime_pos)
    linarith
  · push Not at hpos
    have h0 : I.minSavedLengthAfter v T = 0 :=
      le_antisymm hpos (I.minSavedLengthAfter_nonneg v T)
    rw [h0, sub_zero, zero_div, add_zero]
    rw [I.minRechargeTime_eq_sub] at hT_le
    linarith

/-- Sharp positive competitive-ratio theorem for `Δt`-`Adaptive`:
under `v_i ≤ v < v₀` and `0 ≤ Δt ≤ T_ra + T_f0`, `Δt`-`Adaptive` achieves competitive ratio at
most `ξ(∅) / (T_min + (a - Len(T_min)) / v₀ + Len(T_min) / v)` where
`T_min = max ((1 - α / β) * (Δt - T_f0)) 0`. -/
public theorem adaptive_competitiveRatio_sharp (I : Instance) {v Δt : ℝ}
    (hv : 0 < v) (hv_lt : v < I.v₀)
    (hΔt_le : Δt ≤ I.minRechargeTime + I.initFlyTime)
    {S : List Ride} (hS : FixedGapStream I Δt S) (hvel : ∀ V ∈ S, V.v ≤ v) :
    arrivalTime I (adaptiveHitching I Δt S) / optArrivalTime I S ≤
      I.noRideArrivalTime /
        (minForcedWait I Δt + (I.a - I.minSavedLengthAfter v (minForcedWait I Δt)) / I.v₀ +
          I.minSavedLengthAfter v (minForcedWait I Δt) / v) := by
  set T := minForcedWait I Δt
  have hT_nn : 0 ≤ T := le_max_right _ _
  have hT_le_Tra : T ≤ I.minRechargeTime := by
    simp only [T, minForcedWait, max_le_iff]
    refine ⟨?_, le_of_lt I.minRechargeTime_pos⟩
    have hcoef1 : 0 ≤ 1 - I.α / I.β := by
      have : I.α / I.β < 1 := (div_lt_one I.hβ).mpr I.hαβ
      linarith
    have hcoef2 : 1 - I.α / I.β ≤ 1 := by
      have : 0 < I.α / I.β := div_pos I.hα I.hβ
      linarith
    have h1 : (1 - I.α / I.β) * (Δt - I.initFlyTime) ≤ (1 - I.α / I.β) * I.minRechargeTime :=
      mul_le_mul_of_nonneg_left (by linarith) hcoef1
    have h2 : (1 - I.α / I.β) * I.minRechargeTime ≤ 1 * I.minRechargeTime :=
      mul_le_mul_of_nonneg_right hcoef2 (le_of_lt I.minRechargeTime_pos)
    linarith
  have hdenom_pos : 0 < T + (I.a - I.minSavedLengthAfter v T) / I.v₀ +
      I.minSavedLengthAfter v T / v := adaptiveDenom_pos I hv hT_nn
  have halg_le : arrivalTime I (adaptiveHitching I Δt S) ≤ I.noRideArrivalTime :=
    adaptiveHitching_arrivalTime_le_noRide I Δt S
  have hopt_pos : 0 < optArrivalTime I S := optArrivalTime_pos I S
  cases hopt : optimalHitching I S with
  | nil =>
    have hopt_eq : optArrivalTime I S = I.noRideArrivalTime := by
      rw [optArrivalTime_eq, hopt, arrivalTime_nil]
    have hratio_le_one : arrivalTime I (adaptiveHitching I Δt S) / optArrivalTime I S ≤ 1 := by
      rw [hopt_eq]
      exact (div_le_one I.noRideArrivalTime_pos).mpr halg_le
    have hone_le_rhs : 1 ≤ I.noRideArrivalTime /
        (T + (I.a - I.minSavedLengthAfter v T) / I.v₀ + I.minSavedLengthAfter v T / v) :=
      (one_le_div hdenom_pos).mpr (adaptiveDenom_le_noRide I hv hT_le_Tra)
    exact le_trans hratio_le_one hone_le_rhs
  | cons V rest =>
    have hopt_feas := optimalHitching_isFeasibleFor I S
    have hfeas : IsFeasible I (V :: rest) := hopt ▸ hopt_feas.feasible
    have hVmem : V ∈ S := hopt_feas.subperm.subset (hopt ▸ List.mem_cons_self)
    have hwait : T ≤ totalWaitTime I (V :: rest) :=
      totalWaitTime_ge_minForcedWait hfeas (hS.gap_eq V hVmem)
    have hopt_vel : ∀ W ∈ V :: rest, W.v ≤ v :=
      fun W hW ↦ hvel W (hopt_feas.subperm.subset (hopt ▸ hW))
    have hopt_ge : T + (I.a - I.minSavedLengthAfter v T) / I.v₀ +
        I.minSavedLengthAfter v T / v ≤ optArrivalTime I S := by
      rw [optArrivalTime_eq, hopt]
      exact arrivalTime_ge_of_wait_ge hfeas hv hv_lt hopt_vel hwait
    calc arrivalTime I (adaptiveHitching I Δt S) / optArrivalTime I S
        ≤ I.noRideArrivalTime / optArrivalTime I S :=
          div_le_div_of_nonneg_right halg_le (le_of_lt hopt_pos)
      _ ≤ I.noRideArrivalTime /
            (T + (I.a - I.minSavedLengthAfter v T) / I.v₀ + I.minSavedLengthAfter v T / v) :=
          div_le_div_of_nonneg_left (le_of_lt I.noRideArrivalTime_pos) hdenom_pos hopt_ge

/-- Exact regime where Theorem 5's formula holds: when `v_i ≤ v < v₀`, `0 ≤ Δt ≤ T_ra + T_f0`,
and `2 * P₀ ≤ (β - 2 * α) * Δt` (in particular whenever `P₀ = 0` and `2 * α ≤ β`),
`Δt`-`Adaptive` achieves `theorem5Bound I v Δt`. -/
public theorem adaptive_competitiveRatio_of_large_gap (I : Instance) {v Δt : ℝ}
    (hv : 0 < v) (hv_lt : v < I.v₀) (hΔt_nn : 0 ≤ Δt)
    (hΔt_le : Δt ≤ I.minRechargeTime + I.initFlyTime)
    (hgap_cond : 2 * I.P₀ ≤ (I.β - 2 * I.α) * Δt)
    {S : List Ride} (hS : FixedGapStream I Δt S) (hvel : ∀ V ∈ S, V.v ≤ v) :
    arrivalTime I (adaptiveHitching I Δt S) / optArrivalTime I S ≤ theorem5Bound I v Δt := by
  have hhalf_le : Δt / 2 ≤ minForcedWait I Δt := by
    simp only [minForcedWait]
    refine le_trans ?_ (le_max_left _ _)
    rw [initFlyTime_eq I]
    have hβpos : 0 < I.β := I.hβ
    have hβne : I.β ≠ 0 := ne_of_gt hβpos
    have hβαne : I.β - I.α ≠ 0 := ne_of_gt I.β_sub_α_pos
    have hident : ((1 - I.α / I.β) * (Δt - I.P₀ / (I.β - I.α)) - Δt / 2) * (2 * I.β) =
        (I.β - 2 * I.α) * Δt - 2 * I.P₀ := by
      field_simp [hβne, hβαne]
      ring
    have hnn : 0 ≤ ((1 - I.α / I.β) * (Δt - I.P₀ / (I.β - I.α)) - Δt / 2) * (2 * I.β) := by
      linarith
    have := nonneg_of_mul_nonneg_left hnn (by linarith)
    linarith
  have hdenom_pos : 0 < Δt / 2 + (I.a - I.minSavedLengthAfter v (Δt / 2)) / I.v₀ +
      I.minSavedLengthAfter v (Δt / 2) / v := adaptiveDenom_pos I hv (by linarith)
  have hT_le_Tra : Δt / 2 ≤ I.minRechargeTime := by
    have h1 : (1 - I.α / I.β) * (Δt - I.initFlyTime) ≤ I.minRechargeTime := by
      have hc1 : 0 ≤ 1 - I.α / I.β := by
        have : I.α / I.β < 1 := (div_lt_one I.hβ).mpr I.hαβ; linarith
      have hc2 : 1 - I.α / I.β ≤ 1 := by
        have : 0 < I.α / I.β := div_pos I.hα I.hβ; linarith
      have ha := mul_le_mul_of_nonneg_left (show Δt - I.initFlyTime ≤ I.minRechargeTime by linarith)
        hc1
      have hb := mul_le_mul_of_nonneg_right hc2 (le_of_lt I.minRechargeTime_pos)
      linarith
    have hT_le : minForcedWait I Δt ≤ I.minRechargeTime := by
      simp only [minForcedWait, max_le_iff]
      exact ⟨h1, le_of_lt I.minRechargeTime_pos⟩
    linarith
  have halg_le : arrivalTime I (adaptiveHitching I Δt S) ≤ I.noRideArrivalTime :=
    adaptiveHitching_arrivalTime_le_noRide I Δt S
  have hopt_pos : 0 < optArrivalTime I S := optArrivalTime_pos I S
  cases hopt : optimalHitching I S with
  | nil =>
    have hopt_eq : optArrivalTime I S = I.noRideArrivalTime := by
      rw [optArrivalTime_eq, hopt, arrivalTime_nil]
    have hratio_le_one : arrivalTime I (adaptiveHitching I Δt S) / optArrivalTime I S ≤ 1 := by
      rw [hopt_eq]
      exact (div_le_one I.noRideArrivalTime_pos).mpr halg_le
    have hone_le_rhs : 1 ≤ theorem5Bound I v Δt :=
      (one_le_div hdenom_pos).mpr (adaptiveDenom_le_noRide I hv hT_le_Tra)
    exact le_trans hratio_le_one hone_le_rhs
  | cons V rest =>
    have hopt_feas := optimalHitching_isFeasibleFor I S
    have hfeas : IsFeasible I (V :: rest) := hopt ▸ hopt_feas.feasible
    have hVmem : V ∈ S := hopt_feas.subperm.subset (hopt ▸ List.mem_cons_self)
    have hwait : Δt / 2 ≤ totalWaitTime I (V :: rest) :=
      le_trans hhalf_le (totalWaitTime_ge_minForcedWait hfeas (hS.gap_eq V hVmem))
    have hopt_vel : ∀ W ∈ V :: rest, W.v ≤ v :=
      fun W hW ↦ hvel W (hopt_feas.subperm.subset (hopt ▸ hW))
    have hopt_ge : Δt / 2 + (I.a - I.minSavedLengthAfter v (Δt / 2)) / I.v₀ +
        I.minSavedLengthAfter v (Δt / 2) / v ≤ optArrivalTime I S := by
      rw [optArrivalTime_eq, hopt]
      exact arrivalTime_ge_of_wait_ge hfeas hv hv_lt hopt_vel hwait
    simp only [theorem5Bound]
    calc arrivalTime I (adaptiveHitching I Δt S) / optArrivalTime I S
        ≤ I.noRideArrivalTime / optArrivalTime I S :=
          div_le_div_of_nonneg_right halg_le (le_of_lt hopt_pos)
      _ ≤ I.noRideArrivalTime /
            (Δt / 2 + (I.a - I.minSavedLengthAfter v (Δt / 2)) / I.v₀ +
              I.minSavedLengthAfter v (Δt / 2) / v) :=
          div_le_div_of_nonneg_left (le_of_lt I.noRideArrivalTime_pos) hdenom_pos hopt_ge

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

/-- Concrete intended-domain witness inhabiting all standing hypotheses (`P₀ > 0`, `0 < v < v₀`,
`0 < α < β`, `0 < Δt < T_ra + T_f0`, `2 P₀ ≤ (β - 2α) Δt`) with two non-overlapping rides whose
sequential execution strictly outperforms both `[]` and each single ride individually. -/
public theorem nontrivial_joint_witness :
    ∃ (I : Instance) (v Δt : ℝ) (V₁ V₂ : Ride),
      0 < I.P₀ ∧ 0 < v ∧ v < I.v₀ ∧
      0 < Δt ∧ Δt < I.minRechargeTime + I.initFlyTime ∧
      2 * I.P₀ ≤ (I.β - 2 * I.α) * Δt ∧
      FixedGapStream I Δt [V₁, V₂] ∧
      V₁.v = v ∧ V₂.v = v ∧
      V₁.o < V₂.o ∧
      IsFeasible I [V₁, V₂] ∧
      arrivalTime I [V₁, V₂] < arrivalTime I [V₁] ∧
      arrivalTime I [V₁, V₂] < arrivalTime I [V₂] ∧
      arrivalTime I [V₁, V₂] < I.noRideArrivalTime := by
  let I : Instance := ⟨100, 1, 1, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  let V₁ : Ride := ⟨20, 40, 10, 30, 1 / 2⟩
  let V₂ : Ride := ⟨100, 120, 40, 60, 1 / 2⟩
  have hV₁ : V₁.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hV₂ : V₂.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hstream := fixedGapStream_pair 20 hV₁ hV₂ (by norm_num [V₁, V₂])
    (by rw [Ride.timeGap_eq]; norm_num [V₁]) (by rw [Ride.timeGap_eq]; norm_num [V₂])
  have hfeas1 : IsFeasible I [V₁] := by
    rw [isFeasible_singleton_iff]
    exact ⟨hV₁, by norm_num [I, V₁], by norm_num [I, V₁]⟩
  have hfeas12 : IsFeasible I [V₁, V₂] := by
    have h : IsFeasible I ([V₁] ++ [V₂]) := by
      rw [isFeasible_append_singleton_iff]
      refine ⟨hfeas1, hV₂, ?_, ?_⟩
      · rw [timeCompat_iff, lastRide_singleton]; norm_num [I, V₁, V₂]
      · rw [powerCompat_iff, lastRide_singleton, powerAt_singleton I hV₁.ho, ptf_eq]
        norm_num [I, V₁, V₂]
    simpa using h
  refine ⟨I, 1 / 2, 20, V₁, V₂, by norm_num [I], by norm_num, by norm_num [I], by norm_num,
    ?_, by norm_num [I], hstream, rfl, rfl, by norm_num [V₁, V₂], hfeas12, ?_, ?_, ?_⟩
  · rw [minRechargeTime_eq, initFlyTime_eq]; norm_num [I]
  · rw [arrivalTime_pair I hV₁.ho, arrivalTime_singleton I hV₁.ho]
    norm_num [I, V₁, V₂]
  · rw [arrivalTime_pair I hV₁.ho, arrivalTime_singleton I hV₂.ho]
    norm_num [I, V₁, V₂]
  · rw [arrivalTime_pair I hV₁.ho, noRideArrivalTime_eq]
    norm_num [I, V₁, V₂]

end Papers.arxiv_2108_09606

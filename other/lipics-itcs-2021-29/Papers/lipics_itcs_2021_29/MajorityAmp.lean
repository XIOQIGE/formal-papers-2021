module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_29.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.Concentration

/-!
# Parallel Majority Amplification for Nonadaptive Oracle PPT Reductions

Given any `R : NonadaptiveOraclePPT α β encA encB` with a default query `defaultQ : α` and
polynomial query-count bound `qB`, running `T = 109` independent padded copies of `R` in parallel
and taking the majority vote yields a `NonadaptiveOraclePPT` whose two-sided error is at most
`1 / 64` for every oracle `O` under which `R` decides `L` with error at most `1 / 3`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators ENNReal

/-- Constant number of parallel repetitions yielding error at most `1 / 64` from `1 / 3`. -/
@[expose] def majorityReps : ℕ := 109

theorem majorityReps_eq : majorityReps = 109 := rfl

private theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).mpr ha)]

theorem sampleAnswers_append {α β : Type} (O : α → PMF β) (qs₁ qs₂ : List α) :
    sampleAnswers O (qs₁ ++ qs₂) =
      (sampleAnswers O qs₁).bind fun a₁ =>
        (sampleAnswers O qs₂).map fun a₂ => a₁ ++ a₂ := by
  induction qs₁ with
  | nil =>
    simp only [List.nil_append, sampleAnswers_nil, PMF.pure_bind]
    exact (PMF.map_id (sampleAnswers O qs₂)).symm
  | cons q qs ih =>
    simp only [List.cons_append, sampleAnswers_cons, ih, PMF.bind_bind, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]

theorem length_of_mem_support_sampleAnswers {α β : Type} (O : α → PMF β) (qs : List α)
    {ans : List β} (hans : ans ∈ (sampleAnswers O qs).support) :
    ans.length = qs.length := by
  induction qs generalizing ans with
  | nil =>
    simp only [sampleAnswers_nil, PMF.mem_support_pure_iff] at hans
    simp [hans]
  | cons q qs ih =>
    simp only [sampleAnswers_cons, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hans
    rcases hans with ⟨b, _, rest, hrest, rfl⟩
    simp [ih hrest]

theorem sampleAnswers_append_take {α β : Type} (O : α → PMF β) (qs pad : List α) :
    (sampleAnswers O (qs ++ pad)).map (fun ans => ans.take qs.length) = sampleAnswers O qs := by
  rw [sampleAnswers_append, PMF.map_bind]
  trans (sampleAnswers O qs).bind fun a₁ => PMF.pure a₁
  · refine bind_congr_support _ _ _ fun a₁ ha₁ => ?_
    have hlen : a₁.length = qs.length := length_of_mem_support_sampleAnswers O qs ha₁
    rw [PMF.map_comp]
    have hconst : ((fun ans : List β => ans.take qs.length) ∘ fun a₂ => a₁ ++ a₂) =
        Function.const _ a₁ := by
      funext a₂
      simp [List.take_left' hlen]
    rw [hconst, PMF.map_const]
  · exact PMF.bind_pure _

/-- Padded parallel query generator for `T` copies of `R`. -/
@[expose] def majorityQueryGen {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (R : NonadaptiveOraclePPT α β encA encB) (defaultQ : α) (qB : Polynomial ℕ) (T : ℕ)
    (p : List Bool × List Bool) : List α :=
  let c := R.coinPoly.eval p.1.length
  let M := qB.eval p.1.length
  (List.range T).flatMap fun t =>
    let qs := R.queryGen (p.1, (p.2.drop (t * c)).take c)
    qs ++ List.replicate (M - qs.length) defaultQ

theorem majorityQueryGen_eq {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (R : NonadaptiveOraclePPT α β encA encB) (defaultQ : α) (qB : Polynomial ℕ) (T : ℕ)
    (p : List Bool × List Bool) :
    majorityQueryGen R defaultQ qB T p =
      let c := R.coinPoly.eval p.1.length
      let M := qB.eval p.1.length
      (List.range T).flatMap fun t =>
        let qs := R.queryGen (p.1, (p.2.drop (t * c)).take c)
        qs ++ List.replicate (M - qs.length) defaultQ := rfl

/-- Vector of `T` parallel votes produced by `R` from padded answers. -/
@[expose] def majorityVotes {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (R : NonadaptiveOraclePPT α β encA encB) (qB : Polynomial ℕ) (T : ℕ)
    (p : (List Bool × List Bool) × List β) : List Bool :=
  let c := R.coinPoly.eval p.1.1.length
  let M := qB.eval p.1.1.length
  (List.range T).map fun t =>
    let rt := (p.1.2.drop (t * c)).take c
    let qs := R.queryGen (p.1.1, rt)
    R.combine ((p.1.1, rt), (p.2.drop (t * M)).take qs.length)

/-- Majority vote over the `T` parallel runs. -/
@[expose] def majorityCombine {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (R : NonadaptiveOraclePPT α β encA encB) (qB : Polynomial ℕ) (T : ℕ)
    (p : (List Bool × List Bool) × List β) : Bool :=
  decide (T < 2 * ((majorityVotes R qB T p).filter id).length)

private theorem length_majorityQueryGen {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (R : NonadaptiveOraclePPT α β encA encB) (defaultQ : α) (qB : Polynomial ℕ)
    (hqB : ∀ x r, r.length = R.coinPoly.eval x.length →
      (R.queryGen (x, r)).length ≤ qB.eval x.length)
    (T : ℕ) (x r : List Bool) (hr : r.length = T * R.coinPoly.eval x.length) :
    (majorityQueryGen R defaultQ qB T (x, r)).length = T * qB.eval x.length := by
  simp only [majorityQueryGen, List.length_flatMap]
  have hterm : ∀ t ∈ List.range T,
      ((R.queryGen (x, (r.drop (t * R.coinPoly.eval x.length)).take (R.coinPoly.eval x.length))) ++
        List.replicate (qB.eval x.length -
          (R.queryGen (x, (r.drop (t * R.coinPoly.eval x.length)).take
            (R.coinPoly.eval x.length))).length) defaultQ).length = qB.eval x.length := by
    intro t ht
    rw [List.mem_range] at ht
    have hrt : ((r.drop (t * R.coinPoly.eval x.length)).take (R.coinPoly.eval x.length)).length =
        R.coinPoly.eval x.length := by
      rw [List.length_take, List.length_drop, hr]
      have h1 : (t + 1) * R.coinPoly.eval x.length ≤ T * R.coinPoly.eval x.length :=
        Nat.mul_le_mul_right _ ht
      have h2 : (t + 1) * R.coinPoly.eval x.length =
          t * R.coinPoly.eval x.length + R.coinPoly.eval x.length := Nat.succ_mul _ _
      omega
    have hle := hqB x _ hrt
    simp only [List.length_append, List.length_replicate]
    omega
  rw [List.map_congr_left hterm]
  simp

private theorem slice_append_left {γ : Type} {a b : List γ} {i len : ℕ}
    (h : i + len ≤ a.length) :
    ((a ++ b).drop i).take len = (a.drop i).take len := by
  rw [List.drop_append]
  have h2 : len ≤ (a.drop i).length := by rw [List.length_drop]; omega
  rw [List.take_append_of_le_length h2]

private theorem eval_majorityVotes_eq_pi {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (R : NonadaptiveOraclePPT α β encA encB) (defaultQ : α) (qB : Polynomial ℕ)
    (hqB : ∀ x r, r.length = R.coinPoly.eval x.length →
      (R.queryGen (x, r)).length ≤ qB.eval x.length)
    (O : α → PMF β) (x : List Bool) (T : ℕ) :
    (BitString.uniformList (T * R.coinPoly.eval x.length)).bind (fun r =>
      (sampleAnswers O (majorityQueryGen R defaultQ qB T (x, r))).map (fun ans =>
        majorityVotes R qB T ((x, r), ans))) =
    (PMF.pi (fun _ : Fin T => R.eval O x)).map List.ofFn := by
  set c := R.coinPoly.eval x.length
  set M := qB.eval x.length
  induction T with
  | zero =>
    have hconstL : (fun _ : List β => ([] : List Bool)) = Function.const (List β) [] := rfl
    have hconstR : (List.ofFn : (Fin 0 → Bool) → List Bool) = Function.const _ [] := by
      funext _; simp
    simp only [Nat.zero_mul, majorityQueryGen, majorityVotes, List.range_zero, List.flatMap_nil,
      List.map_nil, sampleAnswers_nil, hconstL, hconstR, PMF.map_const, PMF.bind_const]
  | succ T ih =>
    have hmul : (T + 1) * c = T * c + c := Nat.succ_mul T c
    rw [hmul, BitString.uniformList_add]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hstep :
        (BitString.uniformList (T * c)).bind (fun rf =>
          (BitString.uniformList c).bind fun rl =>
            (sampleAnswers O (majorityQueryGen R defaultQ qB (T + 1) (x, rf ++ rl))).map fun ans =>
              majorityVotes R qB (T + 1) ((x, rf ++ rl), ans)) =
        ((BitString.uniformList (T * c)).bind fun rf =>
          (sampleAnswers O (majorityQueryGen R defaultQ qB T (x, rf))).map fun af =>
            majorityVotes R qB T ((x, rf), af)).bind fun vs =>
          (R.eval O x).map fun v => vs ++ [v] := by
      simp only [PMF.bind_bind]
      refine bind_congr_support _ _ _ fun rf hrf => ?_
      have hrfLen : rf.length = T * c := BitString.length_of_mem_support_uniformList hrf
      have hqFrontLen : (majorityQueryGen R defaultQ qB T (x, rf)).length = T * M :=
        length_majorityQueryGen R defaultQ qB hqB T x rf hrfLen
      rw [PMF.bind_map]
      simp only [Function.comp_def, NonadaptiveOraclePPT.eval_eq, PMF.map_bind, PMF.map_comp]
      rw [PMF.bind_comm (sampleAnswers O (majorityQueryGen R defaultQ qB T (x, rf)))]
      refine bind_congr_support _ _ _ fun rl hrl => ?_
      have hrlLen : rl.length = c := BitString.length_of_mem_support_uniformList hrl
      have hqSplit : majorityQueryGen R defaultQ qB (T + 1) (x, rf ++ rl) =
          majorityQueryGen R defaultQ qB T (x, rf) ++
            (R.queryGen (x, rl) ++ List.replicate (M - (R.queryGen (x, rl)).length) defaultQ) := by
        simp only [majorityQueryGen, List.range_succ, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        congr 1
        · refine List.flatMap_congr fun t ht => ?_
          rw [List.mem_range] at ht
          have hle : t * c + c ≤ rf.length := by
            rw [hrfLen]
            have h1 : (t + 1) * c ≤ T * c := Nat.mul_le_mul_right c ht
            have h2 : (t + 1) * c = t * c + c := Nat.succ_mul t c
            omega
          rw [slice_append_left hle]
        · have hlast : ((rf ++ rl).drop (T * c)).take c = rl := by
            rw [← hrfLen, List.drop_left, ← hrlLen, List.take_length]
          rw [hlast]
      rw [hqSplit, sampleAnswers_append, PMF.map_bind]
      refine bind_congr_support _ _ _ fun af haf => ?_
      have hafLen : af.length = T * M := by
        rw [length_of_mem_support_sampleAnswers O _ haf, hqFrontLen]
      rw [PMF.map_comp]
      have hvs_eq :
          ((fun ans : List β => majorityVotes R qB (T + 1) ((x, rf ++ rl), ans)) ∘
            fun al => af ++ al) =
          fun al => majorityVotes R qB T ((x, rf), af) ++
            [R.combine ((x, rl), al.take (R.queryGen (x, rl)).length)] := by
        funext al
        simp only [Function.comp_def, majorityVotes, List.range_succ, List.map_append,
          List.map_cons, List.map_nil]
        congr 1
        · refine List.map_congr_left fun t ht => ?_
          rw [List.mem_range] at ht
          have hleR : t * c + c ≤ rf.length := by
            rw [hrfLen]
            have h1 : (t + 1) * c ≤ T * c := Nat.mul_le_mul_right c ht
            have h2 : (t + 1) * c = t * c + c := Nat.succ_mul t c
            omega
          have hrt : ((rf.drop (t * c)).take c).length = c := by
            rw [List.length_take, List.length_drop, hrfLen]
            have h1 : (t + 1) * c ≤ T * c := Nat.mul_le_mul_right c ht
            have h2 : (t + 1) * c = t * c + c := Nat.succ_mul t c
            omega
          have hqle : (R.queryGen (x, (rf.drop (t * c)).take c)).length ≤ M := hqB x _ hrt
          have hleA : t * M + (R.queryGen (x, (rf.drop (t * c)).take c)).length ≤ af.length := by
            rw [hafLen]
            have h1 : (t + 1) * M ≤ T * M := Nat.mul_le_mul_right M ht
            have h2 : (t + 1) * M = t * M + M := Nat.succ_mul t M
            omega
          rw [slice_append_left hleR, slice_append_left hleA]
        · have hlastR : ((rf ++ rl).drop (T * c)).take c = rl := by
            rw [← hrfLen, List.drop_left, ← hrlLen, List.take_length]
          have hlastA : (af ++ al).drop (T * M) = al := by
            rw [← hafLen, List.drop_left]
          rw [hlastR, hlastA]
      rw [hvs_eq]
      have hmap :
          (sampleAnswers O (R.queryGen (x, rl) ++
            List.replicate (M - (R.queryGen (x, rl)).length) defaultQ)).map
            (fun al => majorityVotes R qB T ((x, rf), af) ++
              [R.combine ((x, rl), al.take (R.queryGen (x, rl)).length)]) =
          ((sampleAnswers O (R.queryGen (x, rl) ++
            List.replicate (M - (R.queryGen (x, rl)).length) defaultQ)).map
              (fun al => al.take (R.queryGen (x, rl)).length)).map
            (fun a => majorityVotes R qB T ((x, rf), af) ++ [R.combine ((x, rl), a)]) := by
        rw [PMF.map_comp]; rfl
      rw [hmap, sampleAnswers_append_take]
    have hstep' :
        (BitString.uniformList (T * c)).bind (fun rf =>
          (BitString.uniformList c).bind fun rl =>
            (sampleAnswers O (majorityQueryGen R defaultQ qB (T + 1) (x, rf ++ rl))).map fun ans =>
              majorityVotes R qB (T + 1) ((x, rf ++ rl), ans)) =
        (PMF.pi (fun _ : Fin T => R.eval O x)).bind fun f =>
          (R.eval O x).map fun v => List.ofFn f ++ [v] := by
      rw [hstep, ih, PMF.bind_map]
      rfl
    rw [hstep']
    have hsnoc :
        (PMF.pi (fun _ : Fin (T + 1) => R.eval O x)) =
          (PMF.pi (fun _ : Fin T => R.eval O x)).bind fun f =>
            (R.eval O x).map fun v => Fin.snoc f v := by
      ext g
      simp only [PMF.pi_apply, PMF.bind_apply, PMF.map_apply]
      rw [Fin.prod_univ_castSucc]
      have huniq : ∀ (f : Fin T → Bool) (v : Bool),
          (g = Fin.snoc f v) ↔ (f = Fin.init g ∧ v = g (Fin.last T)) := by
        intro f v
        constructor
        · rintro rfl
          exact ⟨by funext i; simp [Fin.init, Fin.snoc], by simp [Fin.snoc]⟩
        · rintro ⟨rfl, rfl⟩
          exact (Fin.snoc_init_self g).symm
      trans ∑' f : Fin T → Bool,
          (∏ i : Fin T, R.eval O x (f i)) *
            if f = Fin.init g then R.eval O x (g (Fin.last T)) else 0
      · rw [tsum_eq_single (Fin.init g)]
        · simp [Fin.init]
        · intro f hf; simp [hf]
      · refine tsum_congr fun f => ?_
        congr 1
        by_cases hf : f = Fin.init g
        · simp only [hf, ↓reduceIte]
          rw [tsum_eq_single (g (Fin.last T))]
          · simp
          · intro v hv; simp [huniq, hv]
        · simp only [hf, ↓reduceIte]
          symm
          refine (tsum_congr fun a => ?_).trans tsum_zero
          simp [huniq, hf]
    rw [hsnoc, PMF.map_bind]
    refine bind_congr_support _ _ _ fun f _ => ?_
    rw [PMF.map_comp]
    congr 1
    funext v
    change List.ofFn f ++ [v] = List.ofFn (Fin.snoc f v)
    rw [List.ofFn_succ']
    simp [Fin.snoc_castSucc, Fin.snoc_last]

private theorem queryGen_polyTime_majority {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool}
    (R : NonadaptiveOraclePPT α β encA encB) (defaultQ : α) (qB : Polynomial ℕ) (T : ℕ) :
    ComputableInPolyTime (majorityQueryGen R defaultQ qB T)
      (encPair encBits encBits) (encList encA) := by
  have hx := ComputableInPolyTime.fst encBits encBits
  have hr := ComputableInPolyTime.snd encBits encBits
  have hxlen := (ComputableInPolyTime.length encBool).comp hx
  have hc := (ComputableInPolyTime.unary_eval R.coinPoly).comp hxlen
  have hM := (ComputableInPolyTime.unary_eval qB).comp hxlen
  refine ComputableInPolyTime.flatMapConst (List.range T) fun t _ => ?_
  have htc := (ComputableInPolyTime.const t).unary_mul' hc
  have hrt := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hr htc) hc
  have hqs := R.queryGen_polyTime.comp (hx.prod hrt)
  have hqlen := (ComputableInPolyTime.length encA).comp hqs
  have hdiff := ComputableInPolyTime.unary_sub.comp (hM.prod hqlen)
  have hpad := ComputableInPolyTime.replicate (encA := encA) hdiff
    (ComputableInPolyTime.const defaultQ)
  exact (ComputableInPolyTime.listAppend encA).comp (hqs.prod hpad)

private theorem combine_polyTime_majority {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (R : NonadaptiveOraclePPT α β encA encB) (qB : Polynomial ℕ) (T : ℕ) :
    ComputableInPolyTime (majorityCombine R qB T)
      (encPair (encPair encBits encBits) (encList encB)) encBool := by
  let eIn := encPair (encPair encBits encBits) (encList encB)
  have hxr := ComputableInPolyTime.fst (encPair encBits encBits) (encList encB)
  have hans := ComputableInPolyTime.snd (encPair encBits encBits) (encList encB)
  have hx := hxr.fst'
  have hr := hxr.snd'
  have hxlen := (ComputableInPolyTime.length encBool).comp hx
  have hc := (ComputableInPolyTime.unary_eval R.coinPoly).comp hxlen
  have hM := (ComputableInPolyTime.unary_eval qB).comp hxlen
  have hvotes : ComputableInPolyTime (majorityVotes R qB T) eIn (encList encBool) := by
    refine ComputableInPolyTime.mapConst (List.range T) fun t _ => ?_
    have htc := (ComputableInPolyTime.const t).unary_mul' hc
    have hrt := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hr htc) hc
    have hqs := R.queryGen_polyTime.comp (hx.prod hrt)
    have hqlen := (ComputableInPolyTime.length encA).comp hqs
    have htM := (ComputableInPolyTime.const t).unary_mul' hM
    have hslice := ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listDropWithInput hans htM) hqlen
    exact R.combine_polyTime.comp ((hx.prod hrt).prod hslice)
  have hfilt := (ComputableInPolyTime.filter (encA := encBool) ComputableInPolyTime.id').comp hvotes
  have hcnt := (ComputableInPolyTime.length encBool).comp hfilt
  have h2cnt := (ComputableInPolyTime.const 2).unary_mul' hcnt
  exact ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const T) h2cnt

/-- Majority-amplified nonadaptive oracle PPT machine running `109` independent copies of `R`. -/
noncomputable def NonadaptiveOraclePPT.majorityAmp {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (R : NonadaptiveOraclePPT α β encA encB) (defaultQ : α)
    (qB : Polynomial ℕ) : NonadaptiveOraclePPT α β encA encB where
  coinPoly := Polynomial.C majorityReps * R.coinPoly
  queryGen := majorityQueryGen R defaultQ qB majorityReps
  combine := majorityCombine R qB majorityReps
  queryGen_polyTime := queryGen_polyTime_majority R defaultQ qB majorityReps
  combine_polyTime := combine_polyTime_majority R qB majorityReps

theorem NonadaptiveOraclePPT.majorityAmp_coinPoly {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (R : NonadaptiveOraclePPT α β encA encB) (defaultQ : α)
    (qB : Polynomial ℕ) :
    (R.majorityAmp defaultQ qB).coinPoly = Polynomial.C majorityReps * R.coinPoly := by rfl

theorem NonadaptiveOraclePPT.majorityAmp_queryGen {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (R : NonadaptiveOraclePPT α β encA encB) (defaultQ : α)
    (qB : Polynomial ℕ) :
    (R.majorityAmp defaultQ qB).queryGen = majorityQueryGen R defaultQ qB majorityReps := by rfl

theorem NonadaptiveOraclePPT.majorityAmp_combine {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (R : NonadaptiveOraclePPT α β encA encB) (defaultQ : α)
    (qB : Polynomial ℕ) :
    (R.majorityAmp defaultQ qB).combine = majorityCombine R qB majorityReps := by rfl

theorem NonadaptiveOraclePPT.majorityAmp_queryLen {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (R : NonadaptiveOraclePPT α β encA encB) (defaultQ : α)
    (qB : Polynomial ℕ)
    (hqB : ∀ x r, r.length = R.coinPoly.eval x.length →
      (R.queryGen (x, r)).length ≤ qB.eval x.length)
    (x r : List Bool) (hr : r.length = (R.majorityAmp defaultQ qB).coinPoly.eval x.length) :
    ((R.majorityAmp defaultQ qB).queryGen (x, r)).length = majorityReps * qB.eval x.length := by
  have hr' : r.length = majorityReps * R.coinPoly.eval x.length := by
    simpa [majorityAmp_coinPoly] using hr
  rw [majorityAmp_queryGen]
  exact length_majorityQueryGen R defaultQ qB hqB majorityReps x r hr'

private theorem exp_neg_majority_le :
    Real.exp (-2 * (majorityReps : ℝ) * (1 / 6 : ℝ) ^ 2) ≤ 1 / 64 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h6 : (64 : ℝ) ≤ Real.exp 6 := by
    have hpow : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    exact hpow
  have hexp6 : Real.exp (-6 : ℝ) ≤ 1 / 64 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h6
  refine le_trans (Real.exp_le_exp.mpr ?_) hexp6
  unfold majorityReps
  norm_num

private theorem count_filter_id_ofFn {T : ℕ} (v : Fin T → Bool) :
    (((List.ofFn v).filter id).length : ℝ) = ∑ i : Fin T, (if v i then (1 : ℝ) else 0) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.sum_univ_succ]
    specialize ih (fun i => v i.succ)
    cases hv : v 0
    · simp only [id, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih
    · simp only [id, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private theorem pmf_toOuterMeasure_ne_top {α : Type} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc ∑' x, s.indicator p x ≤ ∑' x, p x :=
        tsum_le_tsum (f := s.indicator p) (g := p) fun x =>
          Set.indicator_le_self' (fun _ _ => zero_le) x
    _ = 1 := p.tsum_coe

/-- Majority amplification lowers two-sided error from `1 / 3` to at most `1 / 64`. -/
theorem NonadaptiveOraclePPT.majorityAmp_error_le {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (R : NonadaptiveOraclePPT α β encA encB) (defaultQ : α)
    (qB : Polynomial ℕ)
    (hqB : ∀ x r, r.length = R.coinPoly.eval x.length →
      (R.queryGen (x, r)).length ≤ qB.eval x.length)
    {O : α → PMF β} {L : Set (List Bool)} (hdec : R.DecidesWithOracle O L) (x : List Bool) :
    (x ∈ L → ((R.majorityAmp defaultQ qB).eval O x false).toReal ≤ 1 / 64) ∧
    (x ∉ L → ((R.majorityAmp defaultQ qB).eval O x true).toReal ≤ 1 / 64) := by
  have heval : (R.majorityAmp defaultQ qB).eval O x =
      (PMF.pi (fun _ : Fin majorityReps => R.eval O x)).map
        (fun v => decide (majorityReps < 2 * ((List.ofFn v).filter id).length)) := by
    simp only [NonadaptiveOraclePPT.eval_eq, majorityAmp_coinPoly, majorityAmp_queryGen,
      majorityAmp_combine, Polynomial.eval_mul, Polynomial.eval_C, majorityCombine]
    have hlaw := eval_majorityVotes_eq_pi R defaultQ qB hqB O x majorityReps
    have hmap :
        (BitString.uniformList (majorityReps * R.coinPoly.eval x.length)).bind (fun r =>
          (sampleAnswers O (majorityQueryGen R defaultQ qB majorityReps (x, r))).map fun ans =>
            decide (majorityReps <
              2 * ((majorityVotes R qB majorityReps ((x, r), ans)).filter id).length)) =
        ((BitString.uniformList (majorityReps * R.coinPoly.eval x.length)).bind fun r =>
          (sampleAnswers O (majorityQueryGen R defaultQ qB majorityReps (x, r))).map fun ans =>
            majorityVotes R qB majorityReps ((x, r), ans)).map
          (fun vs => decide (majorityReps < 2 * (vs.filter id).length)) := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hmap, hlaw, PMF.map_comp]
    rfl
  let score : Fin majorityReps → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ i b, b ∈ (R.eval O x).support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _; cases b <;> simp [score]
  have hmean : ∀ i : Fin majorityReps,
      ∑ b : Bool, (R.eval O x b).toReal * score i b = (R.eval O x true).toReal := by
    intro _; simp [score]
  constructor
  · intro hx
    have h23 : (2 : ℝ) / 3 ≤ (R.eval O x true).toReal := (hdec x).1 hx
    rw [heval]
    have hle : (((PMF.pi (fun _ : Fin majorityReps => R.eval O x)).map
        (fun v => decide (majorityReps < 2 * ((List.ofFn v).filter id).length))) false).toReal ≤
        ((PMF.pi (fun _ : Fin majorityReps => R.eval O x)).toOuterMeasure
          {v | ∑ i : Fin majorityReps, score i (v i) ≤
            (∑ i : Fin majorityReps, ∑ b : Bool, (R.eval O x b).toReal * score i b) -
              (Fintype.card (Fin majorityReps) : ℝ) * (1 / 6)}).toReal := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      refine ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_mono _ ?_)
      intro v hv
      have hv' : ¬ majorityReps < 2 * ((List.ofFn v).filter id).length := by
        have h1 : decide (majorityReps < 2 * ((List.ofFn v).filter id).length) = false := hv.1
        simpa using h1
      have hcnt : (∑ i : Fin majorityReps, score i (v i)) =
          (((List.ofFn v).filter id).length : ℝ) := (count_filter_id_ofFn v).symm
      change ∑ i : Fin majorityReps, score i (v i) ≤ _
      simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcnt]
      have hvR : (2 : ℝ) * (((List.ofFn v).filter id).length : ℝ) ≤ (majorityReps : ℝ) := by
        exact_mod_cast le_of_not_gt hv'
      nlinarith
    refine hle.trans ((PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin majorityReps => R.eval O x)
      score hscore (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans ?_)
    simpa only [Fintype.card_fin] using exp_neg_majority_le
  · intro hx
    have h13 : (R.eval O x true).toReal ≤ 1 / 3 := by
      have h23 := (hdec x).2 hx
      have hsum : (R.eval O x true).toReal + (R.eval O x false).toReal = 1 := by
        have htsum := (R.eval O x).tsum_coe
        rw [tsum_bool] at htsum
        have h := congrArg ENNReal.toReal htsum
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at h
        linarith
      linarith
    rw [heval]
    have hle : (((PMF.pi (fun _ : Fin majorityReps => R.eval O x)).map
        (fun v => decide (majorityReps < 2 * ((List.ofFn v).filter id).length))) true).toReal ≤
        ((PMF.pi (fun _ : Fin majorityReps => R.eval O x)).toOuterMeasure
          {v | (∑ i : Fin majorityReps, ∑ b : Bool, (R.eval O x b).toReal * score i b) +
              (Fintype.card (Fin majorityReps) : ℝ) * (1 / 6) ≤
            ∑ i : Fin majorityReps, score i (v i)}).toReal := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      refine ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_mono _ ?_)
      intro v hv
      have hv' : majorityReps < 2 * ((List.ofFn v).filter id).length := by
        have h1 : decide (majorityReps < 2 * ((List.ofFn v).filter id).length) = true := hv.1
        simpa using h1
      have hcnt : (∑ i : Fin majorityReps, score i (v i)) =
          (((List.ofFn v).filter id).length : ℝ) := (count_filter_id_ofFn v).symm
      change _ ≤ ∑ i : Fin majorityReps, score i (v i)
      simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcnt]
      have hvR : (majorityReps : ℝ) < (2 : ℝ) * (((List.ofFn v).filter id).length : ℝ) := by
        exact_mod_cast hv'
      nlinarith
    refine hle.trans ((PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin majorityReps => R.eval O x)
      score hscore (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans ?_)
    simpa only [Fintype.card_fin] using exp_neg_majority_le

end Papers.lipics_itcs_2021_29

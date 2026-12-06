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

public import Papers.lipics_itcs_2021_29.CollapseParams
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy/Light Query Decomposition for Nonadaptive HSG Reductions

Given an auxiliary-input stretching function `G` and a nonadaptive PPT reduction `R₀` deciding a
language `L` with any `(3/4)`-avoider for `hsgEval G`, this module proves:

* `ampEvalDet_err_le`: 84-fold majority amplification has error `≤ 1/128` on every deterministic
  `(3/4)`-avoider.
* `sum_queryAt_eq_card_emit`: exact fiber-count identity between per-run query slots `queryAt`
  and single emitted queries `emit`.
* `idealOracle_avoids`: `idealOracle` unconditionally `(3/4)`-avoids `hsgEval G`.
* `card_badU_le` and `hlOracle_err_le_of_goodU`: at least `99/100` of threshold shifts
  `u ∈ Fin (K N)` have Gray probability `≤ 1 / (20000 * Qpow N)`, and on every such good `u`,
  `hlOracle` agrees with `idealOracle` up to total error `≤ 1/50` on `ampEvalDet`.
* Exact `θ(N, u)` integer threshold inequalities (`theta_light_bound`, `theta_heavy_pow_ge`,
  `slb_soundness_of_light`, `slb_completeness_of_heavy`, `heavy_false_light_gap`,
  `heavy_honest_ct_true`) and polynomial-time certificates for `queryAt` and `emit`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.Probability Cslib.BitString Turing.MultiTapeTM

section FixedReduction

variable (G : AuxInputFunction)
variable (R₀ : NonadaptiveOraclePPT (List Bool) Bool encBits encBool)
variable (q₀ : Polynomial ℕ)

/-- Parameters induced by `(R₀, q₀)`. -/
@[expose] def paramsOf : CollapseParams := ⟨R₀.coinPoly, q₀⟩

theorem paramsOf_eq : paramsOf R₀ q₀ = ⟨R₀.coinPoly, q₀⟩ := rfl

/-- Deterministic evaluation of `R₀` with deterministic oracle `O : List Bool → Bool`. -/
@[expose] def baseEvalDet (O : List Bool → Bool) (x r₀ : List Bool) : Bool :=
  R₀.combine ((x, r₀), (R₀.queryGen (x, r₀)).map O)

theorem baseEvalDet_eq (O : List Bool → Bool) (x r₀ : List Bool) :
    baseEvalDet R₀ O x r₀ = R₀.combine ((x, r₀), (R₀.queryGen (x, r₀)).map O) := rfl

/-- 84-fold parallel majority evaluation of `R₀` with deterministic oracle `O`. -/
@[expose] noncomputable def ampEvalDet (O : List Bool → Bool) (x r : List Bool) : Bool :=
  let c₀ := R₀.coinPoly.eval x.length
  decide (42 < (List.range 84).countP fun t => baseEvalDet R₀ O x (listRow c₀ t r))

theorem ampEvalDet_eq (O : List Bool → Bool) (x r : List Bool) :
    ampEvalDet R₀ O x r =
      let c₀ := R₀.coinPoly.eval x.length
      decide (42 < (List.range 84).countP fun t =>
        baseEvalDet R₀ O x (listRow c₀ t r)) := rfl

/-- Deterministic evaluation of `R₀` on a fixed answer map `ans : ℕ → Bool` over the `84 * q₀`
query slots. -/
@[expose] noncomputable def ampEvalFromSlots (x r : List Bool) (ans : ℕ → Bool) : Bool :=
  let c₀ := R₀.coinPoly.eval x.length
  let qN := q₀.eval x.length
  decide (42 < (List.range 84).countP fun t =>
    let r₀ := listRow c₀ t r
    let qs := R₀.queryGen (x, r₀)
    R₀.combine ((x, r₀), (List.range qs.length).map fun idx => ans (t * qN + idx)))

/-- The `j`-th query slot of the 84-fold amplified reduction on `(x, r)`. -/
@[expose] noncomputable def queryAt (x r : List Bool) (j : ℕ) : Option (List Bool) :=
  let c₀ := R₀.coinPoly.eval x.length
  let qN := q₀.eval x.length
  if qN = 0 then none
  else
    let t := j / qN
    let idx := j % qN
    if t < 84 then (R₀.queryGen (x, listRow c₀ t r))[idx]? else none

theorem queryAt_eq (x r : List Bool) (j : ℕ) :
    queryAt R₀ q₀ x r j =
      let c₀ := R₀.coinPoly.eval x.length
      let qN := q₀.eval x.length
      if qN = 0 then none
      else
        let t := j / qN
        let idx := j % qN
        if t < 84 then (R₀.queryGen (x, listRow c₀ t r))[idx]? else none := rfl

/-- Single-query emission map `emit x w`: splits `w` into `r` (`cR` bits) and `j_bits` (`bq` bits),
decoding `j = boundedBinaryValue (84 * q₀) j_bits`. -/
@[expose] noncomputable def emit (x w : List Bool) : Option (List Bool) :=
  let P := paramsOf R₀ q₀
  let cR := P.cRPoly.eval x.length
  let qNum := P.qNumPoly.eval x.length
  let r := w.take cR
  let jBits := (w.drop cR).take (P.bq x.length)
  let j := BitString.boundedBinaryValue qNum jBits
  if j < qNum then queryAt R₀ q₀ x r j else none

theorem emit_eq (x w : List Bool) :
    emit R₀ q₀ x w =
      let P := paramsOf R₀ q₀
      let cR := P.cRPoly.eval x.length
      let qNum := P.qNumPoly.eval x.length
      let r := w.take cR
      let jBits := (w.drop cR).take (P.bq x.length)
      let j := BitString.boundedBinaryValue qNum jBits
      if j < qNum then queryAt R₀ q₀ x r j else none := rfl

/-- Fiber size `cnt x z = #{w : BitString (D |x|) | emit x w = z}`. -/
@[expose] noncomputable def cnt (x : List Bool) (z : Option (List Bool)) : ℕ :=
  #{w : BitString ((paramsOf R₀ q₀).D x.length) | emit R₀ q₀ x (List.ofFn w) = z}

theorem cnt_eq (x : List Bool) (z : Option (List Bool)) :
    cnt R₀ q₀ x z =
      #{w : BitString ((paramsOf R₀ q₀).D x.length) | emit R₀ q₀ x (List.ofFn w) = z} := rfl

theorem baseEvalDet_eq_eval (O : List Bool → Bool) (x : List Bool) (b : Bool) :
    (R₀.eval (fun y => PMF.pure (O y)) x b).toReal =
      (#{r₀ : BitString (R₀.coinPoly.eval x.length) |
        baseEvalDet R₀ O x (List.ofFn r₀) = b} : ℝ) / 2 ^ (R₀.coinPoly.eval x.length) := by
  set c₀ := R₀.coinPoly.eval x.length
  have hlaw : R₀.eval (fun y => PMF.pure (O y)) x =
      (BitString.uniformList c₀).map (fun r₀ => baseEvalDet R₀ O x r₀) := by
    simp only [NonadaptiveOraclePPT.eval_eq, sampleAnswers_pure, PMF.pure_map]
    rfl
  rw [hlaw]
  change (((PMF.uniformOfFintype (BitString c₀)).map List.ofFn).map
    (fun r₀ => baseEvalDet R₀ O x r₀) b).toReal = _
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
  have hsum : (∑ r₀ : BitString c₀,
      if b = ((fun r => baseEvalDet R₀ O x r) ∘ List.ofFn) r₀ then
        PMF.uniformOfFintype (BitString c₀) r₀
      else 0) =
      ((#{r₀ : BitString c₀ | baseEvalDet R₀ O x (List.ofFn r₀) = b} : ℕ) : ENNReal) *
        ((2 ^ c₀ : ℕ) : ENNReal)⁻¹ := by
    trans ∑ r₀ : BitString c₀,
        if baseEvalDet R₀ O x (List.ofFn r₀) = b then ((2 ^ c₀ : ℕ) : ENNReal)⁻¹ else 0
    · refine Finset.sum_congr rfl fun r₀ _ => ?_
      simp only [Function.comp_apply]
      by_cases h : baseEvalDet R₀ O x (List.ofFn r₀) = b
      · simp [h, PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
      · simp [h, Ne.symm h]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc _ = (((#{r₀ : BitString c₀ | baseEvalDet R₀ O x (List.ofFn r₀) = b} : ℕ) : ENNReal) *
        ((2 ^ c₀ : ℕ) : ENNReal)⁻¹).toReal := by
        congr 1
        refine (Finset.sum_congr rfl fun r _ => by split_ifs <;> rfl).trans hsum
    _ = (#{r₀ : BitString c₀ | baseEvalDet R₀ O x (List.ofFn r₀) = b} : ℝ) / 2 ^ c₀ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, div_eq_mul_inv]
        push_cast
        rfl

/-- Error amplification of `R₀`: if `R₀` decides `L` with deterministic oracle `O`, then the
84-fold majority `ampEvalDet R₀ O x` errs on at most `1 / 128` of `r : BitString (84 * c₀)`. -/
theorem ampEvalDet_err_le {O : List Bool → Bool} {L : Set (List Bool)}
    (hDec : R₀.DecidesWithOracle (fun y => PMF.pure (O y)) L) (x : List Bool) (b : Bool)
    (hb : b = true ↔ x ∈ L) :
    128 * #{r : BitString ((paramsOf R₀ q₀).cRPoly.eval x.length) |
        ampEvalDet R₀ O x (List.ofFn r) ≠ b} ≤
      2 ^ ((paramsOf R₀ q₀).cRPoly.eval x.length) := by
  set c₀ := R₀.coinPoly.eval x.length
  have hbase_real : (2 : ℝ) / 3 ≤
      (#{r₀ : BitString c₀ | baseEvalDet R₀ O x (List.ofFn r₀) = b} : ℝ) / 2 ^ c₀ := by
    rw [← baseEvalDet_eq_eval R₀ O x b]
    cases b
    · exact (hDec x).2 (fun h => Bool.false_ne_true (hb.mpr h))
    · exact (hDec x).1 (hb.mp rfl)
  have hbase_nat :
      2 * 2 ^ c₀ ≤ 3 * #{r₀ : BitString c₀ | baseEvalDet R₀ O x (List.ofFn r₀) = b} := by
    have hpow_pos : (0 : ℝ) < 2 ^ c₀ := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hpow_pos] at hbase_real
    exact_mod_cast (by linarith : (2 : ℝ) * 2 ^ c₀ ≤ 3 *
      (#{r₀ : BitString c₀ | baseEvalDet R₀ O x (List.ofFn r₀) = b} : ℝ))
  have hmaj := BitString.two_pow_mul_card_filter_card_filter_block_le (m := c₀) (e := 7) (R := 42)
    rfl (fun r₀ : BitString c₀ => baseEvalDet R₀ O x (List.ofFn r₀) = b) hbase_nat
  have hcR : (paramsOf R₀ q₀).cRPoly.eval x.length = 2 * 42 * c₀ := by
    simp [paramsOf, CollapseParams.cRPoly_eq, c₀]
  rw [hcR]
  refine Nat.le_trans (Nat.mul_le_mul_left 128 (card_le_card fun r hr => ?_)) (by simpa using hmaj)
  rw [mem_filter] at hr ⊢
  refine ⟨mem_univ _, ?_⟩
  have hcnt_eq : ((List.range 84).countP fun t =>
      baseEvalDet R₀ O x (listRow c₀ t (List.ofFn r))) =
      #{i : Fin (2 * 42) | baseEvalDet R₀ O x (List.ofFn (BitString.block r i)) = true} := by
    have hrange : List.range 84 = List.ofFn fun i : Fin (2 * 42) => i.val :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp only [List.getElem_range, List.getElem_ofFn]
    rw [hrange, List.countP_ofFn]
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
    rw [listRow_eq_ofFn c₀ i (List.ofFn r), BitString.ofList_ofFn]
  have hamp : ampEvalDet R₀ O x (List.ofFn r) =
      decide (42 < #{i : Fin (2 * 42) |
        baseEvalDet R₀ O x (List.ofFn (BitString.block r i)) = true}) := by
    simp [ampEvalDet, c₀, hcnt_eq]
  cases b
  · have hgt : 42 < #{i : Fin (2 * 42) |
        baseEvalDet R₀ O x (List.ofFn (BitString.block r i)) = true} := by
      simpa [hamp] using hr.2
    have hsum : #{i : Fin (2 * 42) |
          baseEvalDet R₀ O x (List.ofFn (BitString.block r i)) = true} +
        #{i : Fin (2 * 42) |
          baseEvalDet R₀ O x (List.ofFn (BitString.block r i)) = false} = 84 := by
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * 42))))
        (p := fun i => baseEvalDet R₀ O x (List.ofFn (BitString.block r i)) = true)
      have h2 : #{i : Fin (2 * 42) |
            ¬ baseEvalDet R₀ O x (List.ofFn (BitString.block r i)) = true} =
          #{i : Fin (2 * 42) |
            baseEvalDet R₀ O x (List.ofFn (BitString.block r i)) = false} :=
        congrArg Finset.card (Finset.filter_congr fun i _ => Bool.eq_false_iff.symm)
      rw [h2] at h1
      simpa using h1
    have hle : #{i : Fin (2 * 42) |
        baseEvalDet R₀ O x (List.ofFn (BitString.block r i)) = false} ≤ 42 := by omega
    simpa only [Finset.filter_congr fun _ _ => Iff.rfl] using hle
  · have hle : #{i : Fin (2 * 42) |
        baseEvalDet R₀ O x (List.ofFn (BitString.block r i)) = true} ≤ 42 := by
      have hnot : ¬ (42 < #{i : Fin (2 * 42) |
          baseEvalDet R₀ O x (List.ofFn (BitString.block r i)) = true}) := by
        simpa [hamp] using hr.2
      omega
    simpa only [Finset.filter_congr fun _ _ => Iff.rfl] using hle

/-- Exact correspondence between `emit` fiber counts and per-run query slot counts for any
predicate `pred` on `List Bool`. -/
theorem sum_queryAt_eq_card_emit (x : List Bool) (pred : List Bool → Prop) [DecidablePred pred] :
    (∑ r : BitString ((paramsOf R₀ q₀).cRPoly.eval x.length),
        #{j : Fin ((paramsOf R₀ q₀).qNumPoly.eval x.length) |
          ∃ y, queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧ pred y}) =
      #{w : BitString ((paramsOf R₀ q₀).D x.length) |
        ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ pred y} := by
  set P := paramsOf R₀ q₀
  set cR := P.cRPoly.eval x.length
  set bq := P.bq x.length
  set qNum := P.qNumPoly.eval x.length
  rw [show #{w : BitString (P.D x.length) |
      ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ pred y} =
    #{w : BitString (cR + bq) |
      ∃ y, emit R₀ q₀ x ((List.ofFn w).take cR ++ (List.ofFn w).drop cR) = some y ∧ pred y} by
      simp_rw [List.take_append_drop]; rfl]
  rw [BitString.card_filter_ofFn_add cR bq (fun u v =>
    ∃ y, emit R₀ q₀ x (u ++ v) = some y ∧ pred y)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hlt_pow : qNum < 2 ^ bq := P.qNum_lt_Qpow x.length
  refine Finset.card_bij
    (fun (j : Fin qNum) _ => BitString.ofList bq (BitString.binaryWord bq j.val))
    (fun j hj => ?_) (fun j₁ _ j₂ _ heq => ?_) (fun v hv => ?_)
  · rw [mem_filter] at hj ⊢
    refine ⟨mem_univ _, ?_⟩
    have hvlen := BitString.length_binaryWord (lt_trans j.isLt hlt_pow)
    have hbb : BitString.boundedBinaryValue qNum
        (List.ofFn (BitString.ofList bq (BitString.binaryWord bq j.val))) = j.val := by
      rw [BitString.ofFn_ofList hvlen, BitString.boundedBinaryValue_eq,
        BitString.binaryValue_binaryWord]
      exact Nat.min_eq_right j.isLt.le
    have htake : (List.ofFn r ++
        List.ofFn (BitString.ofList bq (BitString.binaryWord bq j.val))).take cR =
        List.ofFn r := List.take_left' List.length_ofFn
    have hdrop : ((List.ofFn r ++
        List.ofFn (BitString.ofList bq (BitString.binaryWord bq j.val))).drop cR).take bq =
        List.ofFn (BitString.ofList bq (BitString.binaryWord bq j.val)) := by
      rw [List.drop_left' List.length_ofFn, List.take_of_length_le List.length_ofFn.le]
    have hemit : emit R₀ q₀ x (List.ofFn r ++
        List.ofFn (BitString.ofList bq (BitString.binaryWord bq j.val))) =
        queryAt R₀ q₀ x (List.ofFn r) j.val := by
      dsimp only [emit]
      change (if BitString.boundedBinaryValue qNum
          (((List.ofFn r ++
            List.ofFn (BitString.ofList bq (BitString.binaryWord bq j.val))).drop cR).take bq) <
            qNum then
          queryAt R₀ q₀ x ((List.ofFn r ++
            List.ofFn (BitString.ofList bq (BitString.binaryWord bq j.val))).take cR)
            (BitString.boundedBinaryValue qNum
              (((List.ofFn r ++
                List.ofFn (BitString.ofList bq (BitString.binaryWord bq j.val))).drop cR).take bq))
        else none) = _
      simp only [htake, hdrop, hbb, j.isLt, ↓reduceIte]
    simpa only [hemit] using hj.2
  · have hof := congrArg (fun v : BitString bq => BitString.binaryValue (List.ofFn v)) heq
    rw [BitString.ofFn_ofList (BitString.length_binaryWord (lt_trans j₁.isLt hlt_pow)),
      BitString.ofFn_ofList (BitString.length_binaryWord (lt_trans j₂.isLt hlt_pow)),
      BitString.binaryValue_binaryWord, BitString.binaryValue_binaryWord] at hof
    exact Fin.ext hof
  · rw [mem_filter] at hv
    have htake : (List.ofFn r ++ List.ofFn v).take cR = List.ofFn r :=
      List.take_left' List.length_ofFn
    have hdrop : ((List.ofFn r ++ List.ofFn v).drop cR).take bq = List.ofFn v := by
      rw [List.drop_left' List.length_ofFn, List.take_of_length_le List.length_ofFn.le]
    have hemit : emit R₀ q₀ x (List.ofFn r ++ List.ofFn v) =
        if BitString.boundedBinaryValue qNum (List.ofFn v) < qNum then
          queryAt R₀ q₀ x (List.ofFn r) (BitString.boundedBinaryValue qNum (List.ofFn v))
        else none := by
      dsimp only [emit]
      change (if BitString.boundedBinaryValue qNum
          (((List.ofFn r ++ List.ofFn v).drop cR).take bq) < qNum then
          queryAt R₀ q₀ x ((List.ofFn r ++ List.ofFn v).take cR)
            (BitString.boundedBinaryValue qNum (((List.ofFn r ++ List.ofFn v).drop cR).take bq))
        else none) = _
      rw [htake, hdrop]
    have hmem := hv.2
    rw [hemit] at hmem
    set j := BitString.boundedBinaryValue qNum (List.ofFn v)
    by_cases hj : j < qNum
    · simp only [hj, ↓reduceIte] at hmem
      have hbv : BitString.binaryValue (List.ofFn v) = j := by
        have hmin : min qNum (BitString.binaryValue (List.ofFn v)) = j :=
          (BitString.boundedBinaryValue_eq qNum (List.ofFn v)).symm
        omega
      refine ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hmem⟩, ?_⟩
      apply List.ofFn_injective
      rw [BitString.ofFn_ofList (BitString.length_binaryWord (lt_trans hj hlt_pow))]
      exact BitString.binaryValue_injective_of_length_eq
        ((BitString.length_binaryWord (lt_trans hj hlt_pow)).trans List.length_ofFn.symm)
        ((BitString.binaryValue_binaryWord bq j).trans hbv.symm)
    · simp only [hj, ↓reduceIte, reduceCtorEq, false_and, exists_false] at hmem

/-- Number of runs `r` hitting a query satisfying `pred` is at most the number of `emit` seeds
hitting `pred`. -/
theorem card_runs_hitting_le_card_emit (x : List Bool) (pred : List Bool → Prop)
    [DecidablePred pred] :
    #{r : BitString ((paramsOf R₀ q₀).cRPoly.eval x.length) |
        ∃ j : Fin ((paramsOf R₀ q₀).qNumPoly.eval x.length),
          ∃ y, queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧ pred y} ≤
      #{w : BitString ((paramsOf R₀ q₀).D x.length) |
        ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ pred y} := by
  rw [← sum_queryAt_eq_card_emit R₀ q₀ x pred, card_filter]
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  · exact Nat.zero_le _

/-! ### Heavy, Light, Gray Classification and Ideal / HL Oracles -/

/-- Whether HSG parameter `k` is tiny relative to instance length `N`. -/
@[expose] noncomputable def isTiny (N k : ℕ) : Bool :=
  decide (hsgInputLen G k ≤ (paramsOf R₀ q₀).Mtiny N)

theorem isTiny_eq (N k : ℕ) :
    isTiny G R₀ q₀ N k = decide (hsgInputLen G k ≤ (paramsOf R₀ q₀).Mtiny N) := rfl

/-- `y` is Heavy for `(x, u)` if `findK G y = some k` is non-tiny and
`(K + u + 1) * 2 ^ D ≤ cnt x (some y) * 2 ^ (bK + bB + hsgInputLen G k)`. -/
@[expose] def isHeavy (x : List Bool) (u : ℕ) (y : List Bool) : Prop :=
  let P := paramsOf R₀ q₀
  let N := x.length
  ∃ k, findK G y = some k ∧ isTiny G R₀ q₀ N k = false ∧
    (P.K N + u + 1) * 2 ^ P.D N ≤ cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k)

/-- `y` is Light for `(x, u)` if `findK G y = some k` is non-tiny and
`cnt x (some y) * 2 ^ (bK + bB + hsgInputLen G k) ≤ (K + u) * 2 ^ D`. -/
@[expose] def isLight (x : List Bool) (u : ℕ) (y : List Bool) : Prop :=
  let P := paramsOf R₀ q₀
  let N := x.length
  ∃ k, findK G y = some k ∧ isTiny G R₀ q₀ N k = false ∧
    cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k) ≤ (P.K N + u) * 2 ^ P.D N

/-- `y` is Gray for `(x, u)` if `findK G y = some k` is non-tiny and
`(K + u) * 2 ^ D < cnt x (some y) * 2 ^ (bK + bB + hsgInputLen G k) < (K + u + 1) * 2 ^ D`. -/
@[expose] def isGray (x : List Bool) (u : ℕ) (y : List Bool) : Prop :=
  let P := paramsOf R₀ q₀
  let N := x.length
  ∃ k, findK G y = some k ∧ isTiny G R₀ q₀ N k = false ∧
    (P.K N + u) * 2 ^ P.D N < cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k) ∧
    cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k) < (P.K N + u + 1) * 2 ^ P.D N

/-- Every non-tiny query is partitioned into Light, Gray, or Heavy. -/
theorem trichotomy_nonTiny (x : List Bool) (u : ℕ) (y : List Bool) {k : ℕ}
    (hk : findK G y = some k) (hnt : isTiny G R₀ q₀ x.length k = false) :
    isLight G R₀ q₀ x u y ∨ isGray G R₀ q₀ x u y ∨ isHeavy G R₀ q₀ x u y := by
  set P := paramsOf R₀ q₀
  set N := x.length
  set lhs := cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k)
  by_cases h1 : lhs ≤ (P.K N + u) * 2 ^ P.D N
  · exact Or.inl ⟨k, hk, hnt, h1⟩
  · by_cases h2 : (P.K N + u + 1) * 2 ^ P.D N ≤ lhs
    · exact Or.inr (Or.inr ⟨k, hk, hnt, h2⟩)
    · exact Or.inr (Or.inl ⟨k, hk, hnt, lt_of_not_ge h1, lt_of_not_ge h2⟩)

/-- Ideal deterministic `(3/4)`-avoider `O*_{x, u}`: answers `false` on all of `ImageLang G`
and on all non-tiny non-Light queries, and `true` everywhere else. -/
@[expose] noncomputable def idealOracle (x : List Bool) (u : ℕ) (y : List Bool) : Bool := by
  classical
  exact match findK G y with
  | none => true
  | some k =>
    if isTiny G R₀ q₀ x.length k then
      !(decide (y ∈ ImageLang G))
    else
      if y ∈ ImageLang G ∨ ¬ isLight G R₀ q₀ x u y then false else true

/-- Pure heavy/light oracle `O_HL_{x, u}`: uses exact `ImageLang G` on tiny `k` (computable in
P), and uses ONLY `isHeavy` on non-tiny `k`. -/
@[expose] noncomputable def hlOracle (x : List Bool) (u : ℕ) (y : List Bool) : Bool := by
  classical
  exact match findK G y with
  | none => true
  | some k =>
    if isTiny G R₀ q₀ x.length k then
      !(decide (y ∈ ImageLang G))
    else
      !(decide (isHeavy G R₀ q₀ x u y))

theorem hlOracle_eq (x : List Bool) (u : ℕ) (y : List Bool) :
    hlOracle G R₀ q₀ x u y =
      let _ := Classical.propDecidable
      match findK G y with
      | none => true
      | some k =>
        if isTiny G R₀ q₀ x.length k then
          !(decide (y ∈ ImageLang G))
        else
          !(decide (isHeavy G R₀ q₀ x u y)) := by
  classical
  simp only [hlOracle]
  split <;> simp

/-- `idealOracle` unconditionally `(3/4)`-avoids `hsgEval G` for every `x` and `u`. -/
theorem idealOracle_avoids (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (x : List Bool) (u : ℕ) :
    AvoidsStretchedHSG G (3 / 4) (fun y => PMF.pure (idealOracle G R₀ q₀ x u y)) := by
  classical
  intro k _
  set P := paramsOf R₀ q₀
  set N := x.length
  set Mk := hsgInputLen G k
  set Lk := hsgOutputLen G k
  constructor
  · intro seed hseed
    have hfk := findK_hsgEval G hstretch k seed hseed
    have him : hsgEval G k seed ∈ ImageLang G :=
      ⟨k, hsgEval_length G hstretch k seed hseed, seed, hseed, rfl⟩
    have hval : idealOracle G R₀ q₀ x u (hsgEval G k seed) = false := by
      dsimp only [idealOracle]
      rw [hfk]
      by_cases htiny : isTiny G R₀ q₀ x.length k = true <;> simp [htiny, him]
    dsimp only
    rw [hval]
    norm_num
  · have hfalse_le : 4 * #{y : BitString Lk |
        idealOracle G R₀ q₀ x u (List.ofFn y) = false} ≤ 2 ^ Lk := by
      have him_card : #{y : BitString Lk | List.ofFn y ∈ ImageLang G} ≤ 2 ^ Mk := by
        let S : Finset (BitString Lk) :=
          (univ : Finset (BitString Mk)).image fun s =>
            BitString.ofList Lk (hsgEval G k (List.ofFn s))
        have hsub : (univ.filter fun y : BitString Lk => List.ofFn y ∈ ImageLang G) ⊆ S := by
          intro y hy
          rw [mem_filter] at hy
          obtain ⟨k', hlen', seed, hseed, heq⟩ := hy.2
          have hkk : k' = k := (hsgOutputLen_strictMono G).injective
            (by rw [← hlen', List.length_ofFn])
          subst hkk
          rw [mem_image]
          refine ⟨BitString.ofList Mk seed, mem_univ _, ?_⟩
          rw [BitString.ofFn_ofList hseed, heq, BitString.ofList_ofFn]
        calc #{y : BitString Lk | List.ofFn y ∈ ImageLang G}
            ≤ #S := card_le_card hsub
          _ ≤ #(univ : Finset (BitString Mk)) := card_image_le
          _ = 2 ^ Mk := by simp [Fintype.card_fin, Fintype.card_bool]
      have hLk_ge : 5 * Mk + 16 ≤ Lk := by
        simp only [Lk, Mk, hsgOutputLen_eq, hsgInputLen_eq, stretchSteps_eq]
        omega
      by_cases htiny : isTiny G R₀ q₀ N k = true
      · have hsub : (univ.filter fun y : BitString Lk =>
            idealOracle G R₀ q₀ x u (List.ofFn y) = false) ⊆
            (univ.filter fun y : BitString Lk => List.ofFn y ∈ ImageLang G) := by
          intro y hy
          rw [mem_filter] at hy ⊢
          refine ⟨mem_univ _, ?_⟩
          have hfk : findK G (List.ofFn y) = some k :=
            (findK_eq_some_iff G _ k).mpr (by simp [Lk])
          have h2 := hy.2
          dsimp only [idealOracle] at h2
          rw [hfk] at h2
          change (if isTiny G R₀ q₀ N k = true then !(decide (List.ofFn y ∈ ImageLang G))
            else _) = false at h2
          simp only [htiny, ↓reduceIte] at h2
          simpa using h2
        have hpow : 4 * 2 ^ Mk ≤ 2 ^ Lk := by
          calc 4 * 2 ^ Mk = 2 ^ (Mk + 2) := by ring
            _ ≤ 2 ^ Lk := Nat.pow_le_pow_right (by decide) (by omega)
        exact (Nat.mul_le_mul_left 4 ((card_le_card hsub).trans him_card)).trans hpow
      · have hnt : isTiny G R₀ q₀ N k = false := Bool.eq_false_iff.mpr htiny
        have hMk_gt : P.Mtiny N < Mk := by
          simp only [isTiny, decide_eq_false_iff_not, not_le] at hnt
          exact hnt
        have hB_lt : P.B N < 2 ^ Mk := by
          simp only [CollapseParams.B_eq, CollapseParams.Mtiny_eq] at hMk_gt ⊢
          exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
        have hnotLight_card : #{y : BitString Lk | ¬ isLight G R₀ q₀ x u (List.ofFn y)} ≤
            2 ^ (2 * Mk) := by
          set NL := univ.filter fun y : BitString Lk => ¬ isLight G R₀ q₀ x u (List.ofFn y)
          have hsum_le : ∑ y ∈ NL, cnt R₀ q₀ x (some (List.ofFn y)) ≤ 2 ^ P.D N := by
            have hdisj : (NL : Set (BitString Lk)).PairwiseDisjoint
                (fun y => univ.filter fun w : BitString (P.D N) =>
                  emit R₀ q₀ x (List.ofFn w) = some (List.ofFn y)) := by
              intro y₁ _ y₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              rw [mem_filter] at hw1 hw2
              exact hne (List.ofFn_injective (Option.some.inj (hw1.2.symm.trans hw2.2)))
            rw [show ∑ y ∈ NL, cnt R₀ q₀ x (some (List.ofFn y)) =
                #(NL.biUnion fun y => univ.filter fun w : BitString (P.D N) =>
                  emit R₀ q₀ x (List.ofFn w) = some (List.ofFn y)) from
                (card_biUnion hdisj).symm]
            calc #(NL.biUnion _) ≤ #(univ : Finset (BitString (P.D N))) := card_le_univ _
              _ = 2 ^ P.D N := by simp [Fintype.card_fin, Fintype.card_bool]
          have heach : ∀ y ∈ NL,
              2 ^ P.D N < cnt R₀ q₀ x (some (List.ofFn y)) * (P.B N * 2 ^ Mk) := by
            intro y hy
            have hnl : ¬ isLight G R₀ q₀ x u (List.ofFn y) := (mem_filter.mp hy).2
            have hfk : findK G (List.ofFn y) = some k :=
              (findK_eq_some_iff G _ k).mpr (by simp [Lk])
            have hgt : (P.K N + u) * 2 ^ P.D N <
                cnt R₀ q₀ x (some (List.ofFn y)) * 2 ^ (P.bK N + P.bB N + Mk) := by
              by_contra hle
              exact hnl ⟨k, hfk, hnt, not_lt.mp hle⟩
            have hpow : 2 ^ (P.bK N + P.bB N + Mk) = P.K N * (P.B N * 2 ^ Mk) := by
              simp only [CollapseParams.K_eq, CollapseParams.B_eq, pow_add, mul_assoc]
            rw [hpow] at hgt
            have hKu : P.K N * 2 ^ P.D N ≤ (P.K N + u) * 2 ^ P.D N :=
              Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            have hlt' : P.K N * 2 ^ P.D N <
                P.K N * (cnt R₀ q₀ x (some (List.ofFn y)) * (P.B N * 2 ^ Mk)) := by
              linarith
            exact Nat.lt_of_mul_lt_mul_left hlt'
          have hmul : #NL * 2 ^ P.D N ≤ 2 ^ P.D N * (P.B N * 2 ^ Mk) := by
            calc #NL * 2 ^ P.D N
                = ∑ _y ∈ NL, 2 ^ P.D N := by simp
              _ ≤ ∑ y ∈ NL, cnt R₀ q₀ x (some (List.ofFn y)) * (P.B N * 2 ^ Mk) :=
                  sum_le_sum fun y hy => (heach y hy).le
              _ = (∑ y ∈ NL, cnt R₀ q₀ x (some (List.ofFn y))) * (P.B N * 2 ^ Mk) :=
                  (sum_mul _ _ _).symm
              _ ≤ 2 ^ P.D N * (P.B N * 2 ^ Mk) := Nat.mul_le_mul_right _ hsum_le
          have hNL_le : #NL ≤ P.B N * 2 ^ Mk :=
            Nat.le_of_mul_le_mul_right
              (by simpa only [mul_comm (2 ^ P.D N) (P.B N * 2 ^ Mk)] using hmul)
              (Nat.two_pow_pos _)
          calc #NL ≤ P.B N * 2 ^ Mk := hNL_le
            _ ≤ 2 ^ Mk * 2 ^ Mk := Nat.mul_le_mul_right _ hB_lt.le
            _ = 2 ^ (2 * Mk) := by rw [← pow_add, two_mul]
        have hsub : (univ.filter fun y : BitString Lk =>
            idealOracle G R₀ q₀ x u (List.ofFn y) = false) ⊆
            (univ.filter fun y : BitString Lk => List.ofFn y ∈ ImageLang G) ∪
            (univ.filter fun y : BitString Lk => ¬ isLight G R₀ q₀ x u (List.ofFn y)) := by
          intro y hy
          rw [mem_filter] at hy
          have hfk : findK G (List.ofFn y) = some k :=
            (findK_eq_some_iff G _ k).mpr (by simp [Lk])
          have h2 := hy.2
          dsimp only [idealOracle] at h2
          rw [hfk] at h2
          change (if isTiny G R₀ q₀ N k = true then _
            else if List.ofFn y ∈ ImageLang G ∨ ¬ isLight G R₀ q₀ x u (List.ofFn y)
              then false else true) = false at h2
          simp only [htiny] at h2
          by_cases hc : List.ofFn y ∈ ImageLang G ∨ ¬ isLight G R₀ q₀ x u (List.ofFn y)
          · rcases hc with h1 | h2'
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2'⟩)
          · simp only [hc, ↓reduceIte] at h2
            cases h2
        have hcard : #{y : BitString Lk | idealOracle G R₀ q₀ x u (List.ofFn y) = false} ≤
            2 ^ Mk + 2 ^ (2 * Mk) :=
          (card_le_card hsub).trans
            ((card_union_le _ _).trans (Nat.add_le_add him_card hnotLight_card))
        have hpow : 4 * (2 ^ Mk + 2 ^ (2 * Mk)) ≤ 2 ^ Lk := by
          have hle1 : 2 ^ Mk ≤ 2 ^ (2 * Mk) := Nat.pow_le_pow_right (by decide) (by omega)
          calc 4 * (2 ^ Mk + 2 ^ (2 * Mk))
              ≤ 4 * (2 ^ (2 * Mk) + 2 ^ (2 * Mk)) := by omega
            _ = 2 ^ (2 * Mk + 3) := by ring
            _ ≤ 2 ^ Lk := Nat.pow_le_pow_right (by decide) (by omega)
        exact (Nat.mul_le_mul_left 4 hcard).trans hpow
    have htrue_ge : 3 * 2 ^ Lk ≤ 4 * #{y : BitString Lk |
        idealOracle G R₀ q₀ x u (List.ofFn y) = true} := by
      have hsum : #{y : BitString Lk | idealOracle G R₀ q₀ x u (List.ofFn y) = true} +
          #{y : BitString Lk | idealOracle G R₀ q₀ x u (List.ofFn y) = false} = 2 ^ Lk := by
        have h1 := card_filter_add_card_filter_not (s := (univ : Finset (BitString Lk)))
          (p := fun y => idealOracle G R₀ q₀ x u (List.ofFn y) = true)
        have h2 : #{y : BitString Lk | ¬ idealOracle G R₀ q₀ x u (List.ofFn y) = true} =
            #{y : BitString Lk | idealOracle G R₀ q₀ x u (List.ofFn y) = false} :=
          congrArg Finset.card (Finset.filter_congr fun y _ => Bool.eq_false_iff.symm)
        rw [h2] at h1
        simpa [Fintype.card_fin, Fintype.card_bool] using h1
      omega
    have hprob : (((BitString.uniformList Lk).map fun y =>
        decide ((2 : ℝ) / 3 ≤ (PMF.pure (idealOracle G R₀ q₀ x u y) true).toReal)) true).toReal =
        (#{y : BitString Lk | idealOracle G R₀ q₀ x u (List.ofFn y) = true} : ℝ) / 2 ^ Lk := by
      change (((PMF.uniformOfFintype (BitString Lk)).map List.ofFn).map
        (fun y => decide ((2 : ℝ) / 3 ≤
          (PMF.pure (idealOracle G R₀ q₀ x u y) true).toReal)) true).toReal = _
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
      have hsum : (∑ y : BitString Lk,
          if true = ((fun y => decide ((2 : ℝ) / 3 ≤
              (PMF.pure (idealOracle G R₀ q₀ x u y) true).toReal)) ∘ List.ofFn) y then
            PMF.uniformOfFintype (BitString Lk) y
          else 0) =
          ((#{y : BitString Lk | idealOracle G R₀ q₀ x u (List.ofFn y) = true} : ℕ) : ENNReal) *
            ((2 ^ Lk : ℕ) : ENNReal)⁻¹ := by
        trans ∑ y : BitString Lk,
            if idealOracle G R₀ q₀ x u (List.ofFn y) = true then
              ((2 ^ Lk : ℕ) : ENNReal)⁻¹
            else 0
        · refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Function.comp_apply]
          by_cases h : idealOracle G R₀ q₀ x u (List.ofFn y) = true
          · have ht : decide ((2 : ℝ) / 3 ≤ (PMF.pure true true).toReal) = true := by
              norm_num [PMF.pure_apply]
            simp only [h, ht, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin]
          · have hf : idealOracle G R₀ q₀ x u (List.ofFn y) = false := Bool.eq_false_iff.mpr h
            have hfl : decide ((2 : ℝ) / 3 ≤ (PMF.pure false true).toReal) = false := by
              norm_num [PMF.pure_apply]
            simp only [hf, hfl, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      calc _ = (((#{y : BitString Lk | idealOracle G R₀ q₀ x u (List.ofFn y) = true} : ℕ) :
            ENNReal) * ((2 ^ Lk : ℕ) : ENNReal)⁻¹).toReal := by
            congr 1
            refine (Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl).trans hsum
        _ = (#{y : BitString Lk | idealOracle G R₀ q₀ x u (List.ofFn y) = true} : ℝ) / 2 ^ Lk := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
              ENNReal.toReal_natCast, div_eq_mul_inv]
            push_cast
            rfl
    rw [hprob]
    have hpow_pos : (0 : ℝ) < 2 ^ Lk := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hpow_pos]
    exact_mod_cast (by linarith : 3 * 2 ^ Lk ≤
      #{y : BitString Lk | idealOracle G R₀ q₀ x u (List.ofFn y) = true} * 4)

/-- Where `hlOracle` and `idealOracle` can differ: only on Gray queries or Light image queries. -/
theorem hlOracle_ne_idealOracle_imp (x : List Bool) (u : ℕ) (y : List Bool)
    (hne : hlOracle G R₀ q₀ x u y ≠ idealOracle G R₀ q₀ x u y) :
    isGray G R₀ q₀ x u y ∨ (isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G) := by
  classical
  cases hfk : findK G y with
  | none =>
    simp [hlOracle, idealOracle, hfk] at hne
  | some k =>
    by_cases htiny : isTiny G R₀ q₀ x.length k = true
    · simp [hlOracle, idealOracle, hfk, htiny] at hne
    · have hnt : isTiny G R₀ q₀ x.length k = false := Bool.eq_false_iff.mpr htiny
      rcases trichotomy_nonTiny G R₀ q₀ x u y hfk hnt with hL | hG | hH
      · right
        refine ⟨hL, ?_⟩
        by_contra hnim
        have hnh : ¬ isHeavy G R₀ q₀ x u y := by
          rintro ⟨k', hk', _, hge⟩
          obtain ⟨k1, hk1, _, hle⟩ := hL
          have hkk : k' = k1 := Option.some.inj (hk'.symm.trans hk1)
          subst hkk
          have hpos : 0 < 2 ^ (paramsOf R₀ q₀).D x.length := Nat.two_pow_pos _
          nlinarith
        simp [hlOracle, idealOracle, hfk, hnt, hL, hnh, hnim] at hne
      · exact Or.inl hG
      · exfalso
        have hnl : ¬ isLight G R₀ q₀ x u y := by
          rintro ⟨k1, hk1, _, hle⟩
          obtain ⟨k', hk', _, hge⟩ := hH
          have hkk : k' = k1 := Option.some.inj (hk'.symm.trans hk1)
          subst hkk
          have hpos : 0 < 2 ^ (paramsOf R₀ q₀).D x.length := Nat.two_pow_pos _
          nlinarith
        simp [hlOracle, idealOracle, hfk, hnt, hH, hnl] at hne

/-- Total `emit` weight of Light image queries is at most `2 / (1000 * Qpow)` of `2 ^ D`. -/
theorem card_emit_light_image_le (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x : List Bool) (u : ℕ) (hu : u < (paramsOf R₀ q₀).K x.length) :
    let _ := Classical.decPred fun w : BitString ((paramsOf R₀ q₀).D x.length) =>
      ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G
    500 * (paramsOf R₀ q₀).Qpow x.length *
      #{w : BitString ((paramsOf R₀ q₀).D x.length) |
        ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G} ≤
      2 ^ (paramsOf R₀ q₀).D x.length := by
  classical
  set P := paramsOf R₀ q₀
  set N := x.length
  set Klen := q₀.eval N + 1
  have hsub : (univ.filter fun w : BitString (P.D N) =>
      ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G) ⊆
      (Finset.range Klen).biUnion fun k =>
        (univ : Finset (BitString (hsgInputLen G k))).biUnion fun seed =>
          univ.filter fun w : BitString (P.D N) =>
            emit R₀ q₀ x (List.ofFn w) = some (hsgEval G k (List.ofFn seed)) ∧
            isLight G R₀ q₀ x u (hsgEval G k (List.ofFn seed)) := by
    intro w hw
    rw [mem_filter] at hw
    obtain ⟨y, hemit, hL, ⟨k, hyL, seed, hseed, heq⟩⟩ := hw.2
    have hylen : y.length ≤ q₀.eval N := by
      simp only [emit] at hemit
      split_ifs at hemit with hj
      · simp only [queryAt] at hemit
        split_ifs at hemit with hq0 ht
        · have hmem := List.mem_of_getElem? hemit
          have hrlen : (listRow (R₀.coinPoly.eval N) (BitString.boundedBinaryValue
              (P.qNumPoly.eval N) (((List.ofFn w).drop (P.cRPoly.eval N)).take (P.bq N)) /
              q₀.eval N) ((List.ofFn w).take (P.cRPoly.eval N))).length = R₀.coinPoly.eval N :=
            length_listRow ..
          have hle := (hqBound x _ hrlen).2 y hmem
          simpa [encBits_apply] using hle
    have hk_lt : k < Klen := by
      have hge := hsgOutputLen_ge G k
      have hin : k ≤ hsgInputLen G k := by simp [hsgInputLen_eq]
      omega
    rw [mem_biUnion]
    refine ⟨k, mem_range.mpr hk_lt, mem_biUnion.mpr ⟨BitString.ofList (hsgInputLen G k) seed,
      mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩⟩
    · rw [BitString.ofFn_ofList hseed, heq]; exact hemit
    · rw [BitString.ofFn_ofList hseed, heq]; exact hL
  have hcard_le : #{w : BitString (P.D N) |
        ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G} ≤
      ∑ k ∈ Finset.range Klen, ∑ seed : BitString (hsgInputLen G k),
        #{w : BitString (P.D N) |
          emit R₀ q₀ x (List.ofFn w) = some (hsgEval G k (List.ofFn seed)) ∧
          isLight G R₀ q₀ x u (hsgEval G k (List.ofFn seed))} :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
  have hterm : ∀ k ∈ Finset.range Klen, ∀ seed : BitString (hsgInputLen G k),
      #{w : BitString (P.D N) |
        emit R₀ q₀ x (List.ofFn w) = some (hsgEval G k (List.ofFn seed)) ∧
        isLight G R₀ q₀ x u (hsgEval G k (List.ofFn seed))} * (P.B N * 2 ^ (hsgInputLen G k)) ≤
        2 * 2 ^ P.D N := by
    intro k _ seed
    set y := hsgEval G k (List.ofFn seed)
    by_cases hL : isLight G R₀ q₀ x u y
    · have hfilt : #{w : BitString (P.D N) | emit R₀ q₀ x (List.ofFn w) = some y ∧
          isLight G R₀ q₀ x u y} = cnt R₀ q₀ x (some y) := by
        congr 1; ext w; simp [hL]
      rw [hfilt]
      obtain ⟨k', hk', _, hle⟩ := hL
      have hfk : findK G y = some k := findK_hsgEval G hstretch k _ List.length_ofFn
      have hkk : k' = k := Option.some.inj (hk'.symm.trans hfk)
      rw [hkk] at hle
      have hpow : 2 ^ (P.bK N + P.bB N + hsgInputLen G k) =
          P.K N * (P.B N * 2 ^ hsgInputLen G k) := by
        simp only [CollapseParams.K_eq, CollapseParams.B_eq, pow_add, mul_assoc]
      have hle' : cnt R₀ q₀ x (some y) * (P.K N * (P.B N * 2 ^ hsgInputLen G k)) ≤
          (P.K N + u) * 2 ^ P.D N := by
        rw [← hpow]; exact hle
      have hKu : (P.K N + u) * 2 ^ P.D N ≤ P.K N * (2 * 2 ^ P.D N) := by
        have hsum : P.K N + u ≤ 2 * P.K N := by omega
        calc (P.K N + u) * 2 ^ P.D N ≤ (2 * P.K N) * 2 ^ P.D N := Nat.mul_le_mul_right _ hsum
          _ = P.K N * (2 * 2 ^ P.D N) := by ring
      have hmul' : P.K N * (cnt R₀ q₀ x (some y) * (P.B N * 2 ^ hsgInputLen G k)) ≤
          P.K N * (2 * 2 ^ P.D N) := by linarith
      exact Nat.le_of_mul_le_mul_left hmul' (Nat.two_pow_pos _)
    · have hemp : #{w : BitString (P.D N) | emit R₀ q₀ x (List.ofFn w) = some y ∧
          isLight G R₀ q₀ x u y} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro w _; simp [hL]
      rw [hemp, zero_mul]
      exact Nat.zero_le _
  have hperK : ∀ k ∈ Finset.range Klen,
      (∑ seed : BitString (hsgInputLen G k),
        #{w : BitString (P.D N) |
          emit R₀ q₀ x (List.ofFn w) = some (hsgEval G k (List.ofFn seed)) ∧
          isLight G R₀ q₀ x u (hsgEval G k (List.ofFn seed))}) * P.B N ≤ 2 * 2 ^ P.D N := by
    intro k hk
    have hmul : (∑ seed : BitString (hsgInputLen G k),
          #{w : BitString (P.D N) |
            emit R₀ q₀ x (List.ofFn w) = some (hsgEval G k (List.ofFn seed)) ∧
            isLight G R₀ q₀ x u (hsgEval G k (List.ofFn seed))}) *
          (P.B N * 2 ^ hsgInputLen G k) ≤
        2 ^ hsgInputLen G k * (2 * 2 ^ P.D N) := by
      rw [sum_mul]
      calc ∑ seed : BitString (hsgInputLen G k), _
          ≤ ∑ _seed : BitString (hsgInputLen G k), 2 * 2 ^ P.D N :=
            sum_le_sum fun seed _ => hterm k hk seed
        _ = 2 ^ hsgInputLen G k * (2 * 2 ^ P.D N) := by
            simp [Fintype.card_fin, Fintype.card_bool]
    have hrew : (∑ seed : BitString (hsgInputLen G k),
          #{w : BitString (P.D N) |
            emit R₀ q₀ x (List.ofFn w) = some (hsgEval G k (List.ofFn seed)) ∧
            isLight G R₀ q₀ x u (hsgEval G k (List.ofFn seed))}) * P.B N *
          2 ^ hsgInputLen G k ≤ (2 * 2 ^ P.D N) * 2 ^ hsgInputLen G k := by
      linarith
    exact Nat.le_of_mul_le_mul_right hrew (Nat.two_pow_pos _)
  have htotB : #{w : BitString (P.D N) |
        ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G} *
        P.B N ≤ Klen * (2 * 2 ^ P.D N) := by
    calc _ ≤ (∑ k ∈ Finset.range Klen, ∑ seed : BitString (hsgInputLen G k), _) * P.B N :=
            Nat.mul_le_mul_right _ hcard_le
      _ = ∑ k ∈ Finset.range Klen, (∑ seed : BitString (hsgInputLen G k), _) * P.B N :=
            sum_mul _ _ _
      _ ≤ ∑ _k ∈ Finset.range Klen, 2 * 2 ^ P.D N := sum_le_sum hperK
      _ = Klen * (2 * 2 ^ P.D N) := by simp
  have hBgt := P.B_gt N
  have hQub := P.Qpow_le_Qub N
  have hBge : 1000 * P.Qpow N * Klen ≤ P.B N := by
    have : 1000 * P.Qpow N * Klen ≤ 1000 * P.QubPoly.eval N * Klen :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQub)
    exact this.trans hBgt.le
  have h2K : (2 * Klen) * (500 * P.Qpow N * #{w : BitString (P.D N) |
      ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G}) ≤
      (2 * Klen) * 2 ^ P.D N := by
    calc (2 * Klen) * (500 * P.Qpow N * _)
        = _ * (1000 * P.Qpow N * Klen) := by ring
      _ ≤ _ * P.B N := Nat.mul_le_mul_left _ hBge
      _ ≤ Klen * (2 * 2 ^ P.D N) := htotB
      _ = (2 * Klen) * 2 ^ P.D N := by ring
  exact Nat.le_of_mul_le_mul_left (by convert h2K) (by omega : 0 < 2 * Klen)

/-- A threshold index `u : ℕ` is good if the fraction of `emit` seeds landing in `Gray` is at
most `1 / (20000 * Qpow N)`. -/
@[expose] def isGoodU (x : List Bool) (u : ℕ) : Prop :=
  let _ := Classical.decPred fun w : BitString ((paramsOf R₀ q₀).D x.length) =>
    ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u y
  20000 * (paramsOf R₀ q₀).Qpow x.length *
    #{w : BitString ((paramsOf R₀ q₀).D x.length) |
      ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u y} ≤
    2 ^ (paramsOf R₀ q₀).D x.length

theorem isGoodU_eq (x : List Bool) (u : ℕ) :
    isGoodU G R₀ q₀ x u =
      (let _ := Classical.decPred fun w : BitString ((paramsOf R₀ q₀).D x.length) =>
        ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u y
      20000 * (paramsOf R₀ q₀).Qpow x.length *
        #{w : BitString ((paramsOf R₀ q₀).D x.length) |
          ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u y} ≤
        2 ^ (paramsOf R₀ q₀).D x.length) := rfl

/-- At least `99 / 100` of `u ∈ Fin (K N)` satisfy `isGoodU`. -/
theorem card_badU_le (x : List Bool) :
    let _ := Classical.decPred fun u : Fin ((paramsOf R₀ q₀).K x.length) =>
      ¬ isGoodU G R₀ q₀ x u.val
    100 * #{u : Fin ((paramsOf R₀ q₀).K x.length) | ¬ isGoodU G R₀ q₀ x u.val} ≤
      (paramsOf R₀ q₀).K x.length := by
  classical
  set P := paramsOf R₀ q₀
  set N := x.length
  have hsum_gray : (∑ u : Fin (P.K N),
      #{w : BitString (P.D N) |
        ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u.val y}) ≤ 2 ^ P.D N := by
    have hdisj : ((univ : Finset (Fin (P.K N))) : Set (Fin (P.K N))).PairwiseDisjoint (fun u =>
        univ.filter fun w : BitString (P.D N) =>
          ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u.val y) := by
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [mem_filter] at hw1 hw2
      obtain ⟨y₁, he1, k₁, hk1, _, hlo1, hhi1⟩ := hw1.2
      obtain ⟨y₂, he2, k₂, hk2, _, hlo2, hhi2⟩ := hw2.2
      have hy : y₁ = y₂ := Option.some.inj (he1.symm.trans he2)
      subst hy
      have hk : k₁ = k₂ := Option.some.inj (hk1.symm.trans hk2)
      subst hk
      have hpos : 0 < 2 ^ P.D N := Nat.two_pow_pos _
      have hlt_or : u₁.val < u₂.val ∨ u₂.val < u₁.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
      rcases hlt_or with h | h <;> nlinarith
    rw [← card_biUnion hdisj]
    calc #(univ.biUnion _) ≤ #(univ : Finset (BitString (P.D N))) := card_le_univ _
      _ = 2 ^ P.D N := by simp [Fintype.card_fin, Fintype.card_bool]
  set badU := univ.filter fun u : Fin (P.K N) => ¬ isGoodU G R₀ q₀ x u.val
  have hmul : #badU * 2 ^ P.D N ≤ 20000 * P.Qpow N * 2 ^ P.D N := by
    calc #badU * 2 ^ P.D N
        = ∑ _u ∈ badU, 2 ^ P.D N := by simp
      _ ≤ ∑ u ∈ badU, 20000 * P.Qpow N * #{w : BitString (P.D N) |
            ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u.val y} := by
          refine sum_le_sum fun u hu => ?_
          have hnot : ¬ isGoodU G R₀ q₀ x u.val := (mem_filter.mp hu).2
          simp only [isGoodU, not_le] at hnot
          convert hnot.le
      _ ≤ ∑ u : Fin (P.K N), 20000 * P.Qpow N * #{w : BitString (P.D N) |
            ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u.val y} :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 20000 * P.Qpow N * ∑ u : Fin (P.K N), #{w : BitString (P.D N) |
            ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u.val y} :=
          (mul_sum _ _ _).symm
      _ ≤ 20000 * P.Qpow N * 2 ^ P.D N := Nat.mul_le_mul_left _ hsum_gray
  have hbad_le : #badU ≤ 20000 * P.Qpow N :=
    Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)
  have hKgt := P.K_gt N
  have hQub := P.Qpow_le_Qub N
  simp only [CollapseParams.KPoly_eq, Polynomial.eval_mul, Polynomial.eval_C] at hKgt
  have h100 : 100 * (20000 * P.Qpow N) ≤ 2000000 * P.QubPoly.eval N := by omega
  have hres : 100 * #badU ≤ P.K N := (Nat.mul_le_mul_left 100 hbad_le).trans (h100.trans hKgt.le)
  convert hres

/-- On every good `u < K N`, the pure heavy/light oracle `hlOracle` errs on at most `1 / 50` of
runs `r : BitString (cR N)` of `ampEvalDet`. -/
theorem hlOracle_err_le_of_goodU {L : Set (List Bool)}
    (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (hRed : ∀ O : List Bool → PMF Bool, AvoidsStretchedHSG G (3 / 4) O → R₀.DecidesWithOracle O L)
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x : List Bool) (b : Bool) (hb : b = true ↔ x ∈ L)
    (u : ℕ) (hu : u < (paramsOf R₀ q₀).K x.length) (hgood : isGoodU G R₀ q₀ x u) :
    50 * #{r : BitString ((paramsOf R₀ q₀).cRPoly.eval x.length) |
        ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn r) ≠ b} ≤
      2 ^ ((paramsOf R₀ q₀).cRPoly.eval x.length) := by
  classical
  set P := paramsOf R₀ q₀
  set N := x.length
  set cR := P.cRPoly.eval N
  have hideal : 128 * #{r : BitString cR |
      ampEvalDet R₀ (idealOracle G R₀ q₀ x u) x (List.ofFn r) ≠ b} ≤ 2 ^ cR :=
    ampEvalDet_err_le R₀ q₀ (hRed _ (idealOracle_avoids G R₀ q₀ hstretch x u)) x b hb
  have hdiff_sub : (univ.filter fun r : BitString cR =>
      ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn r) ≠
        ampEvalDet R₀ (idealOracle G R₀ q₀ x u) x (List.ofFn r)) ⊆
      (univ.filter fun r : BitString cR =>
        ∃ j : Fin (P.qNumPoly.eval N), ∃ y,
          queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧ isGray G R₀ q₀ x u y) ∪
      (univ.filter fun r : BitString cR =>
        ∃ j : Fin (P.qNumPoly.eval N), ∃ y,
          queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧
          isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G) := by
    intro r hr
    rw [mem_filter] at hr
    by_contra hnone
    rw [mem_union, not_or] at hnone
    apply hr.2
    simp only [ampEvalDet]
    congr 2
    refine List.countP_congr fun t ht => ?_
    rw [List.mem_range] at ht
    simp only [baseEvalDet]
    have hmap : (R₀.queryGen (x, listRow (R₀.coinPoly.eval N) t (List.ofFn r))).map
        (hlOracle G R₀ q₀ x u) =
      (R₀.queryGen (x, listRow (R₀.coinPoly.eval N) t (List.ofFn r))).map
        (idealOracle G R₀ q₀ x u) := by
      refine List.map_congr_left fun y hy => ?_
      by_contra hne
      have hqN : (R₀.queryGen (x, listRow (R₀.coinPoly.eval N) t (List.ofFn r))).length ≤
          q₀.eval N := (hqBound x _ (length_listRow ..)).1
      obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem hy
      have hqpos : 0 < q₀.eval N := by omega
      have hj_lt : t * q₀.eval N + idx < P.qNumPoly.eval N := by
        simp only [P, paramsOf, CollapseParams.qNumPoly_eq, Polynomial.eval_mul, Polynomial.eval_C]
        have : (t + 1) * q₀.eval N ≤ 84 * q₀.eval N := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hqAt : queryAt R₀ q₀ x (List.ofFn r) (t * q₀.eval N + idx) = some y := by
        have hdiv : (t * q₀.eval N + idx) / q₀.eval N = t := by
          rw [Nat.mul_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod : (t * q₀.eval N + idx) % q₀.eval N = idx := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        dsimp only [queryAt]
        let qs := R₀.queryGen (x, listRow (R₀.coinPoly.eval N)
          ((t * q₀.eval N + idx) / q₀.eval N) (List.ofFn r))
        change (if q₀.eval N = 0 then none
          else if (t * q₀.eval N + idx) / q₀.eval N < 84 then
            qs[(t * q₀.eval N + idx) % q₀.eval N]?
          else none) = some y
        simp only [qs, hqpos.ne', ↓reduceIte, hdiv, hmod, ht]
        rw [List.getElem?_eq_getElem hidx_lt, hget]
      rcases hlOracle_ne_idealOracle_imp G R₀ q₀ x u y hne with hG | hLI
      · exact hnone.1 (mem_filter.mpr ⟨mem_univ _, ⟨⟨_, hj_lt⟩, y, hqAt, hG⟩⟩)
      · exact hnone.2 (mem_filter.mpr ⟨mem_univ _, ⟨⟨_, hj_lt⟩, y, hqAt, hLI⟩⟩)
    rw [hmap]
  have hDpow : 2 ^ P.D N = P.Qpow N * 2 ^ cR := by
    simp only [CollapseParams.D_eq, CollapseParams.Qpow_eq, cR, pow_add, mul_comm]
  have hgray_runs : 20000 * #{r : BitString cR |
      ∃ j : Fin (P.qNumPoly.eval N), ∃ y,
        queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧ isGray G R₀ q₀ x u y} ≤ 2 ^ cR := by
    have h1 := card_runs_hitting_le_card_emit R₀ q₀ x (isGray G R₀ q₀ x u)
    have hgood' : 20000 * P.Qpow N * #{w : BitString (P.D N) |
        ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u y} ≤ 2 ^ P.D N := by
      dsimp only [isGoodU] at hgood
      refine le_trans (Nat.mul_le_mul_left _ (le_of_eq ?_)) hgood
      exact congrArg Finset.card (by ext w; simp)
    have h2 : 20000 * P.Qpow N * #{r : BitString cR |
        ∃ j : Fin (P.qNumPoly.eval N), ∃ y,
          queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧ isGray G R₀ q₀ x u y} ≤
        P.Qpow N * 2 ^ cR := by
      rw [← hDpow]
      exact (Nat.mul_le_mul_left _ h1).trans hgood'
    have h3 : P.Qpow N * (20000 * #{r : BitString cR |
        ∃ j : Fin (P.qNumPoly.eval N), ∃ y,
          queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧ isGray G R₀ q₀ x u y}) ≤
        P.Qpow N * 2 ^ cR := by linarith
    exact Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos _)
  have hlight_runs : 500 * #{r : BitString cR |
      ∃ j : Fin (P.qNumPoly.eval N), ∃ y,
        queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧
        isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G} ≤ 2 ^ cR := by
    have h1 := card_runs_hitting_le_card_emit R₀ q₀ x
      (fun y => isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G)
    have h2 : 500 * P.Qpow N * #{w : BitString (P.D N) |
        ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧
        isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G} ≤ 2 ^ P.D N := by
      convert card_emit_light_image_le G R₀ q₀ hstretch hqBound x u hu
    have h3 : P.Qpow N * (500 * #{r : BitString cR |
        ∃ j : Fin (P.qNumPoly.eval N), ∃ y,
          queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧
          isLight G R₀ q₀ x u y ∧ y ∈ ImageLang G}) ≤ P.Qpow N * 2 ^ cR := by
      rw [← hDpow]
      have := (Nat.mul_le_mul_left (500 * P.Qpow N) h1).trans h2
      linarith
    exact Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos _)
  have htotal : #{r : BitString cR | ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn r) ≠ b} ≤
      #{r : BitString cR | ampEvalDet R₀ (idealOracle G R₀ q₀ x u) x (List.ofFn r) ≠ b} +
      #{r : BitString cR |
        ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn r) ≠
          ampEvalDet R₀ (idealOracle G R₀ q₀ x u) x (List.ofFn r)} := by
    refine (card_le_card fun r hr => ?_).trans (card_union_le _ _)
    rw [mem_filter] at hr
    by_cases heq : ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn r) =
        ampEvalDet R₀ (idealOracle G R₀ q₀ x u) x (List.ofFn r)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by rw [← heq]; exact hr.2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, heq⟩)
  have hdiff_le := (card_le_card hdiff_sub).trans (card_union_le _ _)
  have hscale : 640000 * (50 * #{r : BitString cR |
      ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn r) ≠ b}) ≤ 640000 * 2 ^ cR := by
    omega
  exact Nat.le_of_mul_le_mul_left hscale (by norm_num)

/-! ### Exact `θ(N, u)` Threshold Lemmas for `c_t` and `h_exp` -/

/-- For Light `y`, any honest `b` with `2 ^ b ≤ cnt ^ m` satisfies
`b + m * (bK + bB + M_k) ≤ theta + m * D`. -/
theorem theta_light_bound (x : List Bool) {u k b : ℕ} {y : List Bool}
    (hL : isLight G R₀ q₀ x u y) (hk : findK G y = some k)
    (hb : 2 ^ b ≤ cnt R₀ q₀ x (some y) ^ (paramsOf R₀ q₀).mPoly.eval x.length) :
    let P := paramsOf R₀ q₀
    let N := x.length
    b + P.mPoly.eval N * (P.bK N + P.bB N + hsgInputLen G k) ≤
      P.theta N u + P.mPoly.eval N * P.D N := by
  set P := paramsOf R₀ q₀
  set N := x.length
  set m := P.mPoly.eval N
  obtain ⟨k', hk', _, hle⟩ := hL
  have hkk : k' = k := Option.some.inj (hk'.symm.trans hk)
  rw [hkk] at hle
  have hpow_le : 2 ^ (b + m * (P.bK N + P.bB N + hsgInputLen G k)) ≤
      2 ^ (P.theta N u + m * P.D N) := by
    calc 2 ^ (b + m * (P.bK N + P.bB N + hsgInputLen G k))
        = 2 ^ b * (2 ^ (P.bK N + P.bB N + hsgInputLen G k)) ^ m := by
            rw [pow_add, ← pow_mul, mul_comm m]
      _ ≤ cnt R₀ q₀ x (some y) ^ m * (2 ^ (P.bK N + P.bB N + hsgInputLen G k)) ^ m :=
            Nat.mul_le_mul_right _ hb
      _ = (cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k)) ^ m :=
            (mul_pow _ _ _).symm
      _ ≤ ((P.K N + u) * 2 ^ P.D N) ^ m := Nat.pow_le_pow_left hle m
      _ = (P.K N + u) ^ m * 2 ^ (m * P.D N) := by rw [mul_pow, ← pow_mul, mul_comm m]
      _ ≤ 2 ^ P.theta N u * 2 ^ (m * P.D N) :=
            Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) _)
      _ = 2 ^ (P.theta N u + m * P.D N) := (pow_add _ _ _).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le

/-- For a Heavy query `y` with `u < K N`, `(cnt * 2 ^ (bK + bB + M_k)) ^ m` exceeds
`2 ^ (Lgap - 1 + theta + m * D)`. -/
theorem theta_heavy_pow_ge (x : List Bool) {u k : ℕ} {y : List Bool}
    (hu : u < (paramsOf R₀ q₀).K x.length) (hH : isHeavy G R₀ q₀ x u y)
    (hk : findK G y = some k) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let m := P.mPoly.eval N
    2 ^ (P.LgapPoly.eval N - 1 + P.theta N u + m * P.D N) ≤
      (cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k)) ^ m := by
  set P := paramsOf R₀ q₀
  set N := x.length
  set m := P.mPoly.eval N
  set L := P.LgapPoly.eval N
  obtain ⟨k', hk', _, hge⟩ := hH
  have hkk : k' = k := Option.some.inj (hk'.symm.trans hk)
  rw [hkk] at hge
  have hbern := bernoulli_step_pow_ge hu (P.two_mul_K_mul_Lgap_le_m N)
  have hLpos : 1 ≤ L := by
    have := P.Lgap_ge N
    have : 1 ≤ P.Qpow N := Nat.one_le_pow _ _ (by decide)
    omega
  have htheta_le : 2 ^ P.theta N u ≤ 2 * (P.K N + u) ^ m := by
    have hpos : (P.K N + u) ^ m ≠ 0 := by
      have : 0 < P.K N := Nat.two_pow_pos _
      positivity
    exact (Nat.pow_clog_lt_mul (by decide : 1 < 2) hpos).le
  have hstep : 2 ^ (L - 1) * 2 ^ P.theta N u ≤ (P.K N + u + 1) ^ m := by
    calc 2 ^ (L - 1) * 2 ^ P.theta N u
        ≤ 2 ^ (L - 1) * (2 * (P.K N + u) ^ m) := Nat.mul_le_mul_left _ htheta_le
      _ = 2 ^ L * (P.K N + u) ^ m := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hLpos]
      _ ≤ (P.K N + u + 1) ^ m := hbern
  calc 2 ^ (L - 1 + P.theta N u + m * P.D N)
      = (2 ^ (L - 1) * 2 ^ P.theta N u) * (2 ^ P.D N) ^ m := by
          rw [pow_add, pow_add, ← pow_mul, mul_comm m]
    _ ≤ (P.K N + u + 1) ^ m * (2 ^ P.D N) ^ m := Nat.mul_le_mul_right _ hstep
    _ = ((P.K N + u + 1) * 2 ^ P.D N) ^ m := (mul_pow _ _ _).symm
    _ ≤ (cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k)) ^ m :=
          Nat.pow_le_pow_left hge m

/-- Soundness SLB condition for Light `y` when `hExp > 0`: `4 * cnt ^ m ≤ 2 ^ hExp`. -/
theorem slb_soundness_of_light (x : List Bool) {u k : ℕ} {y : List Bool}
    (hL : isLight G R₀ q₀ x u y) (hk : findK G y = some k)
    (hpos : (paramsOf R₀ q₀).mPoly.eval x.length *
      ((paramsOf R₀ q₀).bK x.length + (paramsOf R₀ q₀).bB x.length + hsgInputLen G k) <
      (paramsOf R₀ q₀).theta x.length u + (paramsOf R₀ q₀).mPoly.eval x.length *
      (paramsOf R₀ q₀).D x.length + 4) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let m := P.mPoly.eval N
    let hExp := (P.theta N u + m * P.D N + 4) - m * (P.bK N + P.bB N + hsgInputLen G k)
    4 * cnt R₀ q₀ x (some y) ^ m ≤ 2 ^ hExp := by
  set P := paramsOf R₀ q₀
  set N := x.length
  set m := P.mPoly.eval N
  set shift := m * (P.bK N + P.bB N + hsgInputLen G k)
  set hExp := (P.theta N u + m * P.D N + 4) - shift
  obtain ⟨k', hk', _, hle⟩ := hL
  have hkk : k' = k := Option.some.inj (hk'.symm.trans hk)
  rw [hkk] at hle
  have hmul : 4 * cnt R₀ q₀ x (some y) ^ m * 2 ^ shift ≤ 2 ^ hExp * 2 ^ shift := by
    have hadd : hExp + shift = P.theta N u + m * P.D N + 4 := Nat.sub_add_cancel hpos.le
    rw [← pow_add, hadd]
    calc 4 * cnt R₀ q₀ x (some y) ^ m * 2 ^ shift
        = 4 * (cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k)) ^ m := by
            rw [mul_pow, ← pow_mul, mul_comm _ m, mul_assoc]
      _ ≤ 4 * ((P.K N + u) * 2 ^ P.D N) ^ m := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle m)
      _ = 4 * ((P.K N + u) ^ m * 2 ^ (m * P.D N)) := by rw [mul_pow, ← pow_mul, mul_comm m]
      _ ≤ 4 * (2 ^ P.theta N u * 2 ^ (m * P.D N)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) _))
      _ = 2 ^ (P.theta N u + m * P.D N + 2) := by rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ (P.theta N u + m * P.D N + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)

/-- Completeness SLB condition for Heavy `y` with `u < K N` and `hExp > 0`:
`4 * 2 ^ hExp ≤ cnt ^ m`. -/
theorem slb_completeness_of_heavy (x : List Bool) {u k : ℕ} {y : List Bool}
    (hu : u < (paramsOf R₀ q₀).K x.length) (hH : isHeavy G R₀ q₀ x u y)
    (hk : findK G y = some k)
    (hpos : (paramsOf R₀ q₀).mPoly.eval x.length *
      ((paramsOf R₀ q₀).bK x.length + (paramsOf R₀ q₀).bB x.length + hsgInputLen G k) <
      (paramsOf R₀ q₀).theta x.length u + (paramsOf R₀ q₀).mPoly.eval x.length *
      (paramsOf R₀ q₀).D x.length + 4) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let m := P.mPoly.eval N
    let hExp := (P.theta N u + m * P.D N + 4) - m * (P.bK N + P.bB N + hsgInputLen G k)
    4 * 2 ^ hExp ≤ cnt R₀ q₀ x (some y) ^ m := by
  set P := paramsOf R₀ q₀
  set N := x.length
  set m := P.mPoly.eval N
  set shift := m * (P.bK N + P.bB N + hsgInputLen G k)
  set hExp := (P.theta N u + m * P.D N + 4) - shift
  have hge := theta_heavy_pow_ge G R₀ q₀ x hu hH hk
  have hLge : 800 ≤ P.LgapPoly.eval N := by
    have := P.Lgap_ge N
    have : 1 ≤ P.Qpow N := Nat.one_le_pow _ _ (by decide)
    omega
  have hmul : 4 * 2 ^ hExp * 2 ^ shift ≤ cnt R₀ q₀ x (some y) ^ m * 2 ^ shift := by
    have hadd : hExp + shift = P.theta N u + m * P.D N + 4 := Nat.sub_add_cancel hpos.le
    calc 4 * 2 ^ hExp * 2 ^ shift
        = 2 ^ (P.theta N u + m * P.D N + 6) := by
            rw [mul_assoc, ← pow_add, hadd, pow_add]; ring
      _ ≤ 2 ^ (P.LgapPoly.eval N - 1 + P.theta N u + m * P.D N) :=
            Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k)) ^ m := hge
      _ = cnt R₀ q₀ x (some y) ^ m * 2 ^ shift := by
            rw [mul_pow, ← pow_mul, mul_comm _ m]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)

/-- Every Heavy query has at least one preimage (`cnt ≥ 1`), giving perfect completeness when
`hExp = 0`. -/
theorem cnt_pos_of_heavy (x : List Bool) {u : ℕ} {y : List Bool}
    (hH : isHeavy G R₀ q₀ x u y) :
    0 < cnt R₀ q₀ x (some y) := by
  obtain ⟨k, _, _, hge⟩ := hH
  have hposD : 0 < ((paramsOf R₀ q₀).K x.length + u + 1) * 2 ^ (paramsOf R₀ q₀).D x.length :=
    Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  by_contra hc0
  have hc : cnt R₀ q₀ x (some y) = 0 := by omega
  rw [hc, zero_mul] at hge
  omega

/-- When `hExp = 0`, every Light query has `cnt = 0`, giving perfect soundness for the single
witness check. -/
theorem cnt_eq_zero_of_light_of_hExp_zero (x : List Bool) {u k : ℕ} {y : List Bool}
    (hL : isLight G R₀ q₀ x u y) (hk : findK G y = some k)
    (hzero : (paramsOf R₀ q₀).theta x.length u + (paramsOf R₀ q₀).mPoly.eval x.length *
      (paramsOf R₀ q₀).D x.length + 4 ≤ (paramsOf R₀ q₀).mPoly.eval x.length *
      ((paramsOf R₀ q₀).bK x.length + (paramsOf R₀ q₀).bB x.length + hsgInputLen G k)) :
    cnt R₀ q₀ x (some y) = 0 := by
  set P := paramsOf R₀ q₀
  set N := x.length
  set m := P.mPoly.eval N
  set shift := m * (P.bK N + P.bB N + hsgInputLen G k)
  obtain ⟨k', hk', _, hle⟩ := hL
  have hkk : k' = k := Option.some.inj (hk'.symm.trans hk)
  rw [hkk] at hle
  have hbound : cnt R₀ q₀ x (some y) ^ m * 2 ^ (P.theta N u + m * P.D N + 4) ≤
      2 ^ (P.theta N u + m * P.D N) := by
    calc cnt R₀ q₀ x (some y) ^ m * 2 ^ (P.theta N u + m * P.D N + 4)
        ≤ cnt R₀ q₀ x (some y) ^ m * 2 ^ shift :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hzero)
      _ = (cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k)) ^ m := by
            rw [mul_pow, ← pow_mul, mul_comm _ m]
      _ ≤ ((P.K N + u) * 2 ^ P.D N) ^ m := Nat.pow_le_pow_left hle m
      _ = (P.K N + u) ^ m * 2 ^ (m * P.D N) := by rw [mul_pow, ← pow_mul, mul_comm m]
      _ ≤ 2 ^ P.theta N u * 2 ^ (m * P.D N) :=
            Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) _)
      _ = 2 ^ (P.theta N u + m * P.D N) := (pow_add _ _ _).symm
  by_contra hne
  have hpos : 1 ≤ cnt R₀ q₀ x (some y) ^ m := Nat.one_le_pow m _ (Nat.pos_of_ne_zero hne)
  have h16 : 16 * 2 ^ (P.theta N u + m * P.D N) ≤
      cnt R₀ q₀ x (some y) ^ m * 2 ^ (P.theta N u + m * P.D N + 4) := by
    calc 16 * 2 ^ (P.theta N u + m * P.D N)
        = 1 * 2 ^ (P.theta N u + m * P.D N + 4) := by rw [pow_add]; ring
      _ ≤ cnt R₀ q₀ x (some y) ^ m * 2 ^ (P.theta N u + m * P.D N + 4) :=
          Nat.mul_le_mul_right _ hpos
  have hpowpos : 0 < 2 ^ (P.theta N u + m * P.D N) := Nat.two_pow_pos _
  omega

/-- For Heavy `y`, if `c_t = false` (`b + m * (bK + bB + M_k) ≤ theta + m * D`), then
`2 ^ (Lgap - 1) * 2 ^ b ≤ cnt ^ m`. -/
theorem heavy_false_light_gap (x : List Bool) {u k b : ℕ} {y : List Bool}
    (hu : u < (paramsOf R₀ q₀).K x.length) (hH : isHeavy G R₀ q₀ x u y)
    (hk : findK G y = some k)
    (hfalse : b + (paramsOf R₀ q₀).mPoly.eval x.length *
      ((paramsOf R₀ q₀).bK x.length + (paramsOf R₀ q₀).bB x.length + hsgInputLen G k) ≤
      (paramsOf R₀ q₀).theta x.length u + (paramsOf R₀ q₀).mPoly.eval x.length *
      (paramsOf R₀ q₀).D x.length) :
    2 ^ ((paramsOf R₀ q₀).LgapPoly.eval x.length - 1) * 2 ^ b ≤
      cnt R₀ q₀ x (some y) ^ (paramsOf R₀ q₀).mPoly.eval x.length := by
  set P := paramsOf R₀ q₀
  set N := x.length
  set m := P.mPoly.eval N
  set shift := m * (P.bK N + P.bB N + hsgInputLen G k)
  have hge := theta_heavy_pow_ge G R₀ q₀ x hu hH hk
  have hmul : (2 ^ (P.LgapPoly.eval N - 1) * 2 ^ b) * 2 ^ shift ≤
      cnt R₀ q₀ x (some y) ^ m * 2 ^ shift := by
    calc (2 ^ (P.LgapPoly.eval N - 1) * 2 ^ b) * 2 ^ shift
        = 2 ^ (P.LgapPoly.eval N - 1 + (b + shift)) := by rw [mul_assoc, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (P.LgapPoly.eval N - 1 + (P.theta N u + m * P.D N)) :=
            Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hfalse _)
      _ = 2 ^ (P.LgapPoly.eval N - 1 + P.theta N u + m * P.D N) := by rw [Nat.add_assoc]
      _ ≤ (cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k)) ^ m := hge
      _ = cnt R₀ q₀ x (some y) ^ m * 2 ^ shift := by
            rw [mul_pow, ← pow_mul, mul_comm _ m]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)

/-- For Heavy `y`, if `cnt ^ m < 2 ^ (b + 1)` (honest `b`), then
`theta + m * D < b + m * (bK + bB + M_k)`. -/
theorem heavy_honest_ct_true (x : List Bool) {u k b : ℕ} {y : List Bool}
    (hu : u < (paramsOf R₀ q₀).K x.length) (hH : isHeavy G R₀ q₀ x u y)
    (hk : findK G y = some k)
    (hb : cnt R₀ q₀ x (some y) ^ (paramsOf R₀ q₀).mPoly.eval x.length < 2 ^ (b + 1)) :
    let P := paramsOf R₀ q₀
    let N := x.length
    P.theta N u + P.mPoly.eval N * P.D N <
      b + P.mPoly.eval N * (P.bK N + P.bB N + hsgInputLen G k) := by
  set P := paramsOf R₀ q₀
  set N := x.length
  set m := P.mPoly.eval N
  set shift := m * (P.bK N + P.bB N + hsgInputLen G k)
  have hge := theta_heavy_pow_ge G R₀ q₀ x hu hH hk
  have hLge : 800 ≤ P.LgapPoly.eval N := by
    have := P.Lgap_ge N
    have : 1 ≤ P.Qpow N := Nat.one_le_pow _ _ (by decide)
    omega
  have hlt : 2 ^ (P.theta N u + m * P.D N + 2) < 2 ^ (b + 1 + shift) := by
    calc 2 ^ (P.theta N u + m * P.D N + 2)
        ≤ 2 ^ (P.LgapPoly.eval N - 1 + P.theta N u + m * P.D N) :=
            Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (cnt R₀ q₀ x (some y) * 2 ^ (P.bK N + P.bB N + hsgInputLen G k)) ^ m := hge
      _ = cnt R₀ q₀ x (some y) ^ m * 2 ^ shift := by
            rw [mul_pow, ← pow_mul, mul_comm _ m]
      _ < 2 ^ (b + 1) * 2 ^ shift := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
      _ = 2 ^ (b + 1 + shift) := (pow_add _ _ _).symm
  have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  change P.theta N u + m * P.D N < b + shift
  omega

/-! ### Polynomial-time certificates for `queryAt` and `emit` -/

theorem computableInPolyTime_queryAt :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ => queryAt R₀ q₀ p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encBits) encUnary) (encOption encBits) := by
  let encIn := encPair (encPair encBits encBits) encUnary
  have hp1 := ComputableInPolyTime.fst (encPair encBits encBits) encUnary
  have hj := ComputableInPolyTime.snd (encPair encBits encBits) encUnary
  have hx := (ComputableInPolyTime.fst encBits encBits).comp hp1
  have hr := (ComputableInPolyTime.snd encBits encBits).comp hp1
  have hxlen := (ComputableInPolyTime.length encBool).comp hx
  have hc0 := (ComputableInPolyTime.unary_eval R₀.coinPoly).comp hxlen
  have hqN := (ComputableInPolyTime.unary_eval q₀).comp hxlen
  have hq0 := ComputableInPolyTime.unary_eq' hqN (ComputableInPolyTime.const 0)
  have ht := ComputableInPolyTime.unary_div' hj hqN
  have hidx := ComputableInPolyTime.unary_mod' hj hqN
  have htlt := ComputableInPolyTime.unary_lt' ht (ComputableInPolyTime.const 84)
  have hrow := ComputableInPolyTime.bitsRowWithInput hc0 ht hr
  have hqs := R₀.queryGen_polyTime.comp (hx.prod hrow)
  have hget : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ =>
        (R₀.queryGen (p.1.1, listRow (R₀.coinPoly.eval p.1.1.length)
          (p.2 / q₀.eval p.1.1.length) p.1.2))[p.2 % q₀.eval p.1.1.length]?)
      encIn (encOption encBits) :=
    ComputableInPolyTime.getElem? hqs hidx
  have hnone : ComputableInPolyTime
      (fun _ : (List Bool × List Bool) × ℕ => (none : Option (List Bool)))
      encIn (encOption encBits) :=
    ComputableInPolyTime.const none
  have hinner := ComputableInPolyTime.ite htlt hget hnone
  exact (ComputableInPolyTime.ite hq0 hnone hinner).of_enc_eq fun p => by
    dsimp only [queryAt, Function.comp_apply]
    by_cases h1 : q₀.eval p.1.1.length = 0
    · simp [h1]
    · by_cases h2 : p.2 / q₀.eval p.1.1.length < 84 <;> simp [h1, h2]

theorem computableInPolyTime_emit :
    ComputableInPolyTime (fun p : List Bool × List Bool => emit R₀ q₀ p.1 p.2)
      (encPair encBits encBits) (encOption encBits) := by
  let P := paramsOf R₀ q₀
  have hx := ComputableInPolyTime.fst encBits encBits
  have hw := ComputableInPolyTime.snd encBits encBits
  have hxlen := (ComputableInPolyTime.length encBool).comp hx
  have hcR := (ComputableInPolyTime.unary_eval P.cRPoly).comp hxlen
  have hqNum := (ComputableInPolyTime.unary_eval P.qNumPoly).comp hxlen
  have hbq := P.computableInPolyTime_bq.comp hxlen
  have hr := ComputableInPolyTime.bitsTakeWithInput hw hcR
  have hjBits := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hw hcR) hbq
  have hj := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hqNum hjBits
  have hlt := ComputableInPolyTime.unary_lt' hj hqNum
  have hq := (computableInPolyTime_queryAt R₀ q₀).comp ((hx.prod hr).prod hj)
  have hnone : ComputableInPolyTime (fun _ : List Bool × List Bool => (none : Option (List Bool)))
      (encPair encBits encBits) (encOption encBits) := ComputableInPolyTime.const none
  exact (ComputableInPolyTime.ite hlt hq hnone).of_enc_eq fun p => by
    dsimp only [emit, P, Function.comp_apply]
    by_cases h : BitString.boundedBinaryValue ((paramsOf R₀ q₀).qNumPoly.eval p.1.length)
        ((p.2.drop ((paramsOf R₀ q₀).cRPoly.eval p.1.length)).take
          ((paramsOf R₀ q₀).bq p.1.length)) <
        (paramsOf R₀ q₀).qNumPoly.eval p.1.length <;> simp [h]

end FixedReduction

end Papers.lipics_itcs_2021_29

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
public import Papers.lipics_itcs_2021_29.AuxInputPRG
public import Papers.lipics_itcs_2021_29.MajorityAmp
public import Papers.lipics_itcs_2021_29.StretchHSG

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Probabilistic.Parameter
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map

/-!
# Stage 2 Definitions for Theorem 8

Candidate infinitely-often one-way function `Stage2Data.candOWF`, query-inversion extractor
`Stage2Data.invFromAg`, empirical failure trial `Stage2Data.failTrial`, and elementary
probability and polynomial-time helpers supporting the Stage 2 reduction in `AIOWFToOWF.lean`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM
open scoped ENNReal

/-! ### Elementary polynomial, list, and probability helpers -/

theorem s2_bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).mpr ha)]

theorem s2_poly_eval_mono {q : Polynomial ℕ} {a b : ℕ} (hab : a ≤ b) :
    q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ih₁ ih₂
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

theorem s2_exists_poly_bound_unary {h : ℕ → ℕ}
    (hh : ComputableInPolyTime h encUnary encUnary) :
    ∃ P : Polynomial ℕ, ∀ n, h n ≤ P.eval n := by
  obtain ⟨_, d, _, c, hc⟩ := hh.exists_degree
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun n => ?_⟩
  have hlen := hc n
  simp only [encUnary_apply, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hlen ⊢
  exact hlen

theorem s2_exists_poly_bound_bits {K : List Bool → List Bool}
    (hK : ComputableInPolyTime K encBits encBits) :
    ∃ P : Polynomial ℕ, ∀ x, (K x).length ≤ P.eval x.length := by
  obtain ⟨_, d, _, c, hc⟩ := hK.exists_degree
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun x => ?_⟩
  have hlen := hc x
  simp only [encBits_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hlen ⊢
  exact hlen

theorem s2_uniformList_take_eq {m n : ℕ} (hmn : m ≤ n) :
    (uniformList n).map (List.take m) = uniformList m := by
  rcases Nat.exists_eq_add_of_le hmn with ⟨d, rfl⟩
  rw [uniformList_add, PMF.map_bind]
  trans (uniformList m).bind fun a => PMF.pure a
  · refine s2_bind_congr_support _ _ _ fun a ha => ?_
    have haLen : a.length = m := length_of_mem_support_uniformList ha
    rw [PMF.map_comp]
    have hconst : (List.take m ∘ fun b : List Bool => a ++ b) = Function.const _ a := by
      funext b; simp [List.take_left' haLen]
    rw [hconst, PMF.map_const]
  · exact PMF.bind_pure _

theorem s2_eval_mapM_eq_sampleAnswers {α β : Type} (prog : α → ProbComp β) (qs : List α) :
    ProbComp.eval (qs.mapM prog) = sampleAnswers (fun q => ProbComp.eval (prog q)) qs := by
  induction qs with
  | nil => simp [sampleAnswers_nil]
  | cons q qs ih =>
    simp only [List.mapM_cons, sampleAnswers_cons, ProbComp.eval_bind, ProbComp.eval_pure, ih]
    refine s2_bind_congr_support _ _ _ fun b _ => ?_
    rfl

private theorem mapM_all_cons_law {α : Type} (test : α → ProbComp Bool) (q : α) (qs : List α) :
    ((ProbComp.eval ((q :: qs).mapM test)).map fun bs => bs.all id) =
      (ProbComp.eval (test q)).bind fun b =>
        ((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id).map fun c => b && c := by
  simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  congr 1; funext b
  ext y
  simp only [PMF.bind_apply, PMF.map_apply, PMF.pure_apply]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (b :: a)]
  · by_cases h : y = (b && a.all id) <;> simp [h]
  · intro x hx; simp [hx]

theorem s2_mapM_all_true_le_mem {α : Type} (test : α → ProbComp Bool) (qs : List α)
    {q₀ : α} (hq₀ : q₀ ∈ qs) :
    (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id) true).toReal ≤
      (ProbComp.eval (test q₀) true).toReal := by
  induction qs with
  | nil => simp at hq₀
  | cons q qs ih =>
    have hlaw := mapM_all_cons_law test q qs
    have hprod :
        (((ProbComp.eval ((q :: qs).mapM test)).map fun bs => bs.all id) true).toReal =
          (ProbComp.eval (test q) true).toReal *
          (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id) true).toReal := by
      rw [hlaw, PMF.bind_apply, tsum_bool]
      have hfalse : (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id).map
          fun c => false && c) true = 0 := by
        simp [PMF.map_apply]
      have htrue : (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id).map
          fun c => true && c) = (ProbComp.eval (qs.mapM test)).map fun bs => bs.all id := by
        have hid : (fun c : Bool => true && c) = id := by funext c; rfl
        rw [hid, PMF.map_id]
      rw [hfalse, mul_zero, zero_add, htrue, ENNReal.toReal_mul]
    rw [hprod]
    rcases List.mem_cons.mp hq₀ with rfl | hmem
    · have hle1 : (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id) true).toReal ≤ 1 := by
        have h1 : (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id) true) ≤ 1 :=
          PMF.coe_le_one _ _
        exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans (by simp)
      nlinarith [ENNReal.toReal_nonneg (a := ProbComp.eval (test q₀) true)]
    · have hle1 : (ProbComp.eval (test q) true).toReal ≤ 1 := by
        have h1 : ProbComp.eval (test q) true ≤ 1 := PMF.coe_le_one _ _
        exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans (by simp)
      have hrec := ih hmem
      have hnonneg : 0 ≤ (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id) true).toReal :=
        ENNReal.toReal_nonneg
      nlinarith [ENNReal.toReal_nonneg (a := ProbComp.eval (test q) true)]

theorem s2_bool_pmf_toReal_add (p : PMF Bool) :
    (p true).toReal + (p false).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_bool] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at hr
  linarith

theorem s2_mapM_all_false_le_sum {α : Type} (test : α → ProbComp Bool) (qs : List α) :
    (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id) false).toReal ≤
      (qs.map fun q => (ProbComp.eval (test q) false).toReal).sum := by
  induction qs with
  | nil =>
    simp [PMF.pure_apply]
  | cons q qs ih =>
    have hlaw := mapM_all_cons_law test q qs
    have hfalse_eq :
        (((ProbComp.eval ((q :: qs).mapM test)).map fun bs => bs.all id) false).toReal =
          (ProbComp.eval (test q) false).toReal +
          (ProbComp.eval (test q) true).toReal *
            (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id) false).toReal := by
      rw [hlaw, PMF.bind_apply, tsum_bool]
      have hf : (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id).map
          fun c => false && c) false = 1 := by
        have hconst : (fun c : Bool => false && c) = Function.const Bool false := by
          funext c; rfl
        rw [hconst, PMF.map_const, PMF.pure_apply]
        simp
      have ht : (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id).map
          fun c => true && c) = (ProbComp.eval (qs.mapM test)).map fun bs => bs.all id := by
        have hid : (fun c : Bool => true && c) = id := by funext c; rfl
        rw [hid, PMF.map_id]
      rw [hf, mul_one, ht,
        ENNReal.toReal_add (PMF.apply_ne_top _ _)
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul]
    rw [hfalse_eq, List.map_cons, List.sum_cons]
    have hle1 : (ProbComp.eval (test q) true).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
    have hnn : 0 ≤ (((ProbComp.eval (qs.mapM test)).map fun bs => bs.all id) false).toReal :=
      ENNReal.toReal_nonneg
    nlinarith

theorem s2_bind_and_not_false_le (p q : PMF Bool) :
    ((p.bind fun a => q.map fun b => a && !b) false).toReal ≤
      (p false).toReal + (q true).toReal := by
  rw [PMF.bind_apply, tsum_bool]
  have hf : (q.map fun b => false && !b) false = 1 := by
    have hconst : (fun b : Bool => false && !b) = Function.const Bool false := by funext b; rfl
    rw [hconst, PMF.map_const, PMF.pure_apply]; simp
  have ht : (q.map fun b => true && !b) false = q true := by
    rw [PMF.map_apply, tsum_bool]; simp
  rw [hf, mul_one, ht,
    ENNReal.toReal_add (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul]
  have hle1 : (p true).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
  nlinarith [ENNReal.toReal_nonneg (a := q true)]

theorem s2_bind_and_not_true_eq (p q : PMF Bool) :
    ((p.bind fun a => q.map fun b => a && !b) true).toReal =
      (p true).toReal * (q false).toReal := by
  rw [PMF.bind_apply, tsum_bool]
  have hf : (q.map fun b => false && !b) true = 0 := by
    have hconst : (fun b : Bool => false && !b) = Function.const Bool false := by funext b; rfl
    rw [hconst, PMF.map_const, PMF.pure_apply]; simp
  have ht : (q.map fun b => true && !b) true = q false := by
    rw [PMF.map_apply, tsum_bool]; simp
  rw [hf, mul_zero, zero_add, ht, ENNReal.toReal_mul]

theorem s2_majorityAmp_query_fst_le
    (R : NonadaptiveOraclePPT (List Bool × List Bool) (List Bool)
      (encPair encBits encBits) encBits)
    (qB : Polynomial ℕ)
    (hqB : ∀ x r, r.length = R.coinPoly.eval x.length →
      (R.queryGen (x, r)).length ≤ qB.eval x.length ∧
      ∀ q ∈ R.queryGen (x, r), (encPair encBits encBits q).length ≤ qB.eval x.length)
    (x r : List Bool) (hr : r.length = (R.majorityAmp ([], []) qB).coinPoly.eval x.length)
    {q : List Bool × List Bool} (hq : q ∈ (R.majorityAmp ([], []) qB).queryGen (x, r)) :
    q.1.length ≤ qB.eval x.length := by
  rw [NonadaptiveOraclePPT.majorityAmp_queryGen, majorityQueryGen_eq, List.mem_flatMap] at hq
  rcases hq with ⟨t, ht, hmem⟩
  rw [List.mem_range] at ht
  rw [NonadaptiveOraclePPT.majorityAmp_coinPoly, Polynomial.eval_mul, Polynomial.eval_C] at hr
  rcases List.mem_append.mp hmem with hmemR | hmemPad
  · have hrt : ((r.drop (t * R.coinPoly.eval x.length)).take (R.coinPoly.eval x.length)).length =
        R.coinPoly.eval x.length := by
      rw [List.length_take, List.length_drop, hr]
      have h1 : (t + 1) * R.coinPoly.eval x.length ≤ majorityReps * R.coinPoly.eval x.length :=
        Nat.mul_le_mul_right _ ht
      have h2 : (t + 1) * R.coinPoly.eval x.length =
          t * R.coinPoly.eval x.length + R.coinPoly.eval x.length := Nat.succ_mul _ _
      omega
    have henc := (hqB x _ hrt).2 q hmemR
    have hfst : q.1.length ≤ (encPair encBits encBits q).length := by
      simp [encPair_apply, frame, encBits_apply]; omega
    exact le_trans hfst henc
  · have hq0 : q = ([], []) := List.eq_of_mem_replicate hmemPad
    simp [hq0]

/-! ### Finding `k` from `y.length = hsgOutputLen G k` and bounding `ImageLang G` -/

/-- Recover the unique `k` with `hsgOutputLen G k = y.length` (or `0` if none exists). -/
@[expose] def s2_findHSGK (G : AuxInputFunction) (y : List Bool) : ℕ :=
  ((List.range (y.length + 1)).filter fun j => decide (hsgOutputLen G j = y.length)).headD 0

theorem s2_findHSGK_eq (G : AuxInputFunction) {k : ℕ} {y : List Bool}
    (hy : y.length = hsgOutputLen G k) :
    s2_findHSGK G y = k := by
  have hk_le : k ≤ y.length := by
    rw [hy]
    exact (hsgOutputLen_strictMono G).id_le k
  have hfilt : ((List.range (y.length + 1)).filter fun j =>
      decide (hsgOutputLen G j = y.length)) = [k] := by
    have hmem : ∀ j, j ∈ ((List.range (y.length + 1)).filter fun j =>
        decide (hsgOutputLen G j = y.length)) ↔ j = k := by
      intro j
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hEq⟩
        exact (hsgOutputLen_strictMono G).injective (hEq.trans hy)
      · rintro rfl
        exact ⟨by omega, hy.symm⟩
    have hnd : ((List.range (y.length + 1)).filter fun j =>
        decide (hsgOutputLen G j = y.length)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    cases hl : ((List.range (y.length + 1)).filter fun j =>
        decide (hsgOutputLen G j = y.length)) with
    | nil =>
      have hk := (hmem k).mpr rfl
      rw [hl] at hk
      simp at hk
    | cons a l =>
      have ha : a = k := (hmem a).mp (by rw [hl]; simp)
      subst ha
      cases l with
      | nil => rfl
      | cons b l' =>
        have hb : b = a := (hmem b).mp (by rw [hl]; simp)
        rw [hl] at hnd
        simp [hb] at hnd
  simp [s2_findHSGK, hfilt]

theorem s2_findHSGK_polyTime (G : AuxInputFunction) :
    ComputableInPolyTime (s2_findHSGK G) encBits encUnary := by
  have hlen : ComputableInPolyTime (fun y : List Bool => y.length) encBits encUnary :=
    ComputableInPolyTime.length encBool
  have hrange : ComputableInPolyTime (fun y : List Bool => List.range (y.length + 1))
      encBits (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_succ.comp hlen)
  have htest : ComputableInPolyTime
      (fun p : List Bool × ℕ => decide (hsgOutputLen G p.2 = p.1.length))
      (encPair encBits encUnary) encBool :=
    ComputableInPolyTime.unary_eq'
      ((hsgOutputLen_polyTime G).comp (ComputableInPolyTime.snd encBits encUnary))
      (hlen.comp (ComputableInPolyTime.fst encBits encUnary))
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (y : List Bool) (j : ℕ) => decide (hsgOutputLen G j = y.length)) hrange htest
  exact (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp hfilt

theorem s2_imageLang_prob_le (G : AuxInputFunction) (k : ℕ) [DecidablePred (· ∈ ImageLang G)] :
    (((uniformList (hsgOutputLen G k)).map fun y =>
      decide (y ∈ ImageLang G)) true).toReal ≤ 1 / 64 := by
  set L := hsgOutputLen G k
  set M := hsgInputLen G k
  have hge : 5 * M + 16 ≤ L := hsgOutputLen_ge G k
  have hML : M + 16 ≤ L := by omega
  change ((((PMF.uniformOfFintype (BitString L)).map List.ofFn).map fun y =>
    decide (y ∈ ImageLang G)) true).toReal ≤ 1 / 64
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
  have hcard_le :
      (Finset.univ.filter fun y : BitString L => List.ofFn y ∈ ImageLang G).card ≤ 2 ^ M := by
    let imgSet : Finset (List Bool) :=
      Finset.univ.image fun s : BitString M => hsgEval G k (List.ofFn s)
    have hsub : (Finset.univ.filter fun y : BitString L => List.ofFn y ∈ ImageLang G).image
        List.ofFn ⊆ imgSet := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have hmem : List.ofFn v ∈ ImageLang G := (Finset.mem_filter.mp hv).2
      rcases hmem with ⟨k', hk', seed, hseed, hev⟩
      have hk_eq : k' = k := (hsgOutputLen_strictMono G).injective (by
        have hlen : (List.ofFn v).length = L := List.length_ofFn
        omega)
      subst hk_eq
      refine Finset.mem_image.mpr ⟨ofList M seed, Finset.mem_univ _, ?_⟩
      rw [ofFn_ofList hseed, hev]
    have hinj : Set.InjOn (List.ofFn : BitString L → List Bool)
        (Finset.univ.filter fun y : BitString L => List.ofFn y ∈ ImageLang G) :=
      fun _ _ _ _ h => List.ofFn_injective h
    calc (Finset.univ.filter fun y : BitString L => List.ofFn y ∈ ImageLang G).card
        = ((Finset.univ.filter fun y : BitString L => List.ofFn y ∈ ImageLang G).image
            List.ofFn).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ imgSet.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (BitString M)).card := Finset.card_image_le
      _ = 2 ^ M := by simp [BitString]
  have hsum : (∑ a : BitString L,
      if true = ((fun y => decide (y ∈ ImageLang G)) ∘ List.ofFn) a then
        PMF.uniformOfFintype (BitString L) a else 0) =
      ((Finset.univ.filter fun y : BitString L => List.ofFn y ∈ ImageLang G).card : ℝ≥0∞) *
        ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := by
    trans ∑ a : BitString L,
        if List.ofFn a ∈ ImageLang G then ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ else 0
    · refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [Function.comp_apply]
      by_cases ha : List.ofFn a ∈ ImageLang G
      · simp only [ha, decide_true, ↓reduceIte, PMF.uniformOfFintype_apply, BitString,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      · simp only [ha, decide_false, Bool.true_eq_false, ↓reduceIte]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hrew : (∑ b : BitString L,
      @ite ℝ≥0∞ (true = ((fun y => decide (y ∈ ImageLang G)) ∘ List.ofFn) b)
        (Classical.propDecidable _) (PMF.uniformOfFintype (BitString L) b) 0) =
      ((Finset.univ.filter fun y : BitString L => List.ofFn y ∈ ImageLang G).card : ℝ≥0∞) *
        ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← hsum]; refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> rfl
  rw [hrew, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← div_eq_mul_inv]
  have hcast : ((2 ^ L : ℕ) : ℝ) = (2 : ℝ) ^ L := by push_cast; rfl
  rw [hcast, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
  have hpow : (64 : ℝ) * (2 : ℝ) ^ M ≤ (2 : ℝ) ^ L := by
    have h64 : (64 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
    have h2 : (2 : ℝ) ^ 16 * (2 : ℝ) ^ M ≤ (2 : ℝ) ^ L := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M]
  have hcardR : ((Finset.univ.filter fun y : BitString L =>
      List.ofFn y ∈ ImageLang G).card : ℝ) ≤ (2 : ℝ) ^ M := by
    exact_mod_cast hcard_le
  nlinarith

theorem s2_markov_avoider_from_avg_false (L : ℕ) (P : List Bool → PMF Bool)
    (havg : (((uniformList L).bind fun y => P y) false).toReal ≤ 1 / 12) :
    (3 : ℝ) / 4 ≤ (((uniformList L).map fun y =>
      decide ((2 : ℝ) / 3 ≤ (P y true).toReal)) true).toReal := by
  have hsum_avg : (∑ y : BitString L, ((2 ^ L : ℕ) : ℝ)⁻¹ * (P (List.ofFn y) false).toReal) =
      (((uniformList L).bind fun y => P y) false).toReal := by
    change _ = (((PMF.uniformOfFintype (BitString L)).map List.ofFn).bind P false).toReal
    rw [PMF.bind_map, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [PMF.uniformOfFintype_apply, BitString, ENNReal.toReal_mul]
  let bad : Finset (BitString L) :=
    Finset.univ.filter fun y => ¬ (2 : ℝ) / 3 ≤ (P (List.ofFn y) true).toReal
  have hbad_lower : (1 / 3 : ℝ) * ((bad.card : ℝ) / (2 ^ L : ℝ)) ≤
      ∑ y : BitString L, ((2 ^ L : ℕ) : ℝ)⁻¹ * (P (List.ofFn y) false).toReal := by
    have h1 : ∑ y ∈ bad, ((2 ^ L : ℕ) : ℝ)⁻¹ * (1 / 3 : ℝ) ≤
        ∑ y ∈ bad, ((2 ^ L : ℕ) : ℝ)⁻¹ * (P (List.ofFn y) false).toReal := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hnot := (Finset.mem_filter.mp hy).2
      have htot := s2_bool_pmf_toReal_add (P (List.ofFn y))
      have hge13 : (1 / 3 : ℝ) ≤ (P (List.ofFn y) false).toReal := by linarith
      exact mul_le_mul_of_nonneg_left hge13 (by positivity)
    have h2 : ∑ y ∈ bad, ((2 ^ L : ℕ) : ℝ)⁻¹ * (P (List.ofFn y) false).toReal ≤
        ∑ y : BitString L, ((2 ^ L : ℕ) : ℝ)⁻¹ * (P (List.ofFn y) false).toReal :=
      Finset.sum_le_univ_sum_of_nonneg fun y =>
        mul_nonneg (by positivity) ENNReal.toReal_nonneg
    have hconst : ∑ _y ∈ bad, ((2 ^ L : ℕ) : ℝ)⁻¹ * (1 / 3 : ℝ) =
        (1 / 3 : ℝ) * ((bad.card : ℝ) / (2 ^ L : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    linarith
  have hbad_frac : (bad.card : ℝ) / (2 ^ L : ℝ) ≤ 1 / 4 := by
    linarith
  have hgood_eq : (((uniformList L).map fun y =>
      decide ((2 : ℝ) / 3 ≤ (P y true).toReal)) true).toReal =
      1 - (bad.card : ℝ) / (2 ^ L : ℝ) := by
    let good : Finset (BitString L) :=
      Finset.univ.filter fun y => (2 : ℝ) / 3 ≤ (P (List.ofFn y) true).toReal
    have hcard_sum : good.card + bad.card = 2 ^ L := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitString L)))
        (p := fun y => (2 : ℝ) / 3 ≤ (P (List.ofFn y) true).toReal)
      simpa [good, bad, BitString] using h
    change ((((PMF.uniformOfFintype (BitString L)).map List.ofFn).map fun y =>
      decide ((2 : ℝ) / 3 ≤ (P y true).toReal)) true).toReal = _
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
    have hsum : (∑ a : BitString L,
        if true = ((fun y => decide ((2 : ℝ) / 3 ≤ (P y true).toReal)) ∘ List.ofFn) a then
          PMF.uniformOfFintype (BitString L) a else 0) =
        (good.card : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := by
      trans ∑ a : BitString L,
          if (2 : ℝ) / 3 ≤ (P (List.ofFn a) true).toReal then ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ else 0
      · refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [Function.comp_apply]
        by_cases ha : (2 : ℝ) / 3 ≤ (P (List.ofFn a) true).toReal
        · simp only [ha, decide_true, ↓reduceIte, PMF.uniformOfFintype_apply, BitString,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        · simp only [ha, decide_false, Bool.true_eq_false, ↓reduceIte]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hrew : (∑ b : BitString L,
        @ite ℝ≥0∞ (true = ((fun y => decide ((2 : ℝ) / 3 ≤ (P y true).toReal)) ∘ List.ofFn) b)
          (Classical.propDecidable _) (PMF.uniformOfFintype (BitString L) b) 0) =
        (good.card : ℝ≥0∞) * ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [← hsum]; refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> rfl
    rw [hrew, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← div_eq_mul_inv]
    have hcast : ((2 ^ L : ℕ) : ℝ) = (2 : ℝ) ^ L := by push_cast; rfl
    rw [hcast]
    have hpos : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hsumR : (good.card : ℝ) + (bad.card : ℝ) = (2 : ℝ) ^ L := by exact_mod_cast hcard_sum
    field_simp [hpos]
    linarith
  linarith

/-! ### Candidate i.o.-OWF construction and query-inversion transfer -/

/-- Padded framed pair `true :: frame z ++ frame yf` padded with `false` to length `outLen`. -/
@[expose] def s2_padFramedPair (outLen : ℕ) (z yf : List Bool) : List Bool :=
  let raw := true :: frame z ++ frame yf
  raw ++ List.replicate (outLen - raw.length) false

theorem s2_padFramedPair_inj {outLen : ℕ} {z₁ yf₁ z₂ yf₂ : List Bool}
    (h : s2_padFramedPair outLen z₁ yf₁ = s2_padFramedPair outLen z₂ yf₂) :
    z₁ = z₂ ∧ yf₁ = yf₂ := by
  simp only [s2_padFramedPair, List.cons_append, List.cons.injEq, true_and] at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hz, hrest⟩ := frame_append_inj h
  obtain ⟨hyf, _⟩ := frame_append_inj hrest
  exact ⟨hz, hyf⟩

theorem s2_replicate_false_ne_padFramedPair {outLen : ℕ} (hpos : 0 < outLen)
    (z yf : List Bool) :
    List.replicate outLen false ≠ s2_padFramedPair outLen z yf := by
  intro h
  have hhd := congrArg (fun l => l.headD false) h
  rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨m, rfl⟩
  simp [s2_padFramedPair, List.replicate_succ] at hhd

/-- Parameters bundled for the Stage 2 candidate OWF `g` and avoider `B`. -/
structure Stage2Data (f : AuxInputFunction) (p : Polynomial ℕ)
    (R : NonadaptiveOraclePPT (List Bool × List Bool) (List Bool)
      (encPair encBits encBits) encBits) where
  /-- Deterministic polynomial-time Karp reduction from `ImageLang (aiPRG f p)` to `L`. -/
  K : List Bool → List Bool
  /-- Polynomial-time certificate for `K`. -/
  hK_poly : ComputableInPolyTime K encBits encBits
  /-- Polynomial bound on query count and encoded query length of `R`. -/
  qB : Polynomial ℕ
  /-- Proof that `R.queryGen` respects the query-count and query-length bound `qB`. -/
  hqB : ∀ x r, r.length = R.coinPoly.eval x.length →
    (R.queryGen (x, r)).length ≤ qB.eval x.length ∧
    ∀ q ∈ R.queryGen (x, r), (encPair encBits encBits q).length ≤ qB.eval x.length
  /-- Polynomial upper bound on `hsgOutputLen (aiPRG f p) k`. -/
  sY : Polynomial ℕ
  /-- Witness that `hsgOutputLen (aiPRG f p) k ≤ sY.eval k`. -/
  hsY : ∀ k, hsgOutputLen (aiPRG f p) k ≤ sY.eval k
  /-- Polynomial upper bound on `|(K y)|` at auxiliary-input length `k`. -/
  kMax : Polynomial ℕ
  /-- Witness that `(K y).length ≤ kMax.eval k` whenever `y` has output length `hsgOutputLen`. -/
  hkMax : ∀ k y, y.length = hsgOutputLen (aiPRG f p) k → (K y).length ≤ kMax.eval k
  /-- Monotone polynomial upper bound on `f.inputLen`. -/
  sX : Polynomial ℕ
  /-- Witness that `f.inputLen k ≤ sX.eval k`. -/
  hsX : ∀ k, f.inputLen k ≤ sX.eval k
  /-- Monotone polynomial upper bound on `f.outputLen`. -/
  outF : Polynomial ℕ
  /-- Witness that `f.outputLen k ≤ outF.eval k`. -/
  houtF : ∀ k, f.outputLen k ≤ outF.eval k

/-- Majority-amplified reduction obtained by repeating `R` with padded query bound `D.qB`. -/
@[expose] noncomputable def Stage2Data.R_amp {f p R} (D : Stage2Data f p R) :
    NonadaptiveOraclePPT (List Bool × List Bool) (List Bool)
      (encPair encBits encBits) encBits :=
  R.majorityAmp ([], []) D.qB

/-- Polynomial bound on the coin length used by `D.R_amp` on `K y`. -/
@[expose] noncomputable def Stage2Data.sR {f p R} (D : Stage2Data f p R) : Polynomial ℕ :=
  D.R_amp.coinPoly.comp D.kMax

theorem Stage2Data.sR_eq {f p R} (D : Stage2Data f p R) :
    D.sR = D.R_amp.coinPoly.comp D.kMax := rfl

/-- Polynomial bound on the query index / auxiliary-input length across `D.R_amp`. -/
@[expose] noncomputable def Stage2Data.Q {f p R} (D : Stage2Data f p R) : Polynomial ℕ :=
  (Polynomial.C majorityReps * D.qB).comp D.kMax + 1

/-- Polynomial bit length for encoding a query index `j < D.Q.eval k`. -/
@[expose] noncomputable def Stage2Data.sJ {f p R} (D : Stage2Data f p R) : Polynomial ℕ :=
  D.Q + 1

theorem Stage2Data.sJ_eq {f p R} (D : Stage2Data f p R) : D.sJ = D.Q + 1 := rfl

/-- Polynomial upper bound on `f.inputLen |z|` for queries `z` issued by `D.R_amp`. -/
@[expose] noncomputable def Stage2Data.sXPoly {f p R} (D : Stage2Data f p R) : Polynomial ℕ :=
  D.sX.comp D.Q

/-- Polynomial upper bound on `f.outputLen |z|` for queries `z` issued by `D.R_amp`. -/
@[expose] noncomputable def Stage2Data.outFPoly {f p R} (D : Stage2Data f p R) : Polynomial ℕ :=
  D.outF.comp D.Q

/-- Input-length polynomial `s` of the candidate i.o.-one-way function `D.candOWF`. -/
@[expose] noncomputable def Stage2Data.s {f p R} (D : Stage2Data f p R) : Polynomial ℕ :=
  D.sY + D.sR + D.sJ + D.sXPoly

theorem Stage2Data.s_eq {f p R} (D : Stage2Data f p R) :
    D.s = D.sY + D.sR + D.sJ + D.sXPoly := rfl

/-- Output-length polynomial `l` of the candidate i.o.-one-way function `D.candOWF`. -/
@[expose] noncomputable def Stage2Data.l {f p R} (D : Stage2Data f p R) : Polynomial ℕ :=
  Polynomial.C 2 * D.Q + Polynomial.C 2 * D.outFPoly + Polynomial.C 10

/-- Polynomial upper bound on `p.eval (f.inputLen |z|)` for queries `z` issued by `D.R_amp`. -/
@[expose] noncomputable def Stage2Data.pMax {f p R} (D : Stage2Data f p R) : Polynomial ℕ :=
  p.comp D.sXPoly + 1

theorem Stage2Data.Q_pos {f p R} (D : Stage2Data f p R) (k : ℕ) :
    0 < D.Q.eval k := by
  simp [Stage2Data.Q]

theorem Stage2Data.l_pos {f p R} (D : Stage2Data f p R) (k : ℕ) :
    0 < D.l.eval k := by
  simp [Stage2Data.l]

theorem Stage2Data.pMax_pos {f p R} (D : Stage2Data f p R) (k : ℕ) :
    0 < D.pMax.eval k := by
  simp [Stage2Data.pMax]

theorem Stage2Data.sR_ge {f p R} (D : Stage2Data f p R) {k : ℕ} {y : List Bool}
    (hy : y.length = hsgOutputLen (aiPRG f p) k) :
    D.R_amp.coinPoly.eval (D.K y).length ≤ D.sR.eval k := by
  simp only [Stage2Data.sR, Polynomial.eval_comp]
  exact s2_poly_eval_mono (D.hkMax k y hy)

theorem Stage2Data.queryLen_le_Q {f p R} (D : Stage2Data f p R) {k : ℕ}
    {y r : List Bool} (hy : y.length = hsgOutputLen (aiPRG f p) k)
    (hr : r.length = D.R_amp.coinPoly.eval (D.K y).length) :
    (D.R_amp.queryGen (D.K y, r)).length ≤ D.Q.eval k := by
  rw [Stage2Data.R_amp, R.majorityAmp_queryLen ([], []) D.qB (fun x r hr => (D.hqB x r hr).1)
    (D.K y) r hr]
  simp only [Stage2Data.Q, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one]
  have hmono : D.qB.eval (D.K y).length ≤ D.qB.eval (D.kMax.eval k) :=
    s2_poly_eval_mono (D.hkMax k y hy)
  have hmul := Nat.mul_le_mul_left majorityReps hmono
  omega

theorem Stage2Data.query_fst_le_Q {f p R} (D : Stage2Data f p R) {k : ℕ}
    {y r : List Bool} (hy : y.length = hsgOutputLen (aiPRG f p) k)
    (hr : r.length = D.R_amp.coinPoly.eval (D.K y).length)
    {q : List Bool × List Bool} (hq : q ∈ D.R_amp.queryGen (D.K y, r)) :
    q.1.length ≤ D.Q.eval k := by
  have h1 := s2_majorityAmp_query_fst_le R D.qB D.hqB (D.K y) r hr hq
  have hmono : D.qB.eval (D.K y).length ≤ D.qB.eval (D.kMax.eval k) :=
    s2_poly_eval_mono (D.hkMax k y hy)
  have hge1 : 1 ≤ majorityReps := by rw [majorityReps_eq]; omega
  have hmul : D.qB.eval (D.kMax.eval k) ≤ majorityReps * D.qB.eval (D.kMax.eval k) :=
    Nat.le_mul_of_pos_left _ (by omega)
  simp only [Stage2Data.Q, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one]
  omega

theorem Stage2Data.log_Q_succ_le_sJ {f p R} (D : Stage2Data f p R) (k : ℕ) :
    Nat.log 2 (D.Q.eval k) + 1 ≤ D.sJ.eval k := by
  have hlog := Nat.log_le_self 2 (D.Q.eval k)
  simp only [Stage2Data.sJ, Polynomial.eval_add, Polynomial.eval_one]
  omega

theorem Stage2Data.inputLen_le_sXPoly {f p R} (D : Stage2Data f p R) {k : ℕ}
    {z : List Bool} (hz : z.length ≤ D.Q.eval k) :
    f.inputLen z.length ≤ D.sXPoly.eval k := by
  simp only [Stage2Data.sXPoly, Polynomial.eval_comp]
  exact le_trans (f.inputLen_mono hz) (D.hsX (D.Q.eval k))

theorem Stage2Data.outputLen_le_outFPoly {f p R} (D : Stage2Data f p R) {k : ℕ}
    {z : List Bool} (hz : z.length ≤ D.Q.eval k) :
    f.outputLen z.length ≤ D.outFPoly.eval k := by
  simp only [Stage2Data.outFPoly, Polynomial.eval_comp]
  exact le_trans (f.outputLen_mono hz) (D.houtF (D.Q.eval k))

theorem Stage2Data.p_le_pMax {f p R} (D : Stage2Data f p R) {k : ℕ}
    {z : List Bool} (hz : z.length ≤ D.Q.eval k) :
    p.eval (f.inputLen z.length) ≤ D.pMax.eval k := by
  have h1 := s2_poly_eval_mono (q := p) (D.inputLen_le_sXPoly hz)
  simp only [Stage2Data.pMax, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_one]
  omega

/-- Candidate i.o.-OWF `g` built from `R_amp`, `K`, and `f`. -/
@[expose] noncomputable def Stage2Data.candOWF {f p R} (D : Stage2Data f p R)
    (k : ℕ) (w : List Bool) : List Bool :=
  let y := w.take (hsgOutputLen (aiPRG f p) k)
  let r := (w.drop (D.sY.eval k)).take (D.R_amp.coinPoly.eval (D.K y).length)
  let jBits := (w.drop (D.sY.eval k + D.sR.eval k)).take (Nat.log 2 (D.Q.eval k) + 1)
  let j := boundedBinaryValue (dyadicSize (D.Q.eval k)) jBits
  let qs := D.R_amp.queryGen (D.K y, r)
  if j < qs.length then
    let z := (qs.getD j ([], [])).1
    let x := (w.drop (D.sY.eval k + D.sR.eval k + D.sJ.eval k)).take (f.inputLen z.length)
    s2_padFramedPair (D.l.eval k) z (f.eval z x)
  else
    List.replicate (D.l.eval k) false

theorem Stage2Data.candOWF_eq {f p R} (D : Stage2Data f p R) (k : ℕ) (w : List Bool) :
    D.candOWF k w =
      let y := w.take (hsgOutputLen (aiPRG f p) k)
      let r := (w.drop (D.sY.eval k)).take (D.R_amp.coinPoly.eval (D.K y).length)
      let jBits := (w.drop (D.sY.eval k + D.sR.eval k)).take (Nat.log 2 (D.Q.eval k) + 1)
      let j := boundedBinaryValue (dyadicSize (D.Q.eval k)) jBits
      let qs := D.R_amp.queryGen (D.K y, r)
      if j < qs.length then
        let z := (qs.getD j ([], [])).1
        let x := (w.drop (D.sY.eval k + D.sR.eval k + D.sJ.eval k)).take (f.inputLen z.length)
        s2_padFramedPair (D.l.eval k) z (f.eval z x)
      else
        List.replicate (D.l.eval k) false := rfl

theorem Stage2Data.candOWF_polyTime {f p R} (D : Stage2Data f p R) :
    ComputableInPolyTime (fun pair : ℕ × List Bool => D.candOWF pair.1 pair.2)
      (encPair encUnary encBits) encBits := by
  let eIn := encPair encUnary encBits
  have hk : ComputableInPolyTime (fun pair : ℕ × List Bool => pair.1) eIn encUnary :=
    ComputableInPolyTime.fst encUnary encBits
  have hw : ComputableInPolyTime (fun pair : ℕ × List Bool => pair.2) eIn encBits :=
    ComputableInPolyTime.snd encUnary encBits
  have hL : ComputableInPolyTime (fun pair : ℕ × List Bool => hsgOutputLen (aiPRG f p) pair.1)
      eIn encUnary := (hsgOutputLen_polyTime (aiPRG f p)).comp hk
  have hy : ComputableInPolyTime (fun pair : ℕ × List Bool =>
      pair.2.take (hsgOutputLen (aiPRG f p) pair.1)) eIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hw hL
  have hKy := D.hK_poly.comp hy
  have hKylen := (ComputableInPolyTime.length encBool).comp hKy
  have hsY := (ComputableInPolyTime.unary_eval D.sY).comp hk
  have hsR := (ComputableInPolyTime.unary_eval D.sR).comp hk
  have hsJ := (ComputableInPolyTime.unary_eval D.sJ).comp hk
  have hQ := (ComputableInPolyTime.unary_eval D.Q).comp hk
  have hl := (ComputableInPolyTime.unary_eval D.l).comp hk
  have hrLen := (ComputableInPolyTime.unary_eval D.R_amp.coinPoly).comp hKylen
  have hr : ComputableInPolyTime (fun pair : ℕ × List Bool =>
      (pair.2.drop (D.sY.eval pair.1)).take (D.R_amp.coinPoly.eval (D.K
        (pair.2.take (hsgOutputLen (aiPRG f p) pair.1))).length)) eIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hw hsY) hrLen
  have hlogQ1 := ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.unary_log_two.comp hQ)
  have hdyQ : ComputableInPolyTime (fun pair : ℕ × List Bool => dyadicSize (D.Q.eval pair.1))
      eIn encUnary :=
    ComputableInPolyTime.unary_dyadicSize.comp hQ
  have hjBits := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hw (ComputableInPolyTime.unary_add' hsY hsR)) hlogQ1
  have hj := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hdyQ hjBits
  have hqs := D.R_amp.queryGen_polyTime.comp (hKy.prod hr)
  have hqlen := (ComputableInPolyTime.length (encPair encBits encBits)).comp hqs
  have hcond := ComputableInPolyTime.unary_lt' hj hqlen
  have hqelem := ComputableInPolyTime.listGetDWithInput hqs hj ([], [])
  have hz := hqelem.fst'
  have hzlen := (ComputableInPolyTime.length encBool).comp hz
  have hfin := f.inputLen_poly.comp hzlen
  have hdropX := ComputableInPolyTime.bitsDropWithInput hw
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hsY hsR) hsJ)
  have hx := ComputableInPolyTime.bitsTakeWithInput hdropX hfin
  have hfx := f.polyTime.comp (hz.prod hx)
  have hraw := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const [true])
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.frame.comp hz)
      (ComputableInPolyTime.frame.comp hfx))
  have hrawLen := (ComputableInPolyTime.length encBool).comp hraw
  have hpadLen := ComputableInPolyTime.unary_sub.comp (hl.prod hrawLen)
  have hthen := ComputableInPolyTime.bitsAppend hraw
    ((ComputableInPolyTime.bitsReplicate false).comp hpadLen)
  have helse := (ComputableInPolyTime.bitsReplicate false).comp hl
  exact (ComputableInPolyTime.ite hcond hthen helse).of_enc_eq fun pair => by
    simp [Stage2Data.candOWF, s2_padFramedPair]

theorem Stage2Data.candOWF_length {f p R} (D : Stage2Data f p R)
    (k : ℕ) (w : List Bool) (hw : w.length = D.s.eval k) :
    (D.candOWF k w).length = D.l.eval k := by
  have hs_eq : D.s.eval k = D.sY.eval k + D.sR.eval k + D.sJ.eval k + D.sXPoly.eval k := by
    simp [Stage2Data.s]
  unfold Stage2Data.candOWF
  dsimp only
  split_ifs with hlt
  · set y := w.take (hsgOutputLen (aiPRG f p) k)
    have hyLen : y.length = hsgOutputLen (aiPRG f p) k := by
      rw [List.length_take, hw, hs_eq]
      have h1 := D.hsY k; omega
    set r := (w.drop (D.sY.eval k)).take (D.R_amp.coinPoly.eval (D.K y).length)
    have hrLen : r.length = D.R_amp.coinPoly.eval (D.K y).length := by
      rw [List.length_take, List.length_drop, hw, hs_eq]
      have h1 := D.sR_ge hyLen; omega
    set jBits := (w.drop (D.sY.eval k + D.sR.eval k)).take (Nat.log 2 (D.Q.eval k) + 1)
    set j := boundedBinaryValue (dyadicSize (D.Q.eval k)) jBits
    set qs := D.R_amp.queryGen (D.K y, r)
    have hqmem : qs.getD j ([], []) ∈ qs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact List.getElem_mem hlt
    have hzLen : (qs.getD j ([], [])).1.length ≤ D.Q.eval k := D.query_fst_le_Q hyLen hrLen hqmem
    set z := (qs.getD j ([], [])).1
    have hfin : f.inputLen z.length ≤ D.sXPoly.eval k := D.inputLen_le_sXPoly hzLen
    set x := (w.drop (D.sY.eval k + D.sR.eval k + D.sJ.eval k)).take (f.inputLen z.length)
    have hxLen : x.length = f.inputLen z.length := by
      rw [List.length_take, List.length_drop, hw, hs_eq]; omega
    have hfxLen : (f.eval z x).length = f.outputLen z.length := f.length_eval z x hxLen
    have hfxLe : (f.eval z x).length ≤ D.outFPoly.eval k := by
      rw [hfxLen]; exact D.outputLen_le_outFPoly hzLen
    have hrawLe : (true :: frame z ++ frame (f.eval z x)).length ≤ D.l.eval k := by
      simp only [List.cons_append, List.length_cons, List.length_append, length_frame,
        Stage2Data.l, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      omega
    have hpad : (s2_padFramedPair (D.l.eval k) z (f.eval z x)).length =
        (true :: frame z ++ frame (f.eval z x)).length +
          (D.l.eval k - (true :: frame z ++ frame (f.eval z x)).length) := by
      simp only [s2_padFramedPair, List.length_append, List.length_replicate]
    omega
  · simp

/-- Inversion of `f_z` extracted from an inverter `A_g` for `D.candOWF`. -/
@[expose] noncomputable def Stage2Data.invFromAg {f p R} (D : Stage2Data f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (k : ℕ) (z yf : List Bool) :
    ProbComp (List Bool) := do
  let w' ← A_g k (s2_padFramedPair (D.l.eval k) z yf)
  pure ((w'.drop (D.sY.eval k + D.sR.eval k + D.sJ.eval k)).take (f.inputLen z.length))

theorem Stage2Data.invFromAg_eq {f p R} (D : Stage2Data f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (k : ℕ) (z yf : List Bool) :
    D.invFromAg A_g k z yf = (do
      let w' ← A_g k (s2_padFramedPair (D.l.eval k) z yf)
      pure ((w'.drop (D.sY.eval k + D.sR.eval k + D.sJ.eval k)).take
        (f.inputLen z.length))) := rfl

theorem Stage2Data.invFromAg_isPPTOn {f p R} (D : Stage2Data f p R)
    {A_g : ℕ → List Bool → ProbComp (List Bool)} (hAg : IsPPT encBits A_g) :
    IsPPTOn (encPair encUnary (encPair encBits encBits)) encBits
      (fun q => D.invFromAg A_g q.1 q.2.1 q.2.2) := by
  let eIn := encPair encUnary (encPair encBits encBits)
  have hk := ComputableInPolyTime.fst encUnary (encPair encBits encBits)
  have hzyf := ComputableInPolyTime.snd encUnary (encPair encBits encBits)
  have hz := hzyf.fst'
  have hyf := hzyf.snd'
  have hl := (ComputableInPolyTime.unary_eval D.l).comp hk
  have hraw := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const [true])
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.frame.comp hz)
      (ComputableInPolyTime.frame.comp hyf))
  have hrawLen := (ComputableInPolyTime.length encBool).comp hraw
  have hpadLen := ComputableInPolyTime.unary_sub.comp (hl.prod hrawLen)
  have harg := ComputableInPolyTime.bitsAppend hraw
    ((ComputableInPolyTime.bitsReplicate false).comp hpadLen)
  have hAg' : IsPPTOn eIn encBits
      (fun q => A_g q.1 (s2_padFramedPair (D.l.eval q.1) q.2.1 q.2.2)) :=
    (hAg.preprocess hk harg).congr fun q => by simp [s2_padFramedPair]
  have hpost : ComputableInPolyTime
      (fun pair : (ℕ × (List Bool × List Bool)) × List Bool =>
        (pair.2.drop (D.sY.eval pair.1.1 + D.sR.eval pair.1.1 + D.sJ.eval pair.1.1)).take
          (f.inputLen pair.1.2.1.length))
      (encPair eIn encBits) encBits := by
    have hp1 := ComputableInPolyTime.fst eIn encBits
    have hw' := ComputableInPolyTime.snd eIn encBits
    have hk' := hk.comp hp1
    have hz' := hz.comp hp1
    have hdrop := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.unary_eval D.sY).comp hk')
        ((ComputableInPolyTime.unary_eval D.sR).comp hk'))
      ((ComputableInPolyTime.unary_eval D.sJ).comp hk')
    have hfin := f.inputLen_poly.comp ((ComputableInPolyTime.length encBool).comp hz')
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw' hdrop) hfin
  exact (hAg'.map_with
    (f := fun (q : ℕ × (List Bool × List Bool)) (w' : List Bool) =>
      (w'.drop (D.sY.eval q.1 + D.sR.eval q.1 + D.sJ.eval q.1)).take (f.inputLen q.2.1.length))
    hpost).congr fun q => by
      simp [Stage2Data.invFromAg, ProbComp.eval_map]

/-- Failure rate of `D.invFromAg A_g k z` on uniform `f.inputLen |z|`-bit inputs. -/
@[expose] noncomputable def Stage2Data.failRate {f p R} (D : Stage2Data f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (k : ℕ) (z : List Bool) : ℝ :=
  1 - invertSuccessProb (f.eval z) (f.inputLen z.length)
    (fun yf => ProbComp.eval (D.invFromAg A_g k z yf))

theorem Stage2Data.failRate_eq {f p R} (D : Stage2Data f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (k : ℕ) (z : List Bool) :
    D.failRate A_g k z =
      1 - invertSuccessProb (f.eval z) (f.inputLen z.length)
        (fun yf => ProbComp.eval (D.invFromAg A_g k z yf)) := rfl

/-- Single randomized trial testing whether `invFromAg` fails on a random input `x`. -/
@[expose] noncomputable def Stage2Data.failTrial {f p R} (D : Stage2Data f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (k : ℕ) (z : List Bool) : ProbComp Bool := do
  let x ← BitString.sampleList (f.inputLen z.length)
  let x' ← D.invFromAg A_g k z (f.eval z x)
  pure !(decide (x'.length = f.inputLen z.length ∧ f.eval z x' = f.eval z x))

theorem Stage2Data.failTrial_eq {f p R} (D : Stage2Data f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (k : ℕ) (z : List Bool) :
    D.failTrial A_g k z = (do
      let x ← BitString.sampleList (f.inputLen z.length)
      let x' ← D.invFromAg A_g k z (f.eval z x)
      pure !(decide (x'.length = f.inputLen z.length ∧ f.eval z x' = f.eval z x))) := rfl

theorem Stage2Data.failTrial_true_eq_failRate {f p R} (D : Stage2Data f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (k : ℕ) (z : List Bool) :
    (ProbComp.eval (D.failTrial A_g k z) true).toReal = D.failRate A_g k z := by
  have hsucc : ProbComp.eval (D.failTrial A_g k z) =
      ((uniformList (f.inputLen z.length)).bind fun x =>
        (ProbComp.eval (D.invFromAg A_g k z (f.eval z x))).map fun x' =>
          decide (x'.length = f.inputLen z.length ∧ f.eval z x' = f.eval z x)).map Bool.not := by
    simp only [Stage2Data.failTrial, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl
  rw [hsucc, PMF.map_apply, tsum_bool]
  simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.true_eq_false, add_zero]
  have hsum := s2_bool_pmf_toReal_add ((uniformList (f.inputLen z.length)).bind fun x =>
    (ProbComp.eval (D.invFromAg A_g k z (f.eval z x))).map fun x' =>
      decide (x'.length = f.inputLen z.length ∧ f.eval z x' = f.eval z x))
  simp only [Stage2Data.failRate, invertSuccessProb_eq]
  linarith

theorem Stage2Data.failTrial_isPPTOn {f p R} (D : Stage2Data f p R)
    {A_g : ℕ → List Bool → ProbComp (List Bool)} (hAg : IsPPT encBits A_g) :
    IsPPTOn (encPair encUnary encBits) encBool (fun q => D.failTrial A_g q.1 q.2) := by
  let eIn := encPair encUnary encBits
  have hk := ComputableInPolyTime.fst encUnary encBits
  have hz := ComputableInPolyTime.snd encUnary encBits
  have hfin := f.inputLen_poly.comp ((ComputableInPolyTime.length encBool).comp hz)
  have hxSample : IsPPTOn eIn encBits (fun q => BitString.sampleList (f.inputLen q.2.length)) :=
    hfin.sampleList
  have hstep1 : IsPPTOn eIn (encPair eIn encBits)
      (fun q => (fun x => (q, x)) <$> BitString.sampleList (f.inputLen q.2.length)) :=
    hxSample.keep_input
  have hinv_step : IsPPTOn (encPair eIn encBits) encBits
      (fun pair => D.invFromAg A_g pair.1.1 pair.1.2 (f.eval pair.1.2 pair.2)) := by
    have hp1 := ComputableInPolyTime.fst eIn encBits
    have hx := ComputableInPolyTime.snd eIn encBits
    have hk' := hk.comp hp1
    have hz' := hz.comp hp1
    have hfx := f.polyTime.comp (hz'.prod hx)
    exact (D.invFromAg_isPPTOn hAg).preprocess (hk'.prod (hz'.prod hfx))
  have hstep2 := hstep1.bind hinv_step.keep_input
  have hpost : ComputableInPolyTime
      (fun t : ((ℕ × List Bool) × List Bool) × List Bool =>
        !(decide (t.2.length = f.inputLen t.1.1.2.length ∧
          f.eval t.1.1.2 t.2 = f.eval t.1.1.2 t.1.2)))
      (encPair (encPair eIn encBits) encBits) encBool := by
    have ht1 := ComputableInPolyTime.fst (encPair eIn encBits) encBits
    have hx' := ComputableInPolyTime.snd (encPair eIn encBits) encBits
    have hz' := hz.comp (ht1.fst')
    have hx := ht1.snd'
    have hx'len := (ComputableInPolyTime.length encBool).comp hx'
    have hfin' := f.inputLen_poly.comp ((ComputableInPolyTime.length encBool).comp hz')
    have hc1 := ComputableInPolyTime.unary_eq' hx'len hfin'
    have hfx' := f.polyTime.comp (hz'.prod hx')
    have hfx := f.polyTime.comp (hz'.prod hx)
    have hc2 := ComputableInPolyTime.decide_eq' hfx' hfx
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' hc1 hc2)
  exact (hstep2.map hpost).congr fun q => by
    simp [Stage2Data.failTrial, ProbComp.eval_bind, ProbComp.eval_map]

/-- If `w'` inverts `D.candOWF k w` on a valid index `j < qs.length`, then the `x'` slice of `w'`
inverts `f_z(x)`. -/
theorem Stage2Data.preimage_transfer {f p R} (D : Stage2Data f p R)
    {k : ℕ} {w w' : List Bool}
    (hw : w.length = D.s.eval k) (hw' : w'.length = D.s.eval k)
    (heq : D.candOWF k w' = D.candOWF k w)
    (hlt : boundedBinaryValue (dyadicSize (D.Q.eval k))
        ((w.drop (D.sY.eval k + D.sR.eval k)).take (Nat.log 2 (D.Q.eval k) + 1)) <
      (D.R_amp.queryGen (D.K (w.take (hsgOutputLen (aiPRG f p) k)),
        (w.drop (D.sY.eval k)).take
          (D.R_amp.coinPoly.eval (D.K (w.take (hsgOutputLen (aiPRG f p) k))).length))).length) :
    let y := w.take (hsgOutputLen (aiPRG f p) k)
    let r := (w.drop (D.sY.eval k)).take (D.R_amp.coinPoly.eval (D.K y).length)
    let j := boundedBinaryValue (dyadicSize (D.Q.eval k))
      ((w.drop (D.sY.eval k + D.sR.eval k)).take (Nat.log 2 (D.Q.eval k) + 1))
    let z := ((D.R_amp.queryGen (D.K y, r)).getD j ([], [])).1
    let x := (w.drop (D.sY.eval k + D.sR.eval k + D.sJ.eval k)).take (f.inputLen z.length)
    let x' := (w'.drop (D.sY.eval k + D.sR.eval k + D.sJ.eval k)).take (f.inputLen z.length)
    x'.length = f.inputLen z.length ∧ f.eval z x' = f.eval z x := by
  have hs_eq : D.s.eval k = D.sY.eval k + D.sR.eval k + D.sJ.eval k + D.sXPoly.eval k := by
    simp [Stage2Data.s]
  dsimp only
  set y := w.take (hsgOutputLen (aiPRG f p) k)
  set r := (w.drop (D.sY.eval k)).take (D.R_amp.coinPoly.eval (D.K y).length)
  set j := boundedBinaryValue (dyadicSize (D.Q.eval k))
    ((w.drop (D.sY.eval k + D.sR.eval k)).take (Nat.log 2 (D.Q.eval k) + 1))
  set qs := D.R_amp.queryGen (D.K y, r)
  set z := (qs.getD j ([], [])).1
  set x := (w.drop (D.sY.eval k + D.sR.eval k + D.sJ.eval k)).take (f.inputLen z.length)
  have hyLen : y.length = hsgOutputLen (aiPRG f p) k := by
    rw [List.length_take, hw, hs_eq]; have := D.hsY k; omega
  have hrLen : r.length = D.R_amp.coinPoly.eval (D.K y).length := by
    rw [List.length_take, List.length_drop, hw, hs_eq]; have := D.sR_ge hyLen; omega
  have hqmem : qs.getD j ([], []) ∈ qs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  have hzLen : z.length ≤ D.Q.eval k := D.query_fst_le_Q hyLen hrLen hqmem
  have hfin : f.inputLen z.length ≤ D.sXPoly.eval k := D.inputLen_le_sXPoly hzLen
  have hgw : D.candOWF k w = s2_padFramedPair (D.l.eval k) z (f.eval z x) := by
    unfold Stage2Data.candOWF; dsimp only; rw [ite_eq_left hlt]
  rw [hgw] at heq
  unfold Stage2Data.candOWF at heq
  dsimp only at heq
  split_ifs at heq with hlt'
  · obtain ⟨hz_eq, hfx_eq⟩ := s2_padFramedPair_inj heq
    refine ⟨?_, ?_⟩
    · rw [List.length_take, List.length_drop, hw', hs_eq]; omega
    · rw [hz_eq] at hfx_eq; exact hfx_eq
  · exact absurd heq (s2_replicate_false_ne_padFramedPair (D.l_pos k) z (f.eval z x))

end Papers.lipics_itcs_2021_29

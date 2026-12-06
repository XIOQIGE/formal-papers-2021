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
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Crypto.Computational.Stretch

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.UniformNat

/-!
# Stretching an Auxiliary-Input Generator into a Hitting Set Generator

Given a stretching auxiliary-input function `G = {G_z : {0,1}^{n(|z|)} → {0,1}^{ℓ(|z|)}}` with
`ℓ(|z|) > n(|z|)`, we truncate each step to one-bit stretch and iterate `PRGStretch.iterate`
for `5 (|z| + n(|z|)) + 16` steps, then absorb `z` into the seed to obtain a hitting set
generator `hsgEval G k : {0,1}^{k + n(k)} → {0,1}^{n(k) + 5(k + n(k)) + 16}`.

Because `hsgOutputLen G k` is strictly increasing in `k`, the image language `ImageLang G` lies
in `NP`. Moreover, a single-query nonadaptive hybrid argument reduces distinguishing `G` to
`(3/4)`-avoiding `hsgEval G`, preserving both nonadaptive black-box reductions (for Theorem 4)
and uniform PPT adversaries (for Theorem 8).
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM

/-! ### Stretched generator and hitting set generator construction -/

/-- Truncate `G_z(x)` to one-bit stretch `n(|z|) + 1`. -/
@[expose] def oneBitStep (G : AuxInputFunction) (z x : List Bool) : List Bool :=
  (G.eval z x).take (G.inputLen z.length + 1)

/-- Number of one-bit stretching steps at auxiliary-input length `k`. -/
@[expose] def stretchSteps (G : AuxInputFunction) (k : ℕ) : ℕ :=
  5 * (k + G.inputLen k) + 16

theorem stretchSteps_eq (G : AuxInputFunction) (k : ℕ) :
    stretchSteps G k = 5 * (k + G.inputLen k) + 16 := rfl

/-- Iterated stretched auxiliary-input generator `G_z^{(s(|z|))}(x)`. -/
@[expose] def stretchedEval (G : AuxInputFunction) (z x : List Bool) : List Bool :=
  PRGStretch.iterate (oneBitStep G z) (G.inputLen z.length) (stretchSteps G z.length) x

/-- Seed length `M(k) = k + n(k)` of the hitting set generator obtained by absorbing `z`. -/
@[expose] def hsgInputLen (G : AuxInputFunction) (k : ℕ) : ℕ :=
  k + G.inputLen k

theorem hsgInputLen_eq (G : AuxInputFunction) (k : ℕ) :
    hsgInputLen G k = k + G.inputLen k := rfl

/-- Output length `L(k) = n(k) + s(k)` of the hitting set generator. -/
@[expose] def hsgOutputLen (G : AuxInputFunction) (k : ℕ) : ℕ :=
  G.inputLen k + stretchSteps G k

theorem hsgOutputLen_eq (G : AuxInputFunction) (k : ℕ) :
    hsgOutputLen G k = G.inputLen k + stretchSteps G k := rfl

/-- Hitting set generator `G'_k(z ‖ x) = G_z^{(s(k))}(x)` taking `(k, seed)`. -/
@[expose] def hsgEval (G : AuxInputFunction) (k : ℕ) (seed : List Bool) : List Bool :=
  stretchedEval G (seed.take k) (seed.drop k)

theorem hsgOutputLen_strictMono (G : AuxInputFunction) : StrictMono (hsgOutputLen G) := by
  intro a b hab
  have hmono : G.inputLen a ≤ G.inputLen b := G.inputLen_mono (Nat.le_of_lt hab)
  simp only [hsgOutputLen, stretchSteps]
  omega

theorem hsgOutputLen_ge (G : AuxInputFunction) (k : ℕ) :
    5 * hsgInputLen G k + 16 ≤ hsgOutputLen G k := by
  simp only [hsgOutputLen, hsgInputLen, stretchSteps]
  omega

theorem hsgInputLen_le_hsgOutputLen (G : AuxInputFunction) (k : ℕ) :
    hsgInputLen G k < hsgOutputLen G k := by
  have := hsgOutputLen_ge G k
  omega

theorem oneBitStep_length (G : AuxInputFunction) (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (z x : List Bool) (hx : x.length = G.inputLen z.length) :
    (oneBitStep G z x).length = G.inputLen z.length + 1 := by
  simp only [oneBitStep, List.length_take, G.length_eval z x hx]
  have hlt := hstretch z.length
  omega

theorem stretchedEval_length (G : AuxInputFunction) (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (z x : List Bool) (hx : x.length = G.inputLen z.length) :
    (stretchedEval G z x).length = hsgOutputLen G z.length := by
  unfold stretchedEval hsgOutputLen
  rw [PRGStretch.length_iterate_of_le (oneBitStep_length G hstretch z) _ _ (le_of_eq hx.symm), hx]

theorem hsgEval_length (G : AuxInputFunction) (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (k : ℕ) (seed : List Bool) (hseed : seed.length = hsgInputLen G k) :
    (hsgEval G k seed).length = hsgOutputLen G k := by
  have htake : (seed.take k).length = k := by
    rw [List.length_take, hseed, hsgInputLen]
    omega
  have hdrop : (seed.drop k).length = G.inputLen k := by
    rw [List.length_drop, hseed, hsgInputLen]
    omega
  unfold hsgEval
  have h := stretchedEval_length G hstretch (seed.take k) (seed.drop k) (by rw [htake, hdrop])
  rwa [htake] at h

theorem stretchSteps_polyTime (G : AuxInputFunction) :
    ComputableInPolyTime (stretchSteps G) encUnary encUnary := by
  have hid : ComputableInPolyTime (fun k : ℕ => k) encUnary encUnary :=
    ComputableInPolyTime.id'
  have hsum := ComputableInPolyTime.unary_add' hid G.inputLen_poly
  have hmul := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5) hsum
  exact ComputableInPolyTime.unary_add' hmul (ComputableInPolyTime.const 16)

theorem hsgInputLen_polyTime (G : AuxInputFunction) :
    ComputableInPolyTime (hsgInputLen G) encUnary encUnary :=
  ComputableInPolyTime.unary_add' ComputableInPolyTime.id' G.inputLen_poly

theorem hsgOutputLen_polyTime (G : AuxInputFunction) :
    ComputableInPolyTime (hsgOutputLen G) encUnary encUnary :=
  ComputableInPolyTime.unary_add' G.inputLen_poly (stretchSteps_polyTime G)

theorem oneBitStep_polyTime (G : AuxInputFunction) :
    ComputableInPolyTime (fun p : List Bool × List Bool => oneBitStep G p.1 p.2)
      (encPair encBits encBits) encBits := by
  have hfst := ComputableInPolyTime.fst encBits encBits
  have hlen := (ComputableInPolyTime.length encBool).comp hfst
  have hn1 := ComputableInPolyTime.unary_succ.comp (G.inputLen_poly.comp hlen)
  exact ComputableInPolyTime.bitsTakeWithInput G.polyTime hn1

theorem stretchedEval_polyTime (G : AuxInputFunction) :
    ComputableInPolyTime (fun p : List Bool × List Bool => stretchedEval G p.1 p.2)
      (encPair encBits encBits) encBits := by
  have hfst := ComputableInPolyTime.fst encBits encBits
  have hsnd := ComputableInPolyTime.snd encBits encBits
  have hlen := (ComputableInPolyTime.length encBool).comp hfst
  have hgen : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool => oneBitStep G q.1.1 q.2)
      (encPair (encPair encBits encBits) encBits) encBits :=
    (oneBitStep_polyTime G).comp
      ((hfst.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  exact PRGStretch.polyTime_iterate hgen (G.inputLen_poly.comp hlen)
    ((stretchSteps_polyTime G).comp hlen) hsnd

theorem hsgEval_polyTime (G : AuxInputFunction) :
    ComputableInPolyTime (fun p : ℕ × List Bool => hsgEval G p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encBits
  have hseed := ComputableInPolyTime.snd encUnary encBits
  have htake := ComputableInPolyTime.bitsTakeWithInput hseed hk
  have hdrop := ComputableInPolyTime.bitsDropWithInput hseed hk
  exact (stretchedEval_polyTime G).comp (htake.prod hdrop)

/-! ### Image language of the stretched HSG lies in NP -/

/-- Image language `Im(G')` of the stretched hitting set generator. -/
@[expose] def ImageLang (G : AuxInputFunction) : Set (List Bool) :=
  { y | ∃ k : ℕ, y.length = hsgOutputLen G k ∧
    ∃ seed : List Bool, seed.length = hsgInputLen G k ∧ hsgEval G k seed = y }

theorem ImageLang_mem_NP (G : AuxInputFunction)
    (_hstretch : ∀ k, G.inputLen k < G.outputLen k) :
    ImageLang G ∈ NP encBits := by
  let certPoly : Polynomial ℕ := Polynomial.X
  let V : List Bool × List Bool → Bool := fun (y, w) =>
    (List.range (y.length + 1)).any fun k =>
      decide (y.length = hsgOutputLen G k) &&
      decide (hsgInputLen G k < w.length + 1) &&
      decide (hsgEval G k (w.take (hsgInputLen G k)) = y)
  have hV_poly : ComputableInPolyTime V (encPair encBits encBits) encBool := by
    have hy := ComputableInPolyTime.fst encBits encBits
    have hw := ComputableInPolyTime.snd encBits encBits
    have hylen := (ComputableInPolyTime.length encBool).comp hy
    have hrange := ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_succ.comp hylen)
    have htest : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × ℕ =>
          decide (p.1.1.length = hsgOutputLen G p.2) &&
          decide (hsgInputLen G p.2 < p.1.2.length + 1) &&
          decide (hsgEval G p.2 (p.1.2.take (hsgInputLen G p.2)) = p.1.1))
        (encPair (encPair encBits encBits) encUnary) encBool := by
      have hp1 := ComputableInPolyTime.fst (encPair encBits encBits) encUnary
      have hk := ComputableInPolyTime.snd (encPair encBits encBits) encUnary
      have hy' := hy.comp hp1
      have hw' := hw.comp hp1
      have hylen' := (ComputableInPolyTime.length encBool).comp hy'
      have hwlen' := (ComputableInPolyTime.length encBool).comp hw'
      have hL := (hsgOutputLen_polyTime G).comp hk
      have hM := (hsgInputLen_polyTime G).comp hk
      have hc1 := ComputableInPolyTime.unary_eq' hylen' hL
      have hc2 := ComputableInPolyTime.unary_lt' hM
        (ComputableInPolyTime.unary_succ.comp hwlen')
      have hev := (hsgEval_polyTime G).comp
        (hk.prod (ComputableInPolyTime.bitsTakeWithInput hw' hM))
      have hc3 := ComputableInPolyTime.decide_eq' hev hy'
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hc1 hc2) hc3
    exact ComputableInPolyTime.anyWith htest ComputableInPolyTime.id' hrange
  refine ⟨certPoly, V, hV_poly, fun y => ?_⟩
  constructor
  · rintro ⟨k, hyL, seed, hseedM, hgy⟩
    have hk_le : k ≤ y.length := by
      have : k ≤ hsgOutputLen G k := by
        simp only [hsgOutputLen, stretchSteps]
        omega
      omega
    have hM_le : hsgInputLen G k ≤ y.length := by
      have := hsgInputLen_le_hsgOutputLen G k
      omega
    let w : List Bool := seed ++ List.replicate (y.length - seed.length) false
    refine ⟨w, by simp [w, certPoly]; omega, ?_⟩
    simp only [V, List.any_eq_true, List.mem_range]
    refine ⟨k, by omega, ?_⟩
    have htake : w.take (hsgInputLen G k) = seed := by
      simp [w, ← hseedM]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hyL, htake, hgy, true_and, and_true]
    simp only [w, List.length_append, List.length_replicate, hseedM]
    omega
  · rintro ⟨w, _, hVw⟩
    simp only [V, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hVw
    obtain ⟨k, _, ⟨hyL, hMlt⟩, hgy⟩ := hVw
    refine ⟨k, hyL, w.take (hsgInputLen G k), ?_, hgy⟩
    rw [List.length_take]
    exact Nat.min_eq_left (Nat.lt_succ_iff.mp hMlt)

/-! ### Avoiding condition for the stretched HSG and hybrid reduction -/

/-- `O` `γ`-avoids the stretched HSG for all `k ≥ k₀`. -/
@[expose] def AvoidsStretchedHSGFrom (G : AuxInputFunction) (k₀ : ℕ) (γ : ℝ)
    (O : List Bool → PMF Bool) : Prop :=
  ∀ k ≥ k₀,
    (∀ seed : List Bool, seed.length = hsgInputLen G k →
      (2 : ℝ) / 3 ≤ (O (hsgEval G k seed) false).toReal) ∧
    γ ≤ (((BitString.uniformList (hsgOutputLen G k)).map fun y =>
      decide ((2 : ℝ) / 3 ≤ (O y true).toReal)) true).toReal

/-- `O` `γ`-avoids the stretched HSG for all `k : ℕ`. -/
@[expose] def AvoidsStretchedHSG (G : AuxInputFunction) (γ : ℝ)
    (O : List Bool → PMF Bool) : Prop :=
  AvoidsStretchedHSGFrom G 0 γ O

/-- Positive polynomial bounding `12 * stretchSteps G k` in terms of `G.inputLen k`. -/
@[expose] noncomputable def stretchDistPoly (G : AuxInputFunction) : Polynomial ℕ :=
  let c := G.inputLen_polyRelated.choose
  let d := G.inputLen_polyRelated.choose_spec.choose
  Polynomial.C (60 * c) * (Polynomial.X + 1) ^ d + Polynomial.C 60 * Polynomial.X +
    Polynomial.C 192

theorem stretchDistPoly_pos (G : AuxInputFunction) (n : ℕ) :
    0 < (stretchDistPoly G).eval n := by
  simp [stretchDistPoly]

theorem twelve_mul_stretchSteps_le (G : AuxInputFunction) (k : ℕ) :
    12 * stretchSteps G k ≤ (stretchDistPoly G).eval (G.inputLen k) := by
  have hrel := G.inputLen_polyRelated.choose_spec.choose_spec k
  have h60 : 60 * k ≤ 60 * G.inputLen_polyRelated.choose *
      (G.inputLen k + 1) ^ G.inputLen_polyRelated.choose_spec.choose := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 60 hrel
  simp only [stretchSteps, stretchDistPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  omega

/-- Single-query randomized hybrid oracle turning an oracle `O` on stretched outputs into a
distinguisher for `G`. -/
@[expose] noncomputable def hybridOracle (G : AuxInputFunction) (O : List Bool → PMF Bool)
    (q : List Bool × List Bool) : PMF Bool :=
  let z := q.1
  let y := q.2
  let k := z.length
  let n := G.inputLen k
  let s := stretchSteps G k
  (PMF.uniformOfFintype (Fin (2 ^ (Nat.log 2 s + 1)))).bind fun i =>
    if i.val < s then
      (BitString.uniformList i.val).bind fun suffix =>
        O (PRGStretch.iterate (oneBitStep G z) n (s - (i.val + 1)) (y.take (n + 1) ++ suffix))
    else
      PMF.pure false

private theorem prob_bind_toReal_le_of_le {α : Type} (μ : PMF α) (f : α → PMF Bool) (c : ℝ)
    (hf : ∀ a ∈ μ.support, (f a true).toReal ≤ c) :
    ((μ.bind f) true).toReal ≤ c := by
  have h1 : ((μ.bind f) true) ≤ ENNReal.ofReal c := by
    rw [PMF.bind_apply]
    calc ∑' a, μ a * f a true
        ≤ ∑' a, μ a * ENNReal.ofReal c := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : μ a = 0
          · simp [ha]
          · gcongr
            have hmem : a ∈ μ.support := (PMF.mem_support_iff _ _).mpr ha
            have hle := hf a hmem
            have hfin : f a true ≠ ⊤ := PMF.apply_ne_top (f a) true
            rw [← ENNReal.ofReal_toReal hfin]
            exact ENNReal.ofReal_le_ofReal hle
      _ = (∑' a, μ a) * ENNReal.ofReal c := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal c := by rw [μ.tsum_coe, one_mul]
  have hc0 : 0 ≤ c := by
    obtain ⟨a, ha⟩ := μ.support_nonempty
    exact le_trans ENNReal.toReal_nonneg (hf a ha)
  calc ((μ.bind f) true).toReal
      ≤ (ENNReal.ofReal c).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = c := ENNReal.toReal_ofReal hc0

private theorem prob_bind_toReal_ge_mul {α : Type} (μ : PMF α) (f : α → PMF Bool) (c : ℝ)
    (hc : 0 ≤ c) :
    c * ((μ.map fun a => decide (c ≤ (f a true).toReal)) true).toReal ≤
      ((μ.bind f) true).toReal := by
  have h1 : ENNReal.ofReal c * (μ.map fun a => decide (c ≤ (f a true).toReal)) true ≤
      (μ.bind f) true := by
    rw [PMF.map_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    by_cases hcond : c ≤ (f a true).toReal
    · have htrue : true = decide (c ≤ (f a true).toReal) := by simp [hcond]
      rw [ite_eq_left htrue, mul_comm (ENNReal.ofReal c)]
      gcongr
      have hfin : f a true ≠ ⊤ := PMF.apply_ne_top (f a) true
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hcond
    · have hfalse : ¬ (true = decide (c ≤ (f a true).toReal)) := by simp [hcond]
      rw [ite_eq_right hfalse, mul_zero]
      exact zero_le
  have h2 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2

private theorem advantage_toReal_eq (p q : PMF Bool) :
    (Game.advantage p q : ℝ) = |(p true).toReal - (q true).toReal| := by
  simpa [Game.succProbability] using Game.coe_advantage p q

/-- Quantitative single-`z` distinguishing bound for `hybridOracle`: if `O` `(3/4)`-avoids
`hsgEval G` at `k = z.length`, then `hybridOracle G O` achieves distinguishing advantage at
least `1 / (stretchDistPoly G).eval (G.inputLen k)` at auxiliary input `z`. -/
theorem hybridOracle_distinguishes_at (G : AuxInputFunction)
    (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (O : List Bool → PMF Bool) (z : List Bool)
    (hAvoid_img : ∀ seed : List Bool, seed.length = hsgInputLen G z.length →
      (2 : ℝ) / 3 ≤ (O (hsgEval G z.length seed) false).toReal)
    (hAvoid_unif : (3 : ℝ) / 4 ≤
      (((BitString.uniformList (hsgOutputLen G z.length)).map fun y =>
        decide ((2 : ℝ) / 3 ≤ (O y true).toReal)) true).toReal) :
    1 / (((stretchDistPoly G).eval (G.inputLen z.length) : ℕ) : ℝ) ≤
      |(((BitString.uniformList (G.inputLen z.length)).bind fun x =>
          hybridOracle G O (z, G.eval z x)) true).toReal -
       (((BitString.uniformList (G.outputLen z.length)).bind fun y =>
          hybridOracle G O (z, y)) true).toReal| := by
  set k := z.length
  set n := G.inputLen k
  set s := stretchSteps G k
  set M := 2 ^ (Nat.log 2 s + 1)
  have hs_pos : 0 < s := by simp [s, stretchSteps]
  have hs_le_M : s ≤ M := Nat.le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two s)
  have hM_le_2s : M ≤ 2 * s := by
    calc M = 2 * 2 ^ Nat.log 2 s := pow_succ' 2 _
      _ ≤ 2 * s := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hs_pos.ne')
  -- Define the hybrid distributions h_i
  let H : ℕ → PMF Bool := fun i => (PRGStretch.hybrid (oneBitStep G z) n s i).bind O
  -- Lower bound |H 0 - H s| ≥ 1/6
  have hH0_le : (H 0 true).toReal ≤ 1 / 3 := by
    change (((BitString.uniformList (n + 0)).map
      (PRGStretch.iterate (oneBitStep G z) n (s - 0))).bind O true).toReal ≤ 1 / 3
    rw [PMF.bind_map]
    refine prob_bind_toReal_le_of_le _ _ (1 / 3) fun x hx => ?_
    have hxlen : x.length = n := by
      simpa using BitString.length_of_mem_support_uniformList hx
    have hseedlen : (z ++ x).length = hsgInputLen G k := by
      simp [hsgInputLen, k, n, hxlen]
    have hEq : hsgEval G k (z ++ x) = PRGStretch.iterate (oneBitStep G z) n (s - 0) x := by
      simp [hsgEval, stretchedEval, k, n, s, List.take_left' (rfl : z.length = k),
        List.drop_left' (rfl : z.length = k)]
    have hfalse := hAvoid_img (z ++ x) hseedlen
    rw [hEq, PMF.toReal_false_eq_one_sub] at hfalse
    change (O (PRGStretch.iterate (oneBitStep G z) n (s - 0) x) true).toReal ≤ 1 / 3
    linarith
  have hHs_ge : (1 : ℝ) / 2 ≤ (H s true).toReal := by
    have hHs_eq : H s = (BitString.uniformList (hsgOutputLen G k)).bind O := by
      simp [H, PRGStretch.hybrid_last, hsgOutputLen, n, s]
    rw [hHs_eq]
    have hmul := prob_bind_toReal_ge_mul (BitString.uniformList (hsgOutputLen G k)) O (2 / 3)
      (by norm_num)
    linarith
  have hgap : (1 : ℝ) / 6 ≤ (Game.advantage (H 0) (H s) : ℝ) := by
    rw [advantage_toReal_eq]
    have : (1 : ℝ) / 6 ≤ (H s true).toReal - (H 0 true).toReal := by linarith
    exact le_trans this (by rw [abs_sub_comm]; exact le_abs_self _)
  -- Relate real/ideal hybridOracle distributions to average of H i vs H (i+1)
  have hreal_eq : ((BitString.uniformList n).bind fun x => hybridOracle G O (z, G.eval z x)) =
      (PMF.uniformOfFintype (Fin M)).bind fun i =>
        if i.val < s then H i.val else PMF.pure false := by
    change ((BitString.uniformList n).bind fun x =>
      (PMF.uniformOfFintype (Fin M)).bind fun i =>
        if i.val < s then
          (BitString.uniformList i.val).bind fun suffix =>
            O (PRGStretch.iterate (oneBitStep G z) n (s - (i.val + 1))
              ((G.eval z x).take (n + 1) ++ suffix))
        else PMF.pure false) = _
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun i _ => ?_
    by_cases hi : i.val < s
    · simp only [hi, ↓reduceIte, H]
      have hreal := PRGStretch.real_hop (oneBitStep G z) n s i.val hi
      have hsub := congrArg (·.bind O) hreal
      simp only [PMF.monad_bind_eq_bind, generatorEnsemble, PMF.bind_map, PMF.bind_bind] at hsub
      rw [← hsub]
      refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
      simp [oneBitStep, k, n, s, Function.comp_def]
    · simp [hi, PMF.bind_const]
  have hideal_eq : ((BitString.uniformList (G.outputLen k)).bind fun y => hybridOracle G O (z, y)) =
      (PMF.uniformOfFintype (Fin M)).bind fun i =>
        if i.val < s then H (i.val + 1) else PMF.pure false := by
    have hn1_le : n + 1 ≤ G.outputLen k := hstretch k
    have htake_eq : (BitString.uniformList (G.outputLen k)).map (List.take (n + 1)) =
        BitString.uniformList (n + 1) := BitString.uniformList_take hn1_le
    change ((BitString.uniformList (G.outputLen k)).bind fun y =>
      (PMF.uniformOfFintype (Fin M)).bind fun i =>
        if i.val < s then
          (BitString.uniformList i.val).bind fun suffix =>
            O (PRGStretch.iterate (oneBitStep G z) n (s - (i.val + 1))
              (y.take (n + 1) ++ suffix))
        else PMF.pure false) = _
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun i _ => ?_
    by_cases hi : i.val < s
    · simp only [hi, ↓reduceIte, H]
      have hideal := PRGStretch.ideal_hop (oneBitStep G z) n s i.val
      have hsub := congrArg (·.bind O) hideal
      simp only [PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_bind] at hsub
      rw [← hsub, ← htake_eq, PMF.bind_map]
      rfl
    · simp [hi, PMF.bind_const]
  have havg := Game.advantage_hybrid_average H s M hs_le_M
  rw [← hreal_eq, ← hideal_eq] at havg
  have havg_real : (Game.advantage (H 0) (H s) : ℝ) =
      (M : ℝ) * |(((BitString.uniformList n).bind fun x =>
          hybridOracle G O (z, G.eval z x)) true).toReal -
        (((BitString.uniformList (G.outputLen k)).bind fun y =>
          hybridOracle G O (z, y)) true).toReal| := by
    have hcoe := congrArg (fun x : NNReal => (x : ℝ)) havg
    rw [NNReal.coe_mul, NNReal.coe_natCast, advantage_toReal_eq] at hcoe
    exact hcoe
  have hpoly_bound : (6 * M : ℝ) ≤ ((stretchDistPoly G).eval n : ℕ) := by
    have hnat : 6 * M ≤ (stretchDistPoly G).eval n := by
      have h12 := twelve_mul_stretchSteps_le G k
      change 12 * s ≤ (stretchDistPoly G).eval n at h12
      omega
    exact_mod_cast hnat
  have hpoly_pos : (0 : ℝ) < ((stretchDistPoly G).eval n : ℕ) := by
    exact_mod_cast stretchDistPoly_pos G n
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  rw [div_le_iff₀ hpoly_pos]
  nlinarith

/-- If `O` `(3/4)`-avoids `hsgEval G` at all `k`, then `hybridOracle G O`
`(1 / stretchDistPoly G)`-distinguishes `G`. -/
theorem hybridOracle_distinguishes (G : AuxInputFunction)
    (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    {O : List Bool → PMF Bool} (hO : AvoidsStretchedHSG G (3 / 4) O) :
    DistinguishesAIF G (fun n => 1 / (((stretchDistPoly G).eval n : ℕ) : ℝ))
      (hybridOracle G O) := fun z =>
  hybridOracle_distinguishes_at G hstretch O z (hO z.length (Nat.zero_le _)).1
    (hO z.length (Nat.zero_le _)).2

/-! ### Composing a nonadaptive reduction with the single-query hybrid gadget -/

private theorem eval_hybrid_seeded (G : AuxInputFunction) (O : List Bool → PMF Bool)
    (z y : List Bool) (logBound stepBound : ℕ)
    (hlog : Nat.log 2 (stretchSteps G z.length) + 1 ≤ logBound)
    (hstep : stretchSteps G z.length ≤ stepBound) :
    let k := z.length
    let n := G.inputLen k
    let s := stretchSteps G k
    let b := Nat.log 2 s + 1
    hybridOracle G O (z, y) =
      (BitString.uniformList (logBound + stepBound)).bind fun block =>
        let i := BitString.boundedBinaryValue s (block.take b)
        if i < s then
          let suffix := (block.drop logBound).take i
          O (PRGStretch.iterate (oneBitStep G z) n (s - (i + 1)) (y.take (n + 1) ++ suffix))
        else
          PMF.pure false := by
  set k := z.length
  set n := G.inputLen k
  set s := stretchSteps G k
  set b := Nat.log 2 s + 1
  rw [BitString.uniformList_add]
  simp only [hybridOracle, PMF.bind_map, PMF.bind_bind]
  have htake_b : (BitString.uniformList logBound).map (List.take b) = BitString.uniformList b :=
    BitString.uniformList_take hlog
  have hval : (BitString.uniformList b).map BitString.binaryValue =
      (PMF.uniformOfFintype (Fin (2 ^ b))).map Fin.val :=
    BitString.uniformList_binaryValue b
  have hinner : ∀ w : List Bool, w.length = logBound →
      ((BitString.uniformList stepBound).bind fun tail =>
        let i := BitString.boundedBinaryValue s ((w ++ tail).take b)
        if i < s then
          O (PRGStretch.iterate (oneBitStep G z) n (s - (i + 1))
            (y.take (n + 1) ++ ((w ++ tail).drop logBound).take i))
        else PMF.pure false) =
      (let i := BitString.binaryValue (w.take b)
       if i < s then
         (BitString.uniformList i).bind fun suffix =>
           O (PRGStretch.iterate (oneBitStep G z) n (s - (i + 1)) (y.take (n + 1) ++ suffix))
       else PMF.pure false) := by
    intro w hw
    have htake_w : (w ++ ·) ⁻¹' Set.univ = Set.univ := rfl
    have hwb : ∀ tail : List Bool, (w ++ tail).take b = w.take b := fun tail =>
      List.take_append_of_le_length (by omega)
    have hdrop_w : ∀ tail : List Bool, (w ++ tail).drop logBound = tail := fun tail =>
      List.drop_left' hw
    simp only [hwb, hdrop_w, BitString.boundedBinaryValue_eq]
    by_cases hlt : BitString.binaryValue (w.take b) < s
    · have hmin : min s (BitString.binaryValue (w.take b)) = BitString.binaryValue (w.take b) :=
        Nat.min_eq_right (Nat.le_of_lt hlt)
      simp only [hmin, hlt, ↓reduceIte]
      have htake_suf := BitString.uniformList_take (le_trans (Nat.le_of_lt hlt) hstep)
      rw [← htake_suf, PMF.bind_map]
      rfl
    · have hmin : min s (BitString.binaryValue (w.take b)) = s :=
        Nat.min_eq_left (Nat.le_of_not_lt hlt)
      simp only [hmin, hlt, lt_irrefl, ↓reduceIte, PMF.bind_const]
  calc (PMF.uniformOfFintype (Fin (2 ^ b))).bind (fun i =>
        if i.val < s then
          (BitString.uniformList i.val).bind fun suffix =>
            O (PRGStretch.iterate (oneBitStep G z) n (s - (i.val + 1)) (y.take (n + 1) ++ suffix))
        else PMF.pure false)
      = ((PMF.uniformOfFintype (Fin (2 ^ b))).map Fin.val).bind (fun i =>
        if i < s then
          (BitString.uniformList i).bind fun suffix =>
            O (PRGStretch.iterate (oneBitStep G z) n (s - (i + 1)) (y.take (n + 1) ++ suffix))
        else PMF.pure false) := by rw [PMF.bind_map]; rfl
    _ = ((BitString.uniformList logBound).map (fun w => BitString.binaryValue (w.take b))).bind
        (fun i =>
          if i < s then
            (BitString.uniformList i).bind fun suffix =>
              O (PRGStretch.iterate (oneBitStep G z) n (s - (i + 1)) (y.take (n + 1) ++ suffix))
          else PMF.pure false) := by
        rw [← hval, ← htake_b, PMF.map_comp]
        rfl
    _ = (BitString.uniformList logBound).bind (fun w =>
          let i := BitString.binaryValue (w.take b)
          if i < s then
            (BitString.uniformList i).bind fun suffix =>
              O (PRGStretch.iterate (oneBitStep G z) n (s - (i + 1)) (y.take (n + 1) ++ suffix))
          else PMF.pure false) := by rw [PMF.bind_map]; rfl
    _ = (BitString.uniformList logBound).bind (fun w =>
          (BitString.uniformList stepBound).bind fun tail =>
            let i := BitString.boundedBinaryValue s ((w ++ tail).take b)
            if i < s then
              O (PRGStretch.iterate (oneBitStep G z) n (s - (i + 1))
                (y.take (n + 1) ++ ((w ++ tail).drop logBound).take i))
            else PMF.pure false) := by
        refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
        exact (hinner w (BitString.length_of_mem_support_uniformList hw)).symm

private theorem eval_sampleAnswers_hybrid (G : AuxInputFunction) (O : List Bool → PMF Bool)
    (logBound stepBound : ℕ) (qs : List (List Bool × List Bool))
    (hlog : ∀ q ∈ qs, Nat.log 2 (stretchSteps G q.1.length) + 1 ≤ logBound)
    (hstep : ∀ q ∈ qs, stretchSteps G q.1.length ≤ stepBound) :
    let blk := logBound + stepBound
    ∀ total : ℕ, qs.length * blk ≤ total →
      sampleAnswers (hybridOracle G O) qs =
        (BitString.uniformList total).bind fun tape =>
          let queryOf := fun (p : (List Bool × List Bool) × ℕ) =>
            let z := p.1.1
            let y := p.1.2
            let block := (tape.drop (p.2 * blk)).take blk
            let s := stretchSteps G z.length
            let b := Nat.log 2 s + 1
            let i := BitString.boundedBinaryValue s (block.take b)
            if i < s then
              PRGStretch.iterate (oneBitStep G z) (G.inputLen z.length) (s - (i + 1))
                (y.take (G.inputLen z.length + 1) ++ (block.drop logBound).take i)
            else []
          let activeOf := fun (p : (List Bool × List Bool) × ℕ) =>
            let z := p.1.1
            let block := (tape.drop (p.2 * blk)).take blk
            let s := stretchSteps G z.length
            let b := Nat.log 2 s + 1
            decide (BitString.boundedBinaryValue s (block.take b) < s)
          (sampleAnswers O (qs.zipIdx.map queryOf)).map fun ans =>
            (qs.zipIdx.map activeOf).zipWith (fun act a => act && a) ans := by
  intro blk
  induction qs with
  | nil =>
    intro total _
    simp only [sampleAnswers_nil, List.zipIdx_nil, List.map_nil, List.zipWith_nil_left,
      PMF.pure_map, PMF.bind_const]
  | cons q qs ih =>
    intro total htot
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at htot
    have htail : qs.length * blk ≤ total - blk := by omega
    have hsplit : blk + (total - blk) = total := by omega
    simp only [sampleAnswers_cons]
    rw [eval_hybrid_seeded G O q.1 q.2 logBound stepBound
      (hlog q (List.mem_cons_self ..)) (hstep q (List.mem_cons_self ..)),
      ih (fun q' hq' => hlog q' (List.mem_cons_of_mem _ hq'))
         (fun q' hq' => hstep q' (List.mem_cons_of_mem _ hq')) (total - blk) htail]
    rw [← hsplit]
    conv_rhs => rw [BitString.uniformList_add]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, Nat.add_sub_cancel_left]
    refine PMF.bind_congr_on_support _ _ _ fun head hhead => ?_
    have hheadLen : head.length = blk := BitString.length_of_mem_support_uniformList hhead
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun rest _ => ?_
    have hshift : ∀ p : (List Bool × List Bool) × ℕ,
        ((head ++ rest).drop ((p.2 + 1) * blk)).take blk = (rest.drop (p.2 * blk)).take blk := by
      intro p
      have : (p.2 + 1) * blk = head.length + p.2 * blk := by rw [hheadLen]; ring
      rw [this, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
        List.nil_append, Nat.add_sub_cancel_left]
    have hzip : (q :: qs).zipIdx = (q, 0) :: (qs.zipIdx.map fun p => (p.1, p.2 + 1)) := by
      rw [List.zipIdx_cons]
      congr 1
      clear * -
      generalize (0 : ℕ) = k
      induction qs generalizing k with
      | nil => rfl
      | cons a l ih => simp [List.zipIdx_cons, ih]
    rw [hzip]
    simp only [List.map_cons, Nat.zero_mul, List.drop_zero, List.take_left' hheadLen,
      List.map_map, Function.comp_def, hshift, sampleAnswers_cons, List.zipWith_cons_cons,
      PMF.map_bind, PMF.map_comp]
    set s := stretchSteps G q.1.length
    set b := Nat.log 2 s + 1
    set i := BitString.boundedBinaryValue s (head.take b)
    by_cases hi : i < s
    · simp only [hi, ↓reduceIte, decide_true, Bool.true_and]
    · simp only [hi, ↓reduceIte, decide_false, Bool.false_and, PMF.pure_bind]
      exact (PMF.bind_const (O []) _).symm

/-- Compose a nonadaptive reduction `R` to distinguishing `G` with the single-query hybrid gadget
to obtain a nonadaptive reduction to `(3/4)`-avoiding the stretched HSG `hsgEval G`. -/
theorem nonadaptive_reduction_to_hsg (L : Set (List Bool)) (G : AuxInputFunction)
    (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (hRed : HasNonadaptiveBBReductionToDistinguish L G) :
    ∃ R' : NonadaptiveOraclePPT (List Bool) Bool encBits encBool,
      ∀ O : List Bool → PMF Bool,
        AvoidsStretchedHSG G (3 / 4) O → R'.DecidesWithOracle O L := by
  obtain ⟨R, hR⟩ := hRed (stretchDistPoly G) (stretchDistPoly_pos G)
  obtain ⟨qBound, hqBound⟩ := R.query_bounds
  obtain ⟨cIn, dIn, hcIn⟩ := G.inputLen_le_poly
  let stepPoly : Polynomial ℕ :=
    Polynomial.C 5 * (qBound + Polynomial.C cIn * (qBound + 1) ^ dIn) + Polynomial.C 16
  let logPoly : Polynomial ℕ := stepPoly + 1
  let blkPoly : Polynomial ℕ := logPoly + stepPoly
  let totalCoinPoly : Polynomial ℕ := R.coinPoly + qBound * blkPoly
  let queryOf := fun (x tape : List Bool) (p : (List Bool × List Bool) × ℕ) =>
    let rest := tape.drop (R.coinPoly.eval x.length)
    let blk := blkPoly.eval x.length
    let logB := logPoly.eval x.length
    let block := (rest.drop (p.2 * blk)).take blk
    let z := p.1.1
    let y := p.1.2
    let s := stretchSteps G z.length
    let b := Nat.log 2 s + 1
    let i := BitString.boundedBinaryValue s (block.take b)
    if i < s then
      PRGStretch.iterate (oneBitStep G z) (G.inputLen z.length) (s - (i + 1))
        (y.take (G.inputLen z.length + 1) ++ (block.drop logB).take i)
    else []
  let activeOf := fun (x tape : List Bool) (p : (List Bool × List Bool) × ℕ) =>
    let rest := tape.drop (R.coinPoly.eval x.length)
    let blk := blkPoly.eval x.length
    let block := (rest.drop (p.2 * blk)).take blk
    let z := p.1.1
    let s := stretchSteps G z.length
    let b := Nat.log 2 s + 1
    decide (BitString.boundedBinaryValue s (block.take b) < s)
  let qGen' : List Bool × List Bool → List (List Bool) := fun (x, tape) =>
    let r := tape.take (R.coinPoly.eval x.length)
    (R.queryGen (x, r)).zipIdx.map (queryOf x tape)
  let comb' : (List Bool × List Bool) × List Bool → Bool := fun ((x, tape), ans) =>
    let r := tape.take (R.coinPoly.eval x.length)
    let acts := (R.queryGen (x, r)).zipIdx.map (activeOf x tape)
    let masked := acts.zipWith (fun act a => act && a) ans
    R.combine ((x, r), masked)
  -- Poly-time proofs for qGen' and comb'
  have hbase_poly :
      ComputableInPolyTime (fun p : List Bool × List Bool =>
        (p.1, p.2.take (R.coinPoly.eval p.1.length)))
        (encPair encBits encBits) (encPair encBits encBits) := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have ht := ComputableInPolyTime.snd encBits encBits
    have hc := (ComputableInPolyTime.unary_eval R.coinPoly).comp
      ((ComputableInPolyTime.length encBool).comp hx)
    exact hx.prod (ComputableInPolyTime.bitsTakeWithInput ht hc)
  have hzip_poly :
      ComputableInPolyTime (fun p : List Bool × List Bool =>
        (R.queryGen (p.1, p.2.take (R.coinPoly.eval p.1.length))).zipIdx)
        (encPair encBits encBits) (encList (encPair (encPair encBits encBits) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encPair encBits encBits)).comp
      (R.queryGen_polyTime.comp hbase_poly)
  let encW := encPair (encPair encBits encBits) (encPair (encPair encBits encBits) encUnary)
  have hblock_poly :
      ComputableInPolyTime
        (fun w : (List Bool × List Bool) × ((List Bool × List Bool) × ℕ) =>
          (((w.1.2.drop (R.coinPoly.eval w.1.1.length)).drop
            (w.2.2 * blkPoly.eval w.1.1.length)).take (blkPoly.eval w.1.1.length)))
        encW encBits := by
    have hw1 := ComputableInPolyTime.fst (encPair encBits encBits)
      (encPair (encPair encBits encBits) encUnary)
    have hw2 := ComputableInPolyTime.snd (encPair encBits encBits)
      (encPair (encPair encBits encBits) encUnary)
    have hx := (ComputableInPolyTime.fst encBits encBits).comp hw1
    have ht := (ComputableInPolyTime.snd encBits encBits).comp hw1
    have hxlen := (ComputableInPolyTime.length encBool).comp hx
    have hcoin := (ComputableInPolyTime.unary_eval R.coinPoly).comp hxlen
    have hblk := (ComputableInPolyTime.unary_eval blkPoly).comp hxlen
    have hidx := (ComputableInPolyTime.snd (encPair encBits encBits) encUnary).comp hw2
    have hrest := ComputableInPolyTime.bitsDropWithInput ht hcoin
    have hoff := ComputableInPolyTime.unary_mul.comp (hidx.prod hblk)
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hrest hoff) hblk
  have hqGen'_poly : ComputableInPolyTime qGen' (encPair encBits encBits) (encList encBits) := by
    have hstep : ComputableInPolyTime
        (fun w : (List Bool × List Bool) × ((List Bool × List Bool) × ℕ) =>
          queryOf w.1.1 w.1.2 w.2)
        encW encBits := by
      have hw1 := ComputableInPolyTime.fst (encPair encBits encBits)
        (encPair (encPair encBits encBits) encUnary)
      have hw2 := ComputableInPolyTime.snd (encPair encBits encBits)
        (encPair (encPair encBits encBits) encUnary)
      have hx := (ComputableInPolyTime.fst encBits encBits).comp hw1
      have hxlen := (ComputableInPolyTime.length encBool).comp hx
      have hlogB := (ComputableInPolyTime.unary_eval logPoly).comp hxlen
      have hqpair := (ComputableInPolyTime.fst (encPair encBits encBits) encUnary).comp hw2
      have hz := (ComputableInPolyTime.fst encBits encBits).comp hqpair
      have hy := (ComputableInPolyTime.snd encBits encBits).comp hqpair
      have hzlen := (ComputableInPolyTime.length encBool).comp hz
      have hn := G.inputLen_poly.comp hzlen
      have hs := (stretchSteps_polyTime G).comp hzlen
      have hb := ComputableInPolyTime.unary_succ.comp
        (ComputableInPolyTime.unary_log_two.comp hs)
      have hi := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hs
        (ComputableInPolyTime.bitsTakeWithInput hblock_poly hb)
      have hcond := ComputableInPolyTime.unary_lt' hi hs
      have hsteps := ComputableInPolyTime.unary_sub.comp
        (hs.prod (ComputableInPolyTime.unary_succ.comp hi))
      have hpref := ComputableInPolyTime.bitsTakeWithInput hy
        (ComputableInPolyTime.unary_succ.comp hn)
      have hsuf := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hblock_poly hlogB) hi
      have hword := ComputableInPolyTime.bitsAppend hpref hsuf
      have hgen : ComputableInPolyTime
          (fun p : ((List Bool × List Bool) × ((List Bool × List Bool) × ℕ)) × List Bool =>
            oneBitStep G p.1.2.1.1 p.2)
          (encPair encW encBits) encBits :=
        (oneBitStep_polyTime G).comp
          ((hz.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
      have hiter := PRGStretch.polyTime_iterate
        (generator := fun w => oneBitStep G w.2.1.1) hgen hn hsteps hword
      have hnil : ComputableInPolyTime
          (fun _ : (List Bool × List Bool) × ((List Bool × List Bool) × ℕ) => ([] : List Bool))
          encW encBits :=
        ComputableInPolyTime.const []
      exact (ComputableInPolyTime.ite hcond hiter hnil).of_enc_eq fun w => by
        simp [queryOf]
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' hzip_poly
  have hcomb'_poly : ComputableInPolyTime comb'
      (encPair (encPair encBits encBits) (encList encBool)) encBool := by
    have hxt := ComputableInPolyTime.fst (encPair encBits encBits) (encList encBool)
    have hans := ComputableInPolyTime.snd (encPair encBits encBits) (encList encBool)
    have hact_step : ComputableInPolyTime
        (fun w : (List Bool × List Bool) × ((List Bool × List Bool) × ℕ) =>
          activeOf w.1.1 w.1.2 w.2)
        encW encBool := by
      have hw2 := ComputableInPolyTime.snd (encPair encBits encBits)
        (encPair (encPair encBits encBits) encUnary)
      have hqpair := (ComputableInPolyTime.fst (encPair encBits encBits) encUnary).comp hw2
      have hz := (ComputableInPolyTime.fst encBits encBits).comp hqpair
      have hzlen := (ComputableInPolyTime.length encBool).comp hz
      have hs := (stretchSteps_polyTime G).comp hzlen
      have hb := ComputableInPolyTime.unary_succ.comp
        (ComputableInPolyTime.unary_log_two.comp hs)
      have hi := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hs
        (ComputableInPolyTime.bitsTakeWithInput hblock_poly hb)
      exact ComputableInPolyTime.unary_lt' hi hs
    have hacts := (ComputableInPolyTime.mapWith hact_step ComputableInPolyTime.id' hzip_poly).comp
      hxt
    have hzipped := (ComputableInPolyTime.zip encBool encBool).comp (hacts.prod hans)
    have hmasked : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool =>
          ((R.queryGen (p.1.1, p.1.2.take (R.coinPoly.eval p.1.1.length))).zipIdx.map
            (activeOf p.1.1 p.1.2)).zipWith (fun act a => act && a) p.2)
        (encPair (encPair encBits encBits) (encList encBool)) (encList encBool) := by
      have hmap_and : ComputableInPolyTime
          (fun l : List (Bool × Bool) => l.map fun p => p.1 && p.2)
          (encList (encPair encBool encBool)) (encList encBool) :=
        ComputableInPolyTime.map (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.fst encBool encBool) (ComputableInPolyTime.snd encBool encBool))
      have hcomp := hmap_and.comp hzipped
      have hzw : ∀ (l₁ l₂ : List Bool),
          l₁.zipWith (fun act a => act && a) l₂ = (l₁.zip l₂).map fun p => p.1 && p.2 := by
        intro l₁
        induction l₁ with
        | nil => intro l₂; cases l₂ <;> rfl
        | cons a l₁ ih =>
          intro l₂
          cases l₂ with
          | nil => rfl
          | cons b l₂ => simp [ih]
      convert hcomp using 1
      funext ⟨⟨x, tape⟩, ans⟩
      exact hzw _ _
    exact R.combine_polyTime.comp ((hbase_poly.comp hxt).prod hmasked)
  let R' : NonadaptiveOraclePPT (List Bool) Bool encBits encBool :=
    ⟨totalCoinPoly, qGen', comb', hqGen'_poly, hcomb'_poly⟩
  refine ⟨R', fun O hO => ?_⟩
  have hdec := hR (hybridOracle G O) (hybridOracle_distinguishes G hstretch hO)
  intro x
  have heq : R'.eval O x = R.eval (hybridOracle G O) x := by
    have hsplit : totalCoinPoly.eval x.length =
        R.coinPoly.eval x.length + qBound.eval x.length * blkPoly.eval x.length := by
      simp [totalCoinPoly]
    simp only [R', NonadaptiveOraclePPT.eval_eq, hsplit]
    rw [BitString.uniformList_add]
    simp only [PMF.bind_map, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hrLen : r.length = R.coinPoly.eval x.length :=
      BitString.length_of_mem_support_uniformList hr
    obtain ⟨hql, hqenc⟩ := hqBound x r hrLen
    have hstep_bound : ∀ q ∈ R.queryGen (x, r),
        stretchSteps G q.1.length ≤ stepPoly.eval x.length := by
      intro q hq
      have hlen_pair := hqenc q hq
      have hz_le : q.1.length ≤ qBound.eval x.length := by
        have h1 : q.1.length ≤ (encPair encBits encBits q).length := by
          simp [encPair_apply, Turing.MultiTapeTM.frame, encBits_apply]
          omega
        omega
      have hin_le : G.inputLen q.1.length ≤ cIn * (qBound.eval x.length + 1) ^ dIn :=
        le_trans (hcIn q.1.length)
          (Nat.mul_le_mul_left cIn (Nat.pow_le_pow_left (Nat.add_le_add_right hz_le 1) dIn))
      simp only [stretchSteps, stepPoly, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one]
      omega
    have hlog_bound : ∀ q ∈ R.queryGen (x, r),
        Nat.log 2 (stretchSteps G q.1.length) + 1 ≤ logPoly.eval x.length := by
      intro q hq
      have hs := hstep_bound q hq
      have hlog_le : Nat.log 2 (stretchSteps G q.1.length) ≤ stretchSteps G q.1.length :=
        Nat.log_le_self 2 _
      simp only [logPoly, Polynomial.eval_add, Polynomial.eval_one]
      omega
    have hblk_eq : blkPoly.eval x.length = logPoly.eval x.length + stepPoly.eval x.length := by
      simp [blkPoly]
    have htot_le : (R.queryGen (x, r)).length * (logPoly.eval x.length + stepPoly.eval x.length) ≤
        qBound.eval x.length * blkPoly.eval x.length := by
      rw [hblk_eq]
      exact Nat.mul_le_mul_right _ hql
    rw [eval_sampleAnswers_hybrid G O (logPoly.eval x.length) (stepPoly.eval x.length)
      (R.queryGen (x, r)) hlog_bound hstep_bound
      (qBound.eval x.length * blkPoly.eval x.length) htot_le]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun rest _ => ?_
    simp only [qGen', comb', queryOf, activeOf, List.take_left' hrLen, List.drop_left' hrLen,
      hblk_eq]
  rw [heq]
  exact hdec x

/-! ### Uniform PPT hybrid distinguisher (used in Theorem 8) -/

/-- Uniform PPT hybrid distinguisher turning a PPT avoider `B` for `hsgEval G` into a PPT
distinguisher for `G`. -/
@[expose] noncomputable def hybridDistinguisherPPT (G : AuxInputFunction)
    (B : List Bool → ProbComp Bool) (q : List Bool × List Bool) : ProbComp Bool :=
  PRGStretch.test (oneBitStep G q.1) (G.inputLen q.1.length) (stretchSteps G q.1.length) B
    (q.2.take (G.inputLen q.1.length + 1))

theorem isPPTOn_hybridDistinguisherPPT (G : AuxInputFunction) {B : List Bool → ProbComp Bool}
    (hB : IsPPTOn encBits encBool B) :
    IsPPTOn (encPair encBits encBits) encBool (hybridDistinguisherPPT G B) := by
  have hfst := ComputableInPolyTime.fst encBits encBits
  have hsnd := ComputableInPolyTime.snd encBits encBits
  have hzlen := (ComputableInPolyTime.length encBool).comp hfst
  have hn := G.inputLen_poly.comp hzlen
  have hs := (stretchSteps_polyTime G).comp hzlen
  have hch := ComputableInPolyTime.bitsTakeWithInput hsnd
    (ComputableInPolyTime.unary_succ.comp hn)
  have hgen : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => oneBitStep G p.1.1 p.2)
      (encPair (encPair encBits encBits) encBits) encBits :=
    (oneBitStep_polyTime G).comp
      ((hfst.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hB' : IsPPTOn (encPair (encPair encBits encBits) encBits) encBool
      (fun p : (List Bool × List Bool) × List Bool => B p.2) :=
    hB.preprocess (ComputableInPolyTime.snd (encPair encBits encBits) encBits)
  exact PRGStretch.isPPT_test hgen hn hs hB' hch

theorem eval_hybridDistinguisherPPT (G : AuxInputFunction) (B : List Bool → ProbComp Bool)
    (q : List Bool × List Bool) :
    ProbComp.eval (hybridDistinguisherPPT G B q) =
      hybridOracle G (fun y => ProbComp.eval (B y)) q := by
  simp only [hybridDistinguisherPPT, PRGStretch.test, PRGStretch.eval_reduction, hybridOracle]
  refine PMF.bind_congr_on_support _ _ _ fun i _ => ?_
  by_cases hi : i.val < stretchSteps G q.1.length
  · simp [PRGStretch.hop, hi, BitString.eval_sampleList, ProbComp.eval_bind]
  · simp [PRGStretch.hop, hi, ProbComp.eval_pure]

/-- If a uniform PPT algorithm `B` `(3/4)`-avoids `hsgEval G` for all `k ≥ k₀`, then
`hybridDistinguisherPPT G B` `(1 / stretchDistPoly G)`-distinguishes `G` on all auxiliary
inputs `z` of length `≥ k₀`. -/
theorem hybridDistinguisherPPT_distinguishes_ge (G : AuxInputFunction)
    (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    {B : List Bool → ProbComp Bool} {k₀ : ℕ}
    (hB : AvoidsStretchedHSGFrom G k₀ (3 / 4) (fun y => ProbComp.eval (B y))) :
    ∀ z : List Bool, k₀ ≤ z.length →
      1 / (((stretchDistPoly G).eval (G.inputLen z.length) : ℕ) : ℝ) ≤
        |(((BitString.uniformList (G.inputLen z.length)).bind fun x =>
            ProbComp.eval (hybridDistinguisherPPT G B (z, G.eval z x))) true).toReal -
         (((BitString.uniformList (G.outputLen z.length)).bind fun y =>
            ProbComp.eval (hybridDistinguisherPPT G B (z, y))) true).toReal| := by
  intro z hz
  simp only [eval_hybridDistinguisherPPT]
  exact hybridOracle_distinguishes_at G hstretch (fun y => ProbComp.eval (B y)) z
    (hB z.length hz).1 (hB z.length hz).2

end Papers.lipics_itcs_2021_29

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "Local classical MAX-CUT
   algorithm outperforms $p=2$ QAOA on high-girth regular graphs", arXiv:2101.05513,
   https://arxiv.org/abs/2101.05513, DOI: https://doi.org/10.22331/q-2021-04-20-437. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05513.QAOA2Formula

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Properties of the Depth-$2$ QAOA Formula (`arXiv:2101.05513`)

This module proves the analytical properties of `qaoa2Formula` from Section 2, Section 3, and
Appendix C (`\label{sec:correctness_qaoa2formula}`) of `arXiv:2101.05513`:

## Main results

* `Papers.«arxiv-2101.05513».qaoa2Alpha_zero_left`, `qaoa2Formula_zero_left`,
  `qaoa2Formula_zero_right`: Appendix C.1 (`main.tex:580-600`) recovery of the $p=1$ formula
  when $(\gamma_1, \beta_1) = (0, 0)$ or $(\gamma_2, \beta_2) = (0, 0)$.
* `Papers.«arxiv-2101.05513».qaoa2Alpha_two`, `qaoa2Kappa_two`, `qaoa2Formula_two`:
  Appendix C.2 (`main.tex:602-637`) simplification to the ring ($D = 2$).
* `Papers.«arxiv-2101.05513».qaoa2FormulaReal_two_le_five_sixths`,
  `qaoa2_expectedCutFraction_two_le_five_sixths`: exact upper bound $f_2(D = 2) \le 5/6$
  (improvement $\le 1/3$, Section 3 `main.tex:123`, citing Mbeng et al. 2019), proved via an
  exact two-mode Bloch-sphere rotation representation.
* `Papers.«arxiv-2101.05513».qaoa2_strictly_outperforms_qaoa1`,
  `qaoa2_outperforms_qaoa1_on_graph`: for every degree $D \ge 2$, depth-$2$ QAOA strictly
  outperforms the global maximum of depth-$1$ QAOA (Abstract `main.tex:27`, Section 2
  `main.tex:94`).
* `Papers.«arxiv-2101.05513».qaoa2FormulaReal_four_exceeds_table_entry`: explicit rational-sine
  angle witness showing $f_2(D = 4) - 1/2 > 21/100 > 0.1693$ (documenting the Table I row $D = 4$
  column swap noted in `README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Complex Finset Matrix SimpleGraph
open scoped BigOperators

section AppendixC

/-- Appendix C.1 (`main.tex:581-587`): at $\gamma_1 = \beta_1 = 0$,
$\alpha(0, 0, \gamma_2) = -2 \sin(\gamma_2) \cos^{D-1}(\gamma_2)$. -/
theorem qaoa2Alpha_zero_left (D : ℕ) (γ₂ : ℝ) :
    qaoa2Alpha D 0 0 γ₂ = -2 * (Real.sin γ₂ : ℂ) * (Real.cos γ₂ : ℂ) ^ (D - 1) := by
  rw [qaoa2Alpha_eq]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero]
  ring

/-- Appendix C.1 (`main.tex:589-595`): $f_2(0, 0, \gamma_2, \beta_2) = f_1(\gamma_2, \beta_2)$. -/
theorem qaoa2Formula_zero_left (D : ℕ) (γ₂ β₂ : ℝ) :
    qaoa2Formula D 0 0 γ₂ β₂ = (qaoa1Formula D γ₂ β₂ : ℂ) := by
  rw [qaoa2Formula_eq, qaoa2Alpha_zero_left, qaoa1Formula_eq]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero]
  push_cast
  ring

/-- Appendix C.1 (`main.tex:597-600`): $f_2(\gamma_1, \beta_1, 0, 0) = f_1(\gamma_1, \beta_1)$. -/
theorem qaoa2Formula_zero_right (D : ℕ) (γ₁ β₁ : ℝ) :
    qaoa2Formula D γ₁ β₁ 0 0 = (qaoa1Formula D γ₁ β₁ : ℂ) := by
  rw [qaoa2Formula_eq, qaoa1Formula_eq]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero]
  push_cast
  ring

/-- Appendix C.2 (`main.tex:603-618`): simplification of $\alpha$ for $D = 2$. -/
theorem qaoa2Alpha_two (γ₁ β₁ γ₂ : ℝ) :
    qaoa2Alpha 2 γ₁ β₁ γ₂ =
      let m : ℂ := Real.cos γ₂
      let n : ℂ := Real.sin γ₂
      let r : ℂ := Real.cos (2 * β₁)
      let t : ℂ := Real.sin (2 * β₁)
      let y : ℂ := Real.cos γ₁
      let z : ℂ := Real.sin γ₁
      2 * m * n * (r ^ 2 * z ^ 2 - y ^ 2) +
        2 * y * z * (t ^ 2 - r ^ 2) * (m ^ 2 - n ^ 2) := by
  rw [qaoa2Alpha_eq]
  simp only [Nat.reduceSub, pow_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Appendix C.2 (`main.tex:620-627`): simplification of $\kappa$ for $D = 2$. -/
theorem qaoa2Kappa_two (γ₁ β₁ γ₂ : ℝ) :
    qaoa2Kappa 2 γ₁ β₁ γ₂ =
      let m : ℂ := Real.cos γ₂
      let n : ℂ := Real.sin γ₂
      let r : ℂ := Real.cos (2 * β₁)
      let y : ℂ := Real.cos γ₁
      let z : ℂ := Real.sin γ₁
      4 * m * r * (m * y - n * z) := by
  rw [qaoa2Kappa_eq]
  simp only [Nat.reduceSub, pow_one]
  ring

/-- Appendix C.2 (`main.tex:629-635`): simplification of $f_2$ for $D = 2$. -/
theorem qaoa2Formula_two (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoa2Formula 2 γ₁ β₁ γ₂ β₂ =
      let c : ℂ := Real.cos (2 * β₂)
      let s : ℂ := Real.sin (2 * β₂)
      let m : ℂ := Real.cos γ₂
      let n : ℂ := Real.sin γ₂
      let r : ℂ := Real.cos (2 * β₁)
      let t : ℂ := Real.sin (2 * β₁)
      let y : ℂ := Real.cos γ₁
      let z : ℂ := Real.sin γ₁
      1 / 2 + c ^ 2 * r * t * y * z - c * s * m * n * (r ^ 2 * z ^ 2 - y ^ 2) -
        c * s * y * z * (t ^ 2 - r ^ 2) * (m ^ 2 - n ^ 2) -
        s ^ 2 * t * z * m * r * (m * y - n * z) := by
  rw [qaoa2Formula_eq, qaoa2Alpha_two, qaoa2Kappa_two]
  simp only [Nat.reduceSub, pow_one]
  ring

/-- Real-valued closed form of `qaoa2FormulaReal 2` (Appendix C.2, `main.tex:634`). -/
theorem qaoa2FormulaReal_two (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoa2FormulaReal 2 γ₁ β₁ γ₂ β₂ =
      let c := Real.cos (2 * β₂)
      let s := Real.sin (2 * β₂)
      let m := Real.cos γ₂
      let n := Real.sin γ₂
      let r := Real.cos (2 * β₁)
      let t := Real.sin (2 * β₁)
      let y := Real.cos γ₁
      let z := Real.sin γ₁
      1 / 2 + c ^ 2 * r * t * y * z - c * s * m * n * (r ^ 2 * z ^ 2 - y ^ 2) -
        c * s * y * z * (t ^ 2 - r ^ 2) * (m ^ 2 - n ^ 2) -
        s ^ 2 * t * z * m * r * (m * y - n * z) := by
  have h := qaoa2Formula_two γ₁ β₁ γ₂ β₂
  rw [← ofReal_qaoa2FormulaReal] at h
  apply Complex.ofReal_injective
  rw [h]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]

end AppendixC

section DegreeTwoUpperBound

/-! ### Exact $D = 2$ Upper Bound $f_2(2) \le 5/6$ via Two-Mode Bloch Rotations -/

private def blochNormSq (v : ℝ × ℝ × ℝ) : ℝ :=
  (3 / 4 : ℝ) * (v.1 ^ 2 + v.2.1 ^ 2) + v.2.2 ^ 2

private def blochRotZ (v : ℝ × ℝ × ℝ) (ca sa : ℝ) : ℝ × ℝ × ℝ :=
  (ca * v.1 - sa * v.2.1, sa * v.1 + ca * v.2.1, v.2.2)

private def blochRotU (sgn : ℝ) (v : ℝ × ℝ × ℝ) (ca sa : ℝ) : ℝ × ℝ × ℝ :=
  let uz := sgn / 2
  let dot := (3 / 4 : ℝ) * v.1 + uz * v.2.2
  (v.1 * ca - uz * v.2.1 * sa + dot * (1 - ca),
    v.2.1 * ca + (uz * v.1 - v.2.2) * sa,
    v.2.2 * ca + (3 / 4 : ℝ) * v.2.1 * sa + uz * dot * (1 - ca))

private lemma blochNormSq_rotZ (v : ℝ × ℝ × ℝ) {ca sa : ℝ} (hcs : ca ^ 2 + sa ^ 2 = 1) :
    blochNormSq (blochRotZ v ca sa) = blochNormSq v := by
  unfold blochNormSq blochRotZ
  linear_combination (3 / 4 : ℝ) * (v.1 ^ 2 + v.2.1 ^ 2) * hcs

private lemma blochNormSq_rotU {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (v : ℝ × ℝ × ℝ)
    {ca sa : ℝ} (hcs : ca ^ 2 + sa ^ 2 = 1) :
    blochNormSq (blochRotU sgn v ca sa) = blochNormSq v := by
  unfold blochNormSq blochRotU
  dsimp only
  have h1 : ca ^ 2 = 1 - sa ^ 2 := by linarith
  have h2 : sgn ^ 4 = 1 := by linear_combination (sgn ^ 2 + 1) * hsgn
  have h3 : sgn ^ 3 = sgn := by linear_combination sgn * hsgn
  ring_nf
  simp only [hsgn, h1, h2, h3]
  ring

private lemma blochDot_le_one {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {v : ℝ × ℝ × ℝ}
    (hv : blochNormSq v = 1) :
    (3 / 4 : ℝ) * v.1 + (sgn / 2) * v.2.2 ≤ 1 := by
  unfold blochNormSq at hv
  have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) * ((v.1 - 1) ^ 2 + v.2.1 ^ 2) + (v.2.2 - sgn / 2) ^ 2 := by
    positivity
  have hid : (3 / 4 : ℝ) * ((v.1 - 1) ^ 2 + v.2.1 ^ 2) + (v.2.2 - sgn / 2) ^ 2 =
      ((3 / 4 : ℝ) * (v.1 ^ 2 + v.2.1 ^ 2) + v.2.2 ^ 2) + (3 / 4 + sgn ^ 2 / 4) -
        2 * ((3 / 4 : ℝ) * v.1 + (sgn / 2) * v.2.2) := by
    ring
  linarith [hid, hv, hsgn]

private def blochModeVal (sgn γ₁ β₁ γ₂ β₂ : ℝ) : ℝ :=
  let y := Real.cos γ₁
  let z := Real.sin γ₁
  let r := Real.cos (2 * β₁)
  let t := Real.sin (2 * β₁)
  let m := Real.cos γ₂
  let n := Real.sin γ₂
  let c := Real.cos (2 * β₂)
  let s := Real.sin (2 * β₂)
  let v₁ := blochRotU sgn (0, 0, 1) (y ^ 2 - z ^ 2) (2 * y * z)
  let v₂ := blochRotZ v₁ (r ^ 2 - t ^ 2) (2 * r * t)
  let v₃ := blochRotU sgn v₂ (m ^ 2 - n ^ 2) (2 * m * n)
  let v₄ := blochRotZ v₃ (c ^ 2 - s ^ 2) (2 * c * s)
  (3 / 4 : ℝ) * v₄.1 + (sgn / 2) * v₄.2.2

private lemma blochModeVal_le_one {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (γ₁ β₁ γ₂ β₂ : ℝ) :
    blochModeVal sgn γ₁ β₁ γ₂ β₂ ≤ 1 := by
  unfold blochModeVal
  dsimp only
  set y := Real.cos γ₁
  set z := Real.sin γ₁
  set r := Real.cos (2 * β₁)
  set t := Real.sin (2 * β₁)
  set m := Real.cos γ₂
  set n := Real.sin γ₂
  set c := Real.cos (2 * β₂)
  set s := Real.sin (2 * β₂)
  set v₁ := blochRotU sgn (0, 0, 1) (y ^ 2 - z ^ 2) (2 * y * z)
  set v₂ := blochRotZ v₁ (r ^ 2 - t ^ 2) (2 * r * t)
  set v₃ := blochRotU sgn v₂ (m ^ 2 - n ^ 2) (2 * m * n)
  set v₄ := blochRotZ v₃ (c ^ 2 - s ^ 2) (2 * c * s)
  have h0 : blochNormSq (0, 0, 1) = 1 := by norm_num [blochNormSq]
  have hsq : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 = 1 := by
    intro a b h
    linear_combination (a ^ 2 + b ^ 2 + 1) * h
  have h1 : blochNormSq v₁ = blochNormSq (0, 0, 1) :=
    blochNormSq_rotU hsgn (0, 0, 1) (hsq y z (Real.cos_sq_add_sin_sq γ₁))
  have h2 : blochNormSq v₂ = blochNormSq v₁ :=
    blochNormSq_rotZ v₁ (hsq r t (Real.cos_sq_add_sin_sq (2 * β₁)))
  have h3 : blochNormSq v₃ = blochNormSq v₂ :=
    blochNormSq_rotU hsgn v₂ (hsq m n (Real.cos_sq_add_sin_sq γ₂))
  have h4 : blochNormSq v₄ = blochNormSq v₃ :=
    blochNormSq_rotZ v₃ (hsq c s (Real.cos_sq_add_sin_sq (2 * β₂)))
  refine blochDot_le_one hsgn ?_
  rw [h4, h3, h2, h1, h0]

/-- Exact two-mode Bloch-sphere identity for $D = 2$ QAOA$_2$:
$f_2(2, \gamma_1, \beta_1, \gamma_2, \beta_2) = \frac{1}{2} + \frac{1}{6}(h_+ + h_-)$
where $h_\pm \le 1$ are inner products of rotated unit Bloch vectors. -/
private lemma qaoa2FormulaReal_two_eq_bloch (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoa2FormulaReal 2 γ₁ β₁ γ₂ β₂ =
      1 / 2 + (blochModeVal 1 γ₁ β₁ γ₂ β₂ + blochModeVal (-1) γ₁ β₁ γ₂ β₂) / 6 := by
  rw [qaoa2FormulaReal_two]
  unfold blochModeVal blochRotZ blochRotU
  dsimp only
  set y := Real.cos γ₁
  set z := Real.sin γ₁
  set r := Real.cos (2 * β₁)
  set t := Real.sin (2 * β₁)
  set m := Real.cos γ₂
  set n := Real.sin γ₂
  set c := Real.cos (2 * β₂)
  set s := Real.sin (2 * β₂)
  have hy : y ^ 2 = 1 - z ^ 2 := by linarith [Real.cos_sq_add_sin_sq γ₁]
  have hr : r ^ 2 = 1 - t ^ 2 := by linarith [Real.cos_sq_add_sin_sq (2 * β₁)]
  have hm : m ^ 2 = 1 - n ^ 2 := by linarith [Real.cos_sq_add_sin_sq γ₂]
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith [Real.cos_sq_add_sin_sq (2 * β₂)]
  ring_nf
  simp only [hy, hr, hm, hc]
  ring

/-- **Mbeng et al. upper bound (Section 3, `main.tex:123`)**:
for $D = 2$ and all QAOA$_2$ angles $(\gamma_1, \beta_1, \gamma_2, \beta_2) \in \mathbb{R}^4$,
the expected cut fraction is at most $5/6$ (improvement at most $1/3$). -/
theorem qaoa2FormulaReal_two_le_five_sixths (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoa2FormulaReal 2 γ₁ β₁ γ₂ β₂ ≤ 5 / 6 := by
  rw [qaoa2FormulaReal_two_eq_bloch]
  have h1 := blochModeVal_le_one (sgn := 1) (by norm_num) γ₁ β₁ γ₂ β₂
  have h2 := blochModeVal_le_one (sgn := -1) (by norm_num) γ₁ β₁ γ₂ β₂
  linarith

/-- Graph-level Mbeng et al. upper bound: on every finite $2$-regular graph $G$ of girth $> 5$
with nonempty edge set, QAOA$_2$ achieves expected cut fraction at most $5/6$. -/
theorem qaoa2_expectedCutFraction_two_le_five_sixths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 2) (hg : (5 : ℕ∞) < G.egirth) (hE : G.edgeFinset.Nonempty)
    (γ₁ β₁ γ₂ β₂ : ℝ) :
    (qaoaExpectedCutFraction G (qaoa2Unitary G γ₁ β₁ γ₂ β₂)).re ≤ 5 / 6 := by
  rw [qaoa2_expectedCutFraction_eq hreg hg hE, ← ofReal_qaoa2FormulaReal, Complex.ofReal_re]
  exact qaoa2FormulaReal_two_le_five_sixths γ₁ β₁ γ₂ β₂

end DegreeTwoUpperBound

section QAOA2BeatsQAOA1

private lemma hasDerivAt_ofReal_cos (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin x : ℂ)) x := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := Real.cos x)).comp_hasDerivAt x
    (Real.hasDerivAt_cos x)
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using h

private lemma hasDerivAt_ofReal_sin (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos x : ℂ) x := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := Real.sin x)).comp_hasDerivAt x
    (Real.hasDerivAt_sin x)
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h

private lemma hasDerivAt_qaoa2Alpha_zero {D : ℕ} (hD : 2 ≤ D) (γ₁ β₁ : ℝ) :
    HasDerivAt (fun γ₂ : ℝ ↦ qaoa2Alpha D γ₁ β₁ γ₂)
      (2 * (-(Real.cos γ₁ : ℂ) ^ D +
        ((D - 1 : ℕ) : ℂ) * (Real.cos (2 * β₁) : ℂ) ^ 2 * (Real.sin γ₁ : ℂ) ^ 2 *
          (Real.cos γ₁ : ℂ) ^ (D - 2))) 0 := by
  set r : ℂ := (Real.cos (2 * β₁) : ℂ)
  set t : ℂ := (Real.sin (2 * β₁) : ℂ)
  set y : ℂ := (Real.cos γ₁ : ℂ)
  set z : ℂ := (Real.sin γ₁ : ℂ)
  have hm : HasDerivAt (fun γ₂ : ℝ ↦ (Real.cos γ₂ : ℂ)) 0 0 := by
    simpa only [Real.sin_zero, Complex.ofReal_zero, neg_zero] using hasDerivAt_ofReal_cos 0
  have hn : HasDerivAt (fun γ₂ : ℝ ↦ (Real.sin γ₂ : ℂ)) 1 0 := by
    simpa only [Real.cos_zero, Complex.ofReal_one] using hasDerivAt_ofReal_sin 0
  -- Term 1: (1 + r) * (-m r z - n y) * (m y - n r z)^(D - 1)
  have h1a : HasDerivAt (fun γ₂ : ℝ ↦ -(Real.cos γ₂ : ℂ) * r * z - (Real.sin γ₂ : ℂ) * y)
      (-y) 0 := by
    have ha := ((hm.neg.mul_const r).mul_const z).sub (hn.mul_const y)
    convert ha using 1; ring
  have h1b : HasDerivAt (fun γ₂ : ℝ ↦ ((Real.cos γ₂ : ℂ) * y - (Real.sin γ₂ : ℂ) * r * z) ^ (D - 1))
      (((D - 1 : ℕ) : ℂ) * y ^ (D - 2) * (-r * z)) 0 := by
    have hbase : HasDerivAt (fun γ₂ : ℝ ↦ (Real.cos γ₂ : ℂ) * y - (Real.sin γ₂ : ℂ) * r * z)
        (-r * z) 0 := by
      have ha := (hm.mul_const y).sub ((hn.mul_const r).mul_const z)
      convert ha using 1; ring
    have hp := hbase.pow (D - 1)
    simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
      zero_mul, sub_zero, Nat.sub_sub] at hp
    exact hp
  have h1 : HasDerivAt
      (fun γ₂ : ℝ ↦ (1 + r) * (-(Real.cos γ₂ : ℂ) * r * z - (Real.sin γ₂ : ℂ) * y) *
        ((Real.cos γ₂ : ℂ) * y - (Real.sin γ₂ : ℂ) * r * z) ^ (D - 1))
      ((1 + r) * (-y ^ D + ((D - 1 : ℕ) : ℂ) * r ^ 2 * z ^ 2 * y ^ (D - 2))) 0 := by
    have hprod := (h1a.const_mul (1 + r)).mul h1b
    simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
      zero_mul, sub_zero] at hprod
    have hpow : y * y ^ (D - 1) = y ^ D := by
      rw [← pow_succ', show D - 1 + 1 = D by omega]
    convert hprod using 1
    rw [← hpow]
    ring
  -- Term 2: (1 - r) * (m r z - n y) * (m y + n r z)^(D - 1)
  have h2a : HasDerivAt (fun γ₂ : ℝ ↦ (Real.cos γ₂ : ℂ) * r * z - (Real.sin γ₂ : ℂ) * y)
      (-y) 0 := by
    have ha := ((hm.mul_const r).mul_const z).sub (hn.mul_const y)
    convert ha using 1; ring
  have h2b : HasDerivAt (fun γ₂ : ℝ ↦ ((Real.cos γ₂ : ℂ) * y + (Real.sin γ₂ : ℂ) * r * z) ^ (D - 1))
      (((D - 1 : ℕ) : ℂ) * y ^ (D - 2) * (r * z)) 0 := by
    have hbase : HasDerivAt (fun γ₂ : ℝ ↦ (Real.cos γ₂ : ℂ) * y + (Real.sin γ₂ : ℂ) * r * z)
        (r * z) 0 := by
      have ha := (hm.mul_const y).add ((hn.mul_const r).mul_const z)
      convert ha using 1; ring
    have hp := hbase.pow (D - 1)
    simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
      zero_mul, add_zero, Nat.sub_sub] at hp
    exact hp
  have h2 : HasDerivAt
      (fun γ₂ : ℝ ↦ (1 - r) * ((Real.cos γ₂ : ℂ) * r * z - (Real.sin γ₂ : ℂ) * y) *
        ((Real.cos γ₂ : ℂ) * y + (Real.sin γ₂ : ℂ) * r * z) ^ (D - 1))
      ((1 - r) * (-y ^ D + ((D - 1 : ℕ) : ℂ) * r ^ 2 * z ^ 2 * y ^ (D - 2))) 0 := by
    have hprod := (h2a.const_mul (1 - r)).mul h2b
    simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
      zero_mul, sub_zero, add_zero] at hprod
    have hpow : y * y ^ (D - 1) = y ^ D := by
      rw [← pow_succ', show D - 1 + 1 = D by omega]
    convert hprod using 1
    rw [← hpow]
    ring
  -- Term 3: complex conjugate pair whose derivatives at 0 cancel to 0
  set w : ℂ := t * y ^ (D - 1) * z
  have h3p : HasDerivAt
      (fun γ₂ : ℝ ↦ ((Real.cos γ₂ : ℂ) * t * y ^ (D - 1) * z + Complex.I * (Real.sin γ₂ : ℂ)) *
        ((Real.cos γ₂ : ℂ) +
          Complex.I * (Real.sin γ₂ : ℂ) * t * y ^ (D - 1) * z) ^ (D - 1))
      (Complex.I + w * (((D - 1 : ℕ) : ℂ) * (Complex.I * w))) 0 := by
    have ha : HasDerivAt
        (fun γ₂ : ℝ ↦ (Real.cos γ₂ : ℂ) * t * y ^ (D - 1) * z + Complex.I * (Real.sin γ₂ : ℂ))
        Complex.I 0 := by
      have h :=
        (((hm.mul_const t).mul_const (y ^ (D - 1))).mul_const z).add (hn.const_mul Complex.I)
      convert h using 1; ring
    have hb : HasDerivAt
        (fun γ₂ : ℝ ↦ ((Real.cos γ₂ : ℂ) +
          Complex.I * (Real.sin γ₂ : ℂ) * t * y ^ (D - 1) * z) ^ (D - 1))
        (((D - 1 : ℕ) : ℂ) * (Complex.I * w)) 0 := by
      have hbase : HasDerivAt
          (fun γ₂ : ℝ ↦ (Real.cos γ₂ : ℂ) +
            Complex.I * (Real.sin γ₂ : ℂ) * t * y ^ (D - 1) * z)
          (Complex.I * w) 0 := by
        have h :=
          hm.add ((((hn.const_mul Complex.I).mul_const t).mul_const (y ^ (D - 1))).mul_const z)
        convert h using 1; dsimp only [w]; ring
      have hp := hbase.pow (D - 1)
      simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
        zero_mul, add_zero, one_pow, mul_one] at hp
      exact hp
    have hprod := ha.mul hb
    simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
      mul_zero, zero_mul, add_zero, one_pow, mul_one] at hprod
    convert hprod using 1
  have h3m : HasDerivAt
      (fun γ₂ : ℝ ↦ ((Real.cos γ₂ : ℂ) * t * y ^ (D - 1) * z - Complex.I * (Real.sin γ₂ : ℂ)) *
        ((Real.cos γ₂ : ℂ) -
          Complex.I * (Real.sin γ₂ : ℂ) * t * y ^ (D - 1) * z) ^ (D - 1))
      (-(Complex.I + w * (((D - 1 : ℕ) : ℂ) * (Complex.I * w)))) 0 := by
    have ha : HasDerivAt
        (fun γ₂ : ℝ ↦ (Real.cos γ₂ : ℂ) * t * y ^ (D - 1) * z - Complex.I * (Real.sin γ₂ : ℂ))
        (-Complex.I) 0 := by
      have h :=
        (((hm.mul_const t).mul_const (y ^ (D - 1))).mul_const z).sub (hn.const_mul Complex.I)
      convert h using 1; ring
    have hb : HasDerivAt
        (fun γ₂ : ℝ ↦ ((Real.cos γ₂ : ℂ) -
          Complex.I * (Real.sin γ₂ : ℂ) * t * y ^ (D - 1) * z) ^ (D - 1))
        (-(((D - 1 : ℕ) : ℂ) * (Complex.I * w))) 0 := by
      have hbase : HasDerivAt
          (fun γ₂ : ℝ ↦ (Real.cos γ₂ : ℂ) -
            Complex.I * (Real.sin γ₂ : ℂ) * t * y ^ (D - 1) * z)
          (-(Complex.I * w)) 0 := by
        have h :=
          hm.sub ((((hn.const_mul Complex.I).mul_const t).mul_const (y ^ (D - 1))).mul_const z)
        convert h using 1; dsimp only [w]; ring
      have hp := hbase.pow (D - 1)
      simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
        zero_mul, sub_zero, one_pow, mul_one] at hp
      convert hp using 1; ring
    have hprod := ha.mul hb
    simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
      mul_zero, zero_mul, sub_zero, one_pow, mul_one] at hprod
    convert hprod using 1; ring
  have h3 : HasDerivAt
      (fun γ₂ : ℝ ↦ t *
        (((Real.cos γ₂ : ℂ) * t * y ^ (D - 1) * z + Complex.I * (Real.sin γ₂ : ℂ)) *
            ((Real.cos γ₂ : ℂ) +
              Complex.I * (Real.sin γ₂ : ℂ) * t * y ^ (D - 1) * z) ^ (D - 1) +
          ((Real.cos γ₂ : ℂ) * t * y ^ (D - 1) * z - Complex.I * (Real.sin γ₂ : ℂ)) *
            ((Real.cos γ₂ : ℂ) -
              Complex.I * (Real.sin γ₂ : ℂ) * t * y ^ (D - 1) * z) ^ (D - 1)))
      0 0 := by
    have h := (h3p.add h3m).const_mul t
    convert h using 1; ring
  have htot := (h1.add h2).add h3
  have hfun : (fun γ₂ : ℝ ↦ qaoa2Alpha D γ₁ β₁ γ₂) =
      fun γ₂ : ℝ ↦
        (1 + r) * (-(Real.cos γ₂ : ℂ) * r * z - (Real.sin γ₂ : ℂ) * y) *
            ((Real.cos γ₂ : ℂ) * y - (Real.sin γ₂ : ℂ) * r * z) ^ (D - 1) +
          (1 - r) * ((Real.cos γ₂ : ℂ) * r * z - (Real.sin γ₂ : ℂ) * y) *
            ((Real.cos γ₂ : ℂ) * y + (Real.sin γ₂ : ℂ) * r * z) ^ (D - 1) +
          t * (((Real.cos γ₂ : ℂ) * t * y ^ (D - 1) * z + Complex.I * (Real.sin γ₂ : ℂ)) *
                ((Real.cos γ₂ : ℂ) +
                  Complex.I * (Real.sin γ₂ : ℂ) * t * y ^ (D - 1) * z) ^ (D - 1) +
              ((Real.cos γ₂ : ℂ) * t * y ^ (D - 1) * z - Complex.I * (Real.sin γ₂ : ℂ)) *
                ((Real.cos γ₂ : ℂ) -
                  Complex.I * (Real.sin γ₂ : ℂ) * t * y ^ (D - 1) * z) ^ (D - 1)) := by
    ext γ₂; exact qaoa2Alpha_eq D γ₁ β₁ γ₂
  rw [hfun]
  convert htot using 1
  ring

private lemma exists_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : 0 < d) : ∃ x > 0, f 0 < f x := by
  have ht := hf.tendsto_slope_zero_right
  have hev := (tendsto_order.mp ht).1 0 hd
  rw [Filter.eventually_iff_exists_mem] at hev
  rcases hev with ⟨s, hs, hpos⟩
  rw [Metric.mem_nhdsWithin_iff] at hs
  rcases hs with ⟨ε, hε, hsub⟩
  refine ⟨ε / 2, by linarith, ?_⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ioi 0 := by
    refine ⟨?_, Set.mem_Ioi.mpr (by linarith)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hslope := hpos (ε / 2) (hsub hmem)
  simp only [smul_eq_mul, zero_add] at hslope
  have hpos_inv : (0 : ℝ) < (ε / 2)⁻¹ := inv_pos.mpr (by linarith)
  have hnum : 0 < f (ε / 2) - f 0 := pos_of_mul_pos_right hslope hpos_inv.le
  linarith

/-- **Depth-$2$ QAOA strictly outperforms depth-$1$ QAOA for every $D \ge 2$**
(Abstract `main.tex:27`, Section 2 `main.tex:94`):
for every $D \ge 2$, there exist angles $(\gamma_1, \beta_1, \gamma_2, \beta_2)$ such that
`qaoa2FormulaReal D γ₁ β₁ γ₂ β₂` strictly exceeds `qaoa1Formula D γ β` for all
$(\gamma, \beta) \in \mathbb{R}^2$. -/
theorem qaoa2_strictly_outperforms_qaoa1 {D : ℕ} (hD : 2 ≤ D) :
    ∃ γ₁ β₁ γ₂ β₂ : ℝ, ∀ γ β : ℝ,
      qaoa1Formula D γ β < qaoa2FormulaReal D γ₁ β₁ γ₂ β₂ := by
  let γ₁ : ℝ := Real.arcsin (1 / Real.sqrt D)
  let β₁ : ℝ := Real.pi / 8
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hDge1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt D := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hDge1
  have hinv_le1 : 1 / Real.sqrt D ≤ 1 := div_le_one_of_le₀ hsqrt_ge1 (by positivity)
  have hinv_ge : -1 ≤ 1 / Real.sqrt D := by
    have : (0 : ℝ) ≤ 1 / Real.sqrt D := by positivity
    linarith
  have hsin_g : Real.sin γ₁ = 1 / Real.sqrt D := Real.sin_arcsin hinv_ge hinv_le1
  have hcos_g : Real.cos γ₁ = Real.sqrt (((D : ℝ) - 1) / D) := by
    dsimp only [γ₁]
    rw [Real.cos_arcsin, one_div, inv_pow, Real.sq_sqrt hDpos.le]
    congr 1; field_simp
  have hcos_pos : 0 < Real.cos γ₁ := by
    rw [hcos_g]
    have hDm1 : (0 : ℝ) < (D : ℝ) - 1 := by
      have : (2 : ℝ) ≤ D := by exact_mod_cast hD
      linarith
    exact Real.sqrt_pos.mpr (div_pos hDm1 hDpos)
  have h2b : 2 * β₁ = Real.pi / 4 := by dsimp only [β₁]; ring
  have hr : Real.cos (2 * β₁) = Real.sqrt 2 / 2 := by rw [h2b, Real.cos_pi_div_four]
  have ht : Real.sin (2 * β₁) = Real.sqrt 2 / 2 := by rw [h2b, Real.sin_pi_div_four]
  -- Step 1: Show α(γ₁, π/8, 0) = 0 and d/dγ₂ (Re α)|_{γ₂=0} = -(cos γ₁)^D < 0
  have halpha0 : (qaoa2Alpha D γ₁ β₁ 0).re = 0 := by
    have h0 : qaoa2Alpha D γ₁ β₁ 0 = 0 := by
      rw [qaoa2Alpha_eq]
      simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero]
      rw [hr, ht]
      ring
    rw [h0, Complex.zero_re]
  have hderiv_re : HasDerivAt (fun γ₂ : ℝ ↦ -(qaoa2Alpha D γ₁ β₁ γ₂).re)
      (Real.cos γ₁ ^ D) 0 := by
    have hC := hasDerivAt_qaoa2Alpha_zero hD γ₁ β₁
    have hRe := ((Complex.reCLM.hasFDerivAt (x := qaoa2Alpha D γ₁ β₁ 0)).comp_hasDerivAt 0 hC).neg
    have hval : -((2 * (-(Real.cos γ₁ : ℂ) ^ D +
        ((D - 1 : ℕ) : ℂ) * (Real.cos (2 * β₁) : ℂ) ^ 2 * (Real.sin γ₁ : ℂ) ^ 2 *
          (Real.cos γ₁ : ℂ) ^ (D - 2))).re) = Real.cos γ₁ ^ D := by
      have hcast : 2 * (-(Real.cos γ₁ : ℂ) ^ D +
          ((D - 1 : ℕ) : ℂ) * (Real.cos (2 * β₁) : ℂ) ^ 2 * (Real.sin γ₁ : ℂ) ^ 2 *
            (Real.cos γ₁ : ℂ) ^ (D - 2)) =
          (((2 * (-Real.cos γ₁ ^ D +
            ((D - 1 : ℕ) : ℝ) * Real.cos (2 * β₁) ^ 2 * Real.sin γ₁ ^ 2 *
              Real.cos γ₁ ^ (D - 2)) : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
      have hr2 : Real.cos (2 * β₁) ^ 2 = 1 / 2 := by
        rw [hr, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hz2 : Real.sin γ₁ ^ 2 = 1 / (D : ℝ) := by
        rw [hsin_g, one_div, inv_pow, Real.sq_sqrt hDpos.le, one_div]
      have hy2 : Real.cos γ₁ ^ 2 = ((D : ℝ) - 1) / D := by
        rw [hcos_g, Real.sq_sqrt (by
          have : (2 : ℝ) ≤ D := by exact_mod_cast hD
          exact div_nonneg (by linarith) hDpos.le)]
      have hpow : Real.cos γ₁ ^ 2 * Real.cos γ₁ ^ (D - 2) = Real.cos γ₁ ^ D := by
        rw [← pow_add, show 2 + (D - 2) = D by omega]
      rw [hr2, hz2, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      have hterm : ((D : ℝ) - 1) * (1 / 2) * (1 / (D : ℝ)) = (1 / 2) * (((D : ℝ) - 1) / D) := by
        ring
      rw [hterm, ← hy2]
      linear_combination -hpow
    rw [← hval]
    convert hRe using 1
    · ext x; rfl
    · rfl
  obtain ⟨γ₂, _, hγ₂_neg⟩ := exists_gt_of_hasDerivAt_pos hderiv_re (pow_pos hcos_pos D)
  have halpha_neg : (qaoa2Alpha D γ₁ β₁ γ₂).re < 0 := by linarith [halpha0]
  -- Step 2: Differentiate g(β₂) := qaoa2FormulaReal D γ₁ β₁ γ₂ β₂ at β₂ = 0
  have hreal_form : ∀ β₂ : ℝ, qaoa2FormulaReal D γ₁ β₁ γ₂ β₂ =
      1 / 2 + Real.cos (2 * β₂) ^ 2 *
          (Real.cos (2 * β₁) * Real.sin (2 * β₁) * Real.cos γ₁ ^ (D - 1) * Real.sin γ₁) -
        (Real.cos (2 * β₂) * Real.sin (2 * β₂) / 2) * (qaoa2Alpha D γ₁ β₁ γ₂).re -
        (Real.sin (2 * β₂) ^ 2 * Real.sin (2 * β₁) * Real.sin γ₁ / 4) *
          (qaoa2Kappa D γ₁ β₁ γ₂).re := by
    intro β₂
    have hα : qaoa2Alpha D γ₁ β₁ γ₂ = ((qaoa2Alpha D γ₁ β₁ γ₂).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im, qaoa2Alpha_im])
    have hκ : qaoa2Kappa D γ₁ β₁ γ₂ = ((qaoa2Kappa D γ₁ β₁ γ₂).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im, qaoa2Kappa_im])
    have h := qaoa2Formula_eq D γ₁ β₁ γ₂ β₂
    rw [← ofReal_qaoa2FormulaReal, hα, hκ] at h
    apply Complex.ofReal_injective
    rw [h]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hg0 : qaoa2FormulaReal D γ₁ β₁ γ₂ 0 = qaoa1OptValue D := by
    rw [hreal_form 0]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, zero_mul, zero_div, sub_zero, one_mul]
    have h1 := qaoa1Formula_attains_opt hD
    rw [qaoa1Formula_eq] at h1
    dsimp only [γ₁, β₁]
    linarith
  have hg_deriv : HasDerivAt (fun β₂ : ℝ ↦ qaoa2FormulaReal D γ₁ β₁ γ₂ β₂)
      (-(qaoa2Alpha D γ₁ β₁ γ₂).re) 0 := by
    simp_rw [hreal_form]
    have h2 : HasDerivAt (fun β₂ : ℝ ↦ 2 * β₂) 2 0 := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have hcos : HasDerivAt (fun β₂ : ℝ ↦ Real.cos (2 * β₂)) 0 0 := by
      have h := (Real.hasDerivAt_cos (2 * (0 : ℝ))).comp 0 h2
      simpa only [Function.comp_def, mul_zero, Real.sin_zero, neg_zero, zero_mul] using h
    have hsin : HasDerivAt (fun β₂ : ℝ ↦ Real.sin (2 * β₂)) 2 0 := by
      have h := (Real.hasDerivAt_sin (2 * (0 : ℝ))).comp 0 h2
      simpa only [Function.comp_def, mul_zero, Real.cos_zero, one_mul] using h
    have hcos2 : HasDerivAt (fun β₂ : ℝ ↦ Real.cos (2 * β₂) ^ 2) 0 0 := by
      have h := hcos.mul hcos
      simp only [mul_zero, Real.cos_zero, zero_mul, add_zero] at h
      convert h using 1
      ext β₂; simp only [Pi.mul_apply, sq]
    have hsin2 : HasDerivAt (fun β₂ : ℝ ↦ Real.sin (2 * β₂) ^ 2) 0 0 := by
      have h := hsin.mul hsin
      simp only [mul_zero, Real.sin_zero, zero_mul, add_zero] at h
      convert h using 1
      ext β₂; simp only [Pi.mul_apply, sq]
    have hcs : HasDerivAt (fun β₂ : ℝ ↦ Real.cos (2 * β₂) * Real.sin (2 * β₂) / 2) 1 0 := by
      have h := (hcos.mul hsin).div_const 2
      simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_add, one_mul] at h
      convert h using 1; norm_num
    have ht1 := (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).add
      (hcos2.mul_const
        (Real.cos (2 * β₁) * Real.sin (2 * β₁) * Real.cos γ₁ ^ (D - 1) * Real.sin γ₁))
    have ht2 := ht1.sub (hcs.mul_const (qaoa2Alpha D γ₁ β₁ γ₂).re)
    have ht3 := ht2.sub
      ((((hsin2.mul_const (Real.sin (2 * β₁))).mul_const (Real.sin γ₁)).div_const 4).mul_const
        (qaoa2Kappa D γ₁ β₁ γ₂).re)
    convert ht3 using 1; ring
  obtain ⟨β₂, _, hβ₂⟩ := exists_gt_of_hasDerivAt_pos hg_deriv (by linarith)
  refine ⟨γ₁, β₁, γ₂, β₂, fun γ β ↦ ?_⟩
  exact lt_of_le_of_lt (qaoa1Formula_le_opt hD γ β) (hg0 ▸ hβ₂)

/-- Graph-level strict separation: on every finite $D$-regular graph $G$ ($D \ge 2$) of girth $> 5$
with nonempty edge set, depth-$2$ QAOA strictly outperforms depth-$1$ QAOA. -/
theorem qaoa2_outperforms_qaoa1_on_graph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hD : 2 ≤ D)
    (hreg : G.IsRegularOfDegree D) (hg : (5 : ℕ∞) < G.egirth) (hE : G.edgeFinset.Nonempty) :
    ∃ γ₁ β₁ γ₂ β₂ : ℝ, ∀ γ β : ℝ,
      (qaoaExpectedCutFraction G (qaoa1Unitary G γ β)).re <
        (qaoaExpectedCutFraction G (qaoa2Unitary G γ₁ β₁ γ₂ β₂)).re := by
  have hg3 : (3 : ℕ∞) < G.egirth := lt_trans (by decide : (3 : ℕ∞) < 5) hg
  obtain ⟨γ₁, β₁, γ₂, β₂, hlt⟩ := qaoa2_strictly_outperforms_qaoa1 hD
  refine ⟨γ₁, β₁, γ₂, β₂, fun γ β ↦ ?_⟩
  rw [qaoa1_expectedCutFraction_eq hreg hg3 hE, Complex.ofReal_re,
    qaoa2_expectedCutFraction_eq hreg hg hE, ← ofReal_qaoa2FormulaReal, Complex.ofReal_re]
  exact hlt γ β

end QAOA2BeatsQAOA1

section TableIWitness

/-- Witness theorem for Table I row $D = 4$ (`main.tex:168`): at the explicit rational-sine angles
$\gamma_1 = \arcsin(5/13)$, $\beta_1 = \frac{1}{2}\arcsin(4/5)$, $\gamma_2 = \arcsin(3/5)$,
$\beta_2 = \frac{1}{2}\arcsin(8/17)$, QAOA$_2$ achieves improvement strictly greater than $21/100$
(hence strictly exceeding the transposed `0.1693` entry listed in column `QAOA_2` of Table I). -/
theorem qaoa2FormulaReal_four_exceeds_table_entry :
    (21 : ℝ) / 100 <
      qaoa2FormulaReal 4 (Real.arcsin (5 / 13)) (Real.arcsin (4 / 5) / 2)
        (Real.arcsin (3 / 5)) (Real.arcsin (8 / 17) / 2) - 1 / 2 := by
  have hsin1 : Real.sin (Real.arcsin (5 / 13)) = 5 / 13 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos1 : Real.cos (Real.arcsin (5 / 13)) = 12 / 13 := by
    rw [Real.cos_arcsin]
    rw [show (1 : ℝ) - (5 / 13) ^ 2 = (12 / 13) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2b1 : 2 * (Real.arcsin (4 / 5) / 2) = Real.arcsin (4 / 5) := by ring
  have hsin2 : Real.sin (2 * (Real.arcsin (4 / 5) / 2)) = 4 / 5 := by
    rw [h2b1]; exact Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos2 : Real.cos (2 * (Real.arcsin (4 / 5) / 2)) = 3 / 5 := by
    rw [h2b1, Real.cos_arcsin]
    rw [show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsin3 : Real.sin (Real.arcsin (3 / 5)) = 3 / 5 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos3 : Real.cos (Real.arcsin (3 / 5)) = 4 / 5 := by
    rw [Real.cos_arcsin]
    rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2b2 : 2 * (Real.arcsin (8 / 17) / 2) = Real.arcsin (8 / 17) := by ring
  have hsin4 : Real.sin (2 * (Real.arcsin (8 / 17) / 2)) = 8 / 17 := by
    rw [h2b2]; exact Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos4 : Real.cos (2 * (Real.arcsin (8 / 17) / 2)) = 15 / 17 := by
    rw [h2b2, Real.cos_arcsin]
    rw [show (1 : ℝ) - (8 / 17) ^ 2 = (15 / 17) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let w : ℝ := (4 / 5) * (12 / 13) ^ 3 * (5 / 13)
  let q : ℝ :=
    1 / 2 + (15 / 17) ^ 2 * (3 / 5) * (4 / 5) * (12 / 13) ^ 3 * (5 / 13) -
      ((15 / 17) * (8 / 17) / 2) *
        ((1 + 3 / 5) * (-(4 / 5) * (3 / 5) * (5 / 13) - (3 / 5) * (12 / 13)) *
            ((4 / 5) * (12 / 13) - (3 / 5) * (3 / 5) * (5 / 13)) ^ 3 +
          (1 - 3 / 5) * ((4 / 5) * (3 / 5) * (5 / 13) - (3 / 5) * (12 / 13)) *
            ((4 / 5) * (12 / 13) + (3 / 5) * (3 / 5) * (5 / 13)) ^ 3 +
          (4 / 5) *
            (2 * ((4 / 5) * w) * ((4 / 5) ^ 3 - 3 * (4 / 5) * ((3 / 5) * w) ^ 2) -
              2 * (3 / 5) * (3 * (4 / 5) ^ 2 * ((3 / 5) * w) - ((3 / 5) * w) ^ 3))) -
      ((8 / 17) ^ 2 * (4 / 5) * (5 / 13) / 4) *
        (((1 + 3 / 5) * ((4 / 5) * (12 / 13) - (3 / 5) * (3 / 5) * (5 / 13)) ^ 3 -
            (1 - 3 / 5) * ((4 / 5) * (12 / 13) + (3 / 5) * (3 / 5) * (5 / 13)) ^ 3) *
          (2 * ((4 / 5) ^ 3 - 3 * (4 / 5) * ((3 / 5) * w) ^ 2)))
  have hval :
      qaoa2Formula 4 (Real.arcsin (5 / 13)) (Real.arcsin (4 / 5) / 2)
          (Real.arcsin (3 / 5)) (Real.arcsin (8 / 17) / 2) = (q : ℂ) := by
    dsimp only [q, w]
    rw [qaoa2Formula_eq, qaoa2Alpha_eq, qaoa2Kappa_eq, hsin1, hcos1, hsin2, hcos2, hsin3, hcos3,
      hsin4, hcos4]
    simp only [Nat.reduceSub]
    push_cast
    have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; ring
    ring_nf
    simp only [Complex.I_sq, hI4]
    ring
  rw [← ofReal_qaoa2FormulaReal] at hval
  have hreal := Complex.ofReal_injective hval
  rw [hreal]
  dsimp only [q, w]
  norm_num

end TableIWitness

end Papers.arxiv_2101_05513

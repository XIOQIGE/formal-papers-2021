module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, "A simple evaluation of a
   theta value and the Kronecker limit formula", arXiv:2107.07245,
   https://arxiv.org/abs/2107.07245. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Epstein Zeta Setup and Horizontal-Integral Asymptotics for Kronecker's Limit Formula

Canonical definitions and real-variable integral calculations for Proposition 3.1
(`\label{kronecker}`) of Fernando Chamizo, *A simple evaluation of a theta value and the
Kronecker limit formula* (`arXiv:2107.07245`, July 2021), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_07245.formRoot`: the upper half-plane root `z_Q = (-b + i √D) / (2a)` of a
  positive definite real binary quadratic form `Q : TauCeti.BinaryQuadraticForm ℝ`.
* `Papers.arxiv_2107_07245.epsteinZeta`: the Epstein zeta function
  `ζ(s, Q) = ∑' (m, n) ∈ ℤ² \ {0}, Q(m, n)^(-s)`.
* `Papers.arxiv_2107_07245.summable_epsteinZeta`: absolute convergence of `ζ(s, Q)` for
  `1 < Re s`.
* `Papers.arxiv_2107_07245.kroneckerF`, `Papers.arxiv_2107_07245.kroneckerF_one`,
  `Papers.arxiv_2107_07245.hasDerivAt_kroneckerF_one`: evaluation and derivative at `s = 1` of
  `f(s) = -∫_{-∞}^∞ Q(x, 1)^(-s) dx`.
* `Papers.arxiv_2107_07245.tendsto_kronecker_L2`: evaluation of the limit
  `L₂ = lim_{s → 1⁺} ζ(2s - 1) (√D / (2π) f(s) + 1) = -log √(a / D)`.

## Source correspondence

* `main.tex` (`arXiv:2107.07245`), Section 3:
  * `\label{kronecker}` setup: `formRoot`, `epsteinZeta`, `kroneckerF`, `kroneckerF_one`,
    `hasDerivAt_kroneckerF_one`, `tendsto_kronecker_L2`.
-/

@[expose] public section

namespace Papers.arxiv_2107_07245

open Complex Real MeasureTheory Filter Topology Set
open scoped BigOperators UpperHalfPlane Interval ComplexConjugate

/-! ### Positive definite real binary quadratic forms and `formRoot` -/

/-- Completing the square: `4 a Q(x, y) = (2 a x + b y)² + D y²`, where `D = -Q.discrim`. -/
theorem form_four_mul_eval_eq (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    4 * Q.a * Q.eval x y = (2 * Q.a * x + Q.b * y) ^ 2 + (-Q.discrim) * y ^ 2 := by
  rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  ring

/-- A real binary quadratic form with `a > 0` and `D = 4ac - b² > 0` is strictly positive away
from `(0, 0)`. -/
theorem form_eval_pos_of_ne_zero {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) : 0 < Q.eval x y := by
  have h4 := form_four_mul_eval_eq Q x y
  have hpos : 0 < (2 * Q.a * x + Q.b * y) ^ 2 + (-Q.discrim) * y ^ 2 := by
    rcases eq_or_ne y 0 with rfl | hy
    · have hx : x ≠ 0 := fun hx0 ↦ hxy (by simp [hx0])
      have hterm : 0 < (2 * Q.a * x) ^ 2 := sq_pos_of_ne_zero (by positivity)
      simpa using hterm
    · have h1 : 0 ≤ (2 * Q.a * x + Q.b * y) ^ 2 := sq_nonneg _
      have h2 : 0 < (-Q.discrim) * y ^ 2 := mul_pos hD (sq_pos_of_ne_zero hy)
      linarith
  nlinarith

/-- Coercivity lower bound: `∃ δ > 0, ∀ x y, δ * (x² + y²) ≤ Q(x, y)`. -/
theorem exists_pos_mul_sq_add_sq_le_eval {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) : ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, δ * (x ^ 2 + y ^ 2) ≤ Q.eval x y := by
  set M : ℝ := |Q.a| + |Q.c| + 1
  have hM : 0 < M := by positivity
  set δ : ℝ := min (Q.a / 2) ((-Q.discrim) / (8 * M))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_a : δ ≤ Q.a / 2 := min_le_left _ _
  have hδ_D : δ ≤ (-Q.discrim) / (8 * M) := min_le_right _ _
  let Q' : TauCeti.BinaryQuadraticForm ℝ := ⟨Q.a - δ, Q.b, Q.c - δ⟩
  have ha' : 0 < Q'.a := by dsimp [Q']; linarith
  have hdisc : 0 < -Q'.discrim := by
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
    dsimp [Q']
    have hD_eq : -(Q.b ^ 2 - 4 * Q.a * Q.c) = -Q.discrim := by
      rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
    have hbound : 4 * δ * (Q.a + Q.c) ≤ (-Q.discrim) / 2 := by
      have hac : Q.a + Q.c ≤ M := by
        dsimp [M]; linarith [le_abs_self Q.a, le_abs_self Q.c]
      calc
        4 * δ * (Q.a + Q.c) ≤ 4 * δ * M := by gcongr
        _ ≤ 4 * ((-Q.discrim) / (8 * M)) * M := by gcongr
        _ = (-Q.discrim) / 2 := by field_simp [hM.ne']; ring
    have hsq : 0 ≤ 4 * δ ^ 2 := by positivity
    nlinarith [hD_eq]
  refine ⟨δ, hδ, fun x y ↦ ?_⟩
  have h4 := form_four_mul_eval_eq Q' x y
  have hnn : 0 ≤ (2 * Q'.a * x + Q'.b * y) ^ 2 + (-Q'.discrim) * y ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hdisc.le (sq_nonneg _))
  have hQ' : 0 ≤ Q'.eval x y := by nlinarith
  have hev : Q'.eval x y = Q.eval x y - δ * (x ^ 2 + y ^ 2) := by
    rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.eval_def]
    dsimp [Q']; ring
  linarith

/-- The upper half-plane root `z_Q = (-b + i √D) / (2 a)` of a positive definite real binary
quadratic form `Q`. -/
noncomputable def formRoot (Q : TauCeti.BinaryQuadraticForm ℝ) (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) : ℍ :=
  ⟨((-Q.b : ℂ) + (√(-Q.discrim) : ℂ) * I) / (2 * (Q.a : ℂ)), by
    have him : ((((-Q.b : ℂ) + (√(-Q.discrim) : ℂ) * I) / (2 * (Q.a : ℂ))).im) =
        √(-Q.discrim) / (2 * Q.a) := by
      rw [show (2 * (Q.a : ℂ)) = ((2 * Q.a : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im]
      simp [add_im, neg_im, ofReal_im, mul_im]
    rw [him]
    exact div_pos (Real.sqrt_pos.mpr hD) (by positivity)⟩

/-- Real part of `formRoot Q ha hD`. -/
theorem formRoot_re (Q : TauCeti.BinaryQuadraticForm ℝ) (ha : 0 < Q.a) (hD : 0 < -Q.discrim) :
    ((formRoot Q ha hD : ℂ)).re = -Q.b / (2 * Q.a) := by
  change (((-Q.b : ℂ) + (√(-Q.discrim) : ℂ) * I) / (2 * (Q.a : ℂ))).re = -Q.b / (2 * Q.a)
  rw [show (2 * (Q.a : ℂ)) = ((2 * Q.a : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re]
  simp [add_re, neg_re, ofReal_re, mul_re]

/-- Imaginary part of `formRoot Q ha hD`. -/
theorem formRoot_im (Q : TauCeti.BinaryQuadraticForm ℝ) (ha : 0 < Q.a) (hD : 0 < -Q.discrim) :
    ((formRoot Q ha hD : ℂ)).im = √(-Q.discrim) / (2 * Q.a) := by
  change (((-Q.b : ℂ) + (√(-Q.discrim) : ℂ) * I) / (2 * (Q.a : ℂ))).im =
    √(-Q.discrim) / (2 * Q.a)
  rw [show (2 * (Q.a : ℂ)) = ((2 * Q.a : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im]
  simp [add_im, neg_im, ofReal_im, mul_im]

/-- Factorization `a z² + b z + c = a (z - z_Q)(z - \bar{z}_Q)`. -/
theorem form_eval_complex_eq_factor (Q : TauCeti.BinaryQuadraticForm ℝ) (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) (z : ℂ) :
    (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) =
      (Q.a : ℂ) * (z - (formRoot Q ha hD : ℂ)) * (z - conj (formRoot Q ha hD : ℂ)) := by
  set zQ : ℂ := (formRoot Q ha hD : ℂ)
  have hsum : zQ + conj zQ = ((-Q.b / Q.a : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [add_re, conj_re, formRoot_re, ofReal_re]; ring
    · rw [add_im, conj_im, ofReal_im]; ring
  have hprod : zQ * conj zQ = ((Q.c / Q.a : ℝ) : ℂ) := by
    have hD_eq : (-Q.discrim : ℝ) = 4 * Q.a * Q.c - Q.b ^ 2 := by
      rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim]; ring
    have hsq : (√(-Q.discrim)) ^ 2 = -Q.discrim := Real.sq_sqrt hD.le
    apply Complex.ext
    · rw [mul_re, conj_re, conj_im, formRoot_re, formRoot_im, ofReal_re]
      have ha0 : Q.a ≠ 0 := ha.ne'
      field_simp [ha0]
      nlinarith [hsq, hD_eq]
    · rw [mul_im, conj_re, conj_im, ofReal_im]; ring
  have ha0 : (Q.a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  calc
    (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ)
        = (Q.a : ℂ) * (z ^ 2 - (zQ + conj zQ) * z + zQ * conj zQ) := by
          rw [hsum, hprod]; push_cast; field_simp [ha0]; ring
    _ = (Q.a : ℂ) * (z - zQ) * (z - conj zQ) := by ring

/-- Factorization `a z² - b z + c = a (z + z_Q)(z + \bar{z}_Q)`. -/
theorem form_eval_complex_neg_eq_factor (Q : TauCeti.BinaryQuadraticForm ℝ) (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) (z : ℂ) :
    (Q.a : ℂ) * z ^ 2 - (Q.b : ℂ) * z + (Q.c : ℂ) =
      (Q.a : ℂ) * (z + (formRoot Q ha hD : ℂ)) * (z + conj (formRoot Q ha hD : ℂ)) := by
  have h := form_eval_complex_eq_factor Q ha hD (-z)
  linear_combination h

/-! ### The Epstein zeta function `ζ(s, Q)` -/

/-- The Epstein zeta function $\zeta(s, Q) = \sum_{\vec{n} \in \mathbb{Z}^2 \setminus \{0\}}
Q(\vec{n})^{-s}$ for a real binary quadratic form `Q`. -/
noncomputable def epsteinZeta (Q : TauCeti.BinaryQuadraticForm ℝ) (s : ℂ) : ℂ :=
  ∑' v : {p : ℤ × ℤ // p ≠ 0}, ((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-s))

/-- Definitional unfolding of `epsteinZeta`. -/
theorem epsteinZeta_def (Q : TauCeti.BinaryQuadraticForm ℝ) (s : ℂ) :
    epsteinZeta Q s =
      ∑' v : {p : ℤ × ℤ // p ≠ 0}, ((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-s)) := rfl

private lemma summable_shell_inv_rpow {r : ℝ} (hr : 1 < r) :
    Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (12 : ℝ) * (k : ℝ) * (k : ℝ) ^ (-2 * r)) := by
  have hs : Summable (fun k : ℕ ↦ (12 : ℝ) * (k : ℝ) ^ (-(2 * r - 1))) := by
    refine Summable.mul_left 12 ?_
    have hgt : 1 < 2 * r - 1 := by linarith
    simpa only [Real.rpow_neg (Nat.cast_nonneg _), ← one_div] using
      Real.summable_one_div_nat_rpow.mpr hgt
  refine hs.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · rw [ite_eq_left rfl]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · simp only [hk, ↓reduceIte]
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [mul_assoc, ← Real.rpow_one_add' hkpos.le (by linarith : 1 + (-2 * r) ≠ 0)]
    apply le_of_eq
    congr 2
    ring

/-- Absolute summability of `epsteinZeta Q s` for `1 < Re s` when `Q` is positive definite. -/
theorem summable_epsteinZeta {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {s : ℂ} (hs : 1 < s.re) :
    Summable
      (fun v : {p : ℤ × ℤ // p ≠ 0} ↦ ((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-s))) := by
  classical
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_mul_sq_add_sq_le_eval ha hD
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 12 * (k : ℝ) * (k : ℝ) ^ (-2 * s.re)
  have hu : Summable u := summable_shell_inv_rpow hs
  set C : ℝ := δ ^ (-s.re)
  have hC : 0 ≤ C := Real.rpow_nonneg hδ.le _
  let shell (k : ℕ) : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      fun p : ℤ × ℤ ↦ p ≠ 0 ∧ max p.1.natAbs p.2.natAbs = k
  have hshell_card (k : ℕ) : (shell k).card ≤ 12 * k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : shell 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨m, n⟩ hmn
        have hm := (Finset.mem_filter.mp hmn).2
        have h1 : m.natAbs = 0 := by omega
        have h2 : n.natAbs = 0 := by omega
        exact hm.1 (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
      simp [h0]
    · have hsub : shell k ⊆
          (Finset.Icc (-(k : ℤ)) k ×ˢ ({(k : ℤ), -(k : ℤ)} : Finset ℤ)) ∪
            (({(k : ℤ), -(k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) k) := by
        intro ⟨m, n⟩ hmn
        have hm := (Finset.mem_filter.mp hmn).2.2
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
        rcases le_total m.natAbs n.natAbs with hle | hle
        · left
          refine ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hmn).1).1, ?_⟩
          have hnat : n.natAbs = k := (max_eq_right hle).symm.trans hm
          rcases Int.natAbs_eq n with hpos | hneg
          · rw [hpos, hnat]; simp
          · rw [hneg, hnat]; simp
        · right
          refine ⟨?_, (Finset.mem_product.mp (Finset.mem_filter.mp hmn).1).2⟩
          have hnat : m.natAbs = k := (max_eq_left hle).symm.trans hm
          rcases Int.natAbs_eq m with hpos | hneg
          · rw [hpos, hnat]; simp
          · rw [hneg, hnat]; simp
      calc
        (shell k).card
            ≤ ((Finset.Icc (-(k : ℤ)) k ×ˢ ({(k : ℤ), -(k : ℤ)} : Finset ℤ)) ∪
                (({(k : ℤ), -(k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) k)).card :=
              Finset.card_le_card hsub
        _ ≤ (Finset.Icc (-(k : ℤ)) k ×ˢ ({(k : ℤ), -(k : ℤ)} : Finset ℤ)).card +
              (({(k : ℤ), -(k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) k).card :=
              Finset.card_union_le _ _
        _ ≤ (2 * k + 1) * 2 + 2 * (2 * k + 1) := by
              simp only [Finset.card_product, Int.card_Icc]
              have h2k : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
              have hc2 : ({(k : ℤ), -(k : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
              rw [h2k]
              gcongr
        _ ≤ 12 * k := by omega
  have hnorm_sum : Summable (fun v : {p : ℤ × ℤ // p ≠ 0} ↦
      ‖((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-s))‖) := by
    refine summable_of_sum_le (c := C * ∑' k : ℕ, u k) (fun _ ↦ norm_nonneg _) fun F ↦ ?_
    set N : ℕ := F.sup fun v ↦ max v.1.1.natAbs v.1.2.natAbs
    let grp (k : ℕ) := F.filter fun v ↦ max v.1.1.natAbs v.1.2.natAbs = k
    have hsplit : ∑ v ∈ F, ‖((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-s))‖ =
        ∑ k ∈ Finset.Icc 1 N, ∑ v ∈ grp k,
          ‖((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-s))‖ := by
      refine (Finset.sum_fiberwise_of_maps_to
        (g := fun v : {p : ℤ × ℤ // p ≠ 0} ↦ max v.1.1.natAbs v.1.2.natAbs)
        (t := Finset.Icc 1 N) (fun v hv ↦ ?_)
        (fun v ↦ ‖((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-s))‖)).symm
      rw [Finset.mem_Icc]
      refine ⟨?_, Finset.le_sup (f := fun v ↦ max v.1.1.natAbs v.1.2.natAbs) hv⟩
      by_contra h0
      have h1 : v.1.1.natAbs = 0 := by omega
      have h2 : v.1.2.natAbs = 0 := by omega
      exact v.2 (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
    rw [hsplit]
    calc
      ∑ k ∈ Finset.Icc 1 N, ∑ v ∈ grp k, ‖((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-s))‖
          ≤ ∑ k ∈ Finset.Icc 1 N, C * u k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkpos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hterm : ∀ v ∈ grp k,
                ‖((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-s))‖ ≤ C * (k : ℝ) ^ (-2 * s.re) := by
              intro v hv
              have hmax : max v.1.1.natAbs v.1.2.natAbs = k := (Finset.mem_filter.mp hv).2
              have hvne : ((v.1.1 : ℝ), (v.1.2 : ℝ)) ≠ (0, 0) := by
                intro h0
                exact v.2 (Prod.ext (Int.cast_eq_zero.mp (congrArg Prod.fst h0))
                  (Int.cast_eq_zero.mp (congrArg Prod.snd h0)))
              have hQpos : 0 < Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) :=
                form_eval_pos_of_ne_zero ha hD hvne
              have hsq_ge : (k : ℝ) ^ 2 ≤ (v.1.1 : ℝ) ^ 2 + (v.1.2 : ℝ) ^ 2 := by
                have ha1 : (v.1.1 : ℝ) ^ 2 = ((v.1.1.natAbs : ℝ) ^ 2) := by
                  rw [← Int.cast_pow, ← Int.natAbs_sq]
                  exact Nat.cast_pow _ _
                have ha2 : (v.1.2 : ℝ) ^ 2 = ((v.1.2.natAbs : ℝ) ^ 2) := by
                  rw [← Int.cast_pow, ← Int.natAbs_sq]
                  exact Nat.cast_pow _ _
                rw [ha1, ha2]
                rcases le_total v.1.1.natAbs v.1.2.natAbs with hle | hle
                · have h2 : v.1.2.natAbs = k := (max_eq_right hle).symm.trans hmax
                  rw [h2]; linarith [sq_nonneg (v.1.1.natAbs : ℝ)]
                · have h2 : v.1.1.natAbs = k := (max_eq_left hle).symm.trans hmax
                  rw [h2]; linarith [sq_nonneg (v.1.2.natAbs : ℝ)]
              have hkposR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
              have hQ_ge : δ * (k : ℝ) ^ 2 ≤ Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) :=
                (mul_le_mul_of_nonneg_left hsq_ge hδ.le).trans (hδ_le _ _)
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hQpos, neg_re]
              have hs_neg : -s.re ≤ 0 := by linarith
              calc
                (Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ)) ^ (-s.re)
                    ≤ (δ * (k : ℝ) ^ 2) ^ (-s.re) :=
                      Real.rpow_le_rpow_of_nonpos (by positivity) hQ_ge hs_neg
                _ = C * ((k : ℝ) ^ 2) ^ (-s.re) :=
                      Real.mul_rpow hδ.le (by positivity)
                _ = C * (k : ℝ) ^ (-2 * s.re) := by
                      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hkposR.le]
                      ring_nf
            have hcard_grp : (grp k).card ≤ 12 * k := by
              have hinj : Finset.image Subtype.val (grp k) ⊆ shell k := by
                intro p hp
                rw [Finset.mem_image] at hp
                rcases hp with ⟨v, hv, rfl⟩
                have hmax : max v.1.1.natAbs v.1.2.natAbs = k := (Finset.mem_filter.mp hv).2
                rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
                refine ⟨⟨?_, ?_⟩, v.2, hmax⟩
                · rcases Int.natAbs_eq v.1.1 with h1 | h1 <;> omega
                · rcases Int.natAbs_eq v.1.2 with h1 | h1 <;> omega
              calc
                (grp k).card = (Finset.image Subtype.val (grp k)).card :=
                  (Finset.card_image_of_injective _ Subtype.val_injective).symm
                _ ≤ (shell k).card := Finset.card_le_card hinj
                _ ≤ 12 * k := hshell_card k
            calc
              ∑ v ∈ grp k, ‖((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-s))‖
                  ≤ ∑ _v ∈ grp k, C * (k : ℝ) ^ (-2 * s.re) := Finset.sum_le_sum hterm
              _ = ((grp k).card : ℝ) * (C * (k : ℝ) ^ (-2 * s.re)) := by simp
              _ ≤ ((12 * k : ℕ) : ℝ) * (C * (k : ℝ) ^ (-2 * s.re)) := by gcongr
              _ = C * u k := by
                    have hk0 : k ≠ 0 := by omega
                    simp only [u, hk0, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
                    ring
      _ = C * ∑ k ∈ Finset.Icc 1 N, u k := (Finset.mul_sum _ _ _).symm
      _ ≤ C * ∑' k : ℕ, u k := by
            gcongr
            exact hu.sum_le_tsum (Finset.Icc 1 N) fun k _ ↦ by
              dsimp [u]; split_ifs <;> positivity
  exact hnorm_sum.of_norm

/-- Real-valued summability of `Q(m, n) ^ (-s)` for `1 < s`. -/
theorem summable_epsteinZeta_real {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) :
    Summable (fun v : {p : ℤ × ℤ // p ≠ 0} ↦ (Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ)) ^ (-s)) := by
  have hc := summable_epsteinZeta ha hD (s := (s : ℂ)) (by simpa using hs)
  have heq : (fun v : {p : ℤ × ℤ // p ≠ 0} ↦ ((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-(s : ℂ)))) =
      fun v : {p : ℤ × ℤ // p ≠ 0} ↦ (((Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ)) ^ (-s) : ℝ) : ℂ) := by
    ext v
    have hvne : ((v.1.1 : ℝ), (v.1.2 : ℝ)) ≠ (0, 0) := by
      intro h0
      exact v.2 (Prod.ext (Int.cast_eq_zero.mp (congrArg Prod.fst h0))
        (Int.cast_eq_zero.mp (congrArg Prod.snd h0)))
    have hpos : 0 < Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) := form_eval_pos_of_ne_zero ha hD hvne
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hpos.le]
  rw [heq, Complex.summable_ofReal] at hc
  exact hc

/-- At real `s : ℝ`, `epsteinZeta Q s` is the cast of the real sum. -/
theorem epsteinZeta_ofReal {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) (s : ℝ) :
    epsteinZeta Q s =
      ((∑' v : {p : ℤ × ℤ // p ≠ 0}, (Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ)) ^ (-s) : ℝ) : ℂ) := by
  rw [epsteinZeta_def, Complex.ofReal_tsum]
  refine tsum_congr fun v ↦ ?_
  have hvne : ((v.1.1 : ℝ), (v.1.2 : ℝ)) ≠ (0, 0) := by
    intro h0
    exact v.2 (Prod.ext (Int.cast_eq_zero.mp (congrArg Prod.fst h0))
      (Int.cast_eq_zero.mp (congrArg Prod.snd h0)))
  have hpos : 0 < Q.eval (v.1.1 : ℝ) (v.1.2 : ℝ) := form_eval_pos_of_ne_zero ha hD hvne
  rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hpos.le]

/-! ### The auxiliary integral `kroneckerF` and the limit `L₂` -/

/-- Auxiliary horizontal integral $f(s) = -\int_{-\infty}^{\infty} Q(x, 1)^{-s}\,dx$. -/
noncomputable def kroneckerF (Q : TauCeti.BinaryQuadraticForm ℝ) (s : ℝ) : ℝ :=
  -∫ x : ℝ, (Q.eval x 1) ^ (-s)

/-- Definitional unfolding of `kroneckerF`. -/
theorem kroneckerF_def (Q : TauCeti.BinaryQuadraticForm ℝ) (s : ℝ) :
    kroneckerF Q s = -∫ x : ℝ, (Q.eval x 1) ^ (-s) := rfl

/-- Integrability of `(1 + u ^ 2) ^ (-s)` for `1 / 2 < s`. -/
theorem integrable_one_add_sq_neg_rpow {s : ℝ} (hs : 1 / 2 < s) :
    Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-s)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := volume) (E := ℝ) (r := 2 * s)
    (by simp; linarith)
  refine h.congr (Eventually.of_forall fun u ↦ ?_)
  simp [Real.norm_eq_abs, sq_abs]
  congr 1
  ring

/-- Factorization of `kroneckerF Q s` in terms of `∫ u : ℝ, (1 + u²)⁻ˢ`. -/
theorem kroneckerF_eq_mul_integral_one_add_sq {Q : TauCeti.BinaryQuadraticForm ℝ}
    (ha : 0 < Q.a) (hD : 0 < -Q.discrim) (s : ℝ) :
    kroneckerF Q s =
      -(√(-Q.discrim) / (2 * Q.a)) * ((-Q.discrim) / (4 * Q.a)) ^ (-s) *
        ∫ u : ℝ, (1 + u ^ 2) ^ (-s) := by
  set D : ℝ := -Q.discrim
  set c : ℝ := 2 * Q.a / √D
  set d : ℝ := Q.b / √D
  have hc_pos : 0 < c := div_pos (by positivity) (Real.sqrt_pos.mpr hD)
  have hD4a : 0 < D / (4 * Q.a) := div_pos hD (by positivity)
  have heval (x : ℝ) : Q.eval x 1 = (D / (4 * Q.a)) * (1 + (c * x + d) ^ 2) := by
    have h4 := form_four_mul_eval_eq Q x 1
    have ha0 : Q.a ≠ 0 := ha.ne'
    have hsq : (√D) ^ 2 = D := Real.sq_sqrt hD.le
    dsimp [D, c, d] at *
    field_simp [ha0, (Real.sqrt_pos.mpr hD).ne']
    nlinarith [h4, hsq]
  have hrpow (x : ℝ) : (Q.eval x 1) ^ (-s) =
      (D / (4 * Q.a)) ^ (-s) * (1 + (c * x + d) ^ 2) ^ (-s) := by
    rw [heval x, Real.mul_rpow hD4a.le (by positivity)]
  have hint_eq : (∫ x : ℝ, (Q.eval x 1) ^ (-s)) =
      (D / (4 * Q.a)) ^ (-s) * ∫ x : ℝ, (1 + (c * x + d) ^ 2) ^ (-s) := by
    simp_rw [hrpow]
    exact MeasureTheory.integral_const_mul _ _
  have hshift : (∫ x : ℝ, (1 + (c * x + d) ^ 2) ^ (-s)) =
      ∫ x : ℝ, (1 + (c * x) ^ 2) ^ (-s) := by
    have hsub := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ (1 + (c * x) ^ 2) ^ (-s)) (d / c)
    rw [← hsub]
    congr 1
    ext x
    have hcx : c * (x + d / c) = c * x + d := by field_simp [hc_pos.ne']
    rw [hcx]
  have hscale : (∫ x : ℝ, (1 + (c * x) ^ 2) ^ (-s)) =
      c⁻¹ * ∫ u : ℝ, (1 + u ^ 2) ^ (-s) := by
    have h := MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2) ^ (-s)) c
    simpa [abs_of_pos hc_pos] using h
  rw [kroneckerF_def, hint_eq, hshift, hscale]
  have hcinv : c⁻¹ = √D / (2 * Q.a) := by simp [c, inv_div]
  rw [hcinv]
  ring

/-- Evaluation `f(1) = -2π / √D`. -/
theorem kroneckerF_one {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) : kroneckerF Q 1 = -2 * Real.pi / √(-Q.discrim) := by
  rw [kroneckerF_eq_mul_integral_one_add_sq ha hD 1]
  have hint : (∫ u : ℝ, (1 + u ^ 2) ^ (-1 : ℝ)) = Real.pi := by
    simp_rw [Real.rpow_neg_one]
    exact integral_univ_inv_one_add_sq
  rw [hint, Real.rpow_neg_one]
  have hDpos : 0 < √(-Q.discrim) := Real.sqrt_pos.mpr hD
  have hsq : (√(-Q.discrim)) ^ 2 = -Q.discrim := Real.sq_sqrt hD.le
  have hdisc_ne : Q.discrim ≠ 0 := by linarith
  field_simp [ha.ne', hdisc_ne, hDpos.ne']
  nlinarith [hsq]

/-- Elementary log-cosine period integral $\int_{-\pi}^{\pi} \log |2 \cos(t / 2)|\,dt = 0$. -/
theorem integral_log_abs_two_mul_cos_half :
    ∫ t in (-Real.pi)..Real.pi, Real.log |2 * Real.cos (t / 2)| = 0 := by
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun t : ℝ ↦ Real.log |2 * Real.cos (t / 2)|) Real.pi (a := 0) (b := 2 * Real.pi)
  have hzero : 0 - Real.pi = -Real.pi := by ring
  have htwo : 2 * Real.pi - Real.pi = Real.pi := by ring
  rw [hzero, htwo] at hshift
  rw [← hshift]
  have hsin : (fun x : ℝ ↦ Real.log |2 * Real.cos ((x - Real.pi) / 2)|) =
      fun x : ℝ ↦ Real.log |2 * Real.sin (x / 2)| := by
    ext x
    rw [show (x - Real.pi) / 2 = x / 2 - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  rw [hsin]
  have hscale := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.log |2 * Real.sin u|) (by norm_num : (2⁻¹ : ℝ) ≠ 0)
    (a := 0) (b := 2 * Real.pi)
  have hscale' : (∫ x in (0 : ℝ)..2 * Real.pi, Real.log |2 * Real.sin (x / 2)|) =
      2 * ∫ u in (0 : ℝ)..Real.pi, Real.log |2 * Real.sin u| := by
    have hmul : (fun x : ℝ ↦ Real.log |2 * Real.sin (x / 2)|) =
        fun x : ℝ ↦ Real.log |2 * Real.sin (2⁻¹ * x)| := by
      ext x; ring_nf
    rw [hmul, hscale, smul_eq_mul]
    have h1 : (2⁻¹ : ℝ)⁻¹ = 2 := by norm_num
    have h2 : (2⁻¹ : ℝ) * 0 = 0 := by norm_num
    have h3 : (2⁻¹ : ℝ) * (2 * Real.pi) = Real.pi := by ring
    rw [h1, h2, h3]
  rw [hscale']
  have hcongr : ∫ u in (0 : ℝ)..Real.pi, Real.log |2 * Real.sin u| =
      ∫ u in (0 : ℝ)..Real.pi, (Real.log 2 + Real.log (Real.sin u)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ u : ℝ ∂volume, u ≠ Real.pi :=
      ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
    filter_upwards [hae] with u hu hmem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
    have hs : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hmem.1 (lt_of_le_of_ne hmem.2 hu)
    rw [abs_of_pos (by positivity), Real.log_mul two_ne_zero hs.ne']
  have hint_sin : IntervalIntegrable (fun u : ℝ ↦ Real.log (Real.sin u)) volume 0 Real.pi := by
    simpa [Function.comp_def] using intervalIntegrable_log_sin (a := 0) (b := Real.pi)
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_sin,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_log_sin_zero_pi]
  ring

/-- Integral evaluation $\int_{-\infty}^{\infty} \frac{\log(1 + u^2)}{1 + u^2}\,du = \pi \log 4$. -/
theorem integral_univ_log_one_add_sq_div :
    (∫ u : ℝ, Real.log (1 + u ^ 2) / (1 + u ^ 2)) = Real.pi * Real.log 4 := by
  let f : ℝ → ℝ := fun t ↦ Real.tan (t / 2)
  have hf_img : f '' Set.Ioo (-Real.pi) Real.pi = Set.univ := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_univ, iff_true]
    refine ⟨2 * Real.arctan u, ⟨?_, ?_⟩, ?_⟩
    · linarith [Real.neg_pi_div_two_lt_arctan u]
    · linarith [Real.arctan_lt_pi_div_two u]
    · dsimp [f]
      rw [mul_div_cancel_left₀ (Real.arctan u) two_ne_zero, Real.tan_arctan]
  have hcos_pos : ∀ t ∈ Set.Ioo (-Real.pi) Real.pi, 0 < Real.cos (t / 2) := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hf_deriv : ∀ t ∈ Set.Ioo (-Real.pi) Real.pi,
      HasDerivWithinAt f ((2 * Real.cos (t / 2) ^ 2)⁻¹) (Set.Ioo (-Real.pi) Real.pi) t := by
    intro t ht
    have hcos : Real.cos (t / 2) ≠ 0 := (hcos_pos t ht).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) t :=
      ((hasDerivAt_id t).div_const 2)
    have h2 : HasDerivAt Real.tan (1 / Real.cos (t / 2) ^ 2) (t / 2) :=
      Real.hasDerivAt_tan hcos
    refine ((h2.comp t h1).congr_deriv ?_).hasDerivWithinAt
    field_simp [hcos]
  have hf_mono : MonotoneOn f (Set.Ioo (-Real.pi) Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) ?_ ?_ (fun t ht ↦ ?_)
    · exact Real.continuousOn_tan.comp (continuous_id.div_const 2).continuousOn
        fun t ht ↦ (hcos_pos t ht).ne'
    · refine DifferentiableOn.mono (fun t ht ↦ ?_) interior_subset
      exact (hf_deriv t ht).differentiableWithinAt
    · rw [interior_Ioo] at ht
      have hderiv := (hf_deriv t ht).hasDerivAt
        (isOpen_Ioo.mem_nhds ht)
      rw [hderiv.deriv]
      positivity
  have hsub := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := f) (f' := fun t ↦ (2 * Real.cos (t / 2) ^ 2)⁻¹)
    (g := fun u : ℝ ↦ Real.log (1 + u ^ 2) / (1 + u ^ 2))
    measurableSet_Ioo hf_deriv hf_mono
  rw [hf_img, MeasureTheory.setIntegral_univ] at hsub
  rw [hsub]
  have heq : Set.EqOn
      (fun t : ℝ ↦ (2 * Real.cos (t / 2) ^ 2)⁻¹ •
        (Real.log (1 + f t ^ 2) / (1 + f t ^ 2)))
      (fun t : ℝ ↦ -Real.log (Real.cos (t / 2)))
      (Set.Ioo (-Real.pi) Real.pi) := by
    intro t ht
    have hcp : 0 < Real.cos (t / 2) := hcos_pos t ht
    have hsec : 1 + Real.tan (t / 2) ^ 2 = (Real.cos (t / 2) ^ 2)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      field_simp [hcp.ne']
      linarith [Real.cos_sq_add_sin_sq (t / 2)]
    dsimp [f]
    rw [hsec, Real.log_inv, Real.log_pow]
    field_simp [hcp.ne']
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq]
  have hint_cos :
      (∫ t in Set.Ioo (-Real.pi) Real.pi, -Real.log (Real.cos (t / 2))) =
        -∫ t in (-Real.pi)..Real.pi, Real.log (Real.cos (t / 2)) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      intervalIntegral.integral_neg]
  rw [hint_cos]
  have hint_cos_val :
      (∫ t in (-Real.pi)..Real.pi, Real.log (Real.cos (t / 2))) = -2 * Real.pi * Real.log 2 := by
    have h0 := integral_log_abs_two_mul_cos_half
    have hsplit : (∫ t in (-Real.pi)..Real.pi, Real.log |2 * Real.cos (t / 2)|) =
        ∫ t in (-Real.pi)..Real.pi, (Real.log 2 + Real.log (Real.cos (t / 2))) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ t : ℝ ∂volume, t ≠ -Real.pi ∧ t ≠ Real.pi :=
        (ae_iff.mpr (by simp [MeasureTheory.measure_singleton])).and
          (ae_iff.mpr (by simp [MeasureTheory.measure_singleton]))
      filter_upwards [hae] with t ⟨_, ht2⟩ hmem
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hmem
      have hc : 0 < Real.cos (t / 2) := hcos_pos t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht2⟩
      rw [abs_of_pos (by positivity), Real.log_mul two_ne_zero hc.ne']
    have hint_lcos : IntervalIntegrable (fun t : ℝ ↦ Real.log (Real.cos (t / 2)))
        volume (-Real.pi) Real.pi := by
      have h1 := intervalIntegrable_log_cos (a := -Real.pi / 2) (b := Real.pi / 2)
      have h2 := h1.comp_mul_left (c := (2⁻¹ : ℝ))
      convert h2 using 1
      · ext x
        dsimp [Function.comp_def]
        ring_nf
      · field_simp
      · field_simp
    rw [hsplit, intervalIntegral.integral_add intervalIntegrable_const hint_lcos,
      intervalIntegral.integral_const, smul_eq_mul] at h0
    linarith
  rw [hint_cos_val]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- Derivative of `s ↦ ∫ u : ℝ, (1 + u ^ 2) ^ (-s)` at `s = 1`. -/
theorem hasDerivAt_integral_one_add_sq_neg_rpow_one :
    HasDerivAt (fun s : ℝ ↦ ∫ u : ℝ, (1 + u ^ 2) ^ (-s)) (-Real.pi * Real.log 4) 1 := by
  let F : ℝ → ℝ → ℝ := fun s u ↦ (1 + u ^ 2) ^ (-s)
  let F' : ℝ → ℝ → ℝ := fun s u ↦ -(Real.log (1 + u ^ 2) * (1 + u ^ 2) ^ (-s))
  let bound : ℝ → ℝ := fun u ↦ 8 * (1 + u ^ 2) ^ (-(3 / 4 : ℝ))
  have h1u : ∀ u : ℝ, 0 < 1 + u ^ 2 := fun u ↦ by positivity
  have hbound_int : Integrable bound :=
    (integrable_one_add_sq_neg_rpow (by norm_num : (1 / 2 : ℝ) < 3 / 4)).const_mul 8
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s ↦
    ((continuous_const.add (continuous_id.pow 2)).rpow_const fun u ↦
      Or.inl (h1u u).ne').aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 1) volume :=
    ((((continuous_const.add (continuous_id.pow 2)).log fun u ↦ (h1u u).ne').mul
      ((continuous_const.add (continuous_id.pow 2)).rpow_const fun u ↦
        Or.inl (h1u u).ne')).neg).aestronglyMeasurable
  have hderiv_raw := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (x₀ := (1 : ℝ)) (s := Metric.ball (1 : ℝ) (1 / 8))
    (bound := bound) (Metric.ball_mem_nhds 1 (by norm_num))
    (Eventually.of_forall hF_meas)
    (by
      simpa [F, Real.rpow_neg_one] using integrable_inv_one_add_sq)
    hF'_meas
    (Eventually.of_forall fun u s hs ↦ by
      have hs' : 7 / 8 < s := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
        linarith
      have hpos : 1 ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
      have hlog_nn : 0 ≤ Real.log (1 + u ^ 2) := Real.log_nonneg hpos
      have hlog_le : Real.log (1 + u ^ 2) ≤ 8 * (1 + u ^ 2) ^ (1 / 8 : ℝ) := by
        have := Real.log_le_rpow_div (by positivity : 0 ≤ 1 + u ^ 2) (by norm_num : (0 : ℝ) < 1 / 8)
        linarith
      have hrpow_le : (1 + u ^ 2) ^ (-s) ≤ (1 + u ^ 2) ^ (-(7 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hpos (by linarith)
      rw [Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg hlog_nn (Real.rpow_nonneg (by positivity) _))]
      calc
        Real.log (1 + u ^ 2) * (1 + u ^ 2) ^ (-s)
            ≤ (8 * (1 + u ^ 2) ^ (1 / 8 : ℝ)) * (1 + u ^ 2) ^ (-(7 / 8 : ℝ)) :=
              mul_le_mul hlog_le hrpow_le (Real.rpow_nonneg (by positivity) _) (by positivity)
        _ = 8 * ((1 + u ^ 2) ^ (1 / 8 : ℝ) * (1 + u ^ 2) ^ (-(7 / 8 : ℝ))) := by ring
        _ = 8 * (1 + u ^ 2) ^ (1 / 8 + -(7 / 8) : ℝ) := by
              rw [← Real.rpow_add (by positivity)]
        _ = bound u := by norm_num [bound])
    hbound_int
    (Eventually.of_forall fun u s _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) s := (hasDerivAt_id s).neg
      have h2 := HasDerivAt.const_rpow (f := fun t : ℝ ↦ -t) (x := s) (a := 1 + u ^ 2)
        (h1u u) h1
      refine h2.congr_deriv ?_
      dsimp [F']
      ring)
  refine hderiv_raw.2.congr_deriv ?_
  have heq : (∫ u : ℝ, F' 1 u) = -∫ u : ℝ, Real.log (1 + u ^ 2) / (1 + u ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    congr 1
    ext u
    simp [F', Real.rpow_neg_one, div_eq_mul_inv]
  rw [heq, integral_univ_log_one_add_sq_div]
  ring

/-- Derivative `f'(1) = -(4π / √D) log √(a / D)`. -/
theorem hasDerivAt_kroneckerF_one {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) :
    HasDerivAt (kroneckerF Q)
      (-(4 * Real.pi / √(-Q.discrim)) * Real.log √(Q.a / (-Q.discrim))) 1 := by
  set D : ℝ := -Q.discrim
  set c₁ : ℝ := -(√D / (2 * Q.a))
  set r : ℝ := D / (4 * Q.a)
  have hr : 0 < r := div_pos hD (by positivity)
  have hrpow : HasDerivAt (fun s : ℝ ↦ r ^ (-s)) (Real.log r * (-1) * r ^ (-1 : ℝ)) 1 :=
    HasDerivAt.const_rpow (f := fun t : ℝ ↦ -t) (x := 1) (a := r) hr
      ((hasDerivAt_id (1 : ℝ)).neg)
  have hJ := hasDerivAt_integral_one_add_sq_neg_rpow_one
  have hprod := (hrpow.mul hJ).const_mul c₁
  change HasDerivAt (fun y : ℝ ↦ c₁ * (r ^ (-y) * ∫ u : ℝ, (1 + u ^ 2) ^ (-y))) _ 1 at hprod
  have heq : (fun y : ℝ ↦ c₁ * (r ^ (-y) * ∫ u : ℝ, (1 + u ^ 2) ^ (-y))) = kroneckerF Q := by
    ext s
    rw [kroneckerF_eq_mul_integral_one_add_sq ha hD s]
    ring
  rw [heq] at hprod
  refine hprod.congr_deriv ?_
  have hJ1 : (∫ u : ℝ, (1 + u ^ 2) ^ (-1 : ℝ)) = Real.pi := by
    simp_rw [Real.rpow_neg_one]
    exact integral_univ_inv_one_add_sq
  rw [hJ1, Real.rpow_neg_one]
  have hDpos : 0 < √D := Real.sqrt_pos.mpr hD
  have hsq : (√D) ^ 2 = D := Real.sq_sqrt hD.le
  have hc₁r : c₁ * r⁻¹ = -(2 / √D) := by
    dsimp [c₁, r]
    field_simp [ha.ne', hD.ne', hDpos.ne']
    nlinarith [hsq]
  have hlog : Real.log r + Real.log 4 = 2 * (-Real.log √(Q.a / D)) := by
    rw [← Real.log_mul hr.ne' (by norm_num), show r * 4 = D / Q.a by dsimp [r]; ring,
      Real.log_sqrt (div_pos ha hD).le,
      show 2 * -(Real.log (Q.a / D) / 2) = -Real.log (Q.a / D) by ring,
      ← Real.log_inv, inv_div]
  calc
    c₁ * (Real.log r * (-1) * r⁻¹ * Real.pi + r⁻¹ * (-Real.pi * Real.log 4))
        = (c₁ * r⁻¹) * (-Real.pi * (Real.log r + Real.log 4)) := by ring
    _ = -(2 / √D) * (-Real.pi * (2 * (-Real.log √(Q.a / D)))) := by rw [hc₁r, hlog]
    _ = -(4 * Real.pi / √D) * Real.log √(Q.a / D) := by ring

/-- The limit `L₂ = lim_{s → 1⁺} ζ(2s - 1) (√D / (2π) f(s) + 1) = -log √(a / D)`. -/
theorem tendsto_kronecker_L2 {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) :
    Tendsto
      (fun s : ℝ ↦ (riemannZeta (2 * s - 1)).re *
        (√(-Q.discrim) / (2 * Real.pi) * kroneckerF Q s + 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (-Real.log √(Q.a / (-Q.discrim)))) := by
  have hz : Tendsto (fun s : ℝ ↦ ((2 * s - 2 : ℝ) : ℂ) * riemannZeta (2 * s - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hmap : Tendsto (fun s : ℝ ↦ ((2 * s - 1 : ℝ) : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (Continuous.tendsto
            (by fun_prop : Continuous fun s : ℝ ↦ ((2 * s - 1 : ℝ) : ℂ)) 1)
        convert h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)) using 1
        norm_num
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
        intro heq
        have := congrArg Complex.re heq
        simp only [ofReal_re, one_re] at this
        linarith
    have hres := riemannZeta_residue_one.comp hmap
    refine hres.congr' (Eventually.of_forall fun s ↦ ?_)
    dsimp [Function.comp_def]
    congr 1
    · push_cast
      ring
    · push_cast
      rfl
  have hz_re : Tendsto (fun s : ℝ ↦ (2 * s - 2) * (riemannZeta (2 * s - 1)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hz
    refine h1.congr fun s ↦ ?_
    dsimp [Function.comp_def]
    rw [Complex.re_ofReal_mul]
  have hslope : Tendsto (fun s : ℝ ↦ (kroneckerF Q s - kroneckerF Q 1) / (s - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (-(4 * Real.pi / √(-Q.discrim)) * Real.log √(Q.a / (-Q.discrim)))) := by
    have hs1 := ((hasDerivAt_kroneckerF_one ha hD).tendsto_slope).mono_left
      (nhdsWithin_mono (1 : ℝ) (s := Set.Ioi 1) (t := {1}ᶜ) fun _ hs ↦ ne_of_gt hs)
    refine hs1.congr fun s ↦ ?_
    rw [slope_def_field]
  have hprod := (hz_re.const_mul (√(-Q.discrim) / (4 * Real.pi))).mul hslope
  have hlim : (√(-Q.discrim) / (4 * Real.pi) * 1) *
      (-(4 * Real.pi / √(-Q.discrim)) * Real.log √(Q.a / (-Q.discrim))) =
      -Real.log √(Q.a / (-Q.discrim)) := by
    have hDpos : 0 < √(-Q.discrim) := Real.sqrt_pos.mpr hD
    field_simp [hDpos.ne', Real.pi_ne_zero]
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs.ne'
  have hDpos : 0 < √(-Q.discrim) := Real.sqrt_pos.mpr hD
  have hf1 : kroneckerF Q 1 = -2 * Real.pi / √(-Q.discrim) := kroneckerF_one ha hD
  rw [hf1]
  field_simp [hs1, hDpos.ne', Real.pi_ne_zero]
  ring

end Papers.arxiv_2107_07245

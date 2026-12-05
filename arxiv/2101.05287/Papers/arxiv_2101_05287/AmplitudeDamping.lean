module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Hu, Kade Head-Marsden, David A.
   Mazziotti, Prineha Narang, Sabre Kais, "A general quantum algorithm for open quantum dynamics
   demonstrated with the Fenna-Matthews-Olson complex", arXiv:2101.05287,
   https://arxiv.org/abs/2101.05287, DOI: https://doi.org/10.22331/q-2022-05-30-726. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2101_05287.KrausLindblad
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Zero-Temperature and Finite-Temperature Amplitude Damping Channels

Formalizes the amplitude-damping examples in `arXiv:2101.05287`:

* Main Text Eq. (2) (`main.tex:85-90`) and SI Eq. (S7) (`main.tex:295-308`): the zero-temperature
  amplitude damping channel (both its exact time-dependent Kraus representation and its iterative
  single-step Kraus representation), exact `S`-step formulas for all four density-matrix entries,
  verification that the exact channel solves the Lindblad master equation, and proof that all four
  iterated entries converge to the exact solution as `S → ∞`.
* SI Section S2 (Eqs. S8–S13, `main.tex:313-378`): the finite-temperature amplitude damping
  channel:
  - Naive time-dependent Kraus operators (Eq. S8): trace-preserving, ground-state population
    `ρ_{00}(t) = (1 - e^{-γ₁ t}) ρ_{11}(0) + e^{-γ₂ t} ρ_{00}(0)` (Eq. S9), converging to
    `ρ_{11}(0)` as `t → ∞`.
  - Textbook Lindblad solution (Eq. S10): exact ODE solution with ground-state population
    `e^{-(γ₁+γ₂)t} ρ_{00}(0) + (γ₁/(γ₁+γ₂))(1 - e^{-(γ₁+γ₂)t})`, converging to `γ₁/(γ₁+γ₂)`,
    proving the naive time-dependent ansatz fails whenever `ρ_{11}(0) ≠ γ₁/(γ₁+γ₂)`.
  - Iterative single-step Kraus operators (Eq. S11): trace-preserving, exact `S`-step geometric
    sum and closed form (Eq. S12), and proof that all four entries converge to the exact Lindblad
    solution as `S → ∞` (Eq. S13).
-/

public section

namespace Papers.arxiv_2101_05287

open Matrix Finset Filter Topology Cslib.Quantum
open scoped ComplexOrder

section RealLimitHelpers

/-- Exponential limit `(1 - a / S)^S → exp (-a)` as `S → ∞` (used in Eq. 2 & Eq. S13). -/
private lemma tendsto_one_sub_div_pow_exp (a : ℝ) :
    Tendsto (fun S : ℕ => (1 - a / (S : ℝ)) ^ S) atTop (𝓝 (Real.exp (-a))) := by
  have hlog_deriv : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 := h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa using h2
  have hslope : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope.1 hlog_deriv)
    refine h.congr fun x => ?_
    simp [slope_def_field, Real.log_one]
  have hlog_lim : Tendsto (fun S : ℕ => (S : ℝ) * Real.log (1 - a / (S : ℝ))) atTop (𝓝 (-a)) := by
    by_cases ha : a = 0
    · subst ha
      simp
    · have hseq : Tendsto (fun S : ℕ => -a / (S : ℝ)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hinv : Tendsto (fun S : ℕ => ((S : ℝ))⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          simpa only [div_eq_mul_inv, mul_zero] using
            (tendsto_const_nhds (x := -a)).mul hinv
        · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
          have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          exact Set.mem_compl_singleton_iff.2 (div_ne_zero (neg_ne_zero.2 ha) hS0)
      have hcomp := (hslope.comp hseq).const_mul (-a)
      have hev : (fun S : ℕ => (S : ℝ) * Real.log (1 - a / (S : ℝ))) =ᶠ[atTop]
          fun S : ℕ => -a * (Real.log (1 + -a / (S : ℝ)) / (-a / (S : ℝ))) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with S hS
        have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        rw [show 1 + -a / (S : ℝ) = 1 - a / (S : ℝ) by ring]
        field_simp [ha, hS0]
      rw [tendsto_congr' hev]
      simpa only [Function.comp_def, mul_one] using hcomp
  have hexp : Tendsto (fun S : ℕ => Real.exp ((S : ℝ) * Real.log (1 - a / (S : ℝ))))
      atTop (𝓝 (Real.exp (-a))) :=
    (Real.continuous_exp.tendsto (-a)).comp hlog_lim
  have hev : (fun S : ℕ => (1 - a / (S : ℝ)) ^ S) =ᶠ[atTop]
      fun S : ℕ => Real.exp ((S : ℝ) * Real.log (1 - a / (S : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |a| + 1)] with S hS
    have hpos : 0 < 1 - a / (S : ℝ) := by
      have hSpos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
      have hlt : |a| < (S : ℝ) := by
        have hceil : |a| ≤ (Nat.ceil |a| : ℝ) := Nat.le_ceil _
        have hnat : (Nat.ceil |a| : ℝ) + 1 ≤ S := by exact_mod_cast hS
        linarith
      have ha_lt : a < (S : ℝ) := (le_abs_self a).trans_lt hlt
      rw [sub_pos, div_lt_one hSpos]
      exact ha_lt
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  exact hexp.congr' hev.symm

/-- Half-rate square-root limit `(√(1 - a / S))^S → exp (-a / 2)` as `S → ∞`. -/
private lemma tendsto_sqrt_one_sub_div_pow_exp (a : ℝ) :
    Tendsto (fun S : ℕ => (Real.sqrt (1 - a / (S : ℝ))) ^ S) atTop (𝓝 (Real.exp (-(a / 2)))) := by
  have hlim := (tendsto_one_sub_div_pow_exp a).sqrt
  have heq_rhs : Real.sqrt (Real.exp (-a)) = Real.exp (-(a / 2)) := by
    rw [← Real.exp_half, show (-a) / 2 = -(a / 2) by ring]
  rw [heq_rhs] at hlim
  have hev : (fun S : ℕ => (Real.sqrt (1 - a / (S : ℝ))) ^ S) =ᶠ[atTop]
      fun S : ℕ => Real.sqrt ((1 - a / (S : ℝ)) ^ S) := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |a| + 1)] with S hS
    have hnonneg : 0 ≤ 1 - a / (S : ℝ) := by
      have hSpos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
      have hlt : |a| < (S : ℝ) := by
        have hceil : |a| ≤ (Nat.ceil |a| : ℝ) := Nat.le_ceil _
        have hnat : (Nat.ceil |a| : ℝ) + 1 ≤ S := by exact_mod_cast hS
        linarith
      have ha_le : a ≤ (S : ℝ) := (le_abs_self a).trans hlt.le
      rw [sub_nonneg, div_le_one hSpos]
      exact ha_le
    have hpow : ∀ n : ℕ, (Real.sqrt (1 - a / (S : ℝ))) ^ n =
        Real.sqrt ((1 - a / (S : ℝ)) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hnonneg n)]
    exact hpow S
  exact hlim.congr' hev.symm

end RealLimitHelpers

section ZeroTempAmplitudeDamping

/-- Lowering Lindblad jump operator `L = |0⟩⟨1|` for zero-temperature amplitude damping. -/
def ampDampJump : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Exact time-dependent Kraus operators for the amplitude damping channel
(Eq. S7, `main.tex:299-307`). -/
noncomputable def ampDampExactKraus (γ t : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 1 then ((Real.sqrt (Real.exp (-γ * t)) : ℝ) : ℂ)
      else 0
  | ⟨1, _⟩ => Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then ((Real.sqrt (1 - Real.exp (-γ * t)) : ℝ) : ℂ) else 0

/-- Exact time-dependent amplitude damping Kraus operators are trace-preserving for `γ ≥ 0, t ≥ 0`
(Eq. S7). -/
theorem ampDampExactKraus_isTracePreserving {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    IsTracePreservingKraus (ampDampExactKraus γ t) := by
  have hexp_le : Real.exp (-(γ * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hexp_nonneg : 0 ≤ Real.exp (-(γ * t)) := Real.exp_nonneg _
  rw [isTracePreservingKraus_iff, Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ampDampExactKraus, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.star_def] <;>
    simp [neg_mul, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hexp_nonneg,
      Real.mul_self_sqrt (sub_nonneg.2 hexp_le)]

/-- Closed-form matrix entries of the exact time-dependent amplitude damping channel (Eq. S7). -/
theorem ampDampExact_entries {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    krausMap (ampDampExactKraus γ t) ρ 0 0 =
      ρ 0 0 + ((1 - Real.exp (-γ * t) : ℝ) : ℂ) * ρ 1 1 ∧
    krausMap (ampDampExactKraus γ t) ρ 1 1 =
      ((Real.exp (-γ * t) : ℝ) : ℂ) * ρ 1 1 ∧
    krausMap (ampDampExactKraus γ t) ρ 0 1 =
      ((Real.exp (-γ * t / 2) : ℝ) : ℂ) * ρ 0 1 ∧
    krausMap (ampDampExactKraus γ t) ρ 1 0 =
      ((Real.exp (-γ * t / 2) : ℝ) : ℂ) * ρ 1 0 := by
  have hexp_le : Real.exp (-γ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hexp_nonneg : 0 ≤ Real.exp (-γ * t) := Real.exp_nonneg _
  have hsqrt_exp : Real.sqrt (Real.exp (-γ * t)) = Real.exp (-γ * t / 2) :=
    (Real.exp_half (-γ * t)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [krausMap_eq_sum, Fin.sum_univ_two, ampDampExactKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, map_one, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add, one_mul,
      mul_one]
    rw [mul_assoc, mul_comm (ρ 1 1), ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.2 hexp_le)]
  · simp only [krausMap_eq_sum, Fin.sum_univ_two, ampDampExactKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add]
    rw [mul_assoc, mul_comm (ρ 1 1), ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hexp_nonneg]
  · simp only [krausMap_eq_sum, Fin.sum_univ_two, ampDampExactKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, Complex.conj_ofReal, hsqrt_exp]
    ring
  · simp only [krausMap_eq_sum, Fin.sum_univ_two, ampDampExactKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, map_one, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      hsqrt_exp]

/-- Closed-form amplitude damping evolution `ρ(t)` solving the amplitude-damping Lindblad ODE
for all `t ∈ ℝ`. -/
noncomputable def ampDampSolution (γ t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then ρ 0 0 + ((1 - Real.exp (-γ * t) : ℝ) : ℂ) * ρ 1 1
    else if i = 1 ∧ j = 1 then ((Real.exp (-γ * t) : ℝ) : ℂ) * ρ 1 1
    else if i = 0 ∧ j = 1 then ((Real.exp (-γ * t / 2) : ℝ) : ℂ) * ρ 0 1
    else ((Real.exp (-γ * t / 2) : ℝ) : ℂ) * ρ 1 0

/-- For `γ ≥ 0, t ≥ 0`, `ampDampSolution` coincides with the exact Kraus map of Eq. (S7). -/
theorem ampDampSolution_eq_exactKraus {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ampDampSolution γ t ρ = krausMap (ampDampExactKraus γ t) ρ := by
  obtain ⟨h00, h11, h01, h10⟩ := ampDampExact_entries hγ ht ρ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ampDampSolution, h00, h11, h01, h10]

/-- `ampDampSolution` satisfies the amplitude-damping Lindblad master equation entrywise for all
`t ∈ ℝ`. -/
theorem hasDerivAt_ampDampSolution (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (i j : Fin 2) :
    HasDerivAt (fun u : ℝ => ampDampSolution γ u ρ i j)
      (lindbladDissipator (fun _ : Unit => γ) (fun _ => ampDampJump) (ampDampSolution γ t ρ) i j)
      t := by
  have hd_exp : HasDerivAt (fun u : ℝ => ((Real.exp (-γ * u) : ℝ) : ℂ))
      ((-γ : ℂ) * ((Real.exp (-γ * t) : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun u : ℝ => -γ * u) (-γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-γ * u)) (Real.exp (-γ * t) * (-γ)) t :=
      h1.exp
    have h3 := (Complex.ofRealCLM.hasFDerivAt (x := Real.exp (-γ * t))).comp_hasDerivAt t h2
    refine h3.congr_deriv ?_
    change ((Real.exp (-γ * t) * -γ : ℝ) : ℂ) = _
    push_cast
    ring
  have hd_half : HasDerivAt (fun u : ℝ => ((Real.exp (-γ * u / 2) : ℝ) : ℂ))
      (((-γ / 2 : ℝ) : ℂ) * ((Real.exp (-γ * t / 2) : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun u : ℝ => -γ * u / 2) (-γ / 2) t := by
      have := ((hasDerivAt_id t).const_mul (-γ)).div_const 2
      simpa using this
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-γ * u / 2))
        (Real.exp (-γ * t / 2) * (-γ / 2)) t := h1.exp
    have h3 := (Complex.ofRealCLM.hasFDerivAt (x := Real.exp (-γ * t / 2))).comp_hasDerivAt t h2
    refine h3.congr_deriv ?_
    change ((Real.exp (-γ * t / 2) * (-γ / 2) : ℝ) : ℂ) = _
    push_cast
    ring
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hfun : (fun u : ℝ => ampDampSolution γ u ρ 0 0) =
        fun u : ℝ => ρ 0 0 + (1 - ((Real.exp (-γ * u) : ℝ) : ℂ)) * ρ 1 1 := by
      funext u; simp [ampDampSolution]
    rw [hfun]
    have h := (hasDerivAt_const t (ρ 0 0)).add
      (((hasDerivAt_const t (1 : ℂ)).sub hd_exp).mul_const (ρ 1 1))
    convert h using 1
    simp only [lindbladDissipator_eq_sum, anticommutator_eq_add, ampDampJump, ampDampSolution,
      Fintype.sum_unique, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      smul_eq_mul]
    simp
    ring
  · have hfun : (fun u : ℝ => ampDampSolution γ u ρ 0 1) =
        fun u : ℝ => ((Real.exp (-γ * u / 2) : ℝ) : ℂ) * ρ 0 1 := by
      funext u; simp [ampDampSolution]
    rw [hfun]
    have h := hd_half.mul_const (ρ 0 1)
    convert h using 1
    simp only [lindbladDissipator_eq_sum, anticommutator_eq_add, ampDampJump, ampDampSolution,
      Fintype.sum_unique, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      smul_eq_mul]
    simp
    ring
  · have hfun : (fun u : ℝ => ampDampSolution γ u ρ 1 0) =
        fun u : ℝ => ((Real.exp (-γ * u / 2) : ℝ) : ℂ) * ρ 1 0 := by
      funext u; simp [ampDampSolution]
    rw [hfun]
    have h := hd_half.mul_const (ρ 1 0)
    convert h using 1
    simp only [lindbladDissipator_eq_sum, anticommutator_eq_add, ampDampJump, ampDampSolution,
      Fintype.sum_unique, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      smul_eq_mul]
    simp
    ring
  · have hfun : (fun u : ℝ => ampDampSolution γ u ρ 1 1) =
        fun u : ℝ => ((Real.exp (-γ * u) : ℝ) : ℂ) * ρ 1 1 := by
      funext u; simp [ampDampSolution]
    rw [hfun]
    have h := hd_exp.mul_const (ρ 1 1)
    convert h using 1
    simp only [lindbladDissipator_eq_sum, anticommutator_eq_add, ampDampJump, ampDampSolution,
      Fintype.sum_unique, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      smul_eq_mul]
    simp
    ring

/-- Single-step iterative Kraus operators for zero-temperature amplitude damping with transition
probability `p` (Main Text `main.tex:85`). -/
noncomputable def ampDampStepKraus (p : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 1 then ((Real.sqrt (1 - p) : ℝ) : ℂ)
      else 0
  | ⟨1, _⟩ => Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then ((Real.sqrt p : ℝ) : ℂ) else 0

/-- Single-step amplitude damping Kraus operators are trace-preserving for `p ∈ [0, 1]`. -/
theorem ampDampStepKraus_isTracePreserving {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsTracePreservingKraus (ampDampStepKraus p) := by
  rw [isTracePreservingKraus_iff, Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ampDampStepKraus, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.star_def] <;>
    simp [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0,
      Real.mul_self_sqrt (sub_nonneg.2 hp1)]

/-- Single-step entry formulas for the iterative amplitude damping channel. -/
private lemma krausMap_ampDampStep_entries {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    krausMap (ampDampStepKraus p) ρ 0 0 = ρ 0 0 + (p : ℂ) * ρ 1 1 ∧
    krausMap (ampDampStepKraus p) ρ 1 1 = ((1 - p : ℝ) : ℂ) * ρ 1 1 ∧
    krausMap (ampDampStepKraus p) ρ 0 1 = ((Real.sqrt (1 - p) : ℝ) : ℂ) * ρ 0 1 ∧
    krausMap (ampDampStepKraus p) ρ 1 0 = ((Real.sqrt (1 - p) : ℝ) : ℂ) * ρ 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [krausMap_eq_sum, Fin.sum_univ_two, ampDampStepKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, map_one, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add, one_mul,
      mul_one]
    rw [mul_assoc, mul_comm (ρ 1 1), ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  · simp only [krausMap_eq_sum, Fin.sum_univ_two, ampDampStepKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add]
    rw [mul_assoc, mul_comm (ρ 1 1), ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.2 hp1)]
  · simp only [krausMap_eq_sum, Fin.sum_univ_two, ampDampStepKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, Complex.conj_ofReal, zero_mul, add_zero, zero_add, one_mul, mul_comm]
  · simp only [krausMap_eq_sum, Fin.sum_univ_two, ampDampStepKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, map_one, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add, mul_one]

/-- Exact `S`-step formulas for all four entries of the iterated amplitude damping channel
(Main Text Eq. 2 & prose, `main.tex:86-90`). -/
theorem iterKraus_ampDampStep_entries {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : ℕ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    iterKraus (ampDampStepKraus p) S ρ 1 1 = (((1 - p) ^ S : ℝ) : ℂ) * ρ 1 1 ∧
    iterKraus (ampDampStepKraus p) S ρ 0 0 =
      ρ 0 0 + ((1 - (1 - p) ^ S : ℝ) : ℂ) * ρ 1 1 ∧
    iterKraus (ampDampStepKraus p) S ρ 0 1 =
      (((Real.sqrt (1 - p)) ^ S : ℝ) : ℂ) * ρ 0 1 ∧
    iterKraus (ampDampStepKraus p) S ρ 1 0 =
      (((Real.sqrt (1 - p)) ^ S : ℝ) : ℂ) * ρ 1 0 := by
  induction S with
  | zero =>
    simp [iterKraus_zero]
  | succ S ih =>
    obtain ⟨h11, h00, h01, h10⟩ := ih
    obtain ⟨s00, s11, s01, s10⟩ :=
      krausMap_ampDampStep_entries hp0 hp1 (iterKraus (ampDampStepKraus p) S ρ)
    rw [iterKraus_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [s11, h11, ← mul_assoc, ← Complex.ofReal_mul, pow_succ']
    · rw [s00, h00, h11]
      push_cast
      ring
    · rw [s01, h01, ← mul_assoc, ← Complex.ofReal_mul, pow_succ']
    · rw [s10, h10, ← mul_assoc, ← Complex.ofReal_mul, pow_succ']

/-- Continuum limit of Eq. (2) (`main.tex:87-90`): with `p = γ t / S`, all four entries of
`iterKraus (ampDampStepKraus (γ * (t / S))) S ρ` converge to `ampDampSolution γ t ρ`
(= Eq. S7) as `S → ∞`. -/
theorem tendsto_iterKraus_ampDampStep {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    Tendsto (fun S : ℕ => iterKraus (ampDampStepKraus (γ * (t / S))) S ρ i j)
      atTop (𝓝 (ampDampSolution γ t ρ i j)) := by
  set N0 : ℕ := Nat.ceil (γ * t) + 1
  have hmem : ∀ S : ℕ, N0 ≤ S → 0 ≤ γ * (t / S) ∧ γ * (t / S) ≤ 1 := by
    intro S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc', div_le_one hSpos]
    have hceil : γ * t ≤ (Nat.ceil (γ * t) : ℝ) := Nat.le_ceil _
    have hnat : (Nat.ceil (γ * t) : ℝ) ≤ S := by exact_mod_cast (by omega : Nat.ceil (γ * t) ≤ S)
    linarith
  have h1 : Tendsto (fun S : ℕ => (((1 - γ * (t / S)) ^ S : ℝ) : ℂ))
      atTop (𝓝 ((Real.exp (-γ * t) : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_one_sub_div_pow_exp (γ * t))
    rw [← neg_mul] at h
    refine h.congr fun S => ?_
    simp [mul_div_assoc']
  have h2 : Tendsto (fun S : ℕ => (((Real.sqrt (1 - γ * (t / S))) ^ S : ℝ) : ℂ))
      atTop (𝓝 ((Real.exp (-γ * t / 2) : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_sqrt_one_sub_div_pow_exp (γ * t))
    have heq : -(γ * t / 2) = -γ * t / 2 := by ring
    rw [heq] at h
    refine h.congr fun S => ?_
    simp [mul_div_assoc']
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hev : (fun S : ℕ => iterKraus (ampDampStepKraus (γ * (t / S))) S ρ 0 0) =ᶠ[atTop]
        fun S : ℕ => ρ 0 0 + (1 - (((1 - γ * (t / S)) ^ S : ℝ) : ℂ)) * ρ 1 1 := by
      filter_upwards [Filter.eventually_ge_atTop N0] with S hS
      obtain ⟨hp0, hp1⟩ := hmem S hS
      have h00 := (iterKraus_ampDampStep_entries hp0 hp1 S ρ).2.1
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using h00
    rw [tendsto_congr' hev]
    have hlim := (tendsto_const_nhds (x := ρ 0 0)).add
      (((tendsto_const_nhds (x := (1 : ℂ))).sub h1).mul (tendsto_const_nhds (x := ρ 1 1)))
    simpa [ampDampSolution] using hlim
  · have hev : (fun S : ℕ => iterKraus (ampDampStepKraus (γ * (t / S))) S ρ 0 1) =ᶠ[atTop]
        fun S : ℕ => (((Real.sqrt (1 - γ * (t / S))) ^ S : ℝ) : ℂ) * ρ 0 1 := by
      filter_upwards [Filter.eventually_ge_atTop N0] with S hS
      obtain ⟨hp0, hp1⟩ := hmem S hS
      exact (iterKraus_ampDampStep_entries hp0 hp1 S ρ).2.2.1
    rw [tendsto_congr' hev]
    simpa [ampDampSolution] using h2.mul tendsto_const_nhds
  · have hev : (fun S : ℕ => iterKraus (ampDampStepKraus (γ * (t / S))) S ρ 1 0) =ᶠ[atTop]
        fun S : ℕ => (((Real.sqrt (1 - γ * (t / S))) ^ S : ℝ) : ℂ) * ρ 1 0 := by
      filter_upwards [Filter.eventually_ge_atTop N0] with S hS
      obtain ⟨hp0, hp1⟩ := hmem S hS
      exact (iterKraus_ampDampStep_entries hp0 hp1 S ρ).2.2.2
    rw [tendsto_congr' hev]
    simpa [ampDampSolution] using h2.mul tendsto_const_nhds
  · have hev : (fun S : ℕ => iterKraus (ampDampStepKraus (γ * (t / S))) S ρ 1 1) =ᶠ[atTop]
        fun S : ℕ => (((1 - γ * (t / S)) ^ S : ℝ) : ℂ) * ρ 1 1 := by
      filter_upwards [Filter.eventually_ge_atTop N0] with S hS
      obtain ⟨hp0, hp1⟩ := hmem S hS
      exact (iterKraus_ampDampStep_entries hp0 hp1 S ρ).1
    rw [tendsto_congr' hev]
    simpa [ampDampSolution] using h1.mul tendsto_const_nhds

end ZeroTempAmplitudeDamping

section FiniteTempAmplitudeDamping

/-- Naive time-dependent Kraus operators for finite-temperature amplitude damping
(SI Section S2, Eq. S8, `main.tex:317-326`). -/
noncomputable def finiteTempNaiveKraus (γ₁ γ₂ t : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then ((Real.sqrt (Real.exp (-γ₂ * t)) : ℝ) : ℂ)
      else if i = 1 ∧ j = 1 then ((Real.sqrt (Real.exp (-γ₁ * t)) : ℝ) : ℂ)
      else 0
  | ⟨1, _⟩ => Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then ((Real.sqrt (1 - Real.exp (-γ₁ * t)) : ℝ) : ℂ) else 0
  | ⟨2, _⟩ => Matrix.of fun i j =>
      if i = 1 ∧ j = 0 then ((Real.sqrt (1 - Real.exp (-γ₂ * t)) : ℝ) : ℂ) else 0

/-- Even the naive time-dependent Kraus operators are trace-preserving for `γ₁, γ₂, t ≥ 0`. -/
theorem finiteTempNaiveKraus_isTracePreserving {γ₁ γ₂ t : ℝ} (h1 : 0 ≤ γ₁) (h2 : 0 ≤ γ₂)
    (ht : 0 ≤ t) : IsTracePreservingKraus (finiteTempNaiveKraus γ₁ γ₂ t) := by
  have he1 : Real.exp (-(γ₁ * t)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  have he2 : Real.exp (-(γ₂ * t)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  rw [isTracePreservingKraus_iff, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [finiteTempNaiveKraus, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.star_def] <;>
    simp [neg_mul, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Real.exp_nonneg _), Real.mul_self_sqrt (sub_nonneg.2 he1),
      Real.mul_self_sqrt (sub_nonneg.2 he2)]

/-- Ground-state population under the naive time-dependent Kraus channel
(SI Section S2, Eq. S9, `main.tex:331`). -/
theorem finiteTempNaive_ground_pop {γ₁ γ₂ t : ℝ} (h1 : 0 ≤ γ₁) (ht : 0 ≤ t)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    krausMap (finiteTempNaiveKraus γ₁ γ₂ t) ρ 0 0 =
      ((1 - Real.exp (-γ₁ * t) : ℝ) : ℂ) * ρ 1 1 +
        ((Real.exp (-γ₂ * t) : ℝ) : ℂ) * ρ 0 0 := by
  have he1 : Real.exp (-γ₁ * t) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  simp only [krausMap_eq_sum, Fin.sum_univ_three, finiteTempNaiveKraus, Matrix.add_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
    Complex.star_def]
  simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
    map_zero, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add]
  have hA : ((Real.sqrt (Real.exp (-γ₂ * t)) : ℝ) : ℂ) * ρ 0 0 *
      ((Real.sqrt (Real.exp (-γ₂ * t)) : ℝ) : ℂ) =
      ((Real.exp (-γ₂ * t) : ℝ) : ℂ) * ρ 0 0 := by
    rw [mul_assoc, mul_comm (ρ 0 0), ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Real.exp_nonneg _)]
  have hB : ((Real.sqrt (1 - Real.exp (-γ₁ * t)) : ℝ) : ℂ) * ρ 1 1 *
      ((Real.sqrt (1 - Real.exp (-γ₁ * t)) : ℝ) : ℂ) =
      ((1 - Real.exp (-γ₁ * t) : ℝ) : ℂ) * ρ 1 1 := by
    rw [mul_assoc, mul_comm (ρ 1 1), ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.2 he1)]
  rw [hA, hB, add_comm]

/-- Asymptotic ground-state population of the naive channel is `ρ_{11}(0)` (`main.tex:333`). -/
theorem tendsto_finiteTempNaive_ground_pop {γ₁ γ₂ : ℝ} (h1 : 0 < γ₁) (h2 : 0 < γ₂)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Tendsto (fun t : ℝ => krausMap (finiteTempNaiveKraus γ₁ γ₂ t) ρ 0 0)
      atTop (𝓝 (ρ 1 1)) := by
  have hev : (fun t : ℝ => krausMap (finiteTempNaiveKraus γ₁ γ₂ t) ρ 0 0) =ᶠ[atTop]
      fun t : ℝ => (1 - ((Real.exp (-γ₁ * t) : ℝ) : ℂ)) * ρ 1 1 +
        ((Real.exp (-γ₂ * t) : ℝ) : ℂ) * ρ 0 0 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [Complex.ofReal_sub] using finiteTempNaive_ground_pop h1.le ht ρ
  rw [tendsto_congr' hev]
  have hlim1 : Tendsto (fun t : ℝ => ((Real.exp (-γ₁ * t) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 h1) tendsto_id))
    simpa only [Function.comp_def, id_eq, Complex.ofReal_zero] using h
  have hlim2 : Tendsto (fun t : ℝ => ((Real.exp (-γ₂ * t) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 h2) tendsto_id))
    simpa only [Function.comp_def, id_eq, Complex.ofReal_zero] using h
  have hcomb := (((tendsto_const_nhds (x := (1 : ℂ))).sub hlim1).mul
    (tendsto_const_nhds (x := ρ 1 1))).add (hlim2.mul (tendsto_const_nhds (x := ρ 0 0)))
  simpa using hcomb

/-- Jump operators `L₁ = |0⟩⟨1|` and `L₂ = |1⟩⟨0|` of the finite-temperature amplitude damping
Lindblad equation. -/
def finiteTempJumps : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- Textbook continuous-time Lindblad solution for the finite-temperature amplitude damping
channel (SI Eq. S10, `\label{eq:S3}`, `main.tex:341`). -/
noncomputable def finiteTempExact (γ₁ γ₂ t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then
      ((Real.exp (-(γ₁ + γ₂) * t) : ℝ) : ℂ) * ρ 0 0 +
        (((γ₁ / (γ₁ + γ₂)) * (1 - Real.exp (-(γ₁ + γ₂) * t)) : ℝ) : ℂ) * (ρ 0 0 + ρ 1 1)
    else if i = 1 ∧ j = 1 then
      ((Real.exp (-(γ₁ + γ₂) * t) : ℝ) : ℂ) * ρ 1 1 +
        (((γ₂ / (γ₁ + γ₂)) * (1 - Real.exp (-(γ₁ + γ₂) * t)) : ℝ) : ℂ) * (ρ 0 0 + ρ 1 1)
    else if i = 0 ∧ j = 1 then
      ((Real.exp (-(γ₁ + γ₂) * t / 2) : ℝ) : ℂ) * ρ 0 1
    else
      ((Real.exp (-(γ₁ + γ₂) * t / 2) : ℝ) : ℂ) * ρ 1 0

/-- For unit-trace `ρ`, the `(0, 0)` entry of `finiteTempExact` matches Eq. (S10)
(`main.tex:341`) verbatim. -/
theorem finiteTempExact_ground_pop {γ₁ γ₂ t : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.trace = 1) :
    finiteTempExact γ₁ γ₂ t ρ 0 0 =
      ((Real.exp (-(γ₁ + γ₂) * t) : ℝ) : ℂ) * ρ 0 0 +
        (((γ₁ / (γ₁ + γ₂)) * (1 - Real.exp (-(γ₁ + γ₂) * t)) : ℝ) : ℂ) := by
  have htr : ρ 0 0 + ρ 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hρ
  simp [finiteTempExact, htr]

/-- `finiteTempExact` is an exact entrywise solution to the finite-temperature Lindblad master
equation for all `t ∈ ℝ` whenever `γ₁ + γ₂ ≠ 0`. -/
theorem hasDerivAt_finiteTempExact {γ₁ γ₂ : ℝ} (hsum : γ₁ + γ₂ ≠ 0)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u : ℝ => finiteTempExact γ₁ γ₂ u ρ i j)
      (lindbladDissipator ![γ₁, γ₂] finiteTempJumps (finiteTempExact γ₁ γ₂ t ρ) i j) t := by
  have hsumC : ((γ₁ : ℂ) + (γ₂ : ℂ)) ≠ 0 := by exact_mod_cast hsum
  have hd_exp : HasDerivAt (fun u : ℝ => ((Real.exp (-(γ₁ + γ₂) * u) : ℝ) : ℂ))
      (((-(γ₁ + γ₂) : ℝ) : ℂ) * ((Real.exp (-(γ₁ + γ₂) * t) : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun u : ℝ => -(γ₁ + γ₂) * u) (-(γ₁ + γ₂)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(γ₁ + γ₂))
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(γ₁ + γ₂) * u))
        (Real.exp (-(γ₁ + γ₂) * t) * (-(γ₁ + γ₂))) t := h1.exp
    have h3 := (Complex.ofRealCLM.hasFDerivAt
      (x := Real.exp (-(γ₁ + γ₂) * t))).comp_hasDerivAt t h2
    refine h3.congr_deriv ?_
    change ((Real.exp (-(γ₁ + γ₂) * t) * -(γ₁ + γ₂) : ℝ) : ℂ) = _
    push_cast
    ring
  have hd_half : HasDerivAt (fun u : ℝ => ((Real.exp (-(γ₁ + γ₂) * u / 2) : ℝ) : ℂ))
      (((-(γ₁ + γ₂) / 2 : ℝ) : ℂ) * ((Real.exp (-(γ₁ + γ₂) * t / 2) : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun u : ℝ => -(γ₁ + γ₂) * u / 2) (-(γ₁ + γ₂) / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(γ₁ + γ₂))).div_const 2
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(γ₁ + γ₂) * u / 2))
        (Real.exp (-(γ₁ + γ₂) * t / 2) * (-(γ₁ + γ₂) / 2)) t := h1.exp
    have h3 := (Complex.ofRealCLM.hasFDerivAt
      (x := Real.exp (-(γ₁ + γ₂) * t / 2))).comp_hasDerivAt t h2
    refine h3.congr_deriv ?_
    change ((Real.exp (-(γ₁ + γ₂) * t / 2) * (-(γ₁ + γ₂) / 2) : ℝ) : ℂ) = _
    push_cast
    ring
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hfun : (fun u : ℝ => finiteTempExact γ₁ γ₂ u ρ 0 0) =
        fun u : ℝ => ((Real.exp (-(γ₁ + γ₂) * u) : ℝ) : ℂ) * ρ 0 0 +
          (((γ₁ / (γ₁ + γ₂) : ℝ) : ℂ) * (1 - ((Real.exp (-(γ₁ + γ₂) * u) : ℝ) : ℂ))) *
            (ρ 0 0 + ρ 1 1) := by
      funext u; simp [finiteTempExact]
    rw [hfun]
    have h := (hd_exp.mul_const (ρ 0 0)).add
      ((((hasDerivAt_const t (1 : ℂ)).sub hd_exp).const_mul ((γ₁ / (γ₁ + γ₂) : ℝ) : ℂ)).mul_const
        (ρ 0 0 + ρ 1 1))
    convert h using 1
    simp only [lindbladDissipator_eq_sum, anticommutator_eq_add, finiteTempJumps, finiteTempExact,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    simp
    field_simp [hsumC]
    ring
  · have hfun : (fun u : ℝ => finiteTempExact γ₁ γ₂ u ρ 0 1) =
        fun u : ℝ => ((Real.exp (-(γ₁ + γ₂) * u / 2) : ℝ) : ℂ) * ρ 0 1 := by
      funext u; simp [finiteTempExact]
    rw [hfun]
    have h := hd_half.mul_const (ρ 0 1)
    convert h using 1
    simp only [lindbladDissipator_eq_sum, anticommutator_eq_add, finiteTempJumps, finiteTempExact,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    simp
    ring
  · have hfun : (fun u : ℝ => finiteTempExact γ₁ γ₂ u ρ 1 0) =
        fun u : ℝ => ((Real.exp (-(γ₁ + γ₂) * u / 2) : ℝ) : ℂ) * ρ 1 0 := by
      funext u; simp [finiteTempExact]
    rw [hfun]
    have h := hd_half.mul_const (ρ 1 0)
    convert h using 1
    simp only [lindbladDissipator_eq_sum, anticommutator_eq_add, finiteTempJumps, finiteTempExact,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    simp
    ring
  · have hfun : (fun u : ℝ => finiteTempExact γ₁ γ₂ u ρ 1 1) =
        fun u : ℝ => ((Real.exp (-(γ₁ + γ₂) * u) : ℝ) : ℂ) * ρ 1 1 +
          (((γ₂ / (γ₁ + γ₂) : ℝ) : ℂ) * (1 - ((Real.exp (-(γ₁ + γ₂) * u) : ℝ) : ℂ))) *
            (ρ 0 0 + ρ 1 1) := by
      funext u; simp [finiteTempExact]
    rw [hfun]
    have h := (hd_exp.mul_const (ρ 1 1)).add
      ((((hasDerivAt_const t (1 : ℂ)).sub hd_exp).const_mul ((γ₂ / (γ₁ + γ₂) : ℝ) : ℂ)).mul_const
        (ρ 0 0 + ρ 1 1))
    convert h using 1
    simp only [lindbladDissipator_eq_sum, anticommutator_eq_add, finiteTempJumps, finiteTempExact,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    simp
    field_simp [hsumC]
    ring

/-- Thermal steady-state limit of the textbook solution: `ρ_{00}(∞) = γ₁ / (γ₁ + γ₂)`
(Eq. S10, `main.tex:343`). -/
theorem tendsto_finiteTempExact_ground_pop {γ₁ γ₂ : ℝ} (hsum : 0 < γ₁ + γ₂)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.trace = 1) :
    Tendsto (fun t : ℝ => finiteTempExact γ₁ γ₂ t ρ 0 0)
      atTop (𝓝 (((γ₁ / (γ₁ + γ₂) : ℝ) : ℂ))) := by
  have heq : (fun t : ℝ => finiteTempExact γ₁ γ₂ t ρ 0 0) =
      fun t : ℝ => ((Real.exp (-(γ₁ + γ₂) * t) : ℝ) : ℂ) * ρ 0 0 +
        ((γ₁ / (γ₁ + γ₂) : ℝ) : ℂ) * (1 - ((Real.exp (-(γ₁ + γ₂) * t) : ℝ) : ℂ)) := by
    funext t
    rw [finiteTempExact_ground_pop hρ]
    push_cast
    ring
  rw [heq]
  have hlim : Tendsto (fun t : ℝ => ((Real.exp (-(γ₁ + γ₂) * t) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hsum) tendsto_id))
    simpa only [Function.comp_def, id_eq, Complex.ofReal_zero] using h
  have hcomb := (hlim.mul (tendsto_const_nhds (x := ρ 0 0))).add
    ((tendsto_const_nhds (x := ((γ₁ / (γ₁ + γ₂) : ℝ) : ℂ))).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).sub hlim))
  simpa using hcomb

/-- Failure of naive time-dependent Kraus operators (`main.tex:337, 347`): whenever `γ₁, γ₂ > 0`,
for the pure ground state `ρ = |0⟩⟨0|` (or any state with `ρ_{11}(0) ≠ γ₁/(γ₁+γ₂)`), the naive
asymptotic limit differs from the textbook thermal steady state. -/
theorem finiteTempNaive_disagrees_with_exact {γ₁ γ₂ : ℝ} (h1 : 0 < γ₁) (h2 : 0 < γ₂)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hne : ρ 1 1 ≠ ((γ₁ / (γ₁ + γ₂) : ℝ) : ℂ)) :
    ∀ L_naive L_exact : ℂ,
      Tendsto (fun t : ℝ => krausMap (finiteTempNaiveKraus γ₁ γ₂ t) ρ 0 0) atTop (𝓝 L_naive) →
      Tendsto (fun t : ℝ => finiteTempExact γ₁ γ₂ t ρ 0 0) atTop (𝓝 L_exact) →
      ρ.trace = 1 → L_naive ≠ L_exact := by
  intro L_naive L_exact hLn hLe htr
  have h1' : L_naive = ρ 1 1 :=
    tendsto_nhds_unique hLn (tendsto_finiteTempNaive_ground_pop h1 h2 ρ)
  have h2' : L_exact = ((γ₁ / (γ₁ + γ₂) : ℝ) : ℂ) :=
    tendsto_nhds_unique hLe (tendsto_finiteTempExact_ground_pop (by linarith) htr)
  rw [h1', h2']
  exact hne

/-- Single-step iterative Kraus operators for finite-temperature amplitude damping
(SI Section S2, Eq. S11, `main.tex:352-360`). -/
noncomputable def finiteTempStepKraus (p₁ p₂ : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then ((Real.sqrt (1 - p₂) : ℝ) : ℂ)
      else if i = 1 ∧ j = 1 then ((Real.sqrt (1 - p₁) : ℝ) : ℂ)
      else 0
  | ⟨1, _⟩ => Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then ((Real.sqrt p₁ : ℝ) : ℂ) else 0
  | ⟨2, _⟩ => Matrix.of fun i j =>
      if i = 1 ∧ j = 0 then ((Real.sqrt p₂ : ℝ) : ℂ) else 0

/-- Single-step finite-temperature Kraus operators are trace-preserving for `p₁, p₂ ∈ [0, 1]`. -/
theorem finiteTempStepKraus_isTracePreserving {p₁ p₂ : ℝ} (hp10 : 0 ≤ p₁) (hp11 : p₁ ≤ 1)
    (hp20 : 0 ≤ p₂) (hp21 : p₂ ≤ 1) :
    IsTracePreservingKraus (finiteTempStepKraus p₁ p₂) := by
  rw [isTracePreservingKraus_iff, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [finiteTempStepKraus, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.star_def] <;>
    simp [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp10,
      Real.mul_self_sqrt hp20, Real.mul_self_sqrt (sub_nonneg.2 hp11),
      Real.mul_self_sqrt (sub_nonneg.2 hp21)]

/-- Single-step recurrence for all four entries of the finite-temperature iterative channel. -/
private lemma krausMap_finiteTempStep_entries {p₁ p₂ : ℝ} (hp10 : 0 ≤ p₁) (hp11 : p₁ ≤ 1)
    (hp20 : 0 ≤ p₂) (hp21 : p₂ ≤ 1) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    krausMap (finiteTempStepKraus p₁ p₂) ρ 0 0 =
      ((1 - p₂ : ℝ) : ℂ) * ρ 0 0 + (p₁ : ℂ) * ρ 1 1 ∧
    krausMap (finiteTempStepKraus p₁ p₂) ρ 1 1 =
      (p₂ : ℂ) * ρ 0 0 + ((1 - p₁ : ℝ) : ℂ) * ρ 1 1 ∧
    krausMap (finiteTempStepKraus p₁ p₂) ρ 0 1 =
      ((Real.sqrt (1 - p₂) * Real.sqrt (1 - p₁) : ℝ) : ℂ) * ρ 0 1 ∧
    krausMap (finiteTempStepKraus p₁ p₂) ρ 1 0 =
      ((Real.sqrt (1 - p₁) * Real.sqrt (1 - p₂) : ℝ) : ℂ) * ρ 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [krausMap_eq_sum, Fin.sum_univ_three, finiteTempStepKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add]
    have hA : ((Real.sqrt (1 - p₂) : ℝ) : ℂ) * ρ 0 0 * ((Real.sqrt (1 - p₂) : ℝ) : ℂ) =
        ((1 - p₂ : ℝ) : ℂ) * ρ 0 0 := by
      rw [mul_assoc, mul_comm (ρ 0 0), ← mul_assoc, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (sub_nonneg.2 hp21)]
    have hB : ((Real.sqrt p₁ : ℝ) : ℂ) * ρ 1 1 * ((Real.sqrt p₁ : ℝ) : ℂ) = (p₁ : ℂ) * ρ 1 1 := by
      rw [mul_assoc, mul_comm (ρ 1 1), ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hp10]
    rw [hA, hB]
  · simp only [krausMap_eq_sum, Fin.sum_univ_three, finiteTempStepKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add]
    have hA : ((Real.sqrt (1 - p₁) : ℝ) : ℂ) * ρ 1 1 * ((Real.sqrt (1 - p₁) : ℝ) : ℂ) =
        ((1 - p₁ : ℝ) : ℂ) * ρ 1 1 := by
      rw [mul_assoc, mul_comm (ρ 1 1), ← mul_assoc, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (sub_nonneg.2 hp11)]
    have hB : ((Real.sqrt p₂ : ℝ) : ℂ) * ρ 0 0 * ((Real.sqrt p₂ : ℝ) : ℂ) = (p₂ : ℂ) * ρ 0 0 := by
      rw [mul_assoc, mul_comm (ρ 0 0), ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hp20]
    rw [hA, hB, add_comm]
  · simp only [krausMap_eq_sum, Fin.sum_univ_three, finiteTempStepKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add]
    push_cast
    ring
  · simp only [krausMap_eq_sum, Fin.sum_univ_three, finiteTempStepKraus, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Complex.star_def]
    simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, false_and, one_ne_zero,
      map_zero, Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add]
    push_cast
    ring

/-- Geometric-sum formula after `S` iterations for the ground-state population
(SI Section S2, Eq. S12 first line, `main.tex:365`). -/
theorem iterKraus_finiteTempStep_ground_pop_sum {p₁ p₂ : ℝ} (hp10 : 0 ≤ p₁) (hp11 : p₁ ≤ 1)
    (hp20 : 0 ≤ p₂) (hp21 : p₂ ≤ 1) (S : ℕ) {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.trace = 1) :
    iterKraus (finiteTempStepKraus p₁ p₂) S ρ 0 0 =
      (((1 - p₁ - p₂) ^ S : ℝ) : ℂ) * ρ 0 0 +
        ∑ i ∈ Finset.range S, ((p₁ * (1 - p₁ - p₂) ^ i : ℝ) : ℂ) := by
  have htp := finiteTempStepKraus_isTracePreserving hp10 hp11 hp20 hp21
  have htr : ∀ n : ℕ, (iterKraus (finiteTempStepKraus p₁ p₂) n ρ).trace = 1 := by
    intro n
    induction n with
    | zero => simpa [iterKraus_zero] using hρ
    | succ n ih => rw [iterKraus_succ, krausMap_trace htp, ih]
  induction S with
  | zero => simp [iterKraus_zero]
  | succ S ih =>
    rw [iterKraus_succ]
    have hstep := (krausMap_finiteTempStep_entries hp10 hp11 hp20 hp21
      (iterKraus (finiteTempStepKraus p₁ p₂) S ρ)).1
    have htrS : iterKraus (finiteTempStepKraus p₁ p₂) S ρ 0 0 +
        iterKraus (finiteTempStepKraus p₁ p₂) S ρ 1 1 = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr S
    have h11 : iterKraus (finiteTempStepKraus p₁ p₂) S ρ 1 1 =
        1 - iterKraus (finiteTempStepKraus p₁ p₂) S ρ 0 0 := eq_sub_of_add_eq' htrS
    rw [hstep, h11, ih]
    have hgeom : ∑ i ∈ Finset.range (S + 1), ((p₁ * (1 - p₁ - p₂) ^ i : ℝ) : ℂ) =
        (p₁ : ℂ) + ((1 - p₁ - p₂ : ℝ) : ℂ) *
          ∑ i ∈ Finset.range S, ((p₁ * (1 - p₁ - p₂) ^ i : ℝ) : ℂ) := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [pow_succ']
      ring
    rw [hgeom]
    push_cast
    rw [pow_succ']
    ring

/-- Closed-form `S`-step ground-state population formula
(SI Section S2, Eq. S12 second line, `main.tex:367`). -/
theorem iterKraus_finiteTempStep_ground_pop_closed {p₁ p₂ : ℝ} (hp10 : 0 ≤ p₁) (hp11 : p₁ ≤ 1)
    (hp20 : 0 ≤ p₂) (hp21 : p₂ ≤ 1) (hsum : p₁ + p₂ ≠ 0) (S : ℕ)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.trace = 1) :
    iterKraus (finiteTempStepKraus p₁ p₂) S ρ 0 0 =
      (((1 - p₁ - p₂) ^ S : ℝ) : ℂ) * ρ 0 0 +
        (((p₁ / (p₁ + p₂)) * (1 - (1 - p₁ - p₂) ^ S) : ℝ) : ℂ) := by
  rw [iterKraus_finiteTempStep_ground_pop_sum hp10 hp11 hp20 hp21 S hρ]
  congr 1
  have hsum_real : ∑ i ∈ Finset.range S, p₁ * (1 - p₁ - p₂) ^ i =
      (p₁ / (p₁ + p₂)) * (1 - (1 - p₁ - p₂) ^ S) := by
    rw [← Finset.mul_sum]
    have hgs : (∑ i ∈ Finset.range S, (1 - p₁ - p₂) ^ i) * (p₁ + p₂) =
        1 - (1 - p₁ - p₂) ^ S := by
      have h1 := geom_sum_mul_neg (1 - p₁ - p₂) S
      have h2 : 1 - (1 - p₁ - p₂) = p₁ + p₂ := by ring
      rw [h2] at h1
      exact h1
    have hsum_eq : ∑ i ∈ Finset.range S, (1 - p₁ - p₂) ^ i =
        (1 - (1 - p₁ - p₂) ^ S) / (p₁ + p₂) := eq_div_of_mul_eq hsum hgs
    rw [hsum_eq]
    ring
  rw [← Complex.ofReal_sum, hsum_real]

/-- Full `S`-step closed-form formulas for all four entries of the iterative finite-temperature
amplitude damping channel. -/
theorem iterKraus_finiteTempStep_entries {p₁ p₂ : ℝ} (hp10 : 0 ≤ p₁) (hp11 : p₁ ≤ 1)
    (hp20 : 0 ≤ p₂) (hp21 : p₂ ≤ 1) (hsum : p₁ + p₂ ≠ 0) (S : ℕ)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.trace = 1) :
    iterKraus (finiteTempStepKraus p₁ p₂) S ρ 0 0 =
      (((1 - p₁ - p₂) ^ S : ℝ) : ℂ) * ρ 0 0 +
        (((p₁ / (p₁ + p₂)) * (1 - (1 - p₁ - p₂) ^ S) : ℝ) : ℂ) ∧
    iterKraus (finiteTempStepKraus p₁ p₂) S ρ 1 1 =
      (((1 - p₁ - p₂) ^ S : ℝ) : ℂ) * ρ 1 1 +
        (((p₂ / (p₁ + p₂)) * (1 - (1 - p₁ - p₂) ^ S) : ℝ) : ℂ) ∧
    iterKraus (finiteTempStepKraus p₁ p₂) S ρ 0 1 =
      (((Real.sqrt (1 - p₂) * Real.sqrt (1 - p₁)) ^ S : ℝ) : ℂ) * ρ 0 1 ∧
    iterKraus (finiteTempStepKraus p₁ p₂) S ρ 1 0 =
      (((Real.sqrt (1 - p₁) * Real.sqrt (1 - p₂)) ^ S : ℝ) : ℂ) * ρ 1 0 := by
  have htp := finiteTempStepKraus_isTracePreserving hp10 hp11 hp20 hp21
  have htr : ∀ n : ℕ, (iterKraus (finiteTempStepKraus p₁ p₂) n ρ).trace = 1 := by
    intro n
    induction n with
    | zero => simpa [iterKraus_zero] using hρ
    | succ n ih => rw [iterKraus_succ, krausMap_trace htp, ih]
  have hoff : ∀ n : ℕ,
      iterKraus (finiteTempStepKraus p₁ p₂) n ρ 0 1 =
        (((Real.sqrt (1 - p₂) * Real.sqrt (1 - p₁)) ^ n : ℝ) : ℂ) * ρ 0 1 ∧
      iterKraus (finiteTempStepKraus p₁ p₂) n ρ 1 0 =
        (((Real.sqrt (1 - p₁) * Real.sqrt (1 - p₂)) ^ n : ℝ) : ℂ) * ρ 1 0 := by
    intro n
    induction n with
    | zero => simp [iterKraus_zero]
    | succ n ih =>
      obtain ⟨s01, s10⟩ :=
        (krausMap_finiteTempStep_entries hp10 hp11 hp20 hp21
          (iterKraus (finiteTempStepKraus p₁ p₂) n ρ)).2.2
      rw [iterKraus_succ]
      exact ⟨by rw [s01, ih.1, ← mul_assoc, ← Complex.ofReal_mul, pow_succ'],
        by rw [s10, ih.2, ← mul_assoc, ← Complex.ofReal_mul, pow_succ']⟩
  have h00 := iterKraus_finiteTempStep_ground_pop_closed hp10 hp11 hp20 hp21 hsum S hρ
  have h11 : iterKraus (finiteTempStepKraus p₁ p₂) S ρ 1 1 =
      (((1 - p₁ - p₂) ^ S : ℝ) : ℂ) * ρ 1 1 +
        (((p₂ / (p₁ + p₂)) * (1 - (1 - p₁ - p₂) ^ S) : ℝ) : ℂ) := by
    have htr0 : ρ 0 0 + ρ 1 1 = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hρ
    have htrS : iterKraus (finiteTempStepKraus p₁ p₂) S ρ 0 0 +
        iterKraus (finiteTempStepKraus p₁ p₂) S ρ 1 1 = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr S
    have hsumC : ((p₁ : ℂ) + (p₂ : ℂ)) ≠ 0 := by exact_mod_cast hsum
    have heq : iterKraus (finiteTempStepKraus p₁ p₂) S ρ 1 1 =
        1 - iterKraus (finiteTempStepKraus p₁ p₂) S ρ 0 0 := eq_sub_of_add_eq' htrS
    rw [heq, h00, show ρ 0 0 = 1 - ρ 1 1 from eq_sub_of_add_eq htr0]
    push_cast
    field_simp [hsumC]
    ring
  exact ⟨h00, h11, (hoff S).1, (hoff S).2⟩

/-- Continuum limit of the iterative finite-temperature amplitude damping channel
(SI Section S2, Eq. S13, `main.tex:373-376`): with `p_k = γ_k t / S`, all four entries converge
as `S → ∞` to the exact textbook Lindblad solution `finiteTempExact γ₁ γ₂ t ρ`. -/
theorem tendsto_iterKraus_finiteTempStep {γ₁ γ₂ t : ℝ} (h1 : 0 ≤ γ₁) (h2 : 0 ≤ γ₂)
    (hsum : 0 < γ₁ + γ₂) (ht : 0 < t) {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.trace = 1)
    (i j : Fin 2) :
    Tendsto (fun S : ℕ => iterKraus (finiteTempStepKraus (γ₁ * (t / S)) (γ₂ * (t / S))) S ρ i j)
      atTop (𝓝 (finiteTempExact γ₁ γ₂ t ρ i j)) := by
  set N0 : ℕ := Nat.ceil ((γ₁ + γ₂) * t) + 1
  have hmem : ∀ S : ℕ, N0 ≤ S →
      0 ≤ γ₁ * (t / S) ∧ γ₁ * (t / S) ≤ 1 ∧
      0 ≤ γ₂ * (t / S) ∧ γ₂ * (t / S) ≤ 1 ∧
      γ₁ * (t / S) + γ₂ * (t / S) ≠ 0 := by
    intro S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
    have hle : (γ₁ + γ₂) * t ≤ S := by
      have hceil : (γ₁ + γ₂) * t ≤ (Nat.ceil ((γ₁ + γ₂) * t) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil ((γ₁ + γ₂) * t) : ℝ) ≤ S := by
        exact_mod_cast (by omega : Nat.ceil ((γ₁ + γ₂) * t) ≤ S)
      linarith
    refine ⟨by positivity, ?_, by positivity, ?_, ?_⟩
    · rw [mul_div_assoc', div_le_one hSpos]; nlinarith
    · rw [mul_div_assoc', div_le_one hSpos]; nlinarith
    · have : γ₁ * (t / S) + γ₂ * (t / S) = (γ₁ + γ₂) * (t / S) := by ring
      rw [this]
      exact mul_ne_zero hsum.ne' (div_ne_zero ht.ne' hSpos.ne')
  have hratio1 : ∀ S : ℕ, N0 ≤ S →
      γ₁ * (t / S) / (γ₁ * (t / S) + γ₂ * (t / S)) = γ₁ / (γ₁ + γ₂) := by
    intro S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
    have htS : t / S ≠ 0 := div_ne_zero ht.ne' hSpos.ne'
    have hden : γ₁ * (t / S) + γ₂ * (t / S) = (γ₁ + γ₂) * (t / S) := by ring
    rw [hden, mul_div_mul_right _ _ htS]
  have hratio2 : ∀ S : ℕ, N0 ≤ S →
      γ₂ * (t / S) / (γ₁ * (t / S) + γ₂ * (t / S)) = γ₂ / (γ₁ + γ₂) := by
    intro S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
    have htS : t / S ≠ 0 := div_ne_zero ht.ne' hSpos.ne'
    have hden : γ₁ * (t / S) + γ₂ * (t / S) = (γ₁ + γ₂) * (t / S) := by ring
    rw [hden, mul_div_mul_right _ _ htS]
  have hpow : Tendsto (fun S : ℕ => (((1 - γ₁ * (t / S) - γ₂ * (t / S)) ^ S : ℝ) : ℂ))
      atTop (𝓝 ((Real.exp (-(γ₁ + γ₂) * t) : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_one_sub_div_pow_exp ((γ₁ + γ₂) * t))
    rw [← neg_mul] at h
    refine h.congr fun S => ?_
    dsimp only [Function.comp_def]
    have heq : 1 - (γ₁ + γ₂) * t / (S : ℝ) = 1 - γ₁ * (t / S) - γ₂ * (t / S) := by ring
    rw [heq]
  have hsqrt1 : Tendsto (fun S : ℕ => (((Real.sqrt (1 - γ₁ * (t / S))) ^ S : ℝ) : ℂ))
      atTop (𝓝 ((Real.exp (-(γ₁ * t / 2)) : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_sqrt_one_sub_div_pow_exp (γ₁ * t))
    refine h.congr fun S => ?_
    simp [mul_div_assoc']
  have hsqrt2 : Tendsto (fun S : ℕ => (((Real.sqrt (1 - γ₂ * (t / S))) ^ S : ℝ) : ℂ))
      atTop (𝓝 ((Real.exp (-(γ₂ * t / 2)) : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_sqrt_one_sub_div_pow_exp (γ₂ * t))
    refine h.congr fun S => ?_
    simp [mul_div_assoc']
  have htr : ρ 0 0 + ρ 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hρ
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hev : (fun S : ℕ =>
        iterKraus (finiteTempStepKraus (γ₁ * (t / S)) (γ₂ * (t / S))) S ρ 0 0) =ᶠ[atTop]
        fun S : ℕ => (((1 - γ₁ * (t / S) - γ₂ * (t / S)) ^ S : ℝ) : ℂ) * ρ 0 0 +
          ((γ₁ / (γ₁ + γ₂) : ℝ) : ℂ) *
            (1 - (((1 - γ₁ * (t / S) - γ₂ * (t / S)) ^ S : ℝ) : ℂ)) := by
      filter_upwards [Filter.eventually_ge_atTop N0] with S hS
      obtain ⟨hp10, hp11, hp20, hp21, hps⟩ := hmem S hS
      have h00 := (iterKraus_finiteTempStep_entries hp10 hp11 hp20 hp21 hps S hρ).1
      rw [h00, hratio1 S hS]
      push_cast
      ring
    rw [tendsto_congr' hev]
    have hlim := (hpow.mul (tendsto_const_nhds (x := ρ 0 0))).add
      ((tendsto_const_nhds (x := ((γ₁ / (γ₁ + γ₂) : ℝ) : ℂ))).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub hpow))
    simpa [finiteTempExact, htr] using hlim
  · have hev : (fun S : ℕ =>
        iterKraus (finiteTempStepKraus (γ₁ * (t / S)) (γ₂ * (t / S))) S ρ 0 1) =ᶠ[atTop]
        fun S : ℕ => (((Real.sqrt (1 - γ₂ * (t / S))) ^ S : ℝ) : ℂ) *
          (((Real.sqrt (1 - γ₁ * (t / S))) ^ S : ℝ) : ℂ) * ρ 0 1 := by
      filter_upwards [Filter.eventually_ge_atTop N0] with S hS
      obtain ⟨hp10, hp11, hp20, hp21, hps⟩ := hmem S hS
      have h01 := (iterKraus_finiteTempStep_entries hp10 hp11 hp20 hp21 hps S hρ).2.2.1
      rw [h01, mul_pow, Complex.ofReal_mul]
    rw [tendsto_congr' hev]
    have hlim := (hsqrt2.mul hsqrt1).mul (tendsto_const_nhds (x := ρ 0 1))
    have hexp_mul : ((Real.exp (-(γ₂ * t / 2)) : ℝ) : ℂ) * ((Real.exp (-(γ₁ * t / 2)) : ℝ) : ℂ) =
        ((Real.exp (-(γ₁ + γ₂) * t / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    rw [hexp_mul] at hlim
    simpa [finiteTempExact] using hlim
  · have hev : (fun S : ℕ =>
        iterKraus (finiteTempStepKraus (γ₁ * (t / S)) (γ₂ * (t / S))) S ρ 1 0) =ᶠ[atTop]
        fun S : ℕ => (((Real.sqrt (1 - γ₁ * (t / S))) ^ S : ℝ) : ℂ) *
          (((Real.sqrt (1 - γ₂ * (t / S))) ^ S : ℝ) : ℂ) * ρ 1 0 := by
      filter_upwards [Filter.eventually_ge_atTop N0] with S hS
      obtain ⟨hp10, hp11, hp20, hp21, hps⟩ := hmem S hS
      have h10 := (iterKraus_finiteTempStep_entries hp10 hp11 hp20 hp21 hps S hρ).2.2.2
      rw [h10, mul_pow, Complex.ofReal_mul]
    rw [tendsto_congr' hev]
    have hlim := (hsqrt1.mul hsqrt2).mul (tendsto_const_nhds (x := ρ 1 0))
    have hexp_mul : ((Real.exp (-(γ₁ * t / 2)) : ℝ) : ℂ) * ((Real.exp (-(γ₂ * t / 2)) : ℝ) : ℂ) =
        ((Real.exp (-(γ₁ + γ₂) * t / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    rw [hexp_mul] at hlim
    simpa [finiteTempExact] using hlim
  · have hev : (fun S : ℕ =>
        iterKraus (finiteTempStepKraus (γ₁ * (t / S)) (γ₂ * (t / S))) S ρ 1 1) =ᶠ[atTop]
        fun S : ℕ => (((1 - γ₁ * (t / S) - γ₂ * (t / S)) ^ S : ℝ) : ℂ) * ρ 1 1 +
          ((γ₂ / (γ₁ + γ₂) : ℝ) : ℂ) *
            (1 - (((1 - γ₁ * (t / S) - γ₂ * (t / S)) ^ S : ℝ) : ℂ)) := by
      filter_upwards [Filter.eventually_ge_atTop N0] with S hS
      obtain ⟨hp10, hp11, hp20, hp21, hps⟩ := hmem S hS
      have h11 := (iterKraus_finiteTempStep_entries hp10 hp11 hp20 hp21 hps S hρ).2.1
      rw [h11, hratio2 S hS]
      push_cast
      ring
    rw [tendsto_congr' hev]
    have hlim := (hpow.mul (tendsto_const_nhds (x := ρ 1 1))).add
      ((tendsto_const_nhds (x := ((γ₂ / (γ₁ + γ₂) : ℝ) : ℂ))).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub hpow))
    simpa [finiteTempExact, htr] using hlim

/-- Non-degenerate joint witness verifying that the zero-temperature and finite-temperature
amplitude damping theorems apply to concrete qubit density matrices with distinct naive and
exact thermal steady-state limits (`γ₁ = 3, γ₂ = 1`, `ρ = |0⟩⟨0|`). -/
theorem amplitudeDamping_nonvacuity_witness :
    ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      IsDensityMatrix ρ ∧
      IsTracePreservingKraus (ampDampStepKraus (1 / 4 : ℝ)) ∧
      IsTracePreservingKraus (finiteTempStepKraus (3 / 10 : ℝ) (1 / 10 : ℝ)) ∧
      ρ 1 1 ≠ (((3 : ℝ) / ((3 : ℝ) + (1 : ℝ)) : ℝ) : ℂ) := by
  refine ⟨Matrix.diagonal ![1, 0], ?_,
    ampDampStepKraus_isTracePreserving (by norm_num) (by norm_num),
    finiteTempStepKraus_isTracePreserving (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ?_⟩
  · refine ⟨Matrix.posSemidef_diagonal_iff.2 fun i => ?_, ?_⟩
    · fin_cases i <;> simp
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · norm_num

end FiniteTempAmplitudeDamping

end Papers.arxiv_2101_05287

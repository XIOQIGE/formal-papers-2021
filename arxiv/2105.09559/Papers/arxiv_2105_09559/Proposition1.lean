module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeokjea Kwon, Joonwoo Bae, "Quantum
   Amplitude Amplification Operators", arXiv:2105.09559, https://arxiv.org/abs/2105.09559, DOI:
   https://doi.org/10.1103/PhysRevA.104.062438. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_09559.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 1, Appendix A, Algorithms 1–2, and Parameter Resilience

Formalization of Proposition 1 (`main.tex:255`), Algorithms 1–2 (`main.tex:261-292`), parameter
perturbation resilience (`main.tex:327-332`, Eq. (`eq:ex`)), and Appendix A (`main.tex:444-459`,
Eq. (`eq:a1`)) of Hyeokjea Kwon and Joonwoo Bae, *Quantum Amplitude Amplification Operators*
(`arXiv:2105.09559`).

## Main definitions

* `paramSquare`: the parameter domain `[-π, π] × [-π, π]`.
* `paramProb`: normalized uniform probability on `paramSquare` (two-dimensional Lebesgue measure
  divided by `(2 π)²`).

## Main results

* `coeffB_pos_iff`: `B(β, γ) > 0 ↔ C(β, γ) sin(β / 2) < 0` for `sin θ₀ > 0` (Eq. (`eq:a1`)).
* `increment_ge_of_coeffB_gt_of_le_pi_div_two`, `increment_ge_half_of_coeffB_gt`: sufficiency of
  `B(β, γ) > c N⁻¹/²` (`c > 0`) for a quadratic-speedup QAAO increment `Δ(β, γ) = Ω(N⁻¹/²)`.
* `prob_coeffB_pos_eq_half`: exact uniform probability `1 / 2` for `B(β, γ) > 0` on `[-π, π]²`.
* `tendsto_paramProb_coeffB_gt_eps`, `tendsto_paramProb_increment_pos`: asymptotic half-measure
  limits as `ε → 0⁺` and as `N → ∞`.
* `prob_coeffB_gt_c_le_one_third`, `coeffB_gt_two_empty`, `coeffB_gt_one_four_empty`:
  counterexamples for the literal fixed `c > 1` threshold in Proposition 1 (`main.tex:255`, `446`).
* `coeffC_eq_zero_iff_cot_half_beta`, `coeffC_eq_zero_iff_tan_varphi`,
  `appendixA_zero_locus_counterexample`: exact zero locus of `C(β, γ) = 0` and counterexample to
  the transposed formula at `main.tex:450`.
* `qaaoSeq_targetProb_gt_of_nonempty`, `qaaoSeq_length_le_of_step_bound`: strict monotonicity and
  `O(√N)` step bound for QAAO sequences (Algorithms 1–2).
* `coeffB_ge_of_near_grover`: parameter-noise resilience around `(π, π)` (Eq. (`eq:ex`)).
-/

public section

namespace Papers.arxiv_2105_09559

open scoped Real InnerProductSpace ENNReal
open MeasureTheory Set Filter

/-- The parameter square `[-π, π] × [-π, π]`. -/
noncomputable def paramSquare : Set (ℝ × ℝ) :=
  Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi

/-- Normalized uniform probability of a parameter set `S ⊆ ℝ × ℝ` on `[-π, π]²`. -/
noncomputable def paramProb (S : Set (ℝ × ℝ)) : ℝ :=
  (volume (S ∩ paramSquare)).toReal / (2 * Real.pi) ^ 2

/-! ### Sign characterization and sufficiency of `B(β, γ) > c N⁻¹/²` -/

/-- **Eq. (`eq:a1`), `main.tex:448`**: for `sin θ₀ > 0`, `B(β, γ) > 0` holds iff
`C(β, γ) sin(β / 2) < 0`. -/
theorem coeffB_pos_iff {θ₀ : ℝ} (hsin : 0 < Real.sin θ₀) (φ β γ : ℝ) :
    0 < coeffB θ₀ φ β γ ↔ coeffC θ₀ φ β γ * Real.sin (β / 2) < 0 := by
  rw [coeffB_eq]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Proposition 1 (sufficiency on `θ ∈ (0, π / 2]`)**: if `B(β, γ) > c / √N` (`c > 0`, `N ≥ 1`)
and `θ ∈ (0, π / 2]`, then `Δ(β, γ) > c sin θ / √N`, so `G(β, γ)` is a QAAO with constant
`c sin θ`. -/
theorem increment_ge_of_coeffB_gt_of_le_pi_div_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {N : ℕ} {θ φ β γ c : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ Real.pi / 2) (hc : 0 < c)
    (hB : c / Real.sqrt N < coeffB (uniformInitAngle N) φ β γ) :
    IsQAAO t (qaaoOp (twoDimState t tPerp (uniformInitAngle N) 0) t β γ)
      (twoDimState t tPerp θ φ) N (c * Real.sin θ) := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ₁⟩
  rw [isQAAO_iff]
  refine ⟨mul_pos hc hsin_pos, ?_⟩
  rw [← increment_eq, increment_eq_sim ht htp hperp]
  have hA_nn : 0 ≤ coeffA (uniformInitAngle N) β * Real.cos θ :=
    mul_nonneg (coeffA_nonneg _ _) hcos_nn
  have hB_mul : c * Real.sin θ / Real.sqrt N < coeffB (uniformInitAngle N) φ β γ * Real.sin θ := by
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right hB hsin_pos
  linarith

/-- **Proposition 1 (general `θ ∈ (0, π)` asymptotic sufficiency)**: for any `θ ∈ (0, π)` and
`c > 0`, once `8 * max 0 (-cos θ) ≤ c * sin θ * √N` (which holds for all sufficiently large `N`),
`B(β, γ) > c / √N` implies `Δ(β, γ) ≥ (c sin θ / 2) / √N`, so `G(β, γ)` is a QAAO with quadratic
speedup constant `c sin θ / 2`. -/
theorem increment_ge_half_of_coeffB_gt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {N : ℕ} (hN : 1 ≤ N) {θ φ β γ c : ℝ}
    (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) (hc : 0 < c)
    (hlarge : 8 * max 0 (-Real.cos θ) ≤ c * Real.sin θ * Real.sqrt N)
    (hB : c / Real.sqrt N < coeffB (uniformInitAngle N) φ β γ) :
    IsQAAO t (qaaoOp (twoDimState t tPerp (uniformInitAngle N) 0) t β γ)
      (twoDimState t tPerp θ φ) N (c * Real.sin θ / 2) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ hθπ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  rw [isQAAO_iff]
  refine ⟨by positivity, ?_⟩
  rw [← increment_eq, increment_eq_sim ht htp hperp]
  have hB_mul : c * Real.sin θ / Real.sqrt N < coeffB (uniformInitAngle N) φ β γ * Real.sin θ := by
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right hB hsin_pos
  have hA_bound : -(4 / (N : ℝ)) * max 0 (-Real.cos θ) ≤
      coeffA (uniformInitAngle N) β * Real.cos θ := by
    by_cases hcos : 0 ≤ Real.cos θ
    · have h1 : 0 ≤ coeffA (uniformInitAngle N) β * Real.cos θ :=
        mul_nonneg (coeffA_nonneg _ _) hcos
      have h2 : max 0 (-Real.cos θ) = 0 := max_eq_left (by linarith)
      rw [h2, mul_zero]; exact h1
    · push Not at hcos
      have hmax : max 0 (-Real.cos θ) = -Real.cos θ := max_eq_right (by linarith)
      rw [hmax]
      have hA_le := coeffA_le_four_div hN β
      nlinarith
  have hdiv : 4 / (N : ℝ) * max 0 (-Real.cos θ) ≤ c * Real.sin θ / 2 / Real.sqrt N := by
    have hsq_sq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ hNpos (by positivity)]
    have hmul : 8 * max 0 (-Real.cos θ) * Real.sqrt N ≤
        c * Real.sin θ * Real.sqrt N * Real.sqrt N :=
      mul_le_mul_of_nonneg_right hlarge (le_of_lt hsq_pos)
    rw [mul_assoc (c * Real.sin θ), hsq_sq] at hmul
    linarith
  have hhalf_eq : c * Real.sin θ / 2 / Real.sqrt N = c * Real.sin θ / Real.sqrt N / 2 := by ring
  linarith

/-- Sharpness at the target boundary `θ = π`: when `|s(π, φ)⟩ = e^{i φ}|t⟩` is already the target
state, any `β` with `sin(β / 2) ≠ 0` and `sin θ₀ ≠ 0` gives strictly negative increment `Δ < 0`,
regardless of `B(β, γ)`. -/
theorem increment_neg_at_pi
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ β : ℝ} (hsin₀ : Real.sin θ₀ ≠ 0) (hsinβ : Real.sin (β / 2) ≠ 0) (φ γ : ℝ) :
    increment t tPerp θ₀ Real.pi φ β γ < 0 := by
  rw [increment_eq_sim ht htp hperp, Real.cos_pi, Real.sin_pi, mul_zero, add_zero, mul_neg_one,
    coeffA_eq]
  have h1 : 0 < Real.sin (β / 2) ^ 2 := sq_pos_of_ne_zero hsinβ
  have h2 : 0 < Real.sin θ₀ ^ 2 := sq_pos_of_ne_zero hsin₀
  nlinarith

/-! ### Exact half-measure theorem on `[-π, π]²` (Proposition 1 & Appendix A) -/

/-- Volume of `paramSquare = [-π, π] × [-π, π]` is `ENNReal.ofReal ((2 π)²)`. -/
theorem volume_paramSquare :
    volume paramSquare = ENNReal.ofReal ((2 * Real.pi) ^ 2) := by
  unfold paramSquare
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith [Real.pi_pos])]
  congr 1
  ring

/-- General 1D half-measure lemma: if `f : ℝ → ℝ` is continuous, anti-periodic with period `π`
(`f (γ + π) = -f γ`), and has measure-zero zero set, then `{γ ∈ [-π, π] | f γ > 0}` has Lebesgue
measure exactly `π`. -/
private theorem volume_Icc_pos_eq_pi {f : ℝ → ℝ} (hf : Continuous f)
    (hshift : ∀ γ : ℝ, f (γ + Real.pi) = -f γ) (hzero : volume {γ : ℝ | f γ = 0} = 0) :
    volume ({γ : ℝ | 0 < f γ} ∩ Icc (-Real.pi) Real.pi) = ENNReal.ofReal Real.pi := by
  set posS : Set ℝ := {γ : ℝ | 0 < f γ}
  set negS : Set ℝ := {γ : ℝ | f γ < 0}
  set zeroS : Set ℝ := {γ : ℝ | f γ = 0}
  have hm_pos : MeasurableSet posS := (isOpen_lt continuous_const hf).measurableSet
  have hm_neg : MeasurableSet negS := (isOpen_lt hf continuous_const).measurableSet
  have hmp : MeasurePreserving (· + Real.pi) volume volume :=
    measurePreserving_add_right volume Real.pi
  -- Shift symmetry `γ ↦ γ + π` swaps `posS` and `negS` on `[-π, 0]` and `(0, π]`
  have hhalf1 : volume (posS ∩ Icc (-Real.pi) 0) = volume (negS ∩ Icc 0 Real.pi) := by
    have hpre : (· + Real.pi) ⁻¹' (negS ∩ Icc 0 Real.pi) = posS ∩ Icc (-Real.pi) 0 := by
      ext γ
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Icc, posS, negS, hshift]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
    rw [← hpre, hmp.measure_preimage (hm_neg.inter measurableSet_Icc).nullMeasurableSet]
  have hhalf2 : volume (posS ∩ Ioc 0 Real.pi) = volume (negS ∩ Ioc (-Real.pi) 0) := by
    have hpre : (· + Real.pi) ⁻¹' (posS ∩ Ioc 0 Real.pi) = negS ∩ Ioc (-Real.pi) 0 := by
      ext γ
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Ioc, posS, negS, hshift]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
    rw [← hpre, hmp.measure_preimage (hm_pos.inter measurableSet_Ioc).nullMeasurableSet]
  have hpi_split : Icc (-Real.pi) Real.pi = Icc (-Real.pi) 0 ∪ Ioc 0 Real.pi :=
    (Icc_union_Ioc_eq_Icc (by linarith [Real.pi_pos]) (le_of_lt Real.pi_pos)).symm
  have hdisj1 : Disjoint (posS ∩ Icc (-Real.pi) 0) (posS ∩ Ioc 0 Real.pi) := by
    rw [Set.disjoint_left]; rintro x ⟨_, _, hx1⟩ ⟨_, hx2, _⟩; linarith
  have hpos_eq_neg : volume (posS ∩ Icc (-Real.pi) Real.pi) =
      volume (negS ∩ Icc (-Real.pi) Real.pi) := by
    rw [hpi_split, inter_union_distrib_left,
      measure_union hdisj1 (hm_pos.inter measurableSet_Ioc), hhalf1, hhalf2]
    have hneg_l : volume (negS ∩ Ioc (-Real.pi) 0) = volume (negS ∩ Icc (-Real.pi) 0) := by
      have hdiff : negS ∩ Icc (-Real.pi) 0 ⊆ (negS ∩ Ioc (-Real.pi) 0) ∪ {-Real.pi} := by
        rintro x ⟨hx, h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hx, hlt, h2⟩
      apply le_antisymm
      · exact measure_mono (inter_subset_inter_right _ Ioc_subset_Icc_self)
      · calc volume (negS ∩ Icc (-Real.pi) 0)
            ≤ volume ((negS ∩ Ioc (-Real.pi) 0) ∪ {-Real.pi}) := measure_mono hdiff
          _ ≤ volume (negS ∩ Ioc (-Real.pi) 0) + volume ({-Real.pi} : Set ℝ) :=
              measure_union_le _ _
          _ = volume (negS ∩ Ioc (-Real.pi) 0) := by simp
    have hneg_r : volume (negS ∩ Icc 0 Real.pi) = volume (negS ∩ Ioc 0 Real.pi) := by
      have hdiff : negS ∩ Icc 0 Real.pi ⊆ (negS ∩ Ioc 0 Real.pi) ∪ {0} := by
        rintro x ⟨hx, h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hx, hlt, h2⟩
      apply le_antisymm
      · calc volume (negS ∩ Icc 0 Real.pi)
            ≤ volume ((negS ∩ Ioc 0 Real.pi) ∪ {0}) := measure_mono hdiff
          _ ≤ volume (negS ∩ Ioc 0 Real.pi) + volume ({0} : Set ℝ) := measure_union_le _ _
          _ = volume (negS ∩ Ioc 0 Real.pi) := by simp
      · exact measure_mono (inter_subset_inter_right _ Ioc_subset_Icc_self)
    rw [hneg_l, hneg_r, add_comm]
    have hdisj2 : Disjoint (negS ∩ Icc (-Real.pi) 0) (negS ∩ Ioc 0 Real.pi) := by
      rw [Set.disjoint_left]; rintro x ⟨_, _, hx1⟩ ⟨_, hx2, _⟩; linarith
    rw [← measure_union hdisj2 (hm_neg.inter measurableSet_Ioc), ← inter_union_distrib_left]
  have hpart : Icc (-Real.pi) Real.pi =
      (posS ∩ Icc (-Real.pi) Real.pi) ∪ (negS ∩ Icc (-Real.pi) Real.pi) ∪
        (zeroS ∩ Icc (-Real.pi) Real.pi) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, posS, negS, zeroS]
    constructor
    · intro hx
      rcases lt_trichotomy (f x) 0 with h | h | h
      · exact Or.inl (Or.inr ⟨h, hx⟩)
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl (Or.inl ⟨h, hx⟩)
    · rintro ((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨_, hx⟩) <;> exact hx
  have hzero_vol : volume (zeroS ∩ Icc (-Real.pi) Real.pi) = 0 :=
    measure_mono_null inter_subset_left hzero
  have hdisj_pn : Disjoint (posS ∩ Icc (-Real.pi) Real.pi) (negS ∩ Icc (-Real.pi) Real.pi) := by
    rw [Set.disjoint_left]
    rintro x ⟨h1, _⟩ ⟨h2, _⟩
    simp only [mem_ofPred_eq, posS, negS] at h1 h2
    linarith
  have hsum : volume (posS ∩ Icc (-Real.pi) Real.pi) +
      volume (negS ∩ Icc (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
    calc volume (posS ∩ Icc (-Real.pi) Real.pi) + volume (negS ∩ Icc (-Real.pi) Real.pi)
        = volume ((posS ∩ Icc (-Real.pi) Real.pi) ∪ (negS ∩ Icc (-Real.pi) Real.pi)) :=
            (measure_union hdisj_pn (hm_neg.inter measurableSet_Icc)).symm
      _ = volume ((posS ∩ Icc (-Real.pi) Real.pi) ∪ (negS ∩ Icc (-Real.pi) Real.pi) ∪
            (zeroS ∩ Icc (-Real.pi) Real.pi)) := by
            apply le_antisymm
            · exact measure_mono subset_union_left
            · calc _ ≤ volume ((posS ∩ Icc (-Real.pi) Real.pi) ∪
                      (negS ∩ Icc (-Real.pi) Real.pi)) +
                      volume (zeroS ∩ Icc (-Real.pi) Real.pi) := measure_union_le _ _
                _ = _ := by rw [hzero_vol, add_zero]
      _ = volume (Icc (-Real.pi) Real.pi) := by rw [← hpart]
      _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Icc]; congr 1; ring
  rw [← hpos_eq_neg] at hsum
  have h2pi : ENNReal.ofReal (2 * Real.pi) = ENNReal.ofReal Real.pi + ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_add (le_of_lt Real.pi_pos) (le_of_lt Real.pi_pos), two_mul]
  rw [h2pi, ← two_mul, ← two_mul] at hsum
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp hsum

/-- For any `(a, b) ≠ (0, 0)`, the set of zeros of `γ ↦ a sin(φ - γ) + b cos(φ - γ)` has
Lebesgue measure zero. -/
private theorem volume_trig_linear_eq_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (φ : ℝ) :
    volume {γ : ℝ | a * Real.sin (φ - γ) + b * Real.cos (φ - γ) = 0} = 0 := by
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := by
    apply Real.sqrt_pos.mpr
    rcases hab with ha | hb
    · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg b]
    · have : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      nlinarith [sq_nonneg a]
  set z : ℂ := ⟨a, b⟩
  have hnorm_z : ‖z‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, r, sq]
  have hnorm_ne : ‖z‖ ≠ 0 := by rw [hnorm_z]; exact hr_pos.ne'
  set α : ℝ := Complex.arg z
  have hcos : a = r * Real.cos α := by
    have h := Complex.cos_arg (show z ≠ 0 by intro hz; exact hnorm_ne (by simp [hz]))
    have hre : z.re = a := rfl
    rw [hre, hnorm_z] at h
    rw [h]
    field_simp [hr_pos.ne']
  have hsin : b = r * Real.sin α := by
    have h := Complex.sin_arg z
    have him : z.im = b := rfl
    rw [him, hnorm_z] at h
    rw [h]
    field_simp [hr_pos.ne']
  have hsub : {γ : ℝ | a * Real.sin (φ - γ) + b * Real.cos (φ - γ) = 0} ⊆
      range (fun k : ℤ ↦ φ + α - k * Real.pi) := by
    intro γ hγ
    simp only [mem_ofPred_eq] at hγ
    rw [hcos, hsin] at hγ
    have hsin_eq : r * Real.sin (φ - γ + α) = 0 := by
      rw [Real.sin_add]; linarith
    have hsin0 : Real.sin (φ - γ + α) = 0 := (mul_eq_zero.mp hsin_eq).resolve_left hr_pos.ne'
    rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  exact measure_mono_null hsub ((countable_range _).measure_zero volume)

/-- For any `β` with `sin(β / 2) ≠ 0`, `sin θ₀ ≠ 0`, and `cos(β / 2) ≠ 0 ∨ cos θ₀ ≠ 0`, the zero
set `{γ | coeffB θ₀ φ β γ = 0}` has Lebesgue measure zero. -/
private theorem volume_coeffB_slice_eq_zero {θ₀ φ β : ℝ}
    (hsin₀ : Real.sin θ₀ ≠ 0) (hsinβ : Real.sin (β / 2) ≠ 0)
    (hnondeg : Real.cos (β / 2) ≠ 0 ∨ Real.cos θ₀ ≠ 0) :
    volume {γ : ℝ | coeffB θ₀ φ β γ = 0} = 0 := by
  have heq : {γ : ℝ | coeffB θ₀ φ β γ = 0} =
      {γ : ℝ | Real.cos (β / 2) * Real.sin (φ - γ) +
        (Real.sin (β / 2) * Real.cos θ₀) * Real.cos (φ - γ) = 0} := by
    ext γ
    simp only [mem_ofPred_eq, coeffB_eq, coeffC_eq]
    constructor
    · intro h
      have h1 : -(Real.cos (β / 2) * Real.sin (φ - γ) +
          Real.sin (β / 2) * Real.cos (φ - γ) * Real.cos θ₀) = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · exact (mul_eq_zero.mp h').resolve_right hsinβ
        · exact absurd h' hsin₀
      linarith
    · intro h
      have : Real.cos (β / 2) * Real.sin (φ - γ) +
          Real.sin (β / 2) * Real.cos (φ - γ) * Real.cos θ₀ = 0 := by linarith
      rw [this]; ring
  rw [heq]
  apply volume_trig_linear_eq_zero
  rcases hnondeg with hc | hc
  · exact Or.inl hc
  · exact Or.inr (mul_ne_zero hsinβ hc)

/-- For any `β ∈ (-π, π) \ {0}` and `sin θ₀ ≠ 0`, the `γ`-slice of `{B(β, γ) > 0} ∩ [-π, π]` has
measure `π`. -/
private theorem volume_slice_coeffB_pos {θ₀ φ β : ℝ}
    (hsin₀ : Real.sin θ₀ ≠ 0) (hsinβ : Real.sin (β / 2) ≠ 0)
    (hnondeg : Real.cos (β / 2) ≠ 0 ∨ Real.cos θ₀ ≠ 0) :
    volume ({γ : ℝ | 0 < coeffB θ₀ φ β γ} ∩ Icc (-Real.pi) Real.pi) =
      ENNReal.ofReal Real.pi :=
  volume_Icc_pos_eq_pi
    ((continuous_coeffB θ₀ φ).comp (continuous_const.prodMk continuous_id))
    (fun γ ↦ coeffB_add_pi θ₀ φ β γ)
    (volume_coeffB_slice_eq_zero hsin₀ hsinβ hnondeg)

/-- Helper: `{ -π, 0, π }` has 1D Lebesgue measure zero. -/
private theorem volume_bad_beta_zero : volume ({-Real.pi, 0, Real.pi} : Set ℝ) = 0 :=
  (Set.toFinite ({-Real.pi, 0, Real.pi} : Set ℝ)).countable.measure_zero volume

/-- Helper: for `β ∈ (-π, π) \ {0}`, `sin(β / 2) ≠ 0` and `cos(β / 2) ≠ 0`. -/
private theorem sin_cos_half_ne_zero_of_Icc {β : ℝ} (hmem : β ∈ Icc (-Real.pi) Real.pi)
    (h1 : β ≠ -Real.pi) (h2 : β ≠ 0) (h3 : β ≠ Real.pi) :
    Real.sin (β / 2) ≠ 0 ∧ Real.cos (β / 2) ≠ 0 := by
  have hgt : -Real.pi < β := lt_of_le_of_ne hmem.1 h1.symm
  have hlt : β < Real.pi := lt_of_le_of_ne hmem.2 h3
  refine ⟨?_, (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'⟩
  rcases lt_or_gt_of_ne h2 with hneg | hpos
  · have : Real.sin (-(β / 2)) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at this; linarith
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'

/-- **Proposition 1 & Appendix A exact half-measure theorem (`main.tex:255`, `446-451`)**:
for every `θ₀ ∈ (0, π)` and `φ ∈ ℝ`, the set `{ (β, γ) ∈ [-π, π]² | B(β, γ) > 0 }` has exact
normalized uniform probability `1 / 2`. -/
theorem prob_coeffB_pos_eq_half {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi) (φ : ℝ) :
    paramProb {p : ℝ × ℝ | 0 < coeffB θ₀ φ p.1 p.2} = 1 / 2 := by
  have hsin₀ : Real.sin θ₀ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ₀_pos hθ₀_lt).ne'
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < coeffB θ₀ φ p.1 p.2} ∩ paramSquare
  have hmS : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_coeffB θ₀ φ)).measurableSet.inter
      (measurableSet_Icc.prod measurableSet_Icc)
  have hvol : volume S = ENNReal.ofReal (2 * Real.pi ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hmS]
    have hae : (fun β : ℝ ↦ volume (Prod.mk β ⁻¹' S)) =ᵐ[volume]
        (Icc (-Real.pi) Real.pi).indicator (fun _ ↦ ENNReal.ofReal Real.pi) := by
      filter_upwards [compl_mem_ae_iff.mpr volume_bad_beta_zero] with β hβ
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hβ
      by_cases hmem : β ∈ Icc (-Real.pi) Real.pi
      · rw [indicator_of_mem hmem]
        have hslice : Prod.mk β ⁻¹' S =
            {γ : ℝ | 0 < coeffB θ₀ φ β γ} ∩ Icc (-Real.pi) Real.pi := by
          ext γ
          simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, S, paramSquare, mem_prod, hmem,
            true_and]
        rw [hslice]
        obtain ⟨hsinβ, hcosβ⟩ := sin_cos_half_ne_zero_of_Icc hmem hβ.1 hβ.2.1 hβ.2.2
        exact volume_slice_coeffB_pos hsin₀ hsinβ (Or.inl hcosβ)
      · rw [indicator_of_notMem hmem]
        have hempty : Prod.mk β ⁻¹' S = ∅ := by
          ext γ
          simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, S, paramSquare, mem_prod, hmem,
            false_and, and_false, mem_empty_iff_false]
        rw [hempty, measure_empty]
    rw [lintegral_congr_ae hae, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (le_of_lt Real.pi_pos)]
    congr 1
    ring
  unfold paramProb
  change (volume S).toReal / (2 * Real.pi) ^ 2 = 1 / 2
  rw [hvol, ENNReal.toReal_ofReal (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp

/-- **Formalization Note #1 counterexample (general `c ≥ 1`, `N ≥ 2`)**:
for EVERY `N ≥ 2` and EVERY fixed `c ≥ 1`, the uniform probability on `[-π, π]²` of
`B(β, γ) > c N⁻¹/²` is at most `1 / 3` (strictly bounded away from `1 / 2`), because
`|B(β, γ)| < |sin(β / 2)| · 2 N⁻¹/²` forces `|sin(β / 2)| > 1 / 2` and hence `|β| > π / 3`. -/
theorem prob_coeffB_gt_c_le_one_third {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 1 ≤ c) (φ : ℝ) :
    paramProb {p : ℝ × ℝ | c / Real.sqrt N < coeffB (uniformInitAngle N) φ p.1 p.2} ≤ 1 / 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsin₀_pos : 0 < Real.sin (uniformInitAngle N) := sin_uniformInitAngle_pos hN
  set Bset : Set ℝ := Icc (-Real.pi) (-(Real.pi / 3)) ∪ Icc (Real.pi / 3) Real.pi
  set S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | c / Real.sqrt N < coeffB (uniformInitAngle N) φ p.1 p.2} ∩ paramSquare
  set T : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 < coeffB (uniformInitAngle N) φ p.1 p.2} ∩ (Bset ×ˢ Icc (-Real.pi) Real.pi)
  have hST : S ⊆ T := by
    rintro ⟨β, γ⟩ ⟨hB, hβ, hγ⟩
    have hB_pos : 0 < coeffB (uniformInitAngle N) φ β γ := lt_trans (by positivity) hB
    have habs_sin : 1 / 2 < |Real.sin (β / 2)| := by
      have h1 : coeffB (uniformInitAngle N) φ β γ ≤
          |Real.sin (β / 2)| * Real.sin (uniformInitAngle N) := by
        calc coeffB (uniformInitAngle N) φ β γ
            ≤ |coeffB (uniformInitAngle N) φ β γ| := le_abs_self _
          _ ≤ |Real.sin (β / 2)| * |Real.sin (uniformInitAngle N)| :=
              abs_coeffB_le_abs_sin_mul_sin _ _ _ _
          _ = |Real.sin (β / 2)| * Real.sin (uniformInitAngle N) := by
              rw [abs_of_pos hsin₀_pos]
      have h2 : Real.sin (uniformInitAngle N) < 2 / Real.sqrt N :=
        sin_uniformInitAngle_lt_two_div_sqrt (by omega)
      have h3 : 1 / Real.sqrt N < |Real.sin (β / 2)| * (2 / Real.sqrt N) := by
        have h1' : 1 / Real.sqrt N ≤ c / Real.sqrt N := by gcongr
        have h1'' : 1 / Real.sqrt N < |Real.sin (β / 2)| * Real.sin (uniformInitAngle N) :=
          lt_of_le_of_lt h1' (lt_of_lt_of_le hB h1)
        have hsinβ_pos : 0 < |Real.sin (β / 2)| := by
          by_contra hle
          push Not at hle
          have h0 : |Real.sin (β / 2)| = 0 := le_antisymm hle (abs_nonneg _)
          rw [h0, zero_mul] at h1''
          exact not_lt_of_ge (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt N) h1''
        calc 1 / Real.sqrt N < |Real.sin (β / 2)| * Real.sin (uniformInitAngle N) := h1''
          _ < |Real.sin (β / 2)| * (2 / Real.sqrt N) := mul_lt_mul_of_pos_left h2 hsinβ_pos
      have hmul : (1 / 2 : ℝ) * (2 / Real.sqrt N) = 1 / Real.sqrt N := by ring
      rw [← hmul] at h3
      exact lt_of_mul_lt_mul_right h3 (by positivity)
    have hβ_out : β ∈ Bset := by
      by_contra hnot
      simp only [Bset, mem_union, mem_Icc, not_or, not_and_or, not_le] at hnot
      have hlo : -(Real.pi / 3) < β := by
        rcases hnot.1 with h | h
        · linarith [hβ.1]
        · exact h
      have hhi : β < Real.pi / 3 := by
        rcases hnot.2 with h | h
        · exact h
        · linarith [hβ.2]
      have hsin_le : |Real.sin (β / 2)| ≤ 1 / 2 := by
        rw [abs_le]
        have hmono1 : Real.sin (-(Real.pi / 6)) ≤ Real.sin (β / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos]) (by linarith)
        have hmono2 : Real.sin (β / 2) ≤ Real.sin (Real.pi / 6) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos]) (by linarith)
        rw [Real.sin_neg, Real.sin_pi_div_six] at hmono1
        rw [Real.sin_pi_div_six] at hmono2
        exact ⟨hmono1, hmono2⟩
      linarith
    exact ⟨hB_pos, hβ_out, hγ⟩
  have hmB : MeasurableSet Bset := measurableSet_Icc.union measurableSet_Icc
  have hmT : MeasurableSet T :=
    (isOpen_lt continuous_const (continuous_coeffB (uniformInitAngle N) φ)).measurableSet.inter
      (hmB.prod measurableSet_Icc)
  have hvolT : volume T = ENNReal.ofReal (4 * Real.pi ^ 2 / 3) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hmT]
    have hae : (fun β : ℝ ↦ volume (Prod.mk β ⁻¹' T)) =ᵐ[volume]
        Bset.indicator (fun _ ↦ ENNReal.ofReal Real.pi) := by
      filter_upwards [compl_mem_ae_iff.mpr volume_bad_beta_zero] with β hβ
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hβ
      by_cases hmem : β ∈ Bset
      · rw [indicator_of_mem hmem]
        have hslice : Prod.mk β ⁻¹' T =
            {γ : ℝ | 0 < coeffB (uniformInitAngle N) φ β γ} ∩ Icc (-Real.pi) Real.pi := by
          ext γ
          simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, T, mem_prod, hmem, true_and]
        rw [hslice]
        have hβ_Icc : β ∈ Icc (-Real.pi) Real.pi := by
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, by linarith [Real.pi_pos]⟩
          · exact ⟨by linarith [Real.pi_pos], h2⟩
        obtain ⟨hsinβ, hcosβ⟩ := sin_cos_half_ne_zero_of_Icc hβ_Icc hβ.1 hβ.2.1 hβ.2.2
        exact volume_slice_coeffB_pos hsin₀_pos.ne' hsinβ (Or.inl hcosβ)
      · rw [indicator_of_notMem hmem]
        have hempty : Prod.mk β ⁻¹' T = ∅ := by
          ext γ
          simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, T, mem_prod, hmem, false_and,
            and_false, mem_empty_iff_false]
        rw [hempty, measure_empty]
    have hdisjB : Disjoint (Icc (-Real.pi) (-(Real.pi / 3))) (Icc (Real.pi / 3) Real.pi) := by
      rw [Set.disjoint_left]
      rintro x ⟨_, h1⟩ ⟨h2, _⟩
      linarith [Real.pi_pos]
    have hvolB : volume Bset = ENNReal.ofReal (4 * Real.pi / 3) := by
      rw [measure_union hdisjB measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      congr 1; ring
    rw [lintegral_congr_ae hae, lintegral_indicator_const hmB, hvolB,
      ← ENNReal.ofReal_mul (le_of_lt Real.pi_pos)]
    congr 1; ring
  have hle_vol : (volume S).toReal ≤ 4 * Real.pi ^ 2 / 3 := by
    have hfin : volume T ≠ ⊤ := by rw [hvolT]; exact ENNReal.ofReal_ne_top
    have h := ENNReal.toReal_mono hfin (measure_mono hST)
    rw [hvolT, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  unfold paramProb
  change (volume S).toReal / (2 * Real.pi) ^ 2 ≤ 1 / 3
  have hpi : 0 < (2 * Real.pi) ^ 2 := by positivity
  rw [div_le_iff₀ hpi]
  linarith

/-- **Formalization Note #1 counterexample (`c ≥ 2`)**: for EVERY `N ≥ 1` and `c ≥ 2`,
`{ (β, γ) | B(β, γ) > c N⁻¹/² }` is empty (hence has uniform probability `0`). -/
theorem coeffB_gt_two_empty {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 2 ≤ c) (φ : ℝ) :
    {p : ℝ × ℝ | c / Real.sqrt N < coeffB (uniformInitAngle N) φ p.1 p.2} = ∅ := by
  ext ⟨β, γ⟩
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
  have h1 : coeffB (uniformInitAngle N) φ β γ ≤ |coeffB (uniformInitAngle N) φ β γ| :=
    le_abs_self _
  have h2 : |coeffB (uniformInitAngle N) φ β γ| < 2 / Real.sqrt N :=
    abs_coeffB_lt_two_div_sqrt hN φ β γ
  have h3 : 2 / Real.sqrt N ≤ c / Real.sqrt N := by gcongr
  linarith

/-- **Formalization Note #1 counterexample (`n = 2`, `N = 4`, `c ≥ 1`)**: for 2-qubit search
(`N = 4`), `|B(β, γ)| ≤ 1 / 2 = N⁻¹/²`, so `{ (β, γ) | B(β, γ) > c N⁻¹/² }` is empty for EVERY
`c ≥ 1`. -/
theorem coeffB_gt_one_four_empty {c : ℝ} (hc : 1 ≤ c) (φ : ℝ) :
    {p : ℝ × ℝ | c / Real.sqrt (4 : ℕ) < coeffB (uniformInitAngle 4) φ p.1 p.2} = ∅ := by
  ext ⟨β, γ⟩
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
  have hsq : coeffB (uniformInitAngle 4) φ β γ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h1 := coeffB_sq_le (uniformInitAngle 4) φ β γ
    have h2 :
        coeffA (uniformInitAngle 4) β * (1 - coeffA (uniformInitAngle 4) β) ≤ (1 / 2) ^ 2 := by
      nlinarith [sq_nonneg (coeffA (uniformInitAngle 4) β - 1 / 2)]
    exact h1.trans h2
  have hle : coeffB (uniformInitAngle 4) φ β γ ≤ 1 / 2 := by nlinarith
  have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
    rw [Nat.cast_ofNat]
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  linarith

/-- **Proposition 1 sharp repair (threshold `ε → 0⁺`)**: for every `N ≥ 2` and `φ ∈ ℝ`, as
`ε → 0⁺`, the uniform probability on `[-π, π]²` of `B(β, γ) > ε N⁻¹/²` converges to `1 / 2`. -/
theorem tendsto_paramProb_coeffB_gt_eps {N : ℕ} (hN : 2 ≤ N) (φ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        paramProb {p : ℝ × ℝ | ε / Real.sqrt N < coeffB (uniformInitAngle N) φ p.1 p.2})
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / 2)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hθ₀ := uniformInitAngle_mem_Ioc hN
  have hhalf : paramProb {p : ℝ × ℝ | 0 < coeffB (uniformInitAngle N) φ p.1 p.2} = 1 / 2 :=
    prob_coeffB_pos_eq_half hθ₀.1 (lt_of_le_of_lt hθ₀.2 (by linarith [Real.pi_pos])) φ
  rw [← hhalf]
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hu_pos : ∀ᶠ n in atTop, 0 < u n := hu.eventually self_mem_nhdsWithin
  have hu_lim : Tendsto u atTop (nhds 0) := tendsto_nhds_of_tendsto_nhdsWithin hu
  set μ : Measure (ℝ × ℝ) := volume.restrict paramSquare
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, volume_paramSquare]
    exact ENNReal.ofReal_lt_top⟩
  have hind : ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      (volume (S ∩ paramSquare)).toReal = ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂μ := by
    intro S hmS
    rw [integral_indicator hmS, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply hmS]
  have hm_u : ∀ n, MeasurableSet
      {p : ℝ × ℝ | u n / Real.sqrt N < coeffB (uniformInitAngle N) φ p.1 p.2} := fun n ↦
    (isOpen_lt continuous_const (continuous_coeffB (uniformInitAngle N) φ)).measurableSet
  have hm_0 : MeasurableSet {p : ℝ × ℝ | 0 < coeffB (uniformInitAngle N) φ p.1 p.2} :=
    (isOpen_lt continuous_const (continuous_coeffB (uniformInitAngle N) φ)).measurableSet
  have hconv : Tendsto
      (fun n ↦ ∫ p, ({p : ℝ × ℝ | u n / Real.sqrt N <
          coeffB (uniformInitAngle N) φ p.1 p.2}).indicator (fun _ ↦ (1 : ℝ)) p ∂μ)
      atTop
      (nhds (∫ p, ({p : ℝ × ℝ | 0 <
          coeffB (uniformInitAngle N) φ p.1 p.2}).indicator (fun _ ↦ (1 : ℝ)) p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1)
      ?_ ?_
    · intro n
      exact aestronglyMeasurable_const.indicator (hm_u n)
    · intro n
      refine Eventually.of_forall fun p ↦ ?_
      by_cases hp : p ∈ {p : ℝ × ℝ | u n / Real.sqrt N < coeffB (uniformInitAngle N) φ p.1 p.2}
      · rw [indicator_of_mem hp]; norm_num
      · rw [indicator_of_notMem hp]; norm_num
    · refine Eventually.of_forall fun p ↦ ?_
      by_cases hpos : 0 < coeffB (uniformInitAngle N) φ p.1 p.2
      · rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ |
            0 < coeffB (uniformInitAngle N) φ p.1 p.2} from hpos)]
        have hev : ∀ᶠ n in atTop, u n / Real.sqrt N < coeffB (uniformInitAngle N) φ p.1 p.2 := by
          have hlim : Tendsto (fun n ↦ u n / Real.sqrt N) atTop (nhds 0) := by
            simpa using hu_lim.div_const (Real.sqrt N)
          exact hlim.eventually (gt_mem_nhds hpos)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        exact (indicator_of_mem (show p ∈ {p : ℝ × ℝ |
          u n / Real.sqrt N < coeffB (uniformInitAngle N) φ p.1 p.2} from hn)
          (fun _ ↦ (1 : ℝ))).symm
      · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ |
            0 < coeffB (uniformInitAngle N) φ p.1 p.2} from hpos)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hu_pos] with n hn
        have hnot :
            p ∉ {p : ℝ × ℝ | u n / Real.sqrt N < coeffB (uniformInitAngle N) φ p.1 p.2} := by
          change ¬(u n / Real.sqrt N < coeffB (uniformInitAngle N) φ p.1 p.2)
          have hpos_div : (0 : ℝ) < u n / Real.sqrt N := div_pos hn hsq_pos
          linarith [not_lt.mp hpos]
        exact (indicator_of_notMem hnot (fun _ ↦ (1 : ℝ))).symm
  change Tendsto
    (fun n ↦ (volume ({p : ℝ × ℝ | u n / Real.sqrt N <
      coeffB (uniformInitAngle N) φ p.1 p.2} ∩ paramSquare)).toReal / (2 * Real.pi) ^ 2)
    atTop
    (nhds ((volume ({p : ℝ × ℝ | 0 <
      coeffB (uniformInitAngle N) φ p.1 p.2} ∩ paramSquare)).toReal / (2 * Real.pi) ^ 2))
  simp_rw [hind _ (hm_u _), hind _ hm_0]
  exact hconv.div_const _

/-- **Proposition 1 asymptotic half-measure of `Δ(β, γ) > 0`**: for any fixed `θ ∈ (0, π)` and
`φ ∈ ℝ`, as `N → ∞`, the uniform probability on `[-π, π]²` that `G(β, γ)` strictly increases
target probability converges to `1 / 2`. -/
theorem tendsto_paramProb_increment_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) (φ : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        paramProb {p : ℝ × ℝ |
          0 < coeffA (uniformInitAngle N) p.1 * Real.cos θ +
            coeffB (uniformInitAngle N) φ p.1 p.2 * Real.sin θ})
      atTop (nhds (1 / 2)) := by
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ hθπ
  let gLim : ℝ × ℝ → ℝ := fun p ↦ -Real.sin (p.1 / 2) * Real.sin (φ - p.2 + p.1 / 2)
  have hcont_lim : Continuous gLim := by unfold gLim; fun_prop
  have hzero_slice : ∀ β : ℝ, Real.sin (β / 2) ≠ 0 → volume {γ : ℝ | gLim (β, γ) = 0} = 0 := by
    intro β hsinβ
    have hsub : {γ : ℝ | gLim (β, γ) = 0} ⊆ range (fun k : ℤ ↦ φ + β / 2 - k * Real.pi) := by
      intro γ hγ
      simp only [mem_ofPred_eq, gLim] at hγ
      have hsin0 : Real.sin (φ - γ + β / 2) = 0 := by
        rcases mul_eq_zero.mp hγ with h | h
        · exact absurd (neg_eq_zero.mp h) hsinβ
        · exact h
      rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    exact measure_mono_null hsub ((countable_range _).measure_zero volume)
  have hvol_lim : paramProb {p : ℝ × ℝ | 0 < gLim p} = 1 / 2 := by
    set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < gLim p} ∩ paramSquare
    have hmS : MeasurableSet S :=
      (isOpen_lt continuous_const hcont_lim).measurableSet.inter
        (measurableSet_Icc.prod measurableSet_Icc)
    have hvol : volume S = ENNReal.ofReal (2 * Real.pi ^ 2) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hmS]
      have hae : (fun β : ℝ ↦ volume (Prod.mk β ⁻¹' S)) =ᵐ[volume]
          (Icc (-Real.pi) Real.pi).indicator (fun _ ↦ ENNReal.ofReal Real.pi) := by
        filter_upwards [compl_mem_ae_iff.mpr volume_bad_beta_zero] with β hβ
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hβ
        by_cases hmem : β ∈ Icc (-Real.pi) Real.pi
        · rw [indicator_of_mem hmem]
          have hslice : Prod.mk β ⁻¹' S =
              {γ : ℝ | 0 < gLim (β, γ)} ∩ Icc (-Real.pi) Real.pi := by
            ext γ
            simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, S, paramSquare, mem_prod, hmem,
              true_and]
          rw [hslice]
          obtain ⟨hsinβ, _⟩ := sin_cos_half_ne_zero_of_Icc hmem hβ.1 hβ.2.1 hβ.2.2
          exact volume_Icc_pos_eq_pi (hcont_lim.comp (continuous_const.prodMk continuous_id))
            (fun γ ↦ by
              simp only [gLim, show φ - (γ + Real.pi) + β / 2 = (φ - γ + β / 2) - Real.pi by ring,
                Real.sin_sub_pi]
              ring)
            (hzero_slice β hsinβ)
        · rw [indicator_of_notMem hmem]
          have hempty : Prod.mk β ⁻¹' S = ∅ := by
            ext γ
            simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, S, paramSquare, mem_prod, hmem,
              false_and, and_false, mem_empty_iff_false]
          rw [hempty, measure_empty]
      rw [lintegral_congr_ae hae, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (le_of_lt Real.pi_pos)]
      congr 1; ring
    unfold paramProb
    change (volume S).toReal / (2 * Real.pi) ^ 2 = 1 / 2
    rw [hvol, ENNReal.toReal_ofReal (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  rw [← hvol_lim]
  set μ : Measure (ℝ × ℝ) := volume.restrict paramSquare
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, volume_paramSquare]
    exact ENNReal.ofReal_lt_top⟩
  have hind : ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      (volume (S ∩ paramSquare)).toReal = ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂μ := by
    intro S hmS
    rw [integral_indicator hmS, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply hmS]
  have hm_N : ∀ N : ℕ, MeasurableSet {p : ℝ × ℝ |
      0 < coeffA (uniformInitAngle N) p.1 * Real.cos θ +
        coeffB (uniformInitAngle N) φ p.1 p.2 * Real.sin θ} := fun N ↦ by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        coeffA (uniformInitAngle N) p.1 * Real.cos θ +
          coeffB (uniformInitAngle N) φ p.1 p.2 * Real.sin θ) := by
      fun_prop
    exact (isOpen_lt continuous_const hc).measurableSet
  have hm_lim : MeasurableSet {p : ℝ × ℝ | 0 < gLim p} :=
    (isOpen_lt continuous_const hcont_lim).measurableSet
  have hzero_lim : μ {p : ℝ × ℝ | gLim p = 0} = 0 := by
    have hmZ0 : MeasurableSet {p : ℝ × ℝ | gLim p = 0} :=
      (isClosed_eq hcont_lim continuous_const).measurableSet
    have hmZ : MeasurableSet ({p : ℝ × ℝ | gLim p = 0} ∩ paramSquare) :=
      hmZ0.inter (measurableSet_Icc.prod measurableSet_Icc)
    rw [Measure.restrict_apply hmZ0, Measure.volume_eq_prod, Measure.prod_apply hmZ]
    have hae : (fun β : ℝ ↦ volume (Prod.mk β ⁻¹' ({p : ℝ × ℝ | gLim p = 0} ∩ paramSquare)))
        =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr volume_bad_beta_zero] with β hβ
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hβ
      simp only [Pi.zero_apply]
      by_cases hmem : β ∈ Icc (-Real.pi) Real.pi
      · obtain ⟨hsinβ, _⟩ := sin_cos_half_ne_zero_of_Icc hmem hβ.1 hβ.2.1 hβ.2.2
        have hsub : Prod.mk β ⁻¹' ({p : ℝ × ℝ | gLim p = 0} ∩ paramSquare) ⊆
            {γ : ℝ | gLim (β, γ) = 0} := fun γ hγ ↦ hγ.1
        exact measure_mono_null hsub (hzero_slice β hsinβ)
      · have hempty : Prod.mk β ⁻¹' ({p : ℝ × ℝ | gLim p = 0} ∩ paramSquare) = ∅ := by
          ext γ
          simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, paramSquare, mem_prod, hmem,
            false_and, and_false, mem_empty_iff_false]
        rw [hempty, measure_empty]
    rw [lintegral_congr_ae hae]
    simp only [Pi.zero_apply, lintegral_zero]
  have hconv : Tendsto
      (fun N : ℕ ↦ ∫ p, ({p : ℝ × ℝ |
          0 < coeffA (uniformInitAngle N) p.1 * Real.cos θ +
            coeffB (uniformInitAngle N) φ p.1 p.2 * Real.sin θ}).indicator
        (fun _ ↦ (1 : ℝ)) p ∂μ)
      atTop
      (nhds (∫ p, ({p : ℝ × ℝ | 0 < gLim p}).indicator (fun _ ↦ (1 : ℝ)) p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1)
      ?_ ?_
    · intro N; exact aestronglyMeasurable_const.indicator (hm_N N)
    · intro N
      refine Eventually.of_forall fun p ↦ ?_
      by_cases hp : p ∈ {p : ℝ × ℝ |
          0 < coeffA (uniformInitAngle N) p.1 * Real.cos θ +
            coeffB (uniformInitAngle N) φ p.1 p.2 * Real.sin θ}
      · rw [indicator_of_mem hp]; norm_num
      · rw [indicator_of_notMem hp]; norm_num
    · filter_upwards [compl_mem_ae_iff.mpr hzero_lim] with p hp
      simp only [mem_compl_iff, mem_ofPred_eq] at hp
      have hrescaled : Tendsto
          (fun N : ℕ ↦
            (coeffA (uniformInitAngle N) p.1 * Real.cos θ +
              coeffB (uniformInitAngle N) φ p.1 p.2 * Real.sin θ) /
              Real.sin (uniformInitAngle N))
          atTop (nhds (gLim p * Real.sin θ)) := by
        have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hsin_to_zero :
            Tendsto (fun N : ℕ ↦ Real.sin (uniformInitAngle N)) atTop (nhds 0) := by
          refine squeeze_zero_norm' ?_
            (show Tendsto (fun N : ℕ ↦ 2 / Real.sqrt N) atTop (nhds 0) by
              have hsq : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
                Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
              simpa using tendsto_const_nhds.div_atTop hsq)
          filter_upwards [eventually_ge_atTop 1] with N hN
          rw [Real.norm_eq_abs, abs_of_nonneg (by rw [sin_uniformInitAngle hN]; positivity)]
          exact le_of_lt (sin_uniformInitAngle_lt_two_div_sqrt hN)
        have hcos_to_one : Tendsto (fun N : ℕ ↦ Real.cos (uniformInitAngle N)) atTop (nhds 1) := by
          have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 2 * (N : ℝ)⁻¹) atTop (nhds (1 - 2 * 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
          rw [mul_zero, sub_zero] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with N hN
          rw [cos_uniformInitAngle hN, div_eq_mul_inv]
        have hterm1 : Tendsto
            (fun N : ℕ ↦ Real.sin (p.1 / 2) ^ 2 * Real.sin (uniformInitAngle N) * Real.cos θ)
            atTop (nhds 0) := by
          simpa using (tendsto_const_nhds.mul hsin_to_zero).mul_const (Real.cos θ)
        have hterm2 : Tendsto
            (fun N : ℕ ↦
              -(Real.cos (p.1 / 2) * Real.sin (φ - p.2) +
                Real.sin (p.1 / 2) * Real.cos (φ - p.2) * Real.cos (uniformInitAngle N)) *
                Real.sin (p.1 / 2) * Real.sin θ)
            atTop (nhds (gLim p * Real.sin θ)) := by
          have hC : Tendsto
              (fun N : ℕ ↦ Real.cos (p.1 / 2) * Real.sin (φ - p.2) +
                Real.sin (p.1 / 2) * Real.cos (φ - p.2) * Real.cos (uniformInitAngle N))
              atTop
              (nhds (Real.cos (p.1 / 2) * Real.sin (φ - p.2) +
                Real.sin (p.1 / 2) * Real.cos (φ - p.2) * 1)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.mul hcos_to_one)
          have hlim_eq :
              -(Real.cos (p.1 / 2) * Real.sin (φ - p.2) +
                Real.sin (p.1 / 2) * Real.cos (φ - p.2) * 1) * Real.sin (p.1 / 2) * Real.sin θ =
                gLim p * Real.sin θ := by
            simp only [gLim, Real.sin_add]
            ring
          rw [← hlim_eq]
          exact ((hC.neg).mul_const _).mul_const _
        have hsum := hterm1.add hterm2
        rw [zero_add] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with N hN
        have hsin_ne : Real.sin (uniformInitAngle N) ≠ 0 := (sin_uniformInitAngle_pos hN).ne'
        rw [coeffA_eq, coeffB_eq, coeffC_eq]
        field_simp [hsin_ne]
      rcases lt_or_gt_of_ne hp with hneg | hpos
      · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | 0 < gLim p} by
          change ¬0 < gLim p; linarith)]
        have hneg' : gLim p * Real.sin θ < 0 := mul_neg_of_neg_of_pos hneg hsinθ
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 2, hrescaled.eventually (gt_mem_nhds hneg')]
          with N hN hlt
        have hsin_pos := sin_uniformInitAngle_pos hN
        have hnot : p ∉ {p : ℝ × ℝ |
            0 < coeffA (uniformInitAngle N) p.1 * Real.cos θ +
              coeffB (uniformInitAngle N) φ p.1 p.2 * Real.sin θ} := by
          change ¬(0 < coeffA (uniformInitAngle N) p.1 * Real.cos θ +
            coeffB (uniformInitAngle N) φ p.1 p.2 * Real.sin θ)
          intro hgt
          have : 0 < (coeffA (uniformInitAngle N) p.1 * Real.cos θ +
              coeffB (uniformInitAngle N) φ p.1 p.2 * Real.sin θ) /
              Real.sin (uniformInitAngle N) := div_pos hgt hsin_pos
          linarith
        exact (indicator_of_notMem hnot (fun _ ↦ (1 : ℝ))).symm
      · rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | 0 < gLim p} from hpos)]
        have hpos' : 0 < gLim p * Real.sin θ := mul_pos hpos hsinθ
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 2, hrescaled.eventually (lt_mem_nhds hpos')]
          with N hN hgt
        have hsin_pos := sin_uniformInitAngle_pos hN
        have hok : p ∈ {p : ℝ × ℝ |
            0 < coeffA (uniformInitAngle N) p.1 * Real.cos θ +
              coeffB (uniformInitAngle N) φ p.1 p.2 * Real.sin θ} :=
          (div_pos_iff_of_pos_right hsin_pos).mp hgt
        exact (indicator_of_mem hok (fun _ ↦ (1 : ℝ))).symm
  change Tendsto
    (fun N : ℕ ↦ (volume ({p : ℝ × ℝ |
      0 < coeffA (uniformInitAngle N) p.1 * Real.cos θ +
        coeffB (uniformInitAngle N) φ p.1 p.2 * Real.sin θ} ∩ paramSquare)).toReal /
      (2 * Real.pi) ^ 2)
    atTop
    (nhds ((volume ({p : ℝ × ℝ | 0 < gLim p} ∩ paramSquare)).toReal / (2 * Real.pi) ^ 2))
  simp_rw [hind _ (hm_N _), hind _ hm_lim]
  exact hconv.div_const _

/-! ### Exact zero locus of `C(β, γ) = 0` and Appendix A counterexample (`main.tex:450`) -/

/-- Exact zero locus of `C(β, γ)` solved for `cot(β / 2)`:
when `sin(β / 2) ≠ 0` and `sin(φ - γ) ≠ 0`,
`C(β, γ) = 0 ↔ cot(β / 2) = -cot(φ - γ) cos(θ₀)`. -/
theorem coeffC_eq_zero_iff_cot_half_beta {θ₀ φ β γ : ℝ}
    (hsinβ : Real.sin (β / 2) ≠ 0) (hsinφ : Real.sin (φ - γ) ≠ 0) :
    coeffC θ₀ φ β γ = 0 ↔ Real.cot (β / 2) = -Real.cot (φ - γ) * Real.cos θ₀ := by
  rw [coeffC_eq, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  constructor
  · intro h
    field_simp [hsinβ, hsinφ]
    linarith
  · intro h
    have hmul : Real.cos (β / 2) * Real.sin (φ - γ) =
        -(Real.cos (φ - γ) * Real.cos θ₀ * Real.sin (β / 2)) := by
      field_simp [hsinβ, hsinφ] at h
      linarith
    linarith

/-- Exact zero locus of `C(β, γ)` solved for `tan(φ - γ)`:
when `cos(β / 2) ≠ 0` and `cos(φ - γ) ≠ 0`,
`C(β, γ) = 0 ↔ tan(φ - γ) = -tan(β / 2) cos(θ₀)`. -/
theorem coeffC_eq_zero_iff_tan_varphi {θ₀ φ β γ : ℝ}
    (hcosβ : Real.cos (β / 2) ≠ 0) (hcosφ : Real.cos (φ - γ) ≠ 0) :
    coeffC θ₀ φ β γ = 0 ↔ Real.tan (φ - γ) = -Real.tan (β / 2) * Real.cos θ₀ := by
  rw [coeffC_eq, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  constructor
  · intro h
    field_simp [hcosβ, hcosφ]
    linarith
  · intro h
    have hmul : Real.sin (φ - γ) * Real.cos (β / 2) =
        -(Real.sin (β / 2) * Real.cos θ₀ * Real.cos (φ - γ)) := by
      field_simp [hcosβ, hcosφ] at h
      linarith
    linarith

/-- **Formalization Note #2 counterexample (`main.tex:450`, Fig. 7 caption `main.tex:456`)**:
the printed zero-locus formula `φ - γ = 2 cot⁻¹(-cot β cos θ₀)` has `β` and `φ - γ` transposed.
For 8 qubits (`N = 256`), at `β = π / 2` (so `-cot β cos θ₀ = 0` and `2 cot⁻¹(0) = π`), taking
`φ = 0, γ = -π` (so `φ - γ = π`) gives `C(π / 2, -π) = -sin(π / 4) cos(θ₀) < 0 ≠ 0`. -/
theorem appendixA_zero_locus_counterexample :
    coeffC (uniformInitAngle 256) 0 (Real.pi / 2) (-Real.pi) ≠ 0 := by
  rw [coeffC_eq, show (0 : ℝ) - -Real.pi = Real.pi by ring, Real.sin_pi, Real.cos_pi, mul_zero,
    zero_add, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four,
    cos_uniformInitAngle (by norm_num)]
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-! ### Algorithms 1–2: strict monotonicity and `O(√N)` query complexity -/

/-- Along any sequence of QAAOs (`IsQAAOSequence`), the final target probability is strictly
greater than the initial target probability whenever the sequence is nonempty. -/
theorem qaaoSeq_targetProb_gt_of_nonempty
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s₀ t : E} {params : List (ℝ × ℝ)} {ψ : E}
    (hseq : IsQAAOSequence s₀ t params ψ) (hne : params ≠ []) :
    targetProb t ψ < targetProb t (applyQAAOSeq s₀ t params ψ) := by
  induction params generalizing ψ with
  | nil => exact absurd rfl hne
  | cons p ps ih =>
    rcases p with ⟨β, γ⟩
    rw [isQAAOSequence_cons] at hseq
    rcases hseq with ⟨hstep, hrest⟩
    rw [isAmplitudeAmplifying_iff] at hstep
    have h1 : targetProb t ψ < targetProb t (qaaoOp s₀ t β γ ψ) := by linarith
    rw [applyQAAOSeq_cons]
    cases ps with
    | nil => simpa using h1
    | cons p' ps' => exact lt_trans h1 (ih hrest (List.cons_ne_nil _ _))

/-- Along any `IsQAAOSequence`, target probability is nondecreasing. -/
theorem qaaoSeq_targetProb_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s₀ t : E} {params : List (ℝ × ℝ)} {ψ : E}
    (hseq : IsQAAOSequence s₀ t params ψ) :
    targetProb t ψ ≤ targetProb t (applyQAAOSeq s₀ t params ψ) := by
  cases params with
  | nil => simp
  | cons p ps => exact le_of_lt (qaaoSeq_targetProb_gt_of_nonempty hseq (List.cons_ne_nil _ _))

/-- **Algorithm 1–2 quadratic query-complexity bound (`main.tex:206`, `235-239`, `261-292`)**:
if a sequence of `L` unit-preserving iterations `G(β_i, γ_i)` increases target probability by at
least `c / √N` at every step, then `L * (c / √N) ≤ 1 - targetProb t ψ` (so `L ≤ √N / c = O(√N)`). -/
theorem qaaoSeq_length_le_of_step_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s₀ t : E} (hs₀ : ‖s₀‖ = 1) (ht : ‖t‖ = 1)
    {params : List (ℝ × ℝ)} {ψ : E} (hψ : ‖ψ‖ = 1) {N : ℕ} {c : ℝ}
    (hsteps : ∀ k (hk : k < params.length),
      c / Real.sqrt N ≤
        targetProb t (qaaoOp s₀ t (params[k]).1 (params[k]).2
          (applyQAAOSeq s₀ t (params.take k) ψ)) -
        targetProb t (applyQAAOSeq s₀ t (params.take k) ψ)) :
    (params.length : ℝ) * (c / Real.sqrt N) ≤ 1 - targetProb t ψ := by
  have htelescope :
      (params.length : ℝ) * (c / Real.sqrt N) ≤
        targetProb t (applyQAAOSeq s₀ t params ψ) - targetProb t ψ := by
    induction params generalizing ψ with
    | nil => simp
    | cons p ps ih =>
      have h0 : c / Real.sqrt N ≤
          targetProb t (qaaoOp s₀ t p.1 p.2 ψ) - targetProb t ψ := by
        simpa using hsteps 0 (Nat.zero_lt_succ _)
      have hrest : ∀ k (hk : k < ps.length),
          c / Real.sqrt N ≤
            targetProb t (qaaoOp s₀ t (ps[k]).1 (ps[k]).2
              (applyQAAOSeq s₀ t (ps.take k) (qaaoOp s₀ t p.1 p.2 ψ))) -
            targetProb t (applyQAAOSeq s₀ t (ps.take k) (qaaoOp s₀ t p.1 p.2 ψ)) := by
        intro k hk
        have h := hsteps (k + 1) (Nat.succ_lt_succ hk)
        simpa [List.take_succ_cons] using h
      have hψ' : ‖qaaoOp s₀ t p.1 p.2 ψ‖ = 1 := by rw [norm_qaaoOp hs₀ ht, hψ]
      have hih := ih hψ' hrest
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, applyQAAOSeq_cons]
      linarith
  have hle_one : targetProb t (applyQAAOSeq s₀ t params ψ) ≤ 1 :=
    targetProb_le_one ht (by rw [norm_applyQAAOSeq hs₀ ht, hψ])
  linarith

/-! ### Noise resilience for `δ`-near-optimal parameters (`main.tex:327-332`, Eq. (`eq:ex`)) -/

/-- **Parameter perturbation resilience (`main.tex:327-332`, Eq. (`eq:ex`))**:
whenever `|β - π| ≤ δ` and `|(φ - γ) - π| ≤ δ` with `δ ∈ [0, π / 2)` and `θ₀ ∈ (0, π / 2)`,
`B(β, γ)` satisfies the explicit lower bound
`sin θ₀ · cos(δ / 2) · (cos(δ / 2) cos δ cos θ₀ - sin(δ / 2) sin δ)`.
In particular, whenever `sin(δ / 2) sin δ < cos(δ / 2) cos δ cos θ₀`, every `δ`-perturbed
iteration around the Grover parameters `(π, π)` satisfies `B(β, γ) > 0`. -/
theorem coeffB_ge_of_near_grover {θ₀ φ β γ δ : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hδ₀ : 0 ≤ δ) (hδ_lt : δ < Real.pi / 2)
    (hβ : |β - Real.pi| ≤ δ) (hφ : |(φ - γ) - Real.pi| ≤ δ) :
    Real.sin θ₀ * Real.cos (δ / 2) *
        (Real.cos (δ / 2) * Real.cos δ * Real.cos θ₀ - Real.sin (δ / 2) * Real.sin δ) ≤
      coeffB θ₀ φ β γ := by
  set u : ℝ := β - Real.pi
  set v : ℝ := (φ - γ) - Real.pi
  have hu : |u| ≤ δ := hβ
  have hv : |v| ≤ δ := hφ
  have hsinθ₀ : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  have hcosθ₀ : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₀_lt⟩
  have hβ_eq : β / 2 = Real.pi / 2 + u / 2 := by simp [u]; ring
  have hφ_eq : φ - γ = Real.pi + v := by simp [v]
  have hsin_hb : Real.sin (β / 2) = Real.cos (u / 2) := by
    rw [hβ_eq, add_comm, Real.sin_add_pi_div_two]
  have hcos_hb : Real.cos (β / 2) = -Real.sin (u / 2) := by
    rw [hβ_eq, add_comm, Real.cos_add_pi_div_two]
  have hsin_φ : Real.sin (φ - γ) = -Real.sin v := by
    rw [hφ_eq, add_comm, Real.sin_add_pi]
  have hcos_φ : Real.cos (φ - γ) = -Real.cos v := by
    rw [hφ_eq, add_comm, Real.cos_add_pi]
  have hB_eq : coeffB θ₀ φ β γ =
      Real.sin θ₀ *
        (Real.cos (u / 2) ^ 2 * Real.cos v * Real.cos θ₀ -
          (1 / 2 : ℝ) * Real.sin u * Real.sin v) := by
    have hsinu : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      have h := Real.sin_two_mul (u / 2)
      rwa [show 2 * (u / 2) = u by ring] at h
    rw [coeffB_eq, coeffC_eq, hsin_hb, hcos_hb, hsin_φ, hcos_φ, hsinu]
    ring
  have hlhs_eq :
      Real.sin θ₀ * Real.cos (δ / 2) *
          (Real.cos (δ / 2) * Real.cos δ * Real.cos θ₀ - Real.sin (δ / 2) * Real.sin δ) =
        Real.sin θ₀ *
          (Real.cos (δ / 2) ^ 2 * Real.cos δ * Real.cos θ₀ -
            (1 / 2 : ℝ) * Real.sin δ * Real.sin δ) := by
    have hsinδ : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
      have h := Real.sin_two_mul (δ / 2)
      rwa [show 2 * (δ / 2) = δ by ring] at h
    rw [hsinδ]
    ring
  rw [hB_eq, hlhs_eq]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hsinθ₀)
  have hcos_u : Real.cos (δ / 2) ≤ Real.cos (u / 2) := by
    rw [← Real.cos_abs (u / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have hcos_v : Real.cos δ ≤ Real.cos v := by
    rw [← Real.cos_abs v]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hv
  have hsin_bound : ∀ x : ℝ, |x| ≤ δ → |Real.sin x| ≤ Real.sin δ := fun x hx ↦ by
    rw [abs_le] at hx ⊢
    constructor
    · have h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx.1
      rwa [Real.sin_neg] at h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx.2
  have hsin_u : |Real.sin u| ≤ Real.sin δ := hsin_bound u hu
  have hsin_v : |Real.sin v| ≤ Real.sin δ := hsin_bound v hv
  have hcos_δ2_pos : 0 < Real.cos (δ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_δ_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ_lt⟩
  have hsin_δ_nn : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ₀ (by linarith [Real.pi_pos])
  have hprod_sin : Real.sin u * Real.sin v ≤ Real.sin δ * Real.sin δ := by
    calc Real.sin u * Real.sin v ≤ |Real.sin u * Real.sin v| := le_abs_self _
      _ = |Real.sin u| * |Real.sin v| := abs_mul _ _
      _ ≤ Real.sin δ * Real.sin δ := mul_le_mul hsin_u hsin_v (abs_nonneg _) hsin_δ_nn
  have hcos_u_sq : Real.cos (δ / 2) ^ 2 ≤ Real.cos (u / 2) ^ 2 := by nlinarith
  have hprod_cos : Real.cos (δ / 2) ^ 2 * Real.cos δ ≤ Real.cos (u / 2) ^ 2 * Real.cos v :=
    mul_le_mul hcos_u_sq hcos_v (le_of_lt hcos_δ_pos) (sq_nonneg _)
  nlinarith

end Papers.arxiv_2105_09559

end

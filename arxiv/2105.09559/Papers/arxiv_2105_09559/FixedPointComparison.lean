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
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Point Quantum Search Comparison and Appendix C Foundations

Formalization of Grover's `π / 3` fixed-point algorithm (`main.tex:160, 349`, Fig. 4(B)) and the
general Yoder–Low–Chuang (YLC) fixed-point search parameterization (`main.tex:354-379, 521-579`,
Eq. (`eq:fpa_pg`)) of Hyeokjea Kwon and Joonwoo Bae, *Quantum Amplitude Amplification Operators*
(`arXiv:2105.09559`).

## Main definitions

* `chebyshevReal`: real-order Chebyshev extension `T_r(x) = cosh(r * arcosh x)` for `x ≥ 1`.
* `ylcEta`, `ylcAlpha`, `ylcIteration`, `ylcParams`: Yoder–Low–Chuang fixed-point search phase
  parameters (`L = 2 ℓ + 1` queries, error bound `δ ∈ (0, 1)`).

## Main results

* `increment_pi_div_three_general`, `increment_pi_div_three`, `pi_div_three_query_lower_bound`:
  Grover's `π / 3` fixed-point algorithm contracts failure probability `ε ↦ ε³`, has single-step
  increment `(N - 1)(2 N - 1) / N³ < 2 / N`, and requires `Ω(N)` queries (no quadratic speedup).
* `chebyshevReal_nat_eq_T`, `qaaoOp_neg_params_targetProb`, `exp_neg_I_two_arctan_inv`: Chebyshev
  agreement, conjugation symmetry of `G(±β, ±γ)`, and Weierstrass phase formula.
* `ylc_eta_eight_qubit_bounds`: certified bracket on `√(1 - ylcEta 43 (316 / 1000) ^ 2)`.
* `appendixC_eq_fpa_pg_L_vs_K_discrepancy`: Formalization Note #5 witness distinguishing the
  printed `K* = 21` denominator in Eq. (`eq:fpa_pg`) (`main.tex:529-531`) from `L = 2 K* + 1 = 43`
  used in Table 2.
-/

public section

namespace Papers.arxiv_2105_09559

open scoped Real InnerProductSpace

/-! ### Section 1: Grover's `π / 3` Fixed-Point Quantum Search (`main.tex:160, 349`) -/

/-- **Grover's `π / 3` fixed-point contractivity identity**:
for any state `|s(θ, 0)⟩`, applying `G(π / 3, π / 3)` around `|s₀⟩ = |s(θ, 0)⟩` gives
`Δ(π / 3, π / 3) = sin²(θ / 2) cos²(θ / 2) (1 + cos²(θ / 2))` and updates target probability
`p = sin²(θ / 2) = 1 - ε` to `1 - ε³ = 1 - (1 - sin²(θ / 2))³`. -/
theorem increment_pi_div_three_general
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0) (θ : ℝ) :
    increment t tPerp θ θ 0 (Real.pi / 3) (Real.pi / 3) =
        Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 * (1 + Real.cos (θ / 2) ^ 2) ∧
      targetProb t
        (qaaoOp (twoDimState t tPerp θ 0) t (Real.pi / 3) (Real.pi / 3)
          (twoDimState t tPerp θ 0)) =
        1 - (1 - Real.sin (θ / 2) ^ 2) ^ 3 := by
  have hinc := increment_eq_sim ht htp hperp θ θ 0 (Real.pi / 3) (Real.pi / 3)
  rw [coeffA_eq, coeffB_eq, coeffC_eq, zero_sub, Real.sin_neg, Real.cos_neg,
    show Real.pi / 3 / 2 = Real.pi / 6 by ring,
    Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sin_pi_div_three, Real.cos_pi_div_three] at hinc
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact h
  have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact h
  have hΔ : increment t tPerp θ θ 0 (Real.pi / 3) (Real.pi / 3) =
      Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 * (1 + Real.cos (θ / 2) ^ 2) := by
    rw [hinc, hsin2, hcos2]
    have h1 : -(Real.sqrt 3 / 2 * -(Real.sqrt 3 / 2) + 1 / 2 * (1 / 2) *
        (2 * Real.cos (θ / 2) ^ 2 - 1)) =
        3 / 4 - 1 / 4 * (2 * Real.cos (θ / 2) ^ 2 - 1) := by
      have : Real.sqrt 3 / 2 * -(Real.sqrt 3 / 2) = -(Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
      rw [this, hsq3]; ring
    rw [h1]
    ring
  refine ⟨hΔ, ?_⟩
  rw [increment_eq, targetProb_twoDimState ht hperp] at hΔ
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  have hc : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by linarith
  rw [hc] at hΔ
  linarith

/-- **Single-step increment of Grover's `π / 3` algorithm on an `N`-item uniform state**
(`main.tex:160, 349`):
`Δ(π / 3, π / 3) = (N - 1)(2 N - 1) / N³`, `p₁ = 1 - (1 - 1 / N)³`, and `0 < Δ < 2 / N`,
confirming that the increment scales as `O(N⁻¹)` rather than `Ω(N⁻¹/²)`. -/
theorem increment_pi_div_three
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {N : ℕ} (hN : 2 ≤ N) :
    let θ₀ := uniformInitAngle N
    increment t tPerp θ₀ θ₀ 0 (Real.pi / 3) (Real.pi / 3) =
        ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / (N : ℝ) ^ 3 ∧
      targetProb t
        (qaaoOp (twoDimState t tPerp θ₀ 0) t (Real.pi / 3) (Real.pi / 3)
          (twoDimState t tPerp θ₀ 0)) =
        1 - (1 - 1 / (N : ℝ)) ^ 3 ∧
      0 < increment t tPerp θ₀ θ₀ 0 (Real.pi / 3) (Real.pi / 3) ∧
      increment t tPerp θ₀ θ₀ 0 (Real.pi / 3) (Real.pi / 3) < 2 / (N : ℝ) := by
  intro θ₀
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsin_sq : Real.sin (θ₀ / 2) ^ 2 = 1 / (N : ℝ) := by
    rw [sin_half_uniformInitAngle hN1, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), one_div]
  have hcos_sq : Real.cos (θ₀ / 2) ^ 2 = ((N : ℝ) - 1) / (N : ℝ) := by
    have hsc := Real.sin_sq_add_cos_sq (θ₀ / 2)
    rw [hsin_sq] at hsc
    have hmul : 1 + Real.cos (θ₀ / 2) ^ 2 * (N : ℝ) = (N : ℝ) := by
      field_simp [hNpos.ne'] at hsc
      linarith
    rw [eq_div_iff hNpos.ne']
    linarith
  obtain ⟨hΔ, hp⟩ := increment_pi_div_three_general ht htp hperp θ₀
  have hΔ_eq : increment t tPerp θ₀ θ₀ 0 (Real.pi / 3) (Real.pi / 3) =
      ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / (N : ℝ) ^ 3 := by
    rw [hΔ, hsin_sq, hcos_sq]
    field_simp [hNpos.ne']
    ring
  have hp_eq : targetProb t
      (qaaoOp (twoDimState t tPerp θ₀ 0) t (Real.pi / 3) (Real.pi / 3)
        (twoDimState t tPerp θ₀ 0)) =
      1 - (1 - 1 / (N : ℝ)) ^ 3 := by
    rw [hp, hsin_sq]
  refine ⟨hΔ_eq, hp_eq, ?_, ?_⟩
  · rw [hΔ_eq]
    have hnum : 0 < ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) := by nlinarith
    exact div_pos hnum (pow_pos hNpos 3)
  · rw [hΔ_eq, div_lt_div_iff₀ (pow_pos hNpos 3) hNpos]
    nlinarith

/-- **No quadratic speedup for Grover's recursive `π / 3` algorithm (`main.tex:349`)**:
reaching target probability `1 - (1 - 1 / N) ^ M ≥ 1 / 2` from initial probability `1 / N`
requires `M ≥ (N - 1) log 2 = Ω(N)` oracle evaluations. -/
theorem pi_div_three_query_lower_bound {N M : ℕ} (hN : 2 ≤ N)
    (hprob : (1 / 2 : ℝ) ≤ 1 - (1 - 1 / (N : ℝ)) ^ M) :
    ((N : ℝ) - 1) * Real.log 2 ≤ (M : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hbase_pos : 0 < 1 - 1 / (N : ℝ) := by
    rw [sub_pos, div_lt_one hNpos]
    exact_mod_cast (by omega : 1 < N)
  have hpow_le : (1 - 1 / (N : ℝ)) ^ M ≤ (2 : ℝ)⁻¹ := by linarith
  have hinv_eq : (1 - 1 / (N : ℝ))⁻¹ = 1 + 1 / ((N : ℝ) - 1) := by
    field_simp [hNpos.ne', hNm1_pos.ne']
    ring
  have h2_le : (2 : ℝ) ≤ (1 + 1 / ((N : ℝ) - 1)) ^ M := by
    have h1 : (2 : ℝ) ≤ ((1 - 1 / (N : ℝ)) ^ M)⁻¹ := by
      have hpos := pow_pos hbase_pos M
      rw [le_inv_comm₀ (by norm_num) hpos]
      exact hpow_le
    rw [← inv_pow, hinv_eq] at h1
    exact h1
  have hexp_le : (1 + 1 / ((N : ℝ) - 1)) ^ M ≤ Real.exp ((M : ℝ) / ((N : ℝ) - 1)) := by
    have hstep : 1 + 1 / ((N : ℝ) - 1) ≤ Real.exp (1 / ((N : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((N : ℝ) - 1))]
    calc (1 + 1 / ((N : ℝ) - 1)) ^ M
        ≤ Real.exp (1 / ((N : ℝ) - 1)) ^ M :=
          pow_le_pow_left₀ (by positivity) hstep M
      _ = Real.exp ((M : ℝ) * (1 / ((N : ℝ) - 1))) := (Real.exp_nat_mul _ M).symm
      _ = Real.exp ((M : ℝ) / ((N : ℝ) - 1)) := by ring_nf
  have hlog : Real.log 2 ≤ (M : ℝ) / ((N : ℝ) - 1) := by
    have h := Real.log_le_log (by norm_num) (h2_le.trans hexp_le)
    rwa [Real.log_exp] at h
  have hmul := (le_div_iff₀ hNm1_pos).mp hlog
  linarith

/-! ### Section 2: Yoder–Low–Chuang Fixed-Point Search & Appendix C (`main.tex:354-379, 521-579`) -/

/-- Real-order Chebyshev extension `T_r(x) = cosh(r * arcosh x)` for `x ≥ 1`
(Appendix C, `main.tex:527-531`). -/
noncomputable def chebyshevReal (r x : ℝ) : ℝ :=
  Real.cosh (r * Real.arcosh x)

/-- Formula for `chebyshevReal`. -/
theorem chebyshevReal_eq (r x : ℝ) : chebyshevReal r x = Real.cosh (r * Real.arcosh x) := by rfl

/-- On natural orders `k : ℕ` and arguments `x ≥ 1`, `chebyshevReal k x` coincides with the
Mathlib Chebyshev polynomial of the first kind `Polynomial.Chebyshev.T ℝ k`. -/
theorem chebyshevReal_nat_eq_T (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    chebyshevReal k x = (Polynomial.Chebyshev.T ℝ k).eval x := by
  rw [chebyshevReal_eq]
  have h := Polynomial.Chebyshev.T_real_cosh (n := (k : ℤ)) (θ := Real.arcosh x)
  rw [Real.cosh_arcosh hx] at h
  simpa using h.symm

/-- For `r > 0` and `x > 1`, `chebyshevReal r x > 1`. -/
theorem chebyshevReal_gt_one {r x : ℝ} (hr : 0 < r) (hx : 1 < x) : 1 < chebyshevReal r x := by
  rw [chebyshevReal_eq]
  have ha : 0 < r * Real.arcosh x := mul_pos hr (Real.arcosh_pos hx)
  have h1 : (1 : ℝ) = Real.cosh 0 := Real.cosh_zero.symm
  have h2 : Real.cosh 0 < Real.cosh (r * Real.arcosh x) := by
    rw [Real.cosh_lt_cosh, abs_zero, abs_of_pos ha]
    exact ha
  linarith

/-- Parameter `η = (T_{1 / L}(1 / δ))⁻¹` in Yoder–Low–Chuang fixed-point search
(Appendix C, `main.tex:531`, with query count `L = 2 ℓ + 1`). -/
noncomputable def ylcEta (L : ℕ) (δ : ℝ) : ℝ :=
  (chebyshevReal (1 / (L : ℝ)) (1 / δ))⁻¹

/-- Phase angle `α_j = 2 arctan((tan(2 π j / L) √(1 - η²))⁻¹)` in Yoder–Low–Chuang fixed-point
search (Appendix C, Eq. (`eq:fpa_pg`), `main.tex:529`). -/
noncomputable def ylcAlpha (L : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  2 * Real.arctan ((Real.tan (2 * Real.pi * (j : ℝ) / (L : ℝ)) *
    Real.sqrt (1 - ylcEta L δ ^ 2))⁻¹)

/-- The `j`-th iteration pair `(β_j, γ_j) = (α_j, α_{ℓ + 1 - j})` (`1 ≤ j ≤ ℓ`) in YLC fixed-point
search with `L = 2 ℓ + 1` queries (`main.tex:529`). -/
noncomputable def ylcIteration (ell : ℕ) (δ : ℝ) (j : ℕ) : ℝ × ℝ :=
  (ylcAlpha (2 * ell + 1) δ j, ylcAlpha (2 * ell + 1) δ (ell + 1 - j))

/-- The full `ℓ`-iteration parameter sequence `[(β_1, γ_1), …, (β_ℓ, γ_ℓ)]` of the YLC fixed-point
quantum search algorithm (`L = 2 ℓ + 1` queries, error bound `δ`). -/
noncomputable def ylcParams (ell : ℕ) (δ : ℝ) : List (ℝ × ℝ) :=
  (List.range ell).map (fun i ↦ ylcIteration ell δ (i + 1))

/-- Formula for `ylcEta`. -/
theorem ylcEta_eq (L : ℕ) (δ : ℝ) :
    ylcEta L δ = (chebyshevReal (1 / (L : ℝ)) (1 / δ))⁻¹ := by rfl

/-- Formula for `ylcAlpha`. -/
theorem ylcAlpha_eq (L : ℕ) (δ : ℝ) (j : ℕ) :
    ylcAlpha L δ j =
      2 * Real.arctan ((Real.tan (2 * Real.pi * (j : ℝ) / (L : ℝ)) *
        Real.sqrt (1 - ylcEta L δ ^ 2))⁻¹) := by rfl

/-- Formula for `ylcIteration`. -/
theorem ylcIteration_eq (ell : ℕ) (δ : ℝ) (j : ℕ) :
    ylcIteration ell δ j =
      (ylcAlpha (2 * ell + 1) δ j, ylcAlpha (2 * ell + 1) δ (ell + 1 - j)) := by rfl

/-- Formula for `ylcParams`. -/
theorem ylcParams_eq (ell : ℕ) (δ : ℝ) :
    ylcParams ell δ = (List.range ell).map (fun i ↦ ylcIteration ell δ (i + 1)) := by rfl

/-- Length of `ylcParams ell δ`. -/
theorem ylcParams_length (ell : ℕ) (δ : ℝ) : (ylcParams ell δ).length = ell := by
  simp [ylcParams]

/-- **Complex-conjugation symmetry of generalized Grover sequences**:
starting from any real-amplitude initial state `|s₀⟩ = |s(θ₀, 0)⟩`, negating every phase pair
`(β_j, γ_j) ↦ (-β_j, -γ_j)` conjugates the `{|t⟩, |t^⊥⟩}` coordinates at every step and therefore
preserves `targetProb` identically (connecting Table 2's `φ` column sign convention to
`G(β, γ) = D(β) R(γ)`). -/
theorem qaaoOp_neg_params_targetProb
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    (θ₀ : ℝ) (params : List (ℝ × ℝ)) :
    let s₀ := twoDimState t tPerp θ₀ 0
    targetProb t (applyQAAOSeq s₀ t (params.map (fun p ↦ (-p.1, -p.2))) s₀) =
      targetProb t (applyQAAOSeq s₀ t params s₀) := by
  intro s₀
  have hs₀ : ‖s₀‖ = 1 := norm_twoDimState ht htp hperp θ₀ 0
  have hs₀_eq : s₀ = (Real.sin (θ₀ / 2) : ℂ) • t + (Real.cos (θ₀ / 2) : ℂ) • tPerp := by
    simp only [s₀, twoDimState_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  have hstep : ∀ (β γ : ℝ) (a b : ℂ),
      ∃ a' b' : ℂ,
        qaaoOp s₀ t β γ (a • t + b • tPerp) = a' • t + b' • tPerp ∧
        qaaoOp s₀ t (-β) (-γ) ((starRingEnd ℂ a) • t + (starRingEnd ℂ b) • tPerp) =
          (starRingEnd ℂ a') • t + (starRingEnd ℂ b') • tPerp := by
    intro β γ a b
    have horacle : ∀ (g : ℝ) (x y : ℂ),
        oracleOp t g (x • t + y • tPerp) = (x * Complex.exp (-Complex.I * g)) • t + y • tPerp := by
      intro g x y
      rw [oracleOp_eq, map_add, map_smul, map_smul, phaseShiftOp_self ht,
        phaseShiftOp_of_inner_zero ht hperp, smul_smul]
    have hinner : ∀ x y : ℂ,
        ⟪s₀, x • t + y • tPerp⟫_ℂ =
          (Real.sin (θ₀ / 2) : ℂ) * x + (Real.cos (θ₀ / 2) : ℂ) * y := by
      intro x y
      have hperp' : ⟪tPerp, t⟫_ℂ = 0 := by rw [← inner_conj_symm, hperp, map_zero]
      have htt : ⟪t, t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ht]; simp
      have htpp : ⟪tPerp, tPerp⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, htp]; simp
      rw [hs₀_eq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hperp, hperp', htt, htpp, mul_zero, add_zero, zero_add, mul_one, Complex.conj_ofReal]
      ring
    have hqaao : ∀ (b_ g_ : ℝ) (x y : ℂ),
        qaaoOp s₀ t b_ g_ (x • t + y • tPerp) =
          (x * Complex.exp (-Complex.I * g_) +
              (Complex.exp (-Complex.I * b_) - 1) *
                ((Real.sin (θ₀ / 2) : ℂ) * (x * Complex.exp (-Complex.I * g_)) +
                  (Real.cos (θ₀ / 2) : ℂ) * y) * (Real.sin (θ₀ / 2) : ℂ)) • t +
          (y +
              (Complex.exp (-Complex.I * b_) - 1) *
                ((Real.sin (θ₀ / 2) : ℂ) * (x * Complex.exp (-Complex.I * g_)) +
                  (Real.cos (θ₀ / 2) : ℂ) * y) * (Real.cos (θ₀ / 2) : ℂ)) • tPerp := by
      intro b_ g_ x y
      rw [qaaoOp_apply, horacle, diffusionOp_eq, phaseShiftOp_apply hs₀, hinner, smul_smul]
      set c := (Complex.exp (-Complex.I * b_) - 1) *
        ((Real.sin (θ₀ / 2) : ℂ) * (x * Complex.exp (-Complex.I * g_)) +
          (Real.cos (θ₀ / 2) : ℂ) * y)
      change (x * Complex.exp (-Complex.I * g_)) • t + y • tPerp + c • s₀ = _
      rw [hs₀_eq]
      module
    have hconj_exp : ∀ r : ℝ,
        starRingEnd ℂ (Complex.exp (-Complex.I * (r : ℂ))) =
          Complex.exp (-Complex.I * ((-r : ℝ) : ℂ)) := by
      intro r
      rw [← Complex.exp_conj]
      congr 1
      simp
    refine ⟨_, _, hqaao β γ a b, ?_⟩
    rw [hqaao (-β) (-γ) (starRingEnd ℂ a) (starRingEnd ℂ b)]
    congr 1
    · congr 1
      simp only [map_add, map_mul, map_sub, map_one, Complex.conj_ofReal, hconj_exp]
    · congr 1
      simp only [map_add, map_mul, map_sub, map_one, Complex.conj_ofReal, hconj_exp]
  have hind : ∀ (ps : List (ℝ × ℝ)) (a b : ℂ),
      ∃ a' b' : ℂ,
        applyQAAOSeq s₀ t ps (a • t + b • tPerp) = a' • t + b' • tPerp ∧
        applyQAAOSeq s₀ t (ps.map (fun p ↦ (-p.1, -p.2)))
          ((starRingEnd ℂ a) • t + (starRingEnd ℂ b) • tPerp) =
          (starRingEnd ℂ a') • t + (starRingEnd ℂ b') • tPerp := by
    intro ps
    induction ps with
    | nil =>
      intro a b
      exact ⟨a, b, by simp, by simp⟩
    | cons p rest ih =>
      intro a b
      obtain ⟨a₁, b₁, h1, h1c⟩ := hstep p.1 p.2 a b
      obtain ⟨a₂, b₂, h2, h2c⟩ := ih a₁ b₁
      refine ⟨a₂, b₂, ?_, ?_⟩
      · simpa [applyQAAOSeq_cons, h1] using h2
      · simpa [List.map_cons, applyQAAOSeq_cons, h1c] using h2c
  obtain ⟨a', b', h1, h1c⟩ := hind params (Real.sin (θ₀ / 2) : ℂ) (Real.cos (θ₀ / 2) : ℂ)
  rw [show (starRingEnd ℂ (Real.sin (θ₀ / 2) : ℂ)) • t +
      (starRingEnd ℂ (Real.cos (θ₀ / 2) : ℂ)) • tPerp = s₀ by
    simp only [Complex.conj_ofReal, hs₀_eq]] at h1c
  rw [← hs₀_eq] at h1
  rw [h1, h1c, targetProb_eq, targetProb_eq]
  have htt : ⟪t, t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ht]; simp
  simp only [inner_add_right, inner_smul_right, htt, hperp, mul_zero, add_zero, mul_one,
    Complex.norm_conj]

/-- **Exact Weierstrass phase formula**: for every `x ≠ 0`,
`exp(-i * 2 arctan(x⁻¹)) = ((x² - 1) / (x² + 1)) + ((-2 x) / (x² + 1)) * i`. -/
theorem exp_neg_I_two_arctan_inv {x : ℝ} (hx : x ≠ 0) :
    Complex.exp (-Complex.I * ((2 * Real.arctan x⁻¹ : ℝ) : ℂ)) =
      (((x ^ 2 - 1) / (x ^ 2 + 1) : ℝ) : ℂ) +
        (((-2 * x) / (x ^ 2 + 1) : ℝ) : ℂ) * Complex.I := by
  have harg : -Complex.I * ((2 * Real.arctan x⁻¹ : ℝ) : ℂ) =
      ((-(2 * Real.arctan x⁻¹) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_two_mul', Real.sin_two_mul,
    Real.cos_arctan, Real.sin_arctan]
  have hpos : 0 < 1 + (x⁻¹) ^ 2 := by positivity
  have hx2 : 0 < x ^ 2 + 1 := by positivity
  have hsq : Real.sqrt (1 + (x⁻¹) ^ 2) ^ 2 = 1 + (x⁻¹) ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hre : (1 / Real.sqrt (1 + (x⁻¹) ^ 2)) ^ 2 - (x⁻¹ / Real.sqrt (1 + (x⁻¹) ^ 2)) ^ 2 =
      (x ^ 2 - 1) / (x ^ 2 + 1) := by
    rw [div_pow, div_pow, hsq]
    field_simp [hx, hpos.ne', hx2.ne']
  have him : -(2 * (x⁻¹ / Real.sqrt (1 + (x⁻¹) ^ 2)) * (1 / Real.sqrt (1 + (x⁻¹) ^ 2))) =
      (-2 * x) / (x ^ 2 + 1) := by
    have hmul : Real.sqrt (1 + (x⁻¹) ^ 2) * Real.sqrt (1 + (x⁻¹) ^ 2) = 1 + (x⁻¹) ^ 2 :=
      Real.mul_self_sqrt (le_of_lt hpos)
    have h1 : 2 * (x⁻¹ / Real.sqrt (1 + (x⁻¹) ^ 2)) * (1 / Real.sqrt (1 + (x⁻¹) ^ 2)) =
        2 * x⁻¹ / (Real.sqrt (1 + (x⁻¹) ^ 2) * Real.sqrt (1 + (x⁻¹) ^ 2)) := by ring
    rw [h1, hmul]
    field_simp [hx, hpos.ne', hx2.ne']
  rw [hre, him]

/-- Strict monotonicity of `w ↦ w ^ n + (w ^ n)⁻¹` for `1 ≤ w` and `1 ≤ n`. -/
private theorem pow_add_inv_strictMono {n : ℕ} (hn : 1 ≤ n) {u v : ℝ} (hu : 1 ≤ u) (huv : u < v) :
    u ^ n + (u ^ n)⁻¹ < v ^ n + (v ^ n)⁻¹ := by
  have hup : 0 < u ^ n := pow_pos (by linarith) n
  have hvp : 0 < v ^ n := pow_pos (by linarith) n
  have hlt : u ^ n < v ^ n := pow_lt_pow_left₀ huv (by linarith) (by omega)
  have hu1 : 1 ≤ u ^ n := one_le_pow₀ hu
  have hdiff : (v ^ n + (v ^ n)⁻¹) - (u ^ n + (u ^ n)⁻¹) =
      (v ^ n - u ^ n) * (u ^ n * v ^ n - 1) / (u ^ n * v ^ n) := by
    field_simp [hup.ne', hvp.ne']
    ring
  have hpos : 0 < (v ^ n - u ^ n) * (u ^ n * v ^ n - 1) / (u ^ n * v ^ n) := by
    apply div_pos
    · exact mul_pos (by linarith) (by nlinarith)
    · exact mul_pos hup hvp
  linarith

/-- Certified rational bracket on `√(1 - ylcEta 43 (316 / 1000) ^ 2)` (`L = 43, δ = 0.316`,
Table 2) proved from `w_lo ^ 43 + w_lo ^ (-43) < 500 / 79 < w_hi ^ 43 + w_hi ^ (-43)`. -/
theorem ylc_eta_eight_qubit_bounds :
    (4227 / 100000 : ℝ) ≤ Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ∧
      Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ≤ (4229 / 100000 : ℝ) := by
  set u : ℝ := (1 / (43 : ℝ)) * Real.arcosh (1 / (316 / 1000 : ℝ))
  set w : ℝ := Real.exp u
  have h1d : (1 : ℝ) < 1 / (316 / 1000 : ℝ) := by norm_num
  have hu_pos : 0 < u := mul_pos (by norm_num) (Real.arcosh_pos h1d)
  have hw_gt1 : 1 < w := Real.one_lt_exp_iff.mpr hu_pos
  have hw43_eq : w ^ 43 + (w ^ 43)⁻¹ = 500 / 79 := by
    have hexp43 : w ^ 43 = Real.exp (Real.arcosh (1 / (316 / 1000 : ℝ))) := by
      rw [show w ^ 43 = Real.exp ((43 : ℕ) * u) from (Real.exp_nat_mul u 43).symm]
      congr 1
      simp only [u]; push_cast; ring
    have hcosh : (w ^ 43 + (w ^ 43)⁻¹) / 2 = Real.cosh (Real.arcosh (1 / (316 / 1000 : ℝ))) := by
      rw [hexp43, ← Real.exp_neg, Real.cosh_eq]
    rw [Real.cosh_arcosh (le_of_lt h1d)] at hcosh
    linarith
  have hw_lo : (104321 / 100000 : ℝ) ≤ w := by
    by_contra hlt
    push Not at hlt
    have hmono := pow_add_inv_strictMono (n := 43) (by omega) (le_of_lt hw_gt1) hlt
    rw [hw43_eq] at hmono
    norm_num at hmono
  have hw_hi : w ≤ (104322 / 100000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hmono := pow_add_inv_strictMono (n := 43) (by omega) (by norm_num) hlt
    rw [hw43_eq] at hmono
    norm_num at hmono
  have heta_inv_eq : (ylcEta 43 (316 / 1000))⁻¹ = (w + w⁻¹) / 2 := by
    rw [ylcEta_eq, inv_inv, chebyshevReal_eq, Real.cosh_eq, Real.exp_neg]
    rfl
  have heta_inv_lo : ((104321 / 100000 : ℝ) + (104321 / 100000 : ℝ)⁻¹) / 2 ≤
      (ylcEta 43 (316 / 1000))⁻¹ := by
    rw [heta_inv_eq]
    rcases eq_or_lt_of_le hw_lo with heq | hlt
    · rw [heq]
    · have h := pow_add_inv_strictMono (n := 1) le_rfl (by norm_num) hlt
      simp only [pow_one] at h
      linarith
  have heta_inv_hi : (ylcEta 43 (316 / 1000))⁻¹ ≤
      ((104322 / 100000 : ℝ) + (104322 / 100000 : ℝ)⁻¹) / 2 := by
    rw [heta_inv_eq]
    rcases eq_or_lt_of_le hw_hi with heq | hlt
    · rw [heq]
    · have h := pow_add_inv_strictMono (n := 1) le_rfl (le_of_lt hw_gt1) hlt
      simp only [pow_one] at h
      linarith
  have hinv_pos : 0 < (ylcEta 43 (316 / 1000))⁻¹ := by
    have : (0 : ℝ) < ((104321 / 100000 : ℝ) + (104321 / 100000 : ℝ)⁻¹) / 2 := by norm_num
    linarith
  have heta_pos : 0 < ylcEta 43 (316 / 1000) := inv_pos.mp hinv_pos
  have heta_hi : ylcEta 43 (316 / 1000) ≤
      (((104321 / 100000 : ℝ) + (104321 / 100000 : ℝ)⁻¹) / 2)⁻¹ := by
    rw [← inv_inv (ylcEta 43 (316 / 1000))]
    exact inv_anti₀ (by norm_num) heta_inv_lo
  have heta_lo : (((104322 / 100000 : ℝ) + (104322 / 100000 : ℝ)⁻¹) / 2)⁻¹ ≤
      ylcEta 43 (316 / 1000) := by
    rw [← inv_inv (ylcEta 43 (316 / 1000))]
    exact inv_anti₀ hinv_pos heta_inv_hi
  have hsq_lo : (4227 / 100000 : ℝ) ^ 2 ≤ 1 - ylcEta 43 (316 / 1000) ^ 2 := by
    have h1 : ylcEta 43 (316 / 1000) ^ 2 ≤
        ((((104321 / 100000 : ℝ) + (104321 / 100000 : ℝ)⁻¹) / 2)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt heta_pos) heta_hi 2
    norm_num at h1 ⊢
    linarith
  have hsq_hi : 1 - ylcEta 43 (316 / 1000) ^ 2 ≤ (4229 / 100000 : ℝ) ^ 2 := by
    have h1 : ((((104322 / 100000 : ℝ) + (104322 / 100000 : ℝ)⁻¹) / 2)⁻¹) ^ 2 ≤
        ylcEta 43 (316 / 1000) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) heta_lo 2
    norm_num at h1 ⊢
    linarith
  constructor
  · exact (Real.le_sqrt (by norm_num) (by linarith [sq_nonneg (4227 / 100000 : ℝ)])).mpr hsq_lo
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq_hi⟩

/-- **Formalization Note #5 witness (Appendix C, Eq. (`eq:fpa_pg`), `main.tex:529-531`, Table 2)**:
for `δ = 316 / 1000`, using the iteration count `K* = 21` in `tan(2 π j / K*)` and `T_{1 / K*}`
(as printed in Eq. (`eq:fpa_pg`)) yields `α_1 < 3.10` (`≈ 3.0883`), whereas the YLC query count
`L = 2 K* + 1 = 43` yields `α_1 > 3.12` (`≈ 3.1291`, matching Table 2). -/
theorem appendixC_eq_fpa_pg_L_vs_K_discrepancy :
    ylcAlpha 21 (316 / 1000) 1 < (31 / 10 : ℝ) ∧
      (312 / 100 : ℝ) < ylcAlpha 43 (316 / 1000) 1 := by
  constructor
  · set u21 : ℝ := (1 / (21 : ℝ)) * Real.arcosh (1 / (316 / 1000 : ℝ))
    set w21 : ℝ := Real.exp u21
    have h1d : (1 : ℝ) < 1 / (316 / 1000 : ℝ) := by norm_num
    have hu_pos : 0 < u21 := mul_pos (by norm_num) (Real.arcosh_pos h1d)
    have hw_gt1 : 1 < w21 := Real.one_lt_exp_iff.mpr hu_pos
    have hw21_eq : w21 ^ 21 + (w21 ^ 21)⁻¹ = 500 / 79 := by
      have hexp21 : w21 ^ 21 = Real.exp (Real.arcosh (1 / (316 / 1000 : ℝ))) := by
        rw [show w21 ^ 21 = Real.exp ((21 : ℕ) * u21) from (Real.exp_nat_mul u21 21).symm]
        congr 1; simp only [u21]; push_cast; ring
      have hcosh : (w21 ^ 21 + (w21 ^ 21)⁻¹) / 2 =
          Real.cosh (Real.arcosh (1 / (316 / 1000 : ℝ))) := by
        rw [hexp21, ← Real.exp_neg, Real.cosh_eq]
      rw [Real.cosh_arcosh (le_of_lt h1d)] at hcosh
      linarith
    have hw_lo : (109 / 100 : ℝ) ≤ w21 := by
      by_contra hlt
      push Not at hlt
      have hmono := pow_add_inv_strictMono (n := 21) (by omega) (le_of_lt hw_gt1) hlt
      rw [hw21_eq] at hmono
      norm_num at hmono
    have heta_inv_eq : (ylcEta 21 (316 / 1000))⁻¹ = (w21 + w21⁻¹) / 2 := by
      rw [ylcEta_eq, inv_inv, chebyshevReal_eq, Real.cosh_eq, Real.exp_neg]
      rfl
    have heta_inv_lo : ((109 / 100 : ℝ) + (109 / 100 : ℝ)⁻¹) / 2 ≤
        (ylcEta 21 (316 / 1000))⁻¹ := by
      rw [heta_inv_eq]
      rcases eq_or_lt_of_le hw_lo with heq | hlt
      · rw [heq]
      · have h := pow_add_inv_strictMono (n := 1) le_rfl (by norm_num) hlt
        simp only [pow_one] at h
        linarith
    have hinv_pos : 0 < (ylcEta 21 (316 / 1000))⁻¹ := by
      have : (0 : ℝ) < ((109 / 100 : ℝ) + (109 / 100 : ℝ)⁻¹) / 2 := by norm_num
      linarith
    have heta_pos : 0 < ylcEta 21 (316 / 1000) := inv_pos.mp hinv_pos
    have heta_hi : ylcEta 21 (316 / 1000) ≤
        (((109 / 100 : ℝ) + (109 / 100 : ℝ)⁻¹) / 2)⁻¹ := by
      rw [← inv_inv (ylcEta 21 (316 / 1000))]
      exact inv_anti₀ (by norm_num) heta_inv_lo
    have hsq_eta : (85 / 1000 : ℝ) ≤ Real.sqrt (1 - ylcEta 21 (316 / 1000) ^ 2) := by
      have h1 : ylcEta 21 (316 / 1000) ^ 2 ≤
          ((((109 / 100 : ℝ) + (109 / 100 : ℝ)⁻¹) / 2)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt heta_pos) heta_hi 2
      have h2 : (85 / 1000 : ℝ) ^ 2 ≤ 1 - ylcEta 21 (316 / 1000) ^ 2 := by
        norm_num at h1 ⊢; linarith
      exact (Real.le_sqrt (by norm_num) (by linarith [sq_nonneg (85 / 1000 : ℝ)])).mpr h2
    have htan_lo : (294 / 1000 : ℝ) ≤ Real.tan (2 * Real.pi / 21) := by
      have harg_pos : 0 < 2 * Real.pi / 21 := by positivity
      have harg_lt : 2 * Real.pi / 21 < Real.pi / 2 := by linarith [Real.pi_pos]
      have hsin_gt := Real.sin_gt_sub_cube harg_pos
      have hcos_pos : 0 < Real.cos (2 * Real.pi / 21) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, harg_lt⟩
      have hcos_le : Real.cos (2 * Real.pi / 21) ≤ 1 := Real.cos_le_one _
      have ha_lo : (628 / 2100 : ℝ) < 2 * Real.pi / 21 := by linarith [Real.pi_gt_d2]
      have ha_hi : 2 * Real.pi / 21 < (630 / 2100 : ℝ) := by linarith [Real.pi_lt_d2]
      have hcube : (2 * Real.pi / 21) ^ 3 ≤ (630 / 2100 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt harg_pos) (le_of_lt ha_hi) 3
      have hnum_bd : (294 / 1000 : ℝ) < (628 / 2100 : ℝ) - (630 / 2100 : ℝ) ^ 3 / 6 := by
        norm_num
      have hnum : (294 / 1000 : ℝ) < Real.sin (2 * Real.pi / 21) := by linarith
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos]
      nlinarith
    have hx_gt : (249 / 10000 : ℝ) < Real.tan (2 * Real.pi / 21) *
        Real.sqrt (1 - ylcEta 21 (316 / 1000) ^ 2) := by nlinarith
    have hx_pos : 0 < Real.tan (2 * Real.pi / 21) *
        Real.sqrt (1 - ylcEta 21 (316 / 1000) ^ 2) := by linarith
    have htan45 : Real.tan (1 / 45 : ℝ) < 249 / 10000 := by
      have hsin : Real.sin (1 / 45 : ℝ) ≤ 1 / 45 := Real.sin_le (by norm_num)
      have hcos_bd := Real.cos_bound (x := (1 / 45 : ℝ)) (by norm_num)
      rw [abs_le] at hcos_bd
      have hcos_lo : (99 / 100 : ℝ) < Real.cos (1 / 45 : ℝ) := by norm_num at hcos_bd; linarith
      rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith)]
      linarith
    have harctan_gt : (1 / 45 : ℝ) < Real.arctan (Real.tan (2 * Real.pi / 21) *
        Real.sqrt (1 - ylcEta 21 (316 / 1000) ^ 2)) := by
      have h1 : Real.arctan (Real.tan (1 / 45 : ℝ)) <
          Real.arctan (Real.tan (2 * Real.pi / 21) *
            Real.sqrt (1 - ylcEta 21 (316 / 1000) ^ 2)) :=
        Real.arctan_strictMono (lt_trans htan45 hx_gt)
      rwa [Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at h1
    rw [ylcAlpha_eq, Nat.cast_one, mul_one, Nat.cast_ofNat, Real.arctan_inv_of_pos hx_pos]
    have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
    linarith
  · obtain ⟨hs_lo, hs_hi⟩ := ylc_eta_eight_qubit_bounds
    have harg_pos : 0 < 2 * Real.pi / 43 := by positivity
    have harg_le : 2 * Real.pi / 43 ≤ 1 / 5 := by linarith [Real.pi_lt_d2]
    have hsin_le : Real.sin (2 * Real.pi / 43) ≤ 1 / 5 :=
      (Real.sin_le (le_of_lt harg_pos)).trans harg_le
    have hcos_bd := Real.cos_bound (x := 2 * Real.pi / 43)
      (by rw [abs_of_pos harg_pos]; linarith)
    rw [abs_le, abs_of_pos harg_pos] at hcos_bd
    have hcos_lo : (9 / 10 : ℝ) ≤ Real.cos (2 * Real.pi / 43) := by
      have hsq : (2 * Real.pi / 43) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt harg_pos) harg_le 2
      have h4 : (2 * Real.pi / 43) ^ 4 ≤ (1 / 5 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (le_of_lt harg_pos) harg_le 4
      have hnum : (9 / 10 : ℝ) ≤ 1 - (1 / 5 : ℝ) ^ 2 / 2 - (1 / 5 : ℝ) ^ 4 * (5 / 96) := by
        norm_num
      linarith
    have htan_le : Real.tan (2 * Real.pi / 43) ≤ 2 / 9 := by
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
      linarith
    have htan_pos : 0 < Real.tan (2 * Real.pi / 43) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_gt_three]))
        (by linarith)
    have hx_pos : 0 < Real.tan (2 * Real.pi / 43) *
        Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) := mul_pos htan_pos (by linarith)
    have hx_lt : Real.tan (2 * Real.pi / 43) *
        Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) < 1 / 105 := by
      have hmul := mul_le_mul htan_le hs_hi (Real.sqrt_nonneg _) (by norm_num)
      have hnum : (2 / 9 : ℝ) * (4229 / 100000) < 1 / 105 := by norm_num
      linarith
    have harctan_lt : Real.arctan (Real.tan (2 * Real.pi / 43) *
        Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2)) < 1 / 105 := by
      have htan_ge : (1 / 105 : ℝ) ≤ Real.tan (1 / 105 : ℝ) := by
        have hsin_gt := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 105 by norm_num)
        have hcos_le : Real.cos (1 / 105 : ℝ) ≤ 1 - (1 / 105 : ℝ) ^ 2 / 2 +
            (1 / 105 : ℝ) ^ 4 * (5 / 96) := by
          have h := Real.cos_bound (x := (1 / 105 : ℝ)) (by norm_num)
          rw [abs_le, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 105)] at h
          linarith
        have hcos_pos : 0 < Real.cos (1 / 105 : ℝ) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos]
        norm_num at hsin_gt hcos_le
        nlinarith
      have h1 : Real.arctan (Real.tan (2 * Real.pi / 43) *
            Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2)) <
          Real.arctan (Real.tan (1 / 105 : ℝ)) :=
        Real.arctan_strictMono (lt_of_lt_of_le hx_lt htan_ge)
      rwa [Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at h1
    rw [ylcAlpha_eq, Nat.cast_one, mul_one, Nat.cast_ofNat, Real.arctan_inv_of_pos hx_pos]
    have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    linarith

end Papers.arxiv_2105_09559

end

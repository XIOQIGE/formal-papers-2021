module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.DefiniteMajorArc
public import Papers.arxiv_2107_14536.MinorArcIntegrals
public import Papers.arxiv_2107_14536.TrivialArcs
public import Papers.arxiv_2107_14536.WeightedRestriction

/-!
# Uniform Unit-Width Inhomogeneous Counting Bound and Theorem 1.5

Uniform unit-width inhomogeneous box count bound and discrete $L^{2s}$ restriction estimate
(**Theorem 1.5**, `\label{thm2.1.5}`) for Constantinos Poulias, *Diophantine Inequalities of
Fractional Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`, proved under standard Lean
axioms:

1. **Uniform unit-width counting bound**: combining the trapezoid sandwich
   `inhomogBoxCount_trapezoid_sandwich` with the definite major-arc asymptotic
   `norm_definiteMajorIntegral_sub_le` and the Fejér minor- and trivial-arc bounds
   `norm_setIntegral_minorArcs_fejer_le` and `norm_setIntegral_trivialArcs_fejer_le` yields a
   constant $M > 0$ independent of $P$ and $\ell$ such that
   $\mathcal{N}_{s, \theta}^1(P; \mathbf{1}, \ell) \le M P^{s - \theta}$ for all $P \ge 1$ and
   $\ell \in \mathbb{Z}$.
2. **Theorem 1.5 (`\label{thm2.1.5}`)**: feeding `exists_inhomogBoxCount_one_le` into the
   Section 9 discrete $L^2$-restriction reduction
   `integral_weightedFracExpSum_pow_mul_fejerSincKernel_le` establishes
   $\int_{\mathbb{R}} |f_{\mathfrak{a}}(\alpha; P)|^{2s} K(\alpha)\,d\alpha \le
   C P^{s - \theta} (\sum_{1 \le x \le P} |\mathfrak{a}_x|^2)^s$ uniformly in $\mathfrak{a}$
   and $P \ge 1$.

## Main declarations

- `Papers.arxiv_2107_14536.exists_inhomogBoxCount_one_le`: uniform upper bound
  $\mathcal{N}_{s, \theta}^1(P; \mathbf{1}, \ell) \le M P^{s - \theta}$ for all $P \ge 1$ and
  $\ell \in \mathbb{Z}$.
- `Papers.arxiv_2107_14536.weightedFracExpSum_restriction_le`: **Theorem 1.5**
  (`\label{thm2.1.5}`), discrete $L^{2s}$ restriction estimate for weighted fractional
  exponential sums against `fejerSincKernel`.

## Source correspondence

- `main.tex` (`\label{thm2.1.5}`,
  `\label{eq2.9.1}`–`\label{eq2.9.5}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory
open scoped BigOperators

private lemma definiteCutoffP_one_eq (s : ℕ) (θ ν : ℝ) :
    definiteCutoffP θ (fun _ : Fin s ↦ 1) ν = 2 * ((s : ℝ) + 1) * ν ^ (1 / θ) := by
  rw [definiteCutoffP_def]
  simp

private lemma definiteCutoffP_one_rpow_sub (s : ℕ) {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    (definiteCutoffP θ (fun _ : Fin s ↦ 1) ν) ^ ((s : ℝ) - θ) =
      (2 * ((s : ℝ) + 1)) ^ ((s : ℝ) - θ) * ν ^ ((s : ℝ) / θ - 1) := by
  rw [definiteCutoffP_one_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hν.le _),
    ← Real.rpow_mul hν.le]
  congr 2
  field_simp [hθ.ne']

private lemma inhomogBoxCount_one_le_cutoff {s : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) {ν : ℝ}
    (hν : 1 ≤ ν) (P : ℝ) :
    inhomogBoxCount θ (fun _ : Fin s ↦ 1) ν 1 P ≤
      inhomogBoxCount θ (fun _ : Fin s ↦ 1) ν 1 (definiteCutoffP θ (fun _ : Fin s ↦ 1) ν) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  set Pν : ℝ := definiteCutoffP θ (fun _ : Fin s ↦ 1) ν
  rw [inhomogBoxCount_def, inhomogBoxCount_def]
  refine Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_filter.mp hx with ⟨hxB, hxlt⟩
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hxlt⟩
  have h1_le : (1 : ℝ) ≤ (x i : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxB i)).1
  have hsum_lt : fracPoly θ (fun _ : Fin s ↦ 1) x < 2 * ν := by
    linarith [(abs_lt.mp hxlt).2]
  have hterm_le : (x i : ℝ) ^ θ ≤ fracPoly θ (fun _ : Fin s ↦ 1) x := by
    rw [fracPoly_def]
    simpa only [one_mul] using Finset.single_le_sum
      (fun j _ ↦ by simpa only [one_mul] using Real.rpow_nonneg (Nat.cast_nonneg (x j)) θ)
      (Finset.mem_univ i)
  have hx_le : (x i : ℝ) ≤ (2 * ν) ^ (1 / θ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (hterm_le.trans hsum_lt.le) (by positivity : 0 ≤ 1 / θ)
    rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hθ0.ne', Real.rpow_one] at hpow
  have h2_le : (2 : ℝ) ^ (1 / θ) ≤ 2 := by
    calc
      (2 : ℝ) ^ (1 / θ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hθ0).mpr hθ)
      _ = 2 := Real.rpow_one 2
  have hxPν : (x i : ℝ) ≤ Pν := by
    calc
      (x i : ℝ) ≤ (2 * ν) ^ (1 / θ) := hx_le
      _ = (2 : ℝ) ^ (1 / θ) * ν ^ (1 / θ) := Real.mul_rpow (by norm_num) hν0.le
      _ ≤ 2 * ν ^ (1 / θ) :=
        mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hν0.le _)
      _ ≤ 2 * ((s : ℝ) + 1) * ν ^ (1 / θ) := by
        have h1s : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
        nlinarith [Real.rpow_nonneg hν0.le (1 / θ)]
      _ = Pν := (definiteCutoffP_one_eq s θ ν).symm
  exact mem_Icc_one_floor_iff.mpr ⟨h1_le, hxPν⟩

private lemma exists_inhomogBoxCount_cutoff_le {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) {s : ℕ}
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s) :
    ∃ C_rep ν₁ : ℝ, 0 < C_rep ∧ 3 ≤ ν₁ ∧ ∀ {ν : ℝ}, ν₁ ≤ ν →
      (inhomogBoxCount θ (fun _ : Fin s ↦ 1) ν 1 (definiteCutoffP θ (fun _ : Fin s ↦ 1) ν) : ℝ) ≤
        C_rep * ν ^ ((s : ℝ) / θ - 1) := by
  have hθ0 : 0 < θ := by linarith
  have hθ1 : 1 ≤ θ := by linarith
  have hs_triv : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ s := by omega
  have hs_2θ : 2 * θ < (s : ℝ) := by
    have hfl : 2 * θ < (⌊2 * θ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * θ)
    have hnat : ⌊2 * θ⌋₊ + 1 ≤ s := by nlinarith
    have hcast : ((⌊2 * θ⌋₊ + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hs_gt_θ : θ < (s : ℝ) := by linarith
  have hsθ_sub_pos : 0 < (s : ℝ) / θ - 1 := by
    rw [sub_pos, one_lt_div hθ0]; exact hs_gt_θ
  let lam : Fin s → ℝ := fun _ ↦ 1
  have hlam_pos : ∀ i : Fin s, 0 < lam i := fun _ ↦ one_pos
  have hlam_ne : ∀ i : Fin s, lam i ≠ 0 := fun _ ↦ one_ne_zero
  obtain ⟨C_maj, ν₀, hC_maj, hν₀, hmaj⟩ := norm_definiteMajorIntegral_sub_le hθ hs_2θ hlam_pos
  obtain ⟨δ_m, C_m, hδ_m, hC_m, hmin⟩ :=
    norm_setIntegral_minorArcs_fejer_le hθ hθ_nint hs hlam_ne (τ := 3 / 2) (by norm_num)
  obtain ⟨δ_t, C_t, P₀, hδ_t, hC_t, hP₀_exp, htriv⟩ :=
    norm_setIntegral_trivialArcs_fejer_le hθ hθ_nint hs_triv hlam_ne (τ := 3 / 2) (by norm_num)
  have hP₀_gt1 : 1 < P₀ := (Real.one_lt_exp_iff.mpr one_pos).trans hP₀_exp
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans hP₀_gt1
  set A_pow : ℝ := (2 * ((s : ℝ) + 1)) ^ ((s : ℝ) - θ)
  have hA_pow_pos : 0 < A_pow := Real.rpow_pos_of_pos (by positivity) _
  set K_gam : ℝ := Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)
  have hK_gam_pos : 0 < K_gam :=
    div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) s)
      (Real.Gamma_pos_of_pos (div_pos (by linarith) hθ0))
  set C_tot : ℝ :=
    K_gam * (3 / 2) + 3 * C_maj * A_pow + C_maj * (3 / 2) ^ 2 + (C_m + C_t) * A_pow
  have hC_tot_pos : 0 < C_tot := by positivity
  set ν₁ : ℝ := max (max 3 ν₀) (P₀ ^ θ)
  refine ⟨3 * C_tot, ν₁, by positivity, (le_max_left 3 ν₀).trans (le_max_left _ _),
    fun {ν} hν ↦ ?_⟩
  have hν_ge3 : 3 ≤ ν := (le_max_left 3 ν₀).trans ((le_max_left _ _).trans hν)
  have hν_ge0 : ν₀ ≤ ν := (le_max_right 3 ν₀).trans ((le_max_left _ _).trans hν)
  have hν_geP : P₀ ^ θ ≤ ν := (le_max_right _ _).trans hν
  have hν1 : 1 ≤ ν := by linarith
  have hν_pos : 0 < ν := by linarith
  set P : ℝ := definiteCutoffP θ lam ν
  have hP_ge_P₀ : P₀ ≤ P := by
    have hν_rpow : P₀ ≤ ν ^ (1 / θ) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hP₀_pos.le _) hν_geP
        (by positivity : 0 ≤ 1 / θ)
      rwa [← Real.rpow_mul hP₀_pos.le, mul_one_div_cancel hθ0.ne', Real.rpow_one] at h1
    have hcoeff : (1 : ℝ) ≤ 2 * ((s : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    calc
      P₀ = 1 * P₀ := (one_mul P₀).symm
      _ ≤ 2 * ((s : ℝ) + 1) * ν ^ (1 / θ) := by gcongr
      _ = P := (definiteCutoffP_one_eq s θ ν).symm
  have hP1 : 1 ≤ P := hP₀_gt1.le.trans hP_ge_P₀
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have hP_pow : P ^ ((s : ℝ) - θ) = A_pow * ν ^ ((s : ℝ) / θ - 1) :=
    definiteCutoffP_one_rpow_sub s hθ0 hν_pos
  have htrap := (inhomogBoxCount_trapezoid_sandwich θ lam P ν (τ := 1) (Δ := 1 / 2)
    one_pos (by norm_num)).2
  have hdw1_nn : 0 ≤ definiteWeightedIntegral θ lam P 1 ν := by
    rw [definiteWeightedIntegral_eq_sum θ lam P one_pos ν]
    exact Finset.sum_nonneg fun _ _ ↦ tentKernel_nonneg _
  have hcount_le :
      (inhomogBoxCount θ lam ν 1 P : ℝ) ≤ 3 * definiteWeightedIntegral θ lam P (3 / 2) ν := by
    have h3 : (1 : ℝ) + 1 / (1 / 2 : ℝ) = 3 := by norm_num
    have h2 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [h3, h2, h32] at htrap
    linarith
  let F : ℝ → ℂ := fun α ↦
    (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
      CircleMethod.stdExp (-α * ν) * (scaledFejerKernel (3 / 2) α : ℂ)
  have hF_int : Integrable F :=
    integrable_prod_fracExpSum_mul_scaledFejerKernel θ lam ν (by norm_num) hP0
  have hsplit : ∫ α : ℝ, F α =
      (∫ α in majorArc θ P, F α) + (∫ α in minorArcs θ P, F α) +
        (∫ α in trivialArcs θ P, F α) :=
    integral_eq_add_majorArc_minorArcs_trivialArcs hθ1 hP1 hF_int
  have hdw_le : definiteWeightedIntegral θ lam P (3 / 2) ν ≤
      ‖∫ α in majorArc θ P, F α‖ + ‖∫ α in minorArcs θ P, F α‖ +
        ‖∫ α in trivialArcs θ P, F α‖ := by
    rw [definiteWeightedIntegral_def]
    refine (Complex.re_le_norm _).trans ?_
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hmaj_norm :
      ‖∫ α in majorArc θ P, F α‖ ≤
        (K_gam * (3 / 2) + 3 * C_maj * A_pow + C_maj * (3 / 2) ^ 2) *
          ν ^ ((s : ℝ) / θ - 1) := by
    have hmaj_bd := hmaj (τ := 3 / 2) (by norm_num) (by linarith) hν_ge0
    dsimp only at hmaj_bd
    have hprod_one : (∏ i : Fin s, lam i) ^ (-(1 / θ)) = 1 := by
      simp [lam]
    rw [hprod_one, one_mul] at hmaj_bd
    set w : ℝ := K_gam * (3 / 2) * ν ^ ((s : ℝ) / θ - 1)
    have hw_nn : 0 ≤ w := by positivity
    have htri : ‖∫ α in majorArc θ P, F α‖ ≤ ‖(∫ α in majorArc θ P, F α) - (w : ℂ)‖ + w := by
      have h1 := norm_add_le ((∫ α in majorArc θ P, F α) - (w : ℂ)) (w : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hw_nn] at h1
      exact h1
    have hδ0_pos : 0 < arcDelta0 θ := by rw [arcDelta0_def]; positivity
    have hδ0_le1 : arcDelta0 θ ≤ 1 := by
      rw [arcDelta0_def]
      calc
        (4 : ℝ) ^ (-θ) ≤ (4 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 4
    have hp1 : P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) ≤ P ^ ((s : ℝ) - θ) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    have hp2 : P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) ≤ P ^ ((s : ℝ) - θ) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith)
    have hν2 : ν ^ ((s : ℝ) / θ - 2) ≤ ν ^ ((s : ℝ) / θ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
    calc
      ‖∫ α in majorArc θ P, F α‖
        ≤ ‖(∫ α in majorArc θ P, F α) - (w : ℂ)‖ + w := htri
      _ ≤ C_maj * (3 / 2) * (P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
            P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1))) +
          C_maj * (3 / 2) ^ 2 * ν ^ ((s : ℝ) / θ - 2) + w := add_le_add hmaj_bd le_rfl
      _ ≤ C_maj * (3 / 2) * (P ^ ((s : ℝ) - θ) + P ^ ((s : ℝ) - θ)) +
          C_maj * (3 / 2) ^ 2 * ν ^ ((s : ℝ) / θ - 1) + w := by gcongr
      _ = (K_gam * (3 / 2) + 3 * C_maj * A_pow + C_maj * (3 / 2) ^ 2) *
            ν ^ ((s : ℝ) / θ - 1) := by
          rw [hP_pow]; dsimp [w]; ring
  have hmin_norm :
      ‖∫ α in minorArcs θ P, F α‖ ≤ C_m * A_pow * ν ^ ((s : ℝ) / θ - 1) := by
    calc
      ‖∫ α in minorArcs θ P, F α‖ ≤ ∫ α in minorArcs θ P, ‖F α‖ :=
        norm_integral_le_integral_norm _
      _ ≤ C_m * P ^ ((s : ℝ) - θ - δ_m) := hmin ν hP1
      _ ≤ C_m * P ^ ((s : ℝ) - θ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)) hC_m.le
      _ = C_m * A_pow * ν ^ ((s : ℝ) / θ - 1) := by rw [hP_pow]; ring
  have htriv_norm :
      ‖∫ α in trivialArcs θ P, F α‖ ≤ C_t * A_pow * ν ^ ((s : ℝ) / θ - 1) := by
    calc
      ‖∫ α in trivialArcs θ P, F α‖ ≤ ∫ α in trivialArcs θ P, ‖F α‖ :=
        norm_integral_le_integral_norm _
      _ ≤ C_t * P ^ ((s : ℝ) - θ - δ_t) := htriv ν hP_ge_P₀
      _ ≤ C_t * P ^ ((s : ℝ) - θ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)) hC_t.le
      _ = C_t * A_pow * ν ^ ((s : ℝ) / θ - 1) := by rw [hP_pow]; ring
  have hdw_bd : definiteWeightedIntegral θ lam P (3 / 2) ν ≤ C_tot * ν ^ ((s : ℝ) / θ - 1) := by
    have hsum := add_le_add (add_le_add hmaj_norm hmin_norm) htriv_norm
    refine hdw_le.trans (hsum.trans_eq ?_)
    dsimp [C_tot]; ring
  calc
    (inhomogBoxCount θ lam ν 1 P : ℝ)
      ≤ 3 * definiteWeightedIntegral θ lam P (3 / 2) ν := hcount_le
    _ ≤ 3 * (C_tot * ν ^ ((s : ℝ) / θ - 1)) := mul_le_mul_of_nonneg_left hdw_bd (by norm_num)
    _ = 3 * C_tot * ν ^ ((s : ℝ) / θ - 1) := by ring

/-- Uniform unit-width inhomogeneous box count bound: for non-integral $\theta > 2$ and
$s \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2) + 1$, there exists a constant
$M > 0$ depending only on $s$ and $\theta$ such that
$\mathcal{N}_{s, \theta}^1(P; \mathbf{1}, \ell) \le M P^{s - \theta}$ for all $P \ge 1$ and
$\ell \in \mathbb{Z}$. -/
theorem exists_inhomogBoxCount_one_le {θ : ℝ} (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    {s : ℕ} (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s) :
    ∃ M : ℝ, 0 < M ∧ ∀ {P : ℝ}, 1 ≤ P → ∀ ℓ : ℤ,
      (inhomogBoxCount θ (fun _ : Fin s ↦ 1) (ℓ : ℝ) 1 P : ℝ) ≤ M * P ^ ((s : ℝ) - θ) := by
  have hθ0 : 0 < θ := by linarith
  have hθ1 : 1 ≤ θ := by linarith
  have hs_gt_θ : θ < (s : ℝ) := by
    have hfl : 2 * θ < (⌊2 * θ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * θ)
    have hnat : ⌊2 * θ⌋₊ + 1 ≤ s := by nlinarith
    have hcast : ((⌊2 * θ⌋₊ + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hsθ_sub_nn : 0 ≤ (s : ℝ) / θ - 1 := by
    rw [sub_nonneg, one_le_div hθ0]; exact hs_gt_θ.le
  obtain ⟨C_rep, ν₁, hC_rep, hν₁_ge3, hcutoff⟩ :=
    exists_inhomogBoxCount_cutoff_le hθ hθ_nint hs
  set N₁ : ℕ := ⌊(ν₁ + 1) ^ (1 / θ)⌋₊ + 1
  set K₁ : ℝ := (N₁ : ℝ) ^ s
  set K₂ : ℝ := C_rep * ((s : ℝ) + 1) ^ ((s : ℝ) / θ - 1)
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  set M : ℝ := max K₁ K₂
  refine ⟨M, lt_max_of_lt_left hK₁_pos, fun {P} hP ℓ ↦ ?_⟩
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hP_rpow_ge1 : 1 ≤ P ^ ((s : ℝ) - θ) := Real.one_le_rpow hP (by linarith)
  have hPθ_ge1 : 1 ≤ P ^ θ := Real.one_le_rpow hP hθ0.le
  by_cases hlt1 : (ℓ : ℝ) < ν₁
  · have hsub :
        (Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊)).filter
            (fun x ↦ |fracPoly θ (fun _ : Fin s ↦ 1) x - (ℓ : ℝ)| < 1) ⊆
          Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 N₁) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hxlt⟩
      refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxB i)).1
      · have hterm_le : (x i : ℝ) ^ θ ≤ fracPoly θ (fun _ : Fin s ↦ 1) x := by
          rw [fracPoly_def]
          simpa only [one_mul] using Finset.single_le_sum
            (fun j _ ↦ by simpa only [one_mul] using Real.rpow_nonneg (Nat.cast_nonneg (x j)) θ)
            (Finset.mem_univ i)
        have hsum_lt : fracPoly θ (fun _ : Fin s ↦ 1) x < ν₁ + 1 := by
          linarith [(abs_lt.mp hxlt).2]
        have hx_le : (x i : ℝ) ≤ (ν₁ + 1) ^ (1 / θ) := by
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (hterm_le.trans hsum_lt.le) (by positivity : 0 ≤ 1 / θ)
          rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hθ0.ne',
            Real.rpow_one] at hpow
        have hx_lt : (x i : ℝ) < (N₁ : ℝ) := by
          dsimp [N₁]; push_cast
          exact hx_le.trans_lt (Nat.lt_floor_add_one _)
        exact le_of_lt (by exact_mod_cast hx_lt)
    have hcard : (inhomogBoxCount θ (fun _ : Fin s ↦ 1) (ℓ : ℝ) 1 P : ℝ) ≤ K₁ := by
      rw [inhomogBoxCount_def]
      have hnat :
          ((Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊)).filter
              (fun x ↦ |fracPoly θ (fun _ : Fin s ↦ 1) x - (ℓ : ℝ)| < 1)).card ≤ N₁ ^ s := by
        refine (Finset.card_le_card hsub).trans_eq ?_
        rw [Fintype.card_piFinset]
        simp
      dsimp [K₁]; exact_mod_cast hnat
    calc
      (inhomogBoxCount θ (fun _ : Fin s ↦ 1) (ℓ : ℝ) 1 P : ℝ)
        ≤ K₁ := hcard
      _ ≤ M := le_max_left K₁ K₂
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * P ^ ((s : ℝ) - θ) :=
        mul_le_mul_of_nonneg_left hP_rpow_ge1 (lt_max_of_lt_left hK₁_pos).le
  · push Not at hlt1
    by_cases hle2 : (ℓ : ℝ) ≤ (s : ℝ) * P ^ θ + 1
    · have hℓ1 : 1 ≤ (ℓ : ℝ) := by linarith
      have hℓ_le : (ℓ : ℝ) ≤ ((s : ℝ) + 1) * P ^ θ := by nlinarith
      have hstep :
          (inhomogBoxCount θ (fun _ : Fin s ↦ 1) (ℓ : ℝ) 1 P : ℝ) ≤
            C_rep * (ℓ : ℝ) ^ ((s : ℝ) / θ - 1) := by
        have hcut :
            (inhomogBoxCount θ (fun _ : Fin s ↦ 1) (ℓ : ℝ) 1 P : ℝ) ≤
              (inhomogBoxCount θ (fun _ : Fin s ↦ 1) (ℓ : ℝ) 1
                (definiteCutoffP θ (fun _ : Fin s ↦ 1) (ℓ : ℝ)) : ℝ) := by
          exact_mod_cast inhomogBoxCount_one_le_cutoff hθ1 hℓ1 P
        exact hcut.trans (hcutoff hlt1)
      have hpow_le : (ℓ : ℝ) ^ ((s : ℝ) / θ - 1) ≤
          ((s : ℝ) + 1) ^ ((s : ℝ) / θ - 1) * P ^ ((s : ℝ) - θ) := by
        calc
          (ℓ : ℝ) ^ ((s : ℝ) / θ - 1)
            ≤ (((s : ℝ) + 1) * P ^ θ) ^ ((s : ℝ) / θ - 1) :=
              Real.rpow_le_rpow (by linarith) hℓ_le hsθ_sub_nn
          _ = ((s : ℝ) + 1) ^ ((s : ℝ) / θ - 1) * (P ^ θ) ^ ((s : ℝ) / θ - 1) :=
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hP0 _)
          _ = ((s : ℝ) + 1) ^ ((s : ℝ) / θ - 1) * P ^ ((s : ℝ) - θ) := by
              rw [← Real.rpow_mul hP0]
              congr 2
              field_simp [hθ0.ne']
      calc
        (inhomogBoxCount θ (fun _ : Fin s ↦ 1) (ℓ : ℝ) 1 P : ℝ)
          ≤ C_rep * (ℓ : ℝ) ^ ((s : ℝ) / θ - 1) := hstep
        _ ≤ C_rep * (((s : ℝ) + 1) ^ ((s : ℝ) / θ - 1) * P ^ ((s : ℝ) - θ)) :=
            mul_le_mul_of_nonneg_left hpow_le hC_rep.le
        _ = K₂ * P ^ ((s : ℝ) - θ) := by dsimp [K₂]; ring
        _ ≤ M * P ^ ((s : ℝ) - θ) :=
            mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (Real.rpow_nonneg hP0 _)
    · push Not at hle2
      have hempty :
          (Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊)).filter
              (fun x ↦ |fracPoly θ (fun _ : Fin s ↦ 1) x - (ℓ : ℝ)| < 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hxB hlt
        have hsum_le : fracPoly θ (fun _ : Fin s ↦ 1) x ≤ (s : ℝ) * P ^ θ := by
          rw [fracPoly_def]
          calc
            ∑ i : Fin s, (1 : ℝ) * (x i : ℝ) ^ θ
              ≤ ∑ _i : Fin s, P ^ θ := Finset.sum_le_sum fun i _ ↦ by
                rw [one_mul]
                have hxi : (x i : ℝ) ≤ P :=
                  (mem_Icc_one_floor_iff.mp (Fintype.mem_piFinset.mp hxB i)).2
                exact Real.rpow_le_rpow (Nat.cast_nonneg _) hxi hθ0.le
            _ = (s : ℝ) * P ^ θ := by simp
        linarith [(abs_lt.mp hlt).1]
      have hzero : (inhomogBoxCount θ (fun _ : Fin s ↦ 1) (ℓ : ℝ) 1 P : ℝ) = 0 := by
        rw [inhomogBoxCount_def, hempty]; simp
      rw [hzero]
      exact mul_nonneg (lt_max_of_lt_left hK₁_pos).le (Real.rpow_nonneg hP0 _)

/-- **Theorem 1.5** (`\label{thm2.1.5}`): discrete $L^{2s}$ restriction estimate for weighted
fractional-degree exponential sums. For non-integral $\theta > 2$ and
$s \ge 2(\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2) + 2$, there exists a constant
$C > 0$ depending only on $s$ and $\theta$ such that for every complex sequence
$\mathfrak{a} : \mathbb{N} \to \mathbb{C}$ and every $P \ge 1$,
$\int_{\mathbb{R}} |f_{\mathfrak{a}}(\alpha; P)|^{2s} K(\alpha)\,d\alpha \le
C P^{s - \theta} (\sum_{1 \le x \le P} |\mathfrak{a}_x|^2)^s$. -/
theorem weightedFracExpSum_restriction_le {θ : ℝ} (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ))
    {s : ℕ} (hs : 2 * ((⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2)) + 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) {P : ℝ}, 1 ≤ P →
      ∫ α : ℝ, ‖weightedFracExpSum θ a P α‖ ^ (2 * s) * fejerSincKernel α ≤
        C * P ^ ((s : ℝ) - θ) * (∑ x ∈ Finset.Icc 1 ⌊P⌋₊, ‖a x‖ ^ 2) ^ s := by
  obtain ⟨M, hM_pos, hM⟩ := exists_inhomogBoxCount_one_le (s := s) hθ hθ_nint (by omega)
  refine ⟨3 * M, by positivity, fun a {P} hP ↦ ?_⟩
  have hbound := integral_weightedFracExpSum_pow_mul_fejerSincKernel_le s θ a P
    (M := M * P ^ ((s : ℝ) - θ)) (fun ℓ ↦ hM hP ℓ)
  simpa only [mul_assoc] using hbound

end Papers.arxiv_2107_14536

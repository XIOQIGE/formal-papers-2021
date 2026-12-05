module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08858.CondG

/-!
# The STORC Algorithm and Lemma 20 (3 of Hazan and Luo 2016)

Formalizes Appendix E (``), presenting the STOchastic variance-Reduced Conditional
gradient sliding algorithm (`Algorithm E.1`, ``) and its inner-epoch potential bound
(`Lemma 20`, `3 of Hazan & Luo 2016`) on compact convex sets under standard Lean axioms
(`arXiv:2109.08858v1`). The three-case convergence guarantees (`Theorem 19`, `2 of Hazan & Luo
2016`) are established in `Papers.arxiv_2109_08858.StorcConvergence`.

## Main declarations

* `Papers.arxiv_2109_08858.storcAlpha`, `Papers.arxiv_2109_08858.storcGamma`,
  `Papers.arxiv_2109_08858.storcEta`, `Papers.arxiv_2109_08858.storcGammaWeight`:
  standard STORC step sizes, duality-gap tolerances, and telescopic weights `\Gamma_t`.
* `Papers.arxiv_2109_08858.storcMinibatchGrad`,
  `Papers.arxiv_2109_08858.storcMinibatchGrad_avg_eq`,
  `Papers.arxiv_2109_08858.storcMinibatchGrad_var_le_comp_avg`:
  with-replacement minibatch SVRG gradient estimator, unbiasedness, and variance reduction.
* `Papers.arxiv_2109_08858.storcUnder`, `Papers.arxiv_2109_08858.storcInnerStep`,
  `Papers.arxiv_2109_08858.storcInner`, `Papers.arxiv_2109_08858.storcEpoch`,
  `Papers.arxiv_2109_08858.StorcTape`, `Papers.arxiv_2109_08858.StorcEpochTape`,
  `Papers.arxiv_2109_08858.storcRun`, `Papers.arxiv_2109_08858.storcMeasure`:
  STORC inner/outer recursions and uniform product probability space.
* `Papers.arxiv_2109_08858.storcEpoch_potential_le`,
  `Papers.arxiv_2109_08858.storcEpoch_sub_le`:
  inner-epoch potential and suboptimality bounds (`Lemma 20`, `3 of Hazan & Luo 2016`).

## Source correspondence

* `main.tex:1842-1861` (`Algorithm E.1`, ``): `storcMinibatchGrad`, `storcUnder`,
  `storcInnerStep`, `storcInner`, `storcEpoch`, `StorcTape`, `storcRun`, `storcMeasure`.
* `main.tex:1894-1935` (`Lemma 20`, `3 of Hazan & Luo 2016`, ``):
  `storcAlpha`, `storcGamma`, `storcEta`, `storcGammaWeight`, `storcEpoch_potential_le`,
  `storcEpoch_sub_le`.

## Formalization Notes

None in the definitions and `Lemma 20` formalized in this module; the `Theorem 19` Case (c)
erratum at `main.tex:1889` is documented and formalized in `StorcConvergence.lean` and
`ErrataCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

section StorcParams

/-- STORC extrapolation weight `α_{s,t} = 2 / (t + 1)` (`t ≥ 1`). -/
def storcAlpha (t : ℕ) : ℝ :=
  2 / ((t : ℝ) + 1)

lemma storcAlpha_def (t : ℕ) : storcAlpha t = 2 / ((t : ℝ) + 1) := by rfl

@[simp]
lemma storcAlpha_apply (t : ℕ) : storcAlpha t = 2 / ((t : ℝ) + 1) := by rfl

/-- STORC proximal step size `γ_{s,t} = t / (3 * L)`. -/
def storcGamma (L : ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) / (3 * L)

lemma storcGamma_def (L : ℝ) (t : ℕ) : storcGamma L t = (t : ℝ) / (3 * L) := by rfl

@[simp]
lemma storcGamma_apply (L : ℝ) (t : ℕ) : storcGamma L t = (t : ℝ) / (3 * L) := by rfl

/-- STORC `CondG` duality-gap tolerance `η_{s,t} = 2 * D_s ^ 2 / (3 * T_s)`. -/
def storcEta (Ds : ℝ) (Ts : ℕ) : ℝ :=
  2 * Ds ^ 2 / (3 * (Ts : ℝ))

lemma storcEta_def (Ds : ℝ) (Ts : ℕ) : storcEta Ds Ts = 2 * Ds ^ 2 / (3 * (Ts : ℝ)) := by rfl

@[simp]
lemma storcEta_apply (Ds : ℝ) (Ts : ℕ) : storcEta Ds Ts = 2 * Ds ^ 2 / (3 * (Ts : ℝ)) := by
  rfl

/-- STORC telescoping weight `Γ_t = 2 / (t * (t + 1))`. -/
def storcGammaWeight (t : ℕ) : ℝ :=
  2 / ((t : ℝ) * ((t : ℝ) + 1))

lemma storcGammaWeight_def (t : ℕ) :
    storcGammaWeight t = 2 / ((t : ℝ) * ((t : ℝ) + 1)) := by rfl

@[simp]
lemma storcGammaWeight_apply (t : ℕ) :
    storcGammaWeight t = 2 / ((t : ℝ) * ((t : ℝ) + 1)) := by rfl

lemma storcGammaWeight_one : storcGammaWeight 1 = 1 := by
  simp [storcGammaWeight_apply]; norm_num

lemma storcGammaWeight_recurrence {t : ℕ} (ht : 2 ≤ t) :
    storcGammaWeight t = storcGammaWeight (t - 1) * (1 - storcAlpha t) := by
  have ht1 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  simp only [storcGammaWeight_apply, storcAlpha_apply, hcast]
  have hne1 : (t : ℝ) ≠ 0 := by linarith
  have hne2 : (t : ℝ) + 1 ≠ 0 := by linarith
  have hne3 : (t : ℝ) - 1 ≠ 0 := by linarith
  have hne4 : (t : ℝ) - 1 + 1 ≠ 0 := by linarith
  field_simp; ring

lemma storcAlpha_mem_Ioc {t : ℕ} (ht : 1 ≤ t) : storcAlpha t ∈ Ioc (0 : ℝ) 1 := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [storcAlpha_apply]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity : 0 < (t : ℝ) + 1)]
  linarith

lemma storcGammaWeight_pos {t : ℕ} (ht : 1 ≤ t) : 0 < storcGammaWeight t := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [storcGammaWeight_apply]
  positivity

end StorcParams

section MinibatchEstimator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- With-replacement minibatch SVRG/Katyusha gradient estimator
`m⁻¹ • ∑ j : Fin m, (∇f(x̃) + g (batch j) xUnder - g (batch j) x̃)`. -/
def storcMinibatchGrad {n m : ℕ} (g : Fin n → E → E) (xTil xUnder : E)
    (batch : Fin m → Fin n) : E :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, katyushaGradEst g xTil xUnder (batch j)

lemma storcMinibatchGrad_def {n m : ℕ} (g : Fin n → E → E) (xTil xUnder : E)
    (batch : Fin m → Fin n) :
    storcMinibatchGrad g xTil xUnder batch =
      (m : ℝ)⁻¹ • ∑ j : Fin m, katyushaGradEst g xTil xUnder (batch j) := by rfl

@[simp]
lemma storcMinibatchGrad_apply {n m : ℕ} (g : Fin n → E → E) (xTil xUnder : E)
    (batch : Fin m → Fin n) :
    storcMinibatchGrad g xTil xUnder batch =
      (m : ℝ)⁻¹ • ∑ j : Fin m, katyushaGradEst g xTil xUnder (batch j) := by rfl

private lemma sum_fun_eval_vec_eq {m n : ℕ} (j : Fin m) {V : Type*} [AddCommMonoid V]
    (φ : Fin n → V) :
    ∑ batch : Fin m → Fin n, φ (batch j) = (n ^ (m - 1) : ℕ) • ∑ i : Fin n, φ i := by
  classical
  let e : (Fin m → Fin n) ≃ Fin n × ({k : Fin m // k ≠ j} → Fin n) :=
    { toFun := fun b ↦ (b j, fun k ↦ b k.1)
      invFun := fun p k ↦ if h : k = j then p.1 else p.2 ⟨k, h⟩
      left_inv := fun b ↦ by ext k; by_cases hk : k = j <;> simp [hk]
      right_inv := fun ⟨i, r⟩ ↦ by
        ext k
        · simp
        · dsimp only; have hk : k.1 ≠ j := k.2; simp [hk] }
  have hsum : ∑ b : Fin m → Fin n, φ (b j) =
      ∑ p : Fin n × ({k : Fin m // k ≠ j} → Fin n), φ p.1 :=
    Fintype.sum_equiv e (fun b ↦ φ (b j)) (fun p ↦ φ p.1) (fun _ ↦ rfl)
  rw [hsum, Fintype.sum_prod_type]
  have hcard : Fintype.card ({k : Fin m // k ≠ j} → Fin n) = n ^ (m - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1; rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp only [Finset.sum_const, Finset.card_univ, hcard]
  rw [Finset.smul_sum]

private lemma sum_fun_eval_pair_eq {m n : ℕ} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (φ : Fin n → Fin n → ℝ) :
    ∑ batch : Fin m → Fin n, φ (batch j₁) (batch j₂) =
      ((n ^ (m - 2) : ℕ) : ℝ) * ∑ i₁ : Fin n, ∑ i₂ : Fin n, φ i₁ i₂ := by
  classical
  let e : (Fin m → Fin n) ≃
      (Fin n × Fin n) × ({k : Fin m // k ≠ j₁ ∧ k ≠ j₂} → Fin n) :=
    { toFun := fun b ↦ ((b j₁, b j₂), fun k ↦ b k.1)
      invFun := fun p k ↦
        if h1 : k = j₁ then p.1.1 else if h2 : k = j₂ then p.1.2 else p.2 ⟨k, h1, h2⟩
      left_inv := fun b ↦ by
        ext k
        by_cases h1 : k = j₁
        · simp [h1]
        · by_cases h2 : k = j₂
          · subst h2; simp [hne.symm]
          · simp [h1, h2]
      right_inv := fun ⟨⟨i₁, i₂⟩, r⟩ ↦ by
        ext k
        · simp
        · simp [hne.symm]
        · dsimp only; have h1 : k.1 ≠ j₁ := k.2.1; have h2 : k.1 ≠ j₂ := k.2.2; simp [h1, h2] }
  have hsum : ∑ b : Fin m → Fin n, φ (b j₁) (b j₂) =
      ∑ p : (Fin n × Fin n) × ({k : Fin m // k ≠ j₁ ∧ k ≠ j₂} → Fin n), φ p.1.1 p.1.2 :=
    Fintype.sum_equiv e (fun b ↦ φ (b j₁) (b j₂)) (fun p ↦ φ p.1.1 p.1.2) (fun _ ↦ rfl)
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsub : Fintype.card {k : Fin m // k ≠ j₁ ∧ k ≠ j₂} = m - 2 := by
    have hpred : ∀ k : Fin m, (k ≠ j₁ ∧ k ≠ j₂) ↔ k ∈ ({j₁, j₂}ᶜ : Finset (Fin m)) := by
      intro k; simp
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hpred), Fintype.card_coe,
      Finset.card_compl, Fintype.card_fin, Finset.card_pair hne]
  have hcard : Fintype.card ({k : Fin m // k ≠ j₁ ∧ k ≠ j₂} → Fin n) = n ^ (m - 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, hsub]
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← Finset.mul_sum]

private lemma storc_sum_norm_sub_avg_sq {n : ℕ} (v : Fin n → E) :
    ∑ i : Fin n, ‖v i - (n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 =
      (∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    set vbar : E := (n : ℝ)⁻¹ • ∑ j : Fin n, v j
    have hsum_v : ∑ i : Fin n, v i = (n : ℝ) • vbar := by
      simp [vbar, smul_smul, mul_inv_cancel₀ hnR]
    calc ∑ i : Fin n, ‖v i - vbar‖ ^ 2
        = ∑ i : Fin n, (‖v i‖ ^ 2 - 2 * ⟪v i, vbar⟫ + ‖vbar‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ norm_sub_sq_real (v i) vbar
      _ = (∑ i : Fin n, ‖v i‖ ^ 2) - 2 * ⟪∑ i : Fin n, v i, vbar⟫ + (n : ℝ) * ‖vbar‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖vbar‖ ^ 2 := by
          rw [hsum_v, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring

/-- Unbiasedness of the with-replacement minibatch estimator `storcMinibatchGrad`. -/
theorem storcMinibatchGrad_avg_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (g : Fin n → E → E) (xTil xUnder : E) :
    ((n ^ m : ℕ) : ℝ)⁻¹ • ∑ batch : Fin m → Fin n, storcMinibatchGrad g xTil xUnder batch =
      finiteSumGrad g xUnder := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  simp only [storcMinibatchGrad_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin m,
      ∑ batch : Fin m → Fin n, katyushaGradEst g xTil xUnder (batch j) =
        (((n ^ (m - 1) : ℕ) : ℝ) * (n : ℝ)) • finiteSumGrad g xUnder := by
    intro j
    rw [sum_fun_eval_vec_eq j (katyushaGradEst g xTil xUnder)]
    have hsum_k : ∑ i : Fin n, katyushaGradEst g xTil xUnder i =
        (n : ℝ) • finiteSumGrad g xUnder := by
      have := congrArg (fun v : E ↦ (n : ℝ) • v) (katyushaGradEst_avg_eq hn g xTil xUnder)
      rwa [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul] at this
    rw [hsum_k, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hpow : (m : ℝ) * (((n ^ (m - 1) : ℕ) : ℝ) * (n : ℝ)) = (m : ℝ) * ((n ^ m : ℕ) : ℝ) := by
    have hnat : n ^ (m - 1) * n = n ^ m := by
      conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    have hcast : ((n ^ (m - 1) : ℕ) : ℝ) * (n : ℝ) = ((n ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hcast]
  have hne : ((n ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hpow, show ((n ^ m : ℕ) : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ((m : ℝ) * ((n ^ m : ℕ) : ℝ))) = 1 by
    field_simp [hne, hm_pos.ne'], one_smul]

/-- Variance reduction inequality for the with-replacement minibatch estimator `storcMinibatchGrad`:
`𝔼[‖G - ∇f(x̲)‖ ^ 2] ≤ m⁻¹ * (n⁻¹ * ∑ i, ‖g i x̲ - g i x̃‖ ^ 2)`. -/
theorem storcMinibatchGrad_var_le_comp_avg {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (g : Fin n → E → E) (xTil xUnder : E) :
    ((n ^ m : ℕ) : ℝ)⁻¹ *
        ∑ batch : Fin m → Fin n,
          ‖storcMinibatchGrad g xTil xUnder batch - finiteSumGrad g xUnder‖ ^ 2 ≤
      (m : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i xUnder - g i xTil‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let Y : Fin n → E := fun i ↦ katyushaGradEst g xTil xUnder i - finiteSumGrad g xUnder
  have hY_sum : ∑ i : Fin n, Y i = 0 := by
    have hsum_k : ∑ i : Fin n, katyushaGradEst g xTil xUnder i =
        (n : ℝ) • finiteSumGrad g xUnder := by
      have := congrArg (fun v : E ↦ (n : ℝ) • v) (katyushaGradEst_avg_eq hn g xTil xUnder)
      rwa [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul] at this
    simp only [Y, Finset.sum_sub_distrib, hsum_k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, sub_self]
  have hnorm_sq : ∀ batch : Fin m → Fin n,
      ‖storcMinibatchGrad g xTil xUnder batch - finiteSumGrad g xUnder‖ ^ 2 =
        (m : ℝ)⁻¹ ^ 2 * ∑ j₁ : Fin m, ∑ j₂ : Fin m, ⟪Y (batch j₁), Y (batch j₂)⟫ := by
    intro batch
    have hdiff : storcMinibatchGrad g xTil xUnder batch - finiteSumGrad g xUnder =
        (m : ℝ)⁻¹ • ∑ j : Fin m, Y (batch j) := by
      rw [storcMinibatchGrad_apply]
      simp only [Y, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_pos.ne',
        one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm_pos.le), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ inner_sum _ _ _
  simp_rw [hnorm_sq, ← Finset.mul_sum]
  rw [Finset.sum_comm, show ∑ j₁ : Fin m, ∑ batch : Fin m → Fin n, ∑ j₂ : Fin m,
        ⟪Y (batch j₁), Y (batch j₂)⟫ =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ batch : Fin m → Fin n, ⟪Y (batch j₁), Y (batch j₂)⟫ from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  have hcross : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      ∑ batch : Fin m → Fin n, ⟪Y (batch j₁), Y (batch j₂)⟫ = 0 := by
    intro j₁ j₂ hne
    rw [sum_fun_eval_pair_eq hne (fun i₁ i₂ ↦ ⟪Y i₁, Y i₂⟫)]
    have hzero : ∑ i₁ : Fin n, ∑ i₂ : Fin n, ⟪Y i₁, Y i₂⟫ = 0 := by
      simp_rw [← inner_sum, hY_sum, inner_zero_right, Finset.sum_const_zero]
    rw [hzero, mul_zero]
  have hsum_eq : ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ batch : Fin m → Fin n,
        ⟪Y (batch j₁), Y (batch j₂)⟫ =
      (m : ℝ) * ((n ^ (m - 1) : ℕ) : ℝ) * ∑ i : Fin n, ‖Y i‖ ^ 2 := by
    have hsingle : ∀ j₁ : Fin m,
        ∑ j₂ : Fin m, ∑ batch : Fin m → Fin n, ⟪Y (batch j₁), Y (batch j₂)⟫ =
          ((n ^ (m - 1) : ℕ) : ℝ) * ∑ i : Fin n, ‖Y i‖ ^ 2 := by
      intro j₁
      rw [Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ hcross j₁ j₂ hne.symm) (by simp)]
      simpa only [real_inner_self_eq_norm_sq, nsmul_eq_mul] using
        sum_fun_eval_vec_eq j₁ (fun i : Fin n ↦ ‖Y i‖ ^ 2)
    simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum_eq]
  have hY_var : ∑ i : Fin n, ‖Y i‖ ^ 2 ≤ ∑ i : Fin n, ‖g i xUnder - g i xTil‖ ^ 2 := by
    let v : Fin n → E := fun i ↦ g i xUnder - g i xTil
    have hv_avg : (n : ℝ)⁻¹ • ∑ j : Fin n, v j =
        finiteSumGrad g xUnder - finiteSumGrad g xTil := by
      simp only [v, finiteSumGrad_def, Finset.sum_sub_distrib, smul_sub]
    have hcongr : ∑ i : Fin n, ‖Y i‖ ^ 2 =
        ∑ i : Fin n, ‖v i - (n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hv_avg]; simp only [Y, katyushaGradEst_def, v]; congr 1; abel_nf
    rw [hcongr, storc_sum_norm_sub_avg_sq v]
    linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖(n : ℝ)⁻¹ • ∑ j : Fin n, v j‖)]
  have hpow : ((n ^ m : ℕ) : ℝ) = ((n ^ (m - 1) : ℕ) : ℝ) * (n : ℝ) := by
    have hnat : n ^ (m - 1) * n = n ^ m := by
      conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    exact_mod_cast hnat.symm
  have hcoeff_nn : 0 ≤ ((n ^ m : ℕ) : ℝ)⁻¹ *
      ((m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ((n ^ (m - 1) : ℕ) : ℝ))) := by positivity
  have hsimp : ((n ^ m : ℕ) : ℝ)⁻¹ * ((m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ((n ^ (m - 1) : ℕ) : ℝ))) =
      (m : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
    have hnm1 : ((n ^ (m - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hpow]; field_simp [hn_pos.ne', hm_pos.ne', hnm1]
  have hmul := mul_le_mul_of_nonneg_left hY_var hcoeff_nn
  calc ((n ^ m : ℕ) : ℝ)⁻¹ *
        ((m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ((n ^ (m - 1) : ℕ) : ℝ) * ∑ i : Fin n, ‖Y i‖ ^ 2))
      = ((n ^ m : ℕ) : ℝ)⁻¹ * ((m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ((n ^ (m - 1) : ℕ) : ℝ))) *
          ∑ i : Fin n, ‖Y i‖ ^ 2 := by ring
    _ ≤ ((n ^ m : ℕ) : ℝ)⁻¹ * ((m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ((n ^ (m - 1) : ℕ) : ℝ))) *
          ∑ i : Fin n, ‖g i xUnder - g i xTil‖ ^ 2 := hmul
    _ = (m : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i xUnder - g i xTil‖ ^ 2) := by
          rw [hsimp]; ring

end MinibatchEstimator

section StorcAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extrapolated inner query point `x̲_t = (1 - α) • x̄_{t-1} + α • x_{t-1}`. -/
def storcUnder (α : ℝ) (xBarPrev xPrev : E) : E :=
  (1 - α) • xBarPrev + α • xPrev

lemma storcUnder_def (α : ℝ) (xBarPrev xPrev : E) :
    storcUnder α xBarPrev xPrev = (1 - α) • xBarPrev + α • xPrev := by rfl

@[simp]
lemma storcUnder_apply (α : ℝ) (xBarPrev xPrev : E) :
    storcUnder α xBarPrev xPrev = (1 - α) • xBarPrev + α • xPrev := by rfl

/-- Single inner STORC update taking `(x_{t-1}, x̄_{t-1})` to `(x_t, x̄_t)` using minibatch
`batch : Fin m → Fin n`. -/
def storcInnerStep (C : Set E) (D α γ η : ℝ) {n m : ℕ} (g : Fin n → E → E) (xTil : E)
    (batch : Fin m → Fin n) (xPrev xBarPrev : E) : E × E :=
  let xUnder := storcUnder α xBarPrev xPrev
  let G := storcMinibatchGrad g xTil xUnder batch
  let xCurr := condGSolve C D G xPrev 0 γ 0 η
  let xBarCurr := (1 - α) • xBarPrev + α • xCurr
  (xCurr, xBarCurr)

lemma storcInnerStep_def (C : Set E) (D α γ η : ℝ) {n m : ℕ} (g : Fin n → E → E) (xTil : E)
    (batch : Fin m → Fin n) (xPrev xBarPrev : E) :
    storcInnerStep C D α γ η g xTil batch xPrev xBarPrev =
      let xUnder := storcUnder α xBarPrev xPrev
      let G := storcMinibatchGrad g xTil xUnder batch
      let xCurr := condGSolve C D G xPrev 0 γ 0 η
      (xCurr, (1 - α) • xBarPrev + α • xCurr) := by rfl

@[simp]
lemma storcInnerStep_apply (C : Set E) (D α γ η : ℝ) {n m : ℕ} (g : Fin n → E → E) (xTil : E)
    (batch : Fin m → Fin n) (xPrev xBarPrev : E) :
    storcInnerStep C D α γ η g xTil batch xPrev xBarPrev =
      (condGSolve C D (storcMinibatchGrad g xTil (storcUnder α xBarPrev xPrev) batch)
          xPrev 0 γ 0 η,
        (1 - α) • xBarPrev +
          α • condGSolve C D (storcMinibatchGrad g xTil (storcUnder α xBarPrev xPrev) batch)
            xPrev 0 γ 0 η) := by rfl

/-- Inner STORC trajectory `k ↦ (x_k, x̄_k)` inside one epoch of length `Ts` starting from
`(xTil, xTil)` under step-by-step minibatch draws `batches`. -/
def storcInner (C : Set E) (D L Ds : ℝ) (Ts : ℕ) {n : ℕ} (m : ℕ → ℕ)
    (g : Fin n → E → E) (xTil : E)
    (batches : (k : Fin Ts) → Fin (m (k.1 + 1)) → Fin n) : ℕ → E × E
  | 0 => (xTil, xTil)
  | k + 1 =>
    let prev := storcInner C D L Ds Ts m g xTil batches k
    if hk : k < Ts then
      storcInnerStep C D (storcAlpha (k + 1)) (storcGamma L (k + 1)) (storcEta Ds Ts)
        g xTil (batches ⟨k, hk⟩) prev.1 prev.2
    else prev

@[simp]
lemma storcInner_zero (C : Set E) (D L Ds : ℝ) (Ts : ℕ) {n : ℕ} (m : ℕ → ℕ)
    (g : Fin n → E → E) (xTil : E)
    (batches : (k : Fin Ts) → Fin (m (k.1 + 1)) → Fin n) :
    storcInner C D L Ds Ts m g xTil batches 0 = (xTil, xTil) := by rfl

lemma storcInner_succ_of_lt (C : Set E) (D L Ds : ℝ) (Ts : ℕ) {n : ℕ} (m : ℕ → ℕ)
    (g : Fin n → E → E) (xTil : E)
    (batches : (k : Fin Ts) → Fin (m (k.1 + 1)) → Fin n) {k : ℕ} (hk : k < Ts) :
    storcInner C D L Ds Ts m g xTil batches (k + 1) =
      storcInnerStep C D (storcAlpha (k + 1)) (storcGamma L (k + 1)) (storcEta Ds Ts)
        g xTil (batches ⟨k, hk⟩)
        (storcInner C D L Ds Ts m g xTil batches k).1
        (storcInner C D L Ds Ts m g xTil batches k).2 := by
  simp [storcInner, hk]

/-- Single outer STORC epoch returning `x̃^s = x̄_{T_s}`. -/
def storcEpoch (C : Set E) (D L Ds : ℝ) (Ts : ℕ) {n : ℕ} (m : ℕ → ℕ)
    (g : Fin n → E → E) (xTil : E)
    (batches : (k : Fin Ts) → Fin (m (k.1 + 1)) → Fin n) : E :=
  (storcInner C D L Ds Ts m g xTil batches Ts).2

lemma storcEpoch_def (C : Set E) (D L Ds : ℝ) (Ts : ℕ) {n : ℕ} (m : ℕ → ℕ)
    (g : Fin n → E → E) (xTil : E)
    (batches : (k : Fin Ts) → Fin (m (k.1 + 1)) → Fin n) :
    storcEpoch C D L Ds Ts m g xTil batches =
      (storcInner C D L Ds Ts m g xTil batches Ts).2 := by rfl

/-- Sample tape type for `S` outer epochs of STORC with epoch-`s` length `T s` and inner
minibatch size `m s t` (`s, t` 1-indexed). -/
abbrev StorcTape (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ) (n S : ℕ) : Type :=
  (s : Fin S) → (k : Fin (T (s.1 + 1))) → Fin (m (s.1 + 1) (k.1 + 1)) → Fin n

/-- Sample tape type for a single STORC epoch of length `Ts` and minibatch sizes `m k`. -/
abbrev StorcEpochTape (Ts : ℕ) (m : ℕ → ℕ) (n : ℕ) : Type :=
  (k : Fin Ts) → Fin (m (k.1 + 1)) → Fin n

/-- Outer `S`-epoch STORC trajectory returning `x̃^S(ω)`. -/
def storcRun (C : Set E) (D L : ℝ) (Dseq : ℕ → ℝ) (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
    {n : ℕ} (g : Fin n → E → E) (x0 : E) :
    (S : ℕ) → StorcTape T m n S → E
  | 0, _ => x0
  | S + 1, ω =>
    let xPrev := storcRun C D L Dseq T m g x0 S (fun s ↦ ω s.castSucc)
    storcEpoch C D L (Dseq (S + 1)) (T (S + 1)) (m (S + 1)) g xPrev (ω (Fin.last S))

@[simp]
lemma storcRun_zero (C : Set E) (D L : ℝ) (Dseq : ℕ → ℝ) (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
    {n : ℕ} (g : Fin n → E → E) (x0 : E) (ω : StorcTape T m n 0) :
    storcRun C D L Dseq T m g x0 0 ω = x0 := by rfl

lemma storcRun_succ (C : Set E) (D L : ℝ) (Dseq : ℕ → ℝ) (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
    {n : ℕ} (g : Fin n → E → E) (x0 : E) (S : ℕ) (ω : StorcTape T m n (S + 1)) :
    storcRun C D L Dseq T m g x0 (S + 1) ω =
      storcEpoch C D L (Dseq (S + 1)) (T (S + 1)) (m (S + 1)) g
        (storcRun C D L Dseq T m g x0 S (fun s ↦ ω s.castSucc)) (ω (Fin.last S)) := by rfl

/-- Uniform product probability measure on `StorcTape T m n S`. -/
def storcMeasure (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ) (n S : ℕ) :
    Measure (StorcTape T m n S) :=
  ((Fintype.card (StorcTape T m n S) : ℝ≥0∞))⁻¹ • Measure.count

lemma storcMeasure_def (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ) (n S : ℕ) :
    storcMeasure T m n S =
      ((Fintype.card (StorcTape T m n S) : ℝ≥0∞))⁻¹ • Measure.count := by rfl

lemma isProbabilityMeasure_storcMeasure (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (S : ℕ) : IsProbabilityMeasure (storcMeasure T m n S) := by
  have hcard_pos : 0 < Fintype.card (StorcTape T m n S) := by
    rw [Fintype.card_pi]
    refine Finset.prod_pos fun s _ ↦ ?_
    rw [Fintype.card_pi]
    refine Finset.prod_pos fun k _ ↦ ?_
    rw [Fintype.card_fun, Fintype.card_fin]; exact pow_pos hn _
  refine ⟨?_⟩
  rw [storcMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hcard_pos.ne') (ENNReal.natCast_ne_top _)

lemma integral_storcMeasure_eq_avg (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ) (n S : ℕ)
    (φ : StorcTape T m n S → ℝ) :
    ∫ ω, φ ω ∂storcMeasure T m n S =
      ((Fintype.card (StorcTape T m n S) : ℝ))⁻¹ * ∑ ω : StorcTape T m n S, φ ω := by
  rw [storcMeasure_def, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

lemma storcInner_mem {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) (L Ds : ℝ) (Ts : ℕ)
    {n : ℕ} (m : ℕ → ℕ) (g : Fin n → E → E) {xTil : E} (hxTil : xTil ∈ C)
    (batches : StorcEpochTape Ts m n) (k : ℕ) :
    (storcInner C D L Ds Ts m g xTil batches k).1 ∈ C ∧
      (storcInner C D L Ds Ts m g xTil batches k).2 ∈ C := by
  induction k with
  | zero => exact ⟨hxTil, hxTil⟩
  | succ k ih =>
    by_cases hk : k < Ts
    · rw [storcInner_succ_of_lt _ _ _ _ _ _ _ _ _ hk]
      dsimp only [storcInnerStep]
      have hxCurr := condGSolve_mem hC
        (storcMinibatchGrad g xTil (storcUnder (storcAlpha (k + 1))
          (storcInner C D L Ds Ts m g xTil batches k).2
          (storcInner C D L Ds Ts m g xTil batches k).1) (batches ⟨k, hk⟩))
        ih.1 0 (storcGamma L (k + 1)) 0 (storcEta Ds Ts)
      have hα := storcAlpha_mem_Ioc (Nat.succ_pos k)
      exact ⟨hxCurr, hC.convex ih.2 hxCurr (sub_nonneg.2 hα.2) hα.1.le (by ring)⟩
    · have heq : storcInner C D L Ds Ts m g xTil batches (k + 1) =
          storcInner C D L Ds Ts m g xTil batches k := by
        simp only [storcInner, dite_eq_right_iff]; intro hbad; exact (hk hbad).elim
      rw [heq]; exact ih

lemma storcRun_mem {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) (L : ℝ) (Dseq : ℕ → ℝ)
    (T : ℕ → ℕ) (m : ℕ → ℕ → ℕ) {n : ℕ} (g : Fin n → E → E) {x0 : E} (hx0 : x0 ∈ C)
    (S : ℕ) (ω : StorcTape T m n S) :
    storcRun C D L Dseq T m g x0 S ω ∈ C := by
  induction S with
  | zero => exact hx0
  | succ S ih =>
    rw [storcRun_succ, storcEpoch_def]
    exact (storcInner_mem hC L (Dseq (S + 1)) (T (S + 1)) (m (S + 1)) g
      (ih (fun s ↦ ω s.castSucc)) (ω (Fin.last S)) (T (S + 1))).2

end StorcAlgorithm

section Lemma3

private def uniAvg {α : Type*} [Fintype α] (φ : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x : α, φ x

private lemma uniAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniAvg (fun _ : α ↦ c) = c := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [uniAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hne]

private lemma uniAvg_add {α : Type*} [Fintype α] (φ ψ : α → ℝ) :
    uniAvg (fun x ↦ φ x + ψ x) = uniAvg φ + uniAvg ψ := by
  simp only [uniAvg, Finset.sum_add_distrib]; ring

private lemma uniAvg_sub {α : Type*} [Fintype α] (φ ψ : α → ℝ) :
    uniAvg (fun x ↦ φ x - ψ x) = uniAvg φ - uniAvg ψ := by
  simp only [uniAvg, Finset.sum_sub_distrib]; ring

private lemma uniAvg_mul_left {α : Type*} [Fintype α] (c : ℝ) (φ : α → ℝ) :
    uniAvg (fun x ↦ c * φ x) = c * uniAvg φ := by
  simp only [uniAvg, ← Finset.mul_sum]; ring

private lemma uniAvg_le {α : Type*} [Fintype α] {φ ψ : α → ℝ} (h : ∀ x, φ x ≤ ψ x) :
    uniAvg φ ≤ uniAvg ψ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ h x) (inv_nonneg.2 (Nat.cast_nonneg _))

private lemma uniAvg_nonneg {α : Type*} [Fintype α] {φ : α → ℝ} (h : ∀ x, 0 ≤ φ x) :
    0 ≤ uniAvg φ :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ ↦ h x)

private lemma uniAvg_prod {α β : Type*} [Fintype α] [Fintype β] (φ : α × β → ℝ) :
    uniAvg φ = uniAvg (fun a ↦ uniAvg (fun b ↦ φ (a, b))) := by
  simp only [uniAvg, Fintype.card_prod, Fintype.sum_prod_type, ← Finset.mul_sum]
  push_cast; ring

private lemma uniAvg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (φ : β → ℝ) :
    uniAvg (fun a ↦ φ (e a)) = uniAvg φ := by
  simp only [uniAvg, Fintype.card_congr e, Fintype.sum_equiv e (fun a ↦ φ (e a)) φ (fun _ ↦ rfl)]

private lemma nonempty_storcEpochTape {Ts n : ℕ} (hn : 0 < n) (m : ℕ → ℕ) :
    Nonempty (StorcEpochTape Ts m n) :=
  ⟨fun _ _ ↦ ⟨0, hn⟩⟩

private lemma nonempty_storcTape {T : ℕ → ℕ} {m : ℕ → ℕ → ℕ} {n : ℕ} (hn : 0 < n) (S : ℕ) :
    Nonempty (StorcTape T m n S) :=
  ⟨fun _ _ _ ↦ ⟨0, hn⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma storcInner_update_of_le (C : Set E) (D L Ds : ℝ) (Ts : ℕ) {n : ℕ} (m : ℕ → ℕ)
    (g : Fin n → E → E) (xTil : E) (batches : StorcEpochTape Ts m n)
    (j : Fin Ts) (b : Fin (m (j.1 + 1)) → Fin n) :
    ∀ r : ℕ, r ≤ j.1 →
      storcInner C D L Ds Ts m g xTil (Function.update batches j b) r =
        storcInner C D L Ds Ts m g xTil batches r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkT : k < Ts := lt_of_lt_of_le (by omega) j.2.le
    have hkj : (⟨k, hkT⟩ : Fin Ts) ≠ j := fun h ↦ by
      have hval : k = j.1 := congrArg Fin.val h; omega
    rw [storcInner_succ_of_lt _ _ _ _ _ _ _ _ _ hkT,
      storcInner_succ_of_lt _ _ _ _ _ _ _ _ _ hkT, Function.update_of_ne hkj, ih (by omega)]

private def epochStepEquiv {Ts n : ℕ} (m : ℕ → ℕ) (j : Fin Ts) :
    StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) ≃
      StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) :=
  { toFun := fun p ↦ (Function.update p.1 j p.2, p.1 j)
    invFun := fun p ↦ (Function.update p.1 j p.2, p.1 j)
    left_inv := fun ⟨batches, b⟩ ↦
      Prod.ext (by ext k; by_cases hk : k = j <;> simp [hk]) (by simp)
    right_inv := fun ⟨batches, b⟩ ↦
      Prod.ext (by ext k; by_cases hk : k = j <;> simp [hk]) (by simp) }

private lemma avg_epoch_step_eq (C : Set E) (D L Ds : ℝ) (Ts : ℕ) {n : ℕ} (hn : 0 < n)
    (m : ℕ → ℕ) (g : Fin n → E → E) (xTil : E) (j : Fin Ts) (ψ : E × E → ℝ) :
    uniAvg (fun batches : StorcEpochTape Ts m n ↦
        ψ (storcInner C D L Ds Ts m g xTil batches (j.1 + 1))) =
      uniAvg (fun batches : StorcEpochTape Ts m n ↦
        uniAvg (fun b : Fin (m (j.1 + 1)) → Fin n ↦
          ψ (storcInnerStep C D (storcAlpha (j.1 + 1)) (storcGamma L (j.1 + 1))
            (storcEta Ds Ts) g xTil b (storcInner C D L Ds Ts m g xTil batches j.1).1
            (storcInner C D L Ds Ts m g xTil batches j.1).2))) := by
  have : Nonempty (Fin (m (j.1 + 1)) → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  set inn := storcInner C D L Ds Ts m g xTil
  set st := storcInnerStep C D (storcAlpha (j.1 + 1)) (storcGamma L (j.1 + 1))
    (storcEta Ds Ts) g xTil
  have hL1 : uniAvg (fun batches : StorcEpochTape Ts m n ↦ ψ (inn batches (j.1 + 1))) =
      uniAvg (fun p : StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) ↦
        ψ (st (p.1 j) (inn p.1 j.1).1 (inn p.1 j.1).2)) := by
    rw [uniAvg_prod]
    refine congrArg uniAvg (funext fun batches ↦ ?_)
    dsimp only [inn]
    rw [storcInner_succ_of_lt _ _ _ _ _ _ _ _ _ j.2]
    exact (uniAvg_const _).symm
  have hL2 :
      uniAvg (fun p : StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) ↦
        ψ (st (p.1 j) (inn p.1 j.1).1 (inn p.1 j.1).2)) =
      uniAvg (fun p : StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) ↦
        ψ (st p.2 (inn p.1 j.1).1 (inn p.1 j.1).2)) := by
    rw [← uniAvg_equiv (epochStepEquiv m j)]
    refine congrArg uniAvg (funext fun p ↦ ?_)
    have hupd := storcInner_update_of_le C D L Ds Ts m g xTil p.1 j p.2 j.1 le_rfl
    dsimp only [inn, epochStepEquiv, Equiv.coe_fn_mk]
    rw [Function.update_self, hupd]
  exact hL1.trans (hL2.trans (uniAvg_prod _))

private lemma avg_epoch_grad_eq (C : Set E) (D L Ds : ℝ) (Ts : ℕ) {n : ℕ} (hn : 0 < n)
    (m : ℕ → ℕ) (g : Fin n → E → E) (xTil : E) (j : Fin Ts)
    (φ : E × E → (Fin (m (j.1 + 1)) → Fin n) → ℝ) :
    uniAvg (fun batches : StorcEpochTape Ts m n ↦
        φ (storcInner C D L Ds Ts m g xTil batches j.1) (batches j)) =
      uniAvg (fun batches : StorcEpochTape Ts m n ↦
        uniAvg (fun b : Fin (m (j.1 + 1)) → Fin n ↦
          φ (storcInner C D L Ds Ts m g xTil batches j.1) b)) := by
  have : Nonempty (Fin (m (j.1 + 1)) → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  set inn := storcInner C D L Ds Ts m g xTil
  have hL1 : uniAvg (fun batches : StorcEpochTape Ts m n ↦ φ (inn batches j.1) (batches j)) =
      uniAvg (fun p : StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) ↦
        φ (inn p.1 j.1) (p.1 j)) := by
    rw [uniAvg_prod]
    exact congrArg uniAvg (funext fun _ ↦ (uniAvg_const _).symm)
  have hL2 :
      uniAvg (fun p : StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) ↦
        φ (inn p.1 j.1) (p.1 j)) =
      uniAvg (fun p : StorcEpochTape Ts m n × (Fin (m (j.1 + 1)) → Fin n) ↦
        φ (inn p.1 j.1) p.2) := by
    rw [← uniAvg_equiv (epochStepEquiv m j)]
    refine congrArg uniAvg (funext fun p ↦ ?_)
    have hupd := storcInner_update_of_le C D L Ds Ts m g xTil p.1 j p.2 j.1 le_rfl
    dsimp only [inn, epochStepEquiv, Equiv.coe_fn_mk]
    rw [Function.update_self, hupd]
  exact hL1.trans (hL2.trans (uniAvg_prod _))

private lemma storc_step_pointwise_le {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {n : ℕ} (hn : 0 < n) {L : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i))
    (hL : 0 < L) {xStar : E} (hxStar : xStar ∈ C) {Ds : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (Ts : ℕ)
    {m_k : ℕ} (xTil : E) (batch : Fin m_k → Fin n) {xPrev xBarPrev : E} (hxPrev : xPrev ∈ C) :
    let α := storcAlpha k
    let γ := storcGamma L k
    let η := storcEta Ds Ts
    let xUnder := storcUnder α xBarPrev xPrev
    let G := storcMinibatchGrad g xTil xUnder batch
    let step := storcInnerStep C D α γ η g xTil batch xPrev xBarPrev
    let δ := G - finiteSumGrad g xUnder
    (finiteSumObj f step.2 - finiteSumObj f xStar) ≤
      (1 - α) * (finiteSumObj f xBarPrev - finiteSumObj f xStar) +
        α * (η / γ + (2 * γ)⁻¹ * (‖xPrev - xStar‖ ^ 2 - ‖step.1 - xStar‖ ^ 2) +
          γ / (2 * (1 - L * α * γ)) * ‖δ‖ ^ 2 + ⟪δ, xStar - xPrev⟫) := by
  dsimp only [storcInnerStep]
  set α := storcAlpha k; set γ := storcGamma L k; set η := storcEta Ds Ts
  set xUnder := storcUnder α xBarPrev xPrev; set G := storcMinibatchGrad g xTil xUnder batch
  set xCurr := condGSolve C D G xPrev 0 γ 0 η
  set xBarCurr := (1 - α) • xBarPrev + α • xCurr
  set δ := G - finiteSumGrad g xUnder; set F := finiteSumObj f; set Gf := finiteSumGrad g
  have hα_pos : 0 < α := (storcAlpha_mem_Ioc hk1).1
  have hα_le : α ≤ 1 := (storcAlpha_mem_Ioc hk1).2
  have hγ_pos : 0 < γ := by rw [show γ = (k : ℝ) / (3 * L) from rfl]; positivity
  have hη_nn : 0 ≤ η := by rw [show η = 2 * Ds ^ 2 / (3 * (Ts : ℝ)) from rfl]; positivity
  have hLαγ : L * α * γ = 2 * (k : ℝ) / (3 * ((k : ℝ) + 1)) := by
    simp only [α, γ, storcAlpha_apply, storcGamma_apply]; field_simp [hL.ne']
  have h1mLαγ_pos : 0 < 1 - L * α * γ := by
    rw [hLαγ, sub_pos, div_lt_one (by positivity)]; linarith
  have hF_conv := convexOn_finiteSumObj hconv
  have hF_smooth := hasLipschitzGrad_finiteSumObj hn hsmooth
  have hsmooth_step := hF_smooth.apply_le_add_inner_add_div_norm_sq xUnder xBarCurr
  have hdiff_bar : xBarCurr - xUnder = α • (xCurr - xPrev) := by
    simp only [xBarCurr, xUnder, storcUnder_apply]; module
  have hlin_bar : F xUnder + ⟪Gf xUnder, xBarCurr - xUnder⟫ =
      (1 - α) * linApprox F Gf xUnder xBarPrev +
        α * linApprox F Gf xUnder xStar + α * ⟪Gf xUnder, xCurr - xStar⟫ := by
    simp only [linApprox_apply]
    have hsplit : xBarCurr - xUnder =
        (1 - α) • (xBarPrev - xUnder) + α • (xStar - xUnder) + α • (xCurr - xStar) := by
      simp only [xBarCurr, xUnder, storcUnder_apply]; module
    rw [hsplit]; simp only [inner_add_right, real_inner_smul_right]; ring
  have hnorm_bar : L / 2 * ‖xBarCurr - xUnder‖ ^ 2 = α * (L * α / 2 * ‖xCurr - xPrev‖ ^ 2) := by
    rw [hdiff_bar, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]; ring
  have hconv_prev : linApprox F Gf xUnder xBarPrev ≤ F xBarPrev := by
    rw [linApprox_apply]; exact hF_conv.add_inner_le_of_hasFDerivAt (hF_smooth.hasFDerivAt _) _
  have hconv_star : linApprox F Gf xUnder xStar ≤ F xStar := by
    rw [linApprox_apply]; exact hF_conv.add_inner_le_of_hasFDerivAt (hF_smooth.hasFDerivAt _) _
  have h1 := mul_le_mul_of_nonneg_left hconv_prev (sub_nonneg.2 hα_le)
  have h2 := mul_le_mul_of_nonneg_left hconv_star hα_pos.le
  have houter : F xBarCurr - F xStar ≤ (1 - α) * (F xBarPrev - F xStar) +
      α * (⟪Gf xUnder, xCurr - xStar⟫ + L * α / 2 * ‖xCurr - xPrev‖ ^ 2) := by linarith
  have hgap := (condGSolve_isCondGOutput hC G hxPrev 0 (γ := γ) (τ := 0)
    (by norm_num) hη_nn).inner_le hxStar
  have hgrad_xCurr : condGGrad G xPrev 0 γ 0 xCurr = γ • G + (xCurr - xPrev) := by
    simp [condGGrad_apply]
  rw [hgrad_xCurr, inner_add_left, real_inner_smul_left] at hgap
  have hG_inner : ⟪G, xCurr - xStar⟫ ≤ η / γ - γ⁻¹ * ⟪xCurr - xPrev, xCurr - xStar⟫ := by
    change γ * ⟪G, xCurr - xStar⟫ + ⟪xCurr - xPrev, xCurr - xStar⟫ ≤ η at hgap
    have hmul : γ * (⟪G, xCurr - xStar⟫ + γ⁻¹ * ⟪xCurr - xPrev, xCurr - xStar⟫) ≤ η := by
      have : γ * (⟪G, xCurr - xStar⟫ + γ⁻¹ * ⟪xCurr - xPrev, xCurr - xStar⟫) =
          γ * ⟪G, xCurr - xStar⟫ + ⟪xCurr - xPrev, xCurr - xStar⟫ := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul]
      linarith
    have hdiv := (le_div_iff₀' hγ_pos).2 hmul
    linarith
  have hGf_inner : ⟪Gf xUnder, xCurr - xStar⟫ =
      ⟪G, xCurr - xStar⟫ + ⟪δ, xPrev - xCurr⟫ + ⟪δ, xStar - xPrev⟫ := by
    have hδ : Gf xUnder = G - δ := by simp only [δ]; abel
    have hlin1 : ⟪Gf xUnder, xCurr - xStar⟫ = ⟪G, xCurr - xStar⟫ - ⟪δ, xCurr - xStar⟫ := by
      rw [hδ, inner_sub_left]
    have hlin2 : -⟪δ, xCurr - xStar⟫ = ⟪δ, xPrev - xCurr⟫ + ⟪δ, xStar - xPrev⟫ := by
      rw [← inner_neg_right, show -(xCurr - xStar) = (xPrev - xCurr) + (xStar - xPrev) by abel,
        inner_add_right]
    linarith
  have h3pt : -γ⁻¹ * ⟪xCurr - xPrev, xCurr - xStar⟫ =
      (2 * γ)⁻¹ * (‖xPrev - xStar‖ ^ 2 - ‖xCurr - xStar‖ ^ 2) -
        (2 * γ)⁻¹ * ‖xCurr - xPrev‖ ^ 2 := by
    have h := norm_add_sq_real (xPrev - xCurr) (xCurr - xStar)
    rw [sub_add_sub_cancel, show xPrev - xCurr = -(xCurr - xPrev) by abel,
      inner_neg_left, norm_neg] at h
    have hmid : -⟪xCurr - xPrev, xCurr - xStar⟫ =
        (‖xPrev - xStar‖ ^ 2 - ‖xCurr - xStar‖ ^ 2 - ‖xCurr - xPrev‖ ^ 2) / 2 := by linarith
    calc -γ⁻¹ * ⟪xCurr - xPrev, xCurr - xStar⟫ = γ⁻¹ * (-⟪xCurr - xPrev, xCurr - xStar⟫) := by ring
      _ = (2 * γ)⁻¹ * (‖xPrev - xStar‖ ^ 2 - ‖xCurr - xStar‖ ^ 2) -
            (2 * γ)⁻¹ * ‖xCurr - xPrev‖ ^ 2 := by rw [hmid]; ring
  have hyoung : ⟪δ, xPrev - xCurr⟫ - (γ⁻¹ - L * α) / 2 * ‖xCurr - xPrev‖ ^ 2 ≤
      γ / (2 * (1 - L * α * γ)) * ‖δ‖ ^ 2 := by
    set a : ℝ := γ⁻¹ - L * α
    have ha_eq : a = (1 - L * α * γ) / γ := by dsimp only [a]; field_simp [hγ_pos.ne']
    have ha_pos : 0 < a := by rw [ha_eq]; exact div_pos h1mLαγ_pos hγ_pos
    have hsq : 0 ≤ ‖a⁻¹ • δ - (xPrev - xCurr)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha_pos.le), mul_pow,
      real_inner_smul_left, norm_sub_rev xPrev xCurr] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ a / 2)
    have h1a : a / 2 * (a⁻¹ ^ 2 * ‖δ‖ ^ 2) = γ / (2 * (1 - L * α * γ)) * ‖δ‖ ^ 2 := by
      rw [ha_eq]; field_simp [hγ_pos.ne', h1mLαγ_pos.ne']
    have h2a : a / 2 * (2 * (a⁻¹ * ⟪δ, xPrev - xCurr⟫)) = ⟪δ, xPrev - xCurr⟫ := by
      field_simp [ha_pos.ne']
    nlinarith
  have hquad_coeff : -(2 * γ)⁻¹ * ‖xCurr - xPrev‖ ^ 2 + L * α / 2 * ‖xCurr - xPrev‖ ^ 2 =
      -((γ⁻¹ - L * α) / 2 * ‖xCurr - xPrev‖ ^ 2) := by ring
  have hinner_step : ⟪Gf xUnder, xCurr - xStar⟫ + L * α / 2 * ‖xCurr - xPrev‖ ^ 2 ≤
      η / γ + (2 * γ)⁻¹ * (‖xPrev - xStar‖ ^ 2 - ‖xCurr - xStar‖ ^ 2) +
        γ / (2 * (1 - L * α * γ)) * ‖δ‖ ^ 2 + ⟪δ, xStar - xPrev⟫ := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hinner_step hα_pos.le
  linarith

private lemma storc_coeff_const (L : ℝ) (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    storcAlpha k / (storcGamma L k * storcGammaWeight k) = 3 * L := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  simp only [storcAlpha_apply, storcGamma_apply, storcGammaWeight_apply]
  field_simp [hL.ne', hk_pos.ne']

private lemma storc_step_rhs_simplify (L Ds : ℝ) (hL : 0 < L) {Ts k : ℕ} (hTs : 1 ≤ Ts)
    (hk : 1 ≤ k) :
    let α := storcAlpha k; let γ := storcGamma L k
    let η := storcEta Ds Ts; let Γ := storcGammaWeight k
    (α / Γ) * (η / γ + γ / (2 * (1 - L * α * γ)) *
        (L ^ 2 * Ds ^ 2 / ((Ts : ℝ) * ((k : ℝ) + 1) ^ 2))) ≤
      2 * L * Ds ^ 2 / (Ts : ℝ) + L * Ds ^ 2 * (k : ℝ) / (2 * (Ts : ℝ) * ((k : ℝ) + 1)) := by
  dsimp only
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hTs_pos : (0 : ℝ) < Ts := Nat.cast_pos.2 hTs
  simp only [storcAlpha_apply, storcGamma_apply, storcEta_apply, storcGammaWeight_apply]
  have h1 : (2 / ((k : ℝ) + 1)) / (2 / ((k : ℝ) * ((k : ℝ) + 1))) *
      ((2 * Ds ^ 2 / (3 * (Ts : ℝ))) / ((k : ℝ) / (3 * L))) = 2 * L * Ds ^ 2 / (Ts : ℝ) := by
    field_simp [hL.ne', hk_pos.ne', hTs_pos.ne']
  have hden : 1 - L * (2 / ((k : ℝ) + 1)) * ((k : ℝ) / (3 * L)) =
      ((k : ℝ) + 3) / (3 * ((k : ℝ) + 1)) := by field_simp [hL.ne']; ring
  have h2 : (2 / ((k : ℝ) + 1)) / (2 / ((k : ℝ) * ((k : ℝ) + 1))) *
      (((k : ℝ) / (3 * L)) / (2 * (1 - L * (2 / ((k : ℝ) + 1)) * ((k : ℝ) / (3 * L)))) *
        (L ^ 2 * Ds ^ 2 / ((Ts : ℝ) * ((k : ℝ) + 1) ^ 2))) =
      L * Ds ^ 2 * (k : ℝ) ^ 2 / (2 * (Ts : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 3)) := by
    rw [hden]; field_simp [hL.ne', hk_pos.ne', hTs_pos.ne']
  have hle : L * Ds ^ 2 * (k : ℝ) ^ 2 / (2 * (Ts : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 3)) ≤
      L * Ds ^ 2 * (k : ℝ) / (2 * (Ts : ℝ) * ((k : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum_nn : 0 ≤ L * Ds ^ 2 * (k : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (k : ℝ) * (2 * (Ts : ℝ) * ((k : ℝ) + 1)) ≤
      ((k : ℝ) + 3) * (2 * (Ts : ℝ) * ((k : ℝ) + 1)) from
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hnum_nn]
  linarith

private lemma storc_potential_telescoping (L Ds : ℝ) (hL : 0 < L) {Ts t : ℕ} (hTs : 1 ≤ Ts)
    (ht1 : 1 ≤ t) (htT : t ≤ Ts) (avgF avgX : ℕ → ℝ) (hx0 : avgX 0 ≤ Ds ^ 2)
    (hstep : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      (storcGammaWeight k)⁻¹ * avgF k + 3 * L / 2 * avgX k ≤
        (if k = 1 then 3 * L / 2 * avgX 0
         else (storcGammaWeight (k - 1))⁻¹ * avgF (k - 1) + 3 * L / 2 * avgX (k - 1)) +
          (2 * L * Ds ^ 2 / (Ts : ℝ) +
            L * Ds ^ 2 * (k : ℝ) / (2 * (Ts : ℝ) * ((k : ℝ) + 1)))) :
    (storcGammaWeight t)⁻¹ * avgF t + 3 * L / 2 * avgX t ≤ 4 * L * Ds ^ 2 := by
  have hTs_pos : (0 : ℝ) < Ts := Nat.cast_pos.2 hTs
  let err : ℕ → ℝ := fun k ↦
    2 * L * Ds ^ 2 / (Ts : ℝ) + L * Ds ^ 2 * (k : ℝ) / (2 * (Ts : ℝ) * ((k : ℝ) + 1))
  have hind : ∀ r : ℕ, 1 ≤ r → r ≤ t →
      (storcGammaWeight r)⁻¹ * avgF r + 3 * L / 2 * avgX r ≤
        3 * L / 2 * avgX 0 + ∑ k ∈ Finset.Icc 1 r, err k := by
    intro r hr1 hrt
    induction r with
    | zero => omega
    | succ r ih =>
      have hs := hstep (r + 1) (Nat.succ_pos r) hrt
      by_cases hr0 : r = 0
      · subst hr0
        rw [ite_eq_left_iff.2 (fun h ↦ (h rfl).elim)] at hs
        simpa only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton] using hs
      · have ih' := ih (Nat.one_le_iff_ne_zero.2 hr0) (by omega)
        rw [ite_eq_right_iff.2 (fun h ↦ by omega), Nat.add_sub_cancel] at hs
        have hsum_split : ∑ k ∈ Finset.Icc 1 (r + 1), err k =
            (∑ k ∈ Finset.Icc 1 r, err k) + err (r + 1) := by
          rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
            ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
          rw [Finset.sum_insert (by simp), add_comm]
        linarith
  have hsum_bound : ∑ k ∈ Finset.Icc 1 t, err k ≤ 5 / 2 * L * Ds ^ 2 := by
    have hterm_le : ∀ k ∈ Finset.Icc 1 t, err k ≤ (5 / 2 * L * Ds ^ 2) / (Ts : ℝ) := by
      intro k _
      have hdiv : L * Ds ^ 2 * (k : ℝ) / (2 * (Ts : ℝ) * ((k : ℝ) + 1)) ≤
          L * Ds ^ 2 / (2 * (Ts : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn : 0 ≤ L * Ds ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (show (k : ℝ) * (2 * (Ts : ℝ)) ≤
          ((k : ℝ) + 1) * (2 * (Ts : ℝ)) from
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hnn]
      have h52 : 2 * L * Ds ^ 2 / (Ts : ℝ) + L * Ds ^ 2 / (2 * (Ts : ℝ)) =
          (5 / 2 * L * Ds ^ 2) / (Ts : ℝ) := by ring
      dsimp only [err]; linarith
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum_le
    have ht_le : (t : ℝ) / (Ts : ℝ) ≤ 1 := (div_le_one hTs_pos).2 (by exact_mod_cast htT)
    have hnn : 0 ≤ 5 / 2 * L * Ds ^ 2 := by positivity
    calc ∑ k ∈ Finset.Icc 1 t, err k
        ≤ (t : ℝ) * ((5 / 2 * L * Ds ^ 2) / (Ts : ℝ)) := hsum_le
      _ = (5 / 2 * L * Ds ^ 2) * ((t : ℝ) / (Ts : ℝ)) := by ring
      _ ≤ (5 / 2 * L * Ds ^ 2) * 1 := mul_le_mul_of_nonneg_left ht_le hnn
      _ = 5 / 2 * L * Ds ^ 2 := mul_one _
  have hfinal := hind t ht1 le_rfl
  nlinarith

/-- Inner-epoch strengthened potential bound: under convex finite-sum assumptions, bounded
diameter `D`, `1 ≤ Ts`, `𝔼[‖xTil ω₀ - xStar‖ ^ 2] ≤ Ds ^ 2`, and inner gradient variance
bound `𝔼[‖G_k - ∇f(x̲_k)‖ ^ 2] ≤ L ^ 2 * Ds ^ 2 / (Ts * (k + 1) ^ 2)` for `1 ≤ k ≤ t ≤ Ts`,
`(storcGammaWeight t)⁻¹ * 𝔼[f(x̄_t) - f(xStar)] + 3 * L / 2 * 𝔼[‖x_t - xStar‖ ^ 2] ≤
4 * L * Ds ^ 2`. -/
theorem storcEpoch_potential_le {Ω₀ : Type*} [Fintype Ω₀] [Nonempty Ω₀]
    {C : Set E} {D L Ds : ℝ} (hC : HasBoundedDiam C D) {n : ℕ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : IsConvexSmoothFiniteSum L f g)
    {xStar : E} (hxStar : xStar ∈ C)
    {Ts : ℕ} (hTs : 1 ≤ Ts) {m : ℕ → ℕ} (hm : ∀ k ∈ Finset.Icc 1 Ts, 1 ≤ m k)
    (xTil : Ω₀ → E) (hxTil_mem : ∀ ω₀ : Ω₀, xTil ω₀ ∈ C)
    (hxTil_dist : (Fintype.card Ω₀ : ℝ)⁻¹ * ∑ ω₀ : Ω₀, ‖xTil ω₀ - xStar‖ ^ 2 ≤ Ds ^ 2)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ Ts)
    (hvar : ∀ k : ℕ, 1 ≤ k → ∀ hkT : k ≤ Ts, k ≤ t →
      (Fintype.card Ω₀ : ℝ)⁻¹ * ∑ ω₀ : Ω₀,
        (Fintype.card (StorcEpochTape Ts m n) : ℝ)⁻¹ *
          ∑ batches : StorcEpochTape Ts m n,
            ‖let state := storcInner C D L Ds Ts m g (xTil ω₀) batches (k - 1)
             let xUnder := storcUnder (storcAlpha k) state.2 state.1
             storcMinibatchGrad g (xTil ω₀) xUnder (batches ⟨k - 1, by omega⟩) -
             finiteSumGrad g xUnder‖ ^ 2 ≤
        L ^ 2 * Ds ^ 2 / ((Ts : ℝ) * ((k : ℝ) + 1) ^ 2)) :
    let avgF : ℝ := (Fintype.card Ω₀ : ℝ)⁻¹ * ∑ ω₀ : Ω₀,
      (Fintype.card (StorcEpochTape Ts m n) : ℝ)⁻¹ * ∑ batches : StorcEpochTape Ts m n,
        (finiteSumObj f (storcInner C D L Ds Ts m g (xTil ω₀) batches t).2 -
          finiteSumObj f xStar)
    let avgX : ℝ := (Fintype.card Ω₀ : ℝ)⁻¹ * ∑ ω₀ : Ω₀,
      (Fintype.card (StorcEpochTape Ts m n) : ℝ)⁻¹ * ∑ batches : StorcEpochTape Ts m n,
        ‖(storcInner C D L Ds Ts m g (xTil ω₀) batches t).1 - xStar‖ ^ 2
    (storcGammaWeight t)⁻¹ * avgF + 3 * L / 2 * avgX ≤ 4 * L * Ds ^ 2 := by
  dsimp only
  set F := finiteSumObj f; set Gf := finiteSumGrad g
  have hL := hconv.L_pos; have hn := hconv.n_pos
  have : Nonempty (StorcEpochTape Ts m n) := nonempty_storcEpochTape hn m
  let avgF : ℕ → ℝ := fun r ↦ uniAvg fun ω₀ : Ω₀ ↦ uniAvg fun batches : StorcEpochTape Ts m n ↦
    F (storcInner C D L Ds Ts m g (xTil ω₀) batches r).2 - F xStar
  let avgX : ℕ → ℝ := fun r ↦ uniAvg fun ω₀ : Ω₀ ↦ uniAvg fun batches : StorcEpochTape Ts m n ↦
    ‖(storcInner C D L Ds Ts m g (xTil ω₀) batches r).1 - xStar‖ ^ 2
  have hx0 : avgX 0 ≤ Ds ^ 2 := by
    have heq : avgX 0 = uniAvg (fun ω₀ : Ω₀ ↦ ‖xTil ω₀ - xStar‖ ^ 2) := by
      refine congrArg uniAvg (funext fun ω₀ ↦ ?_); simp [storcInner_zero, uniAvg_const]
    rw [heq]; exact hxTil_dist
  refine storc_potential_telescoping L Ds hL hTs ht1 htT avgF avgX hx0 fun k hk1 hkt ↦ ?_
  have hkT : k ≤ Ts := hkt.trans htT
  let j : Fin Ts := ⟨k - 1, by omega⟩
  have hj_succ : j.1 + 1 = k := Nat.sub_add_cancel hk1
  have hm_k : 1 ≤ m k := hm k (Finset.mem_Icc.2 ⟨hk1, hkT⟩)
  have hm_j : 0 < m (j.1 + 1) := by rw [hj_succ]; omega
  have : Nonempty (Fin (m (j.1 + 1)) → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  set α := storcAlpha k; set γ := storcGamma L k
  set η := storcEta Ds Ts; set Γ := storcGammaWeight k
  have hα_pos : 0 < α := (storcAlpha_mem_Ioc hk1).1
  have hΓ_pos : 0 < Γ := storcGammaWeight_pos hk1
  have hγ_pos : 0 < γ := by rw [show γ = (k : ℝ) / (3 * L) from rfl]; positivity
  have hLαγ : L * α * γ = 2 * (k : ℝ) / (3 * ((k : ℝ) + 1)) := by
    simp only [α, γ, storcAlpha_apply, storcGamma_apply]; field_simp [hL.ne']
  have h1mLαγ_pos : 0 < 1 - L * α * γ := by rw [hLαγ, sub_pos, div_lt_one (by positivity)]; linarith
  let varK : ℝ := uniAvg fun ω₀ : Ω₀ ↦ uniAvg fun batches : StorcEpochTape Ts m n ↦
    ‖let state := storcInner C D L Ds Ts m g (xTil ω₀) batches (k - 1)
     let xUnder := storcUnder α state.2 state.1
     storcMinibatchGrad g (xTil ω₀) xUnder (batches j) - Gf xUnder‖ ^ 2
  have hstep_ω : ∀ ω₀ : Ω₀,
      uniAvg (fun batches : StorcEpochTape Ts m n ↦
        F (storcInner C D L Ds Ts m g (xTil ω₀) batches k).2 - F xStar) ≤
      (1 - α) * uniAvg (fun batches : StorcEpochTape Ts m n ↦
        F (storcInner C D L Ds Ts m g (xTil ω₀) batches (k - 1)).2 - F xStar) +
      α * (η / γ + (2 * γ)⁻¹ *
        (uniAvg (fun batches : StorcEpochTape Ts m n ↦
            ‖(storcInner C D L Ds Ts m g (xTil ω₀) batches (k - 1)).1 - xStar‖ ^ 2) -
         uniAvg (fun batches : StorcEpochTape Ts m n ↦
            ‖(storcInner C D L Ds Ts m g (xTil ω₀) batches k).1 - xStar‖ ^ 2)) +
        γ / (2 * (1 - L * α * γ)) *
          uniAvg (fun batches : StorcEpochTape Ts m n ↦
            ‖let state := storcInner C D L Ds Ts m g (xTil ω₀) batches (k - 1)
             let xUnder := storcUnder α state.2 state.1
             storcMinibatchGrad g (xTil ω₀) xUnder (batches j) - Gf xUnder‖ ^ 2)) := by
    intro ω₀
    let inn := storcInner C D L Ds Ts m g (xTil ω₀)
    have hpt_batch : ∀ batches : StorcEpochTape Ts m n,
        uniAvg (fun b : Fin (m (j.1 + 1)) → Fin n ↦
          F (storcInnerStep C D (storcAlpha (j.1 + 1)) (storcGamma L (j.1 + 1)) (storcEta Ds Ts)
            g (xTil ω₀) b (inn batches j.1).1 (inn batches j.1).2).2 - F xStar) ≤
        (1 - α) * (F (inn batches j.1).2 - F xStar) +
        α * (η / γ + (2 * γ)⁻¹ * (‖(inn batches j.1).1 - xStar‖ ^ 2 -
          uniAvg (fun b : Fin (m (j.1 + 1)) → Fin n ↦
            ‖(storcInnerStep C D (storcAlpha (j.1 + 1)) (storcGamma L (j.1 + 1)) (storcEta Ds Ts)
              g (xTil ω₀) b (inn batches j.1).1 (inn batches j.1).2).1 - xStar‖ ^ 2)) +
          γ / (2 * (1 - L * α * γ)) * uniAvg (fun b : Fin (m (j.1 + 1)) → Fin n ↦
            ‖storcMinibatchGrad g (xTil ω₀)
                  (storcUnder α (inn batches j.1).2 (inn batches j.1).1) b -
              Gf (storcUnder α (inn batches j.1).2 (inn batches j.1).1)‖ ^ 2)) := by
      intro batches
      have hmem := (storcInner_mem hC L Ds Ts m g (hxTil_mem ω₀) batches j.1).1
      have hle := uniAvg_le fun b : Fin (m (j.1 + 1)) → Fin n ↦
        storc_step_pointwise_le hC hn hconv.convex_comp hconv.smooth_comp hL hxStar
          (Ds := Ds) (Nat.succ_pos j.1) Ts (xTil ω₀) b (xBarPrev := (inn batches j.1).2) hmem
      have hzero : uniAvg (fun b : Fin (m (j.1 + 1)) → Fin n ↦
          ⟪storcMinibatchGrad g (xTil ω₀)
              (storcUnder α (inn batches j.1).2 (inn batches j.1).1) b -
            Gf (storcUnder α (inn batches j.1).2 (inn batches j.1).1),
           xStar - (inn batches j.1).1⟫) = 0 := by
        set hxU := storcUnder α (inn batches j.1).2 (inn batches j.1).1
        have havg_g := storcMinibatchGrad_avg_eq hn hm_j g (xTil ω₀) hxU
        have hnm : ((n ^ m (j.1 + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        have hsum_g : ∑ b : Fin (m (j.1 + 1)) → Fin n,
            storcMinibatchGrad g (xTil ω₀) hxU b =
            ((n ^ m (j.1 + 1) : ℕ) : ℝ) • Gf hxU := by
          have := congrArg (fun v : E ↦ ((n ^ m (j.1 + 1) : ℕ) : ℝ) • v) havg_g
          rwa [smul_smul, mul_inv_cancel₀ hnm, one_smul] at this
        have hsum0 : ∑ b : Fin (m (j.1 + 1)) → Fin n,
            (storcMinibatchGrad g (xTil ω₀) hxU b - Gf hxU) = 0 := by
          rw [Finset.sum_sub_distrib, hsum_g, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]
          simp
        rw [uniAvg, ← sum_inner, hsum0, inner_zero_left, mul_zero]
      simp only [Nat.succ_eq_add_one, hj_succ, uniAvg_add, uniAvg_sub, uniAvg_mul_left,
        uniAvg_const] at hle
      rw [show storcAlpha (j.1 + 1) = α from hj_succ ▸ rfl,
        show storcGamma L (j.1 + 1) = γ from hj_succ ▸ rfl,
        show storcEta Ds Ts = η from rfl]
      dsimp only [inn, F, Gf] at hle hzero ⊢
      simp only [uniAvg_sub, uniAvg_const]
      rw [hzero, add_zero] at hle
      exact hle
    have hbatch_avg := uniAvg_le hpt_batch
    simp only [uniAvg_add, uniAvg_sub, uniAvg_mul_left, uniAvg_const] at hbatch_avg
    have hrF := avg_epoch_step_eq C D L Ds Ts hn m g (xTil ω₀) j (fun p ↦ F p.2)
    have hrX := avg_epoch_step_eq C D L Ds Ts hn m g (xTil ω₀) j (fun p ↦ ‖p.1 - xStar‖ ^ 2)
    have hrD := avg_epoch_grad_eq C D L Ds Ts hn m g (xTil ω₀) j fun st b ↦
      ‖storcMinibatchGrad g (xTil ω₀) (storcUnder α st.2 st.1) b -
        Gf (storcUnder α st.2 st.1)‖ ^ 2
    dsimp only [inn] at hbatch_avg
    simp only [hj_succ] at hbatch_avg hrF hrX hrD
    rw [← hrF, ← hrX, ← hrD] at hbatch_avg
    simp only [uniAvg_sub, uniAvg_const]
    linarith
  have hω_avg := uniAvg_le hstep_ω
  simp only [uniAvg_add, uniAvg_sub, uniAvg_mul_left, uniAvg_const] at hω_avg
  have havgF_ineq : avgF k ≤ (1 - α) * avgF (k - 1) +
      α * (η / γ + (2 * γ)⁻¹ * (avgX (k - 1) - avgX k) + γ / (2 * (1 - L * α * γ)) * varK) := by
    simpa only [avgF, avgX, varK, uniAvg_sub, uniAvg_const] using hω_avg
  have hvar_scaled : (α / Γ) * (η / γ + γ / (2 * (1 - L * α * γ)) * varK) ≤
      2 * L * Ds ^ 2 / (Ts : ℝ) + L * Ds ^ 2 * (k : ℝ) / (2 * (Ts : ℝ) * ((k : ℝ) + 1)) := by
    have hvk := hvar k hk1 hkT hkt
    have hvk' : varK ≤ L ^ 2 * Ds ^ 2 / ((Ts : ℝ) * ((k : ℝ) + 1) ^ 2) := by
      simpa only [varK, uniAvg] using hvk
    have hden_pos : 0 ≤ γ / (2 * (1 - L * α * γ)) := div_nonneg hγ_pos.le (by linarith)
    have h1 := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (η / γ)) (mul_le_mul_of_nonneg_left hvk' hden_pos))
      (div_nonneg hα_pos.le hΓ_pos.le)
    exact h1.trans (storc_step_rhs_simplify L Ds hL hTs hk1)
  have hcomb := mul_le_mul_of_nonneg_left havgF_ineq (inv_nonneg.2 hΓ_pos.le)
  have hcoeff_eq : α / (Γ * (2 * γ)) = 3 * L / 2 := by
    have hc := storc_coeff_const L hL hk1
    calc α / (Γ * (2 * γ)) = (α / (γ * Γ)) / 2 := by ring
      _ = (3 * L) / 2 := by rw [hc]
      _ = 3 * L / 2 := by ring
  have hscaled_exp : Γ⁻¹ * ((1 - α) * avgF (k - 1) +
      α * (η / γ + (2 * γ)⁻¹ * (avgX (k - 1) - avgX k) + γ / (2 * (1 - L * α * γ)) * varK)) =
      (Γ⁻¹ * (1 - α)) * avgF (k - 1) + (α / (Γ * (2 * γ))) * (avgX (k - 1) - avgX k) +
      (α / Γ) * (η / γ + γ / (2 * (1 - L * α * γ)) * varK) := by ring
  rw [hscaled_exp, hcoeff_eq] at hcomb
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have hα1 : α = 1 := by simp [α, storcAlpha_apply]; norm_num
    have hΓ1 : Γ = 1 := storcGammaWeight_one
    rw [ite_eq_left_iff.2 fun h ↦ (h rfl).elim]
    have h1m : 1 - α = 0 := by linarith
    rw [h1m, mul_zero, zero_mul, zero_add] at hcomb
    change Γ⁻¹ * avgF 1 + 3 * L / 2 * avgX 1 ≤ _
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hΓ_rec := storcGammaWeight_recurrence hk2
    rw [ite_eq_right_iff.2 fun h ↦ (hk_eq1 h).elim]
    have hratio : Γ⁻¹ * (1 - α) = (storcGammaWeight (k - 1))⁻¹ := by
      have hΓprev : storcGammaWeight (k - 1) ≠ 0 := (storcGammaWeight_pos (by omega)).ne'
      have h1m_ne : 1 - α ≠ 0 := by
        have hlt : α < 1 := by
          simp only [α, storcAlpha_apply]; rw [div_lt_one (by positivity)]
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        linarith
      change (storcGammaWeight k)⁻¹ * (1 - storcAlpha k) = (storcGammaWeight (k - 1))⁻¹
      rw [hΓ_rec, mul_inv, mul_assoc, inv_mul_cancel₀ h1m_ne, mul_one]
    rw [hratio] at hcomb
    change Γ⁻¹ * avgF k + 3 * L / 2 * avgX k ≤ _
    linarith

/-- Inner-epoch suboptimality bound: under the hypotheses of `storcEpoch_potential_le`,
`𝔼[f(x̄_t) - f(xStar)] ≤ 8 * L * Ds ^ 2 / (t * (t + 1))`. -/
theorem storcEpoch_sub_le {Ω₀ : Type*} [Fintype Ω₀] [Nonempty Ω₀]
    {C : Set E} {D L Ds : ℝ} (hC : HasBoundedDiam C D) {n : ℕ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : IsConvexSmoothFiniteSum L f g)
    {xStar : E} (hxStar : xStar ∈ C)
    {Ts : ℕ} (hTs : 1 ≤ Ts) {m : ℕ → ℕ} (hm : ∀ k ∈ Finset.Icc 1 Ts, 1 ≤ m k)
    (xTil : Ω₀ → E) (hxTil_mem : ∀ ω₀ : Ω₀, xTil ω₀ ∈ C)
    (hxTil_dist : (Fintype.card Ω₀ : ℝ)⁻¹ * ∑ ω₀ : Ω₀, ‖xTil ω₀ - xStar‖ ^ 2 ≤ Ds ^ 2)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ Ts)
    (hvar : ∀ k : ℕ, 1 ≤ k → ∀ hkT : k ≤ Ts, k ≤ t →
      (Fintype.card Ω₀ : ℝ)⁻¹ * ∑ ω₀ : Ω₀,
        (Fintype.card (StorcEpochTape Ts m n) : ℝ)⁻¹ *
          ∑ batches : StorcEpochTape Ts m n,
            ‖let state := storcInner C D L Ds Ts m g (xTil ω₀) batches (k - 1)
             let xUnder := storcUnder (storcAlpha k) state.2 state.1
             storcMinibatchGrad g (xTil ω₀) xUnder (batches ⟨k - 1, by omega⟩) -
             finiteSumGrad g xUnder‖ ^ 2 ≤
        L ^ 2 * Ds ^ 2 / ((Ts : ℝ) * ((k : ℝ) + 1) ^ 2)) :
    (Fintype.card Ω₀ : ℝ)⁻¹ * ∑ ω₀ : Ω₀,
      (Fintype.card (StorcEpochTape Ts m n) : ℝ)⁻¹ * ∑ batches : StorcEpochTape Ts m n,
        (finiteSumObj f (storcInner C D L Ds Ts m g (xTil ω₀) batches t).2 -
          finiteSumObj f xStar) ≤
      8 * L * Ds ^ 2 / ((t : ℝ) * ((t : ℝ) + 1)) := by
  have hpot := storcEpoch_potential_le hC hconv hxStar hTs hm xTil hxTil_mem hxTil_dist ht1 htT hvar
  dsimp only at hpot
  have hL := hconv.L_pos
  have hX_nn : 0 ≤ 3 * L / 2 * ((Fintype.card Ω₀ : ℝ)⁻¹ * ∑ ω₀ : Ω₀,
      (Fintype.card (StorcEpochTape Ts m n) : ℝ)⁻¹ * ∑ batches : StorcEpochTape Ts m n,
        ‖(storcInner C D L Ds Ts m g (xTil ω₀) batches t).1 - xStar‖ ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hΓ_pos := storcGammaWeight_pos ht1
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (storcGammaWeight t)⁻¹ * ((Fintype.card Ω₀ : ℝ)⁻¹ * ∑ ω₀ : Ω₀,
      (Fintype.card (StorcEpochTape Ts m n) : ℝ)⁻¹ * ∑ batches : StorcEpochTape Ts m n,
        (finiteSumObj f (storcInner C D L Ds Ts m g (xTil ω₀) batches t).2 -
          finiteSumObj f xStar)) ≤ 4 * L * Ds ^ 2) hΓ_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hΓ_pos.ne', one_mul] at hmul
  exact hmul.trans_eq (by rw [storcGammaWeight_apply]; ring)

end Lemma3

end Papers.arxiv_2109_08858

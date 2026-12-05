module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Bridged Hamiltonian
   Cycles in Sub-critical Random Geometric Graphs", arXiv:2112.05641,
   https://arxiv.org/abs/2112.05641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05641.BackboneEvents

/-!
# Case-1 Counterexamples for Discretization, Sparse-Cell, and Isolated-Component Bounds

This module formalizes three explicit Case-1 counterexamples to literal symbolic statements in
Ganesan (`arXiv:2112.05641`):

1. `appendix_discretization_counterexample` & `appendix_discretization_counterexample_standing`:
   when $\omega_n \to \infty$ grows super-logarithmically without $\theta_n \le D_2 \log n$, no
   integer grid size $N \in \mathbb{N}$ and $\gamma \in (0, 1)$ can satisfy `(3.1)` (`tn_def`),
   even under all Theorem 1 standing hypotheses (`f ≡ 1`, `ε₁ = ε₂ = 1`, `L = 9`, `α = 80`).
2. `good_lem_counterexample`: even for `f ≡ 1`, `L = 9`, `α = 80`, `q = 1`, and an explicit
   super-logarithmic $\omega_n \to \infty$ admitting exact integer grid sizes
   $N_n = \lfloor \sqrt{n / (\log n)^3} \rfloor$ with $\gamma_n = 1/2 \in (0, 1)$, the literal
   upper bound of Lemma 2 (`good_lem`, `(3.2)`) strictly reverses for all sufficiently large $n$.
3. `literal_inEvent_counterexample`: under the literal symbolic formula `(4.2)` (`za_def`) without
   restricting $A$ to dense cells (`isDenseCell L ω A = true`), any configuration in $F_n$ with at
   least one sparse cell triggers `literalInEvent`, keeping `ℙ(I_n^{lit}) ≥ 1/4` even for `f ≡ 1`,
   `L = 9`, `α = 72`, `M = 96`, and `ω_n = log log n → ∞` (which satisfies `θ_n ≤ D₂ log n`),
   contradicting `(4.4)`.
-/

public section

namespace Papers.arxiv_2112_05641

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval ProbabilityTheory

/-! ### 1. Counterexamples to the unrestricted Appendix discretization -/

/-- Counterexample offset sequence $\omega_n = 8n - \log n - \log\log n$ for which
$\theta_n = 8n$ when $\varepsilon_1 = \alpha = 1$. -/
noncomputable def appendixErrataOmega (n : ℕ) : ℝ :=
  8 * (n : ℝ) - Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))

theorem appendixErrataOmega_def (n : ℕ) :
    appendixErrataOmega n = 8 * (n : ℝ) - Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) := by
  rfl

theorem tendsto_appendixErrataOmega :
    Filter.Tendsto appendixErrataOmega Filter.atTop Filter.atTop := by
  have h6 : Filter.Tendsto (fun n : ℕ ↦ (6 : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h6
  refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
  have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hlog_pos
  rw [appendixErrataOmega_def]
  linarith

theorem thetaSeq_appendixErrataOmega :
    ∀ n : ℕ, 2 ≤ n → thetaSeq 1 1 appendixErrataOmega n = 8 * (n : ℝ) := fun n _ ↦ by
  rw [thetaSeq_def, appendixErrataOmega_def]
  ring

private lemma no_perfect_grid_div_of_theta_eq {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : θ = 8 * (n : ℝ)) :
    ¬ ∃ (N : ℕ) (γ : ℝ), γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = θ - γ := by
  rintro ⟨N, γ, hγ, hgrid⟩
  rw [hθ] at hgrid
  rcases Nat.lt_trichotomy N 1 with hN0 | rfl | hN2
  · have hN_eq : N = 0 := by omega
    subst hN_eq
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [CharP.cast_eq_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] at hgrid
    linarith [hγ.2]
  · simp only [Nat.cast_one, div_one, one_pow, mul_one] at hgrid
    linarith [hγ.1]
  · have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hN_sq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hle : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 ≤ 2 * (n : ℝ) := by
      have hdiv : 8 * (n : ℝ) / (N : ℝ) ^ 2 ≤ 8 * (n : ℝ) / 4 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hN_sq
      have heq : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = 8 * (n : ℝ) / (N : ℝ) ^ 2 := by ring
      linarith
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hγ.2]

/-- Counterexample showing that the unrestricted discretization claim in Section 3 / Appendix
requires an upper growth bound on $\theta_n$ (such as $\theta_n \le D_2 \log n$): with
$\varepsilon_1 = 1$, $\alpha = 1$, and $\omega_n \to \infty$ chosen so that $\theta_n = 8n$ for
$n \ge 2$, no $(N, \gamma) \in \mathbb{N} \times (0, 1)$ satisfies
$8 n (1 / N)^2 = \theta_n - \gamma$ for any $n \ge 2$. -/
theorem appendix_discretization_counterexample :
    ∃ (ε₁ α : ℝ) (ω : ℕ → ℝ),
      0 < ε₁ ∧ 0 < α ∧ Filter.Tendsto ω Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, 2 ≤ n → thetaSeq ε₁ α ω n = 8 * (n : ℝ)) ∧
      ∀ n : ℕ, 2 ≤ n → ¬ ∃ (N : ℕ) (γ : ℝ), γ ∈ Set.Ioo (0 : ℝ) 1 ∧
        8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ := by
  refine ⟨1, 1, appendixErrataOmega, one_pos, one_pos, tendsto_appendixErrataOmega,
    thetaSeq_appendixErrataOmega, fun n hn ↦
      no_perfect_grid_div_of_theta_eq hn (thetaSeq_appendixErrataOmega n hn)⟩

/-- Standing-hypothesis strengthening of `appendix_discretization_counterexample`: even under
all Theorem 1 standing hypotheses (`f ≡ 1`, `ε₁ = ε₂ = 1`, `L = 9`, `α = 80`, `ω → ∞`),
without an upper growth condition `θ_n ≤ D₂ log n`, no `(N, γ) ∈ ℕ × (0, 1)` satisfies `(3.1)`
for any `n ≥ 2`. -/
theorem appendix_discretization_counterexample_standing :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ε₁ ε₂ α : ℝ) (L : ℕ) (ω : ℕ → ℝ),
      Measurable f ∧ 0 < ε₁ ∧ (∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂) ∧
      (∫ x in centeredUnitSquare, f x = 1) ∧ 9 ≤ L ∧ 8 * (L : ℝ) - 1 ≤ α ∧
      Filter.Tendsto ω Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, 2 ≤ n → thetaSeq ε₁ α ω n = 8 * (n : ℝ)) ∧
      ∀ n : ℕ, 2 ≤ n → ¬ ∃ (N : ℕ) (γ : ℝ), γ ∈ Set.Ioo (0 : ℝ) 1 ∧
        8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let ω : ℕ → ℝ := fun n ↦ 8 * (n : ℝ) - Real.log (n : ℝ) - 80 * Real.log (Real.log (n : ℝ))
  have hf_int : ∫ x in centeredUnitSquare, f x = 1 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_centeredUnitSquare,
      ENNReal.toReal_one, one_mul]
  have hω : Filter.Tendsto ω Filter.atTop Filter.atTop := by
    have h7 : Filter.Tendsto (fun n : ℕ ↦ (7 : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h7
    refine Filter.eventually_atTop.mpr ⟨26244, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hlog_pos]
    have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h
      linarith [show Real.sqrt (n : ℝ) / (1 / 2 : ℝ) = 2 * Real.sqrt (n : ℝ) by ring]
    have hsqrt_le : 162 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 162)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 162 ^ 2 ≤ n))
    have h162_le : 162 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      calc 162 * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    dsimp only [ω]
    linarith
  have hθ : ∀ n : ℕ, 2 ≤ n → thetaSeq 1 80 ω n = 8 * (n : ℝ) := fun n _ ↦ by
    rw [thetaSeq_def]; dsimp only [ω]; ring
  refine ⟨f, 1, 1, 80, 9, ω, measurable_const, one_pos, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, hf_int,
    le_rfl, by norm_num, hω, hθ, fun n hn ↦ no_perfect_grid_div_of_theta_eq hn (hθ n hn)⟩


/-! ### 2. Elementary binomial and exponential lower bounds -/

private lemma exp_neg_sub_two_sq_le_one_sub {x : ℝ} (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hlog : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  have hinv_diff : (1 - x)⁻¹ - 1 = x + x ^ 2 / (1 - x) := by
    field_simp [h1x.ne']
    ring
  have hquad : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
    have hle : x ^ 2 / (1 - x) ≤ x ^ 2 / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)
    linarith
  have hlog_ge : -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
    rw [Real.log_inv] at hlog
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ge
  rwa [Real.exp_log h1x] at hexp

private lemma one_sub_pow_ge_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    {m n : ℕ} (hmn : m ≤ n) :
    Real.exp (-((n : ℝ) * x) - 2 * (n : ℝ) * x ^ 2) ≤ (1 - x) ^ m := by
  have hbase := exp_neg_sub_two_sq_le_one_sub hx1
  have hpow : (Real.exp (-x - 2 * x ^ 2)) ^ m ≤ (1 - x) ^ m :=
    pow_le_pow_left₀ (Real.exp_pos _).le hbase m
  have hexp_m : (Real.exp (-x - 2 * x ^ 2)) ^ m =
      Real.exp ((m : ℝ) * (-x - 2 * x ^ 2)) :=
    (Real.exp_nat_mul (-x - 2 * x ^ 2) m).symm
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hneg : -x - 2 * x ^ 2 ≤ 0 := by nlinarith
  have harg : -((n : ℝ) * x) - 2 * (n : ℝ) * x ^ 2 ≤ (m : ℝ) * (-x - 2 * x ^ 2) := by
    have hmul : (n : ℝ) * (-x - 2 * x ^ 2) ≤ (m : ℝ) * (-x - 2 * x ^ 2) :=
      mul_le_mul_of_nonpos_right hmn_r hneg
    linarith
  exact (Real.exp_le_exp.mpr harg).trans (hexp_m.symm ▸ hpow)

private lemma nat_choose_eight_ge {n : ℕ} (hn : 16 ≤ n) :
    (n : ℝ) ^ 8 / 10321920 ≤ (n.choose 8 : ℝ) := by
  have hdesc : n.descFactorial 8 = ∏ i ∈ Finset.range 8, (n - i) :=
    Nat.descFactorial_eq_prod_range n 8
  have hprod_nat : (n - 7) ^ 8 ≤ n.descFactorial 8 := by
    rw [hdesc]
    calc (n - 7) ^ 8 = ∏ _i ∈ Finset.range 8, (n - 7) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range 8, (n - i) := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          have hi_lt : i < 8 := Finset.mem_range.mp hi
          omega
  have hprod : ((n : ℝ) / 2) ^ 8 ≤ (n.descFactorial 8 : ℝ) := by
    have h7_le : (n : ℝ) / 2 ≤ ((n - 7 : ℕ) : ℝ) := by
      have hn7 : 7 ≤ n := by omega
      rw [Nat.cast_sub hn7]
      have hn14 : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 14 ≤ n)
      linarith
    have hpow7 : ((n : ℝ) / 2) ^ 8 ≤ ((n - 7 : ℕ) : ℝ) ^ 8 :=
      pow_le_pow_left₀ (by positivity) h7_le 8
    have hcast : ((n - 7 : ℕ) : ℝ) ^ 8 ≤ (n.descFactorial 8 : ℝ) := by exact_mod_cast hprod_nat
    exact hpow7.trans hcast
  have hchoose : (n.choose 8 : ℝ) = (n.descFactorial 8 : ℝ) / (Nat.factorial 8 : ℝ) := by
    have h := Nat.choose_eq_descFactorial_div_factorial n 8
    have hdvd : Nat.factorial 8 ∣ n.descFactorial 8 := Nat.factorial_dvd_descFactorial n 8
    rw [h, Nat.cast_div hdvd (by norm_num)]
  have hfac8 : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [hchoose, hfac8]
  have hnum : (n : ℝ) ^ 8 / 256 ≤ (n.descFactorial 8 : ℝ) := by
    linarith [show ((n : ℝ) / 2) ^ 8 = (n : ℝ) ^ 8 / 256 by ring]
  have hdiv := div_le_div_of_nonneg_right hnum (by norm_num : (0 : ℝ) ≤ 40320)
  linarith

private lemma log_pow_six_lt_mul_nat_eventually {C : ℝ} (hC : 0 ≤ C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C * (Real.log (n : ℝ)) ^ 6 < (n : ℝ) := by
  let B : ℝ := C * 12 ^ 6
  refine ⟨max 2 (Nat.ceil (B ^ 2) + 1), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_bd : Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ (1 / 12 : ℝ) := by
    have h := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 12)
    linarith [show (n : ℝ) ^ (1 / 12 : ℝ) / (1 / 12 : ℝ) = 12 * (n : ℝ) ^ (1 / 12 : ℝ) by ring]
  have hpow6 : (Real.log (n : ℝ)) ^ 6 ≤ 12 ^ 6 * Real.sqrt (n : ℝ) := by
    have h1 : (Real.log (n : ℝ)) ^ 6 ≤ (12 * (n : ℝ) ^ (1 / 12 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ hlog_nn hlog_bd 6
    have h2 : ((n : ℝ) ^ (1 / 12 : ℝ)) ^ 6 = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 12 : ℝ)) 6, ← Real.rpow_mul hn_pos.le,
        show (1 / 12 : ℝ) * (6 : ℕ) = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
    calc (Real.log (n : ℝ)) ^ 6 ≤ 12 ^ 6 * ((n : ℝ) ^ (1 / 12 : ℝ)) ^ 6 := by linarith
      _ = 12 ^ 6 * Real.sqrt (n : ℝ) := by rw [h2]
  have hB : B < Real.sqrt (n : ℝ) := by
    have hn_gt : B ^ 2 < (n : ℝ) := by
      have hceil : (Nat.ceil (B ^ 2) : ℝ) < (n : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
      exact lt_of_le_of_lt (Nat.le_ceil _) hceil
    rw [← Real.sqrt_sq (by positivity : 0 ≤ B)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  calc C * (Real.log (n : ℝ)) ^ 6 ≤ C * (12 ^ 6 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow6 hC
    _ = B * Real.sqrt (n : ℝ) := by dsimp only [B]; ring
    _ < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_right hB hsqrt_pos
    _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le

/-! ### 3. Counterexample to literal Lemma 2 (`good_lem`) under super-logarithmic growth -/

/-- Explicit integer grid count $N_n = \lfloor \sqrt{n / (\log n)^3} \rfloor$ for the Lemma 2
counterexample. -/
noncomputable def goodLemErrataGrid (n : ℕ) : ℕ :=
  Nat.floor (Real.sqrt ((n : ℝ) / (Real.log (n : ℝ)) ^ 3))

theorem goodLemErrataGrid_def (n : ℕ) :
    goodLemErrataGrid n = Nat.floor (Real.sqrt ((n : ℝ) / (Real.log (n : ℝ)) ^ 3)) := by
  rfl

/-- Explicit super-logarithmic sequence $\omega_n = 8n / N_n^2 + 1/2 - \log n - 80\log\log n$
for the Lemma 2 counterexample with $\varepsilon_1 = \varepsilon_2 = 1$, $\alpha = 80$, $L = 9$,
and $\gamma_n = 1/2 \in (0, 1)$. -/
noncomputable def goodLemErrataOmega (n : ℕ) : ℝ :=
  8 * (n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2 + 1 / 2 -
    Real.log (n : ℝ) - 80 * Real.log (Real.log (n : ℝ))

theorem goodLemErrataOmega_def (n : ℕ) :
    goodLemErrataOmega n = 8 * (n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2 + 1 / 2 -
      Real.log (n : ℝ) - 80 * Real.log (Real.log (n : ℝ)) := by
  rfl

private lemma goodLemErrataGrid_bounds :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      16 ≤ n ∧ 4 ≤ Real.log (n : ℝ) ∧ 4 ≤ goodLemErrataGrid n ∧
      (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2 ∧
      (n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 3 ∧
      1 / (goodLemErrataGrid n : ℝ) ^ 2 ≤ 1 / 2 ∧
      2 * (n : ℝ) * (1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ 2 ≤ 1 := by
  obtain ⟨n₁, hn₁⟩ := log_pow_six_lt_mul_nat_eventually (C := 32) (by norm_num)
  let n₂ : ℕ := max 16 (Nat.ceil (Real.exp 4) + 1)
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn_n2
  have hlog4 : 4 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 4 ≤ (n : ℝ) := by
      have : (Nat.ceil (Real.exp 4) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 1) (le_trans (le_max_right _ _) hn_n2)
      exact le_trans (Nat.le_ceil _) this
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 4) hexp
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith
  have hcube_le_six : (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (n : ℝ)) ^ 6 :=
    pow_le_pow_right₀ hlog_ge1 (by norm_num)
  have hsix_lt : 32 * (Real.log (n : ℝ)) ^ 6 < (n : ℝ) := hn₁ n hn_n1
  have hcube_lt : 32 * (Real.log (n : ℝ)) ^ 3 < (n : ℝ) := by linarith
  have hratio_gt : 16 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hlog_pos 3)]
    linarith
  have hsqrt_ge4 : 4 ≤ Real.sqrt ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hN_ge4 : 4 ≤ goodLemErrataGrid n := by
    rw [goodLemErrataGrid_def]
    exact Nat.le_floor hsqrt_ge4
  have hN_pos : (0 : ℝ) < (goodLemErrataGrid n : ℝ) := by positivity
  have hN_le_sqrt : (goodLemErrataGrid n : ℝ) ≤ Real.sqrt ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) := by
    rw [goodLemErrataGrid_def]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  have hN_sq_le : (goodLemErrataGrid n : ℝ) ^ 2 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    have h := pow_le_pow_left₀ hN_pos.le hN_le_sqrt 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hdiv_ge : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hN_pos)]
    have h := mul_le_mul_of_nonneg_right hN_sq_le (pow_nonneg hlog_pos.le 3)
    rw [div_mul_cancel₀ _ (pow_pos hlog_pos 3).ne'] at h
    linarith
  have hsqrt_lt : Real.sqrt ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) <
      2 * (goodLemErrataGrid n : ℝ) := by
    have h1 : Real.sqrt ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) <
        (goodLemErrataGrid n : ℝ) + 1 := by
      rw [goodLemErrataGrid_def]; exact Nat.lt_floor_add_one _
    have hN1 : (1 : ℝ) ≤ (goodLemErrataGrid n : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ goodLemErrataGrid n)
    linarith
  have hratio_lt : (n : ℝ) / (Real.log (n : ℝ)) ^ 3 < 4 * (goodLemErrataGrid n : ℝ) ^ 2 := by
    have h := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at h
    linarith [show (2 * (goodLemErrataGrid n : ℝ)) ^ 2 =
      4 * (goodLemErrataGrid n : ℝ) ^ 2 by ring]
  have hdiv_le : (n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 3 := by
    rw [div_le_iff₀ (sq_pos_of_pos hN_pos)]
    have h := mul_le_mul_of_nonneg_right hratio_lt.le (pow_nonneg hlog_pos.le 3)
    rw [div_mul_cancel₀ _ (pow_pos hlog_pos 3).ne'] at h
    linarith
  have hinv_le : 1 / (goodLemErrataGrid n : ℝ) ^ 2 ≤ 1 / 2 := by
    have hN4 : (4 : ℝ) ≤ (goodLemErrataGrid n : ℝ) := by exact_mod_cast hN_ge4
    have hsq : (2 : ℝ) ≤ (goodLemErrataGrid n : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left zero_le_one zero_lt_two hsq
  have hquad_le : 2 * (n : ℝ) * (1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ 2 ≤ 1 := by
    have hinv_bd :
        1 / (goodLemErrataGrid n : ℝ) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [le_div_iff₀ hn_pos]
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hdiv_le
    have hprod : 2 * ((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2) *
          (1 / (goodLemErrataGrid n : ℝ) ^ 2) ≤
        2 * (4 * (Real.log (n : ℝ)) ^ 3) * (4 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le zero_le_two) hinv_bd
        (by positivity) (by positivity)
    have hlhs_eq : 2 * (n : ℝ) * (1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ 2 =
        2 * ((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2) * (1 / (goodLemErrataGrid n : ℝ) ^ 2) := by
      ring
    have hrhs_eq :
        2 * (4 * (Real.log (n : ℝ)) ^ 3) * (4 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) =
          32 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) := by
      ring
    have hrhs_le : 32 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ))]
      exact hsix_lt.le
    linarith
  exact ⟨hn16, hlog4, hN_ge4, hdiv_ge, hdiv_le, hinv_le, hquad_le⟩

theorem tendsto_goodLemErrataOmega :
    Filter.Tendsto goodLemErrataOmega Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlog
  obtain ⟨n₀, hn₀⟩ := goodLemErrataGrid_bounds
  refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨_, hlog4, _, hdiv_ge, _, _, _⟩ := hn₀ n hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hloglog : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  have hsq : 16 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hcube : 16 * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
    nlinarith [show (Real.log (n : ℝ)) ^ 3 = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 2 by ring]
  dsimp only
  rw [goodLemErrataOmega_def, mul_div_assoc]
  linarith

theorem thetaSeq_goodLemErrataOmega :
    ∀ n : ℕ, 2 ≤ n → 1 ≤ goodLemErrataGrid n →
      8 * (n : ℝ) * (1 / (goodLemErrataGrid n : ℝ)) ^ 2 =
        thetaSeq 1 80 goodLemErrataOmega n - (1 / 2 : ℝ) := fun n _ _ ↦ by
  rw [thetaSeq_def, goodLemErrataOmega_def]
  ring

private lemma good_lem_rhs_eq {C : ℝ} {n : ℕ} (hn2 : 2 ≤ n) :
    C / ((n : ℝ) ^ ((1 : ℕ) / 8 : ℝ) *
        (Real.log (n : ℝ)) ^ (((1 : ℕ) : ℝ) * (80 / 8 - ((9 : ℕ) : ℝ)))) *
      Real.exp (-(((1 : ℕ) : ℝ) * goodLemErrataOmega n / 8)) =
    C * Real.exp (-(1 / 16 : ℝ)) * (Real.log (n : ℝ)) ^ 9 *
      Real.exp (-((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hexp_split :
      Real.exp (-(((1 : ℕ) : ℝ) * goodLemErrataOmega n / 8)) =
        Real.exp (-((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2)) *
          Real.exp (-(1 / 16 : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) * (Real.log (n : ℝ)) ^ 10 := by
    have harg : -(((1 : ℕ) : ℝ) * goodLemErrataOmega n / 8) =
        -((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2) + (-(1 / 16 : ℝ)) +
          (Real.log (n : ℝ) / 8 + 10 * Real.log (Real.log (n : ℝ))) := by
      rw [goodLemErrataOmega_def]; norm_num; ring
    have hn_rpow : Real.exp (Real.log (n : ℝ) / 8) = (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    have hlog_rpow : Real.exp (10 * Real.log (Real.log (n : ℝ))) = (Real.log (n : ℝ)) ^ 10 := by
      rw [show 10 * Real.log (Real.log (n : ℝ)) =
          (10 : ℕ) * Real.log (Real.log (n : ℝ)) by norm_num,
        Real.exp_nat_mul, Real.exp_log hlog_pos]
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_add, hn_rpow, hlog_rpow]
    ring
  have hexp_simp : (((1 : ℕ) : ℝ) * (80 / 8 - ((9 : ℕ) : ℝ))) = 1 := by norm_num
  have hdiv_simp : ((1 : ℕ) : ℝ) / 8 = (1 / 8 : ℝ) := by norm_num
  rw [hexp_split, hexp_simp, hdiv_simp, Real.rpow_one]
  have hne_n : (n : ℝ) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hne_l : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
  field_simp [hne_n, hne_l]

private lemma good_lem_lhs_ge {n : ℕ} (hn16 : 16 ≤ n) (hlog_nn : 0 ≤ Real.log (n : ℝ))
    (hN_pos : 0 < goodLemErrataGrid n)
    (hdiv_ge : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2)
    (hinv_le : 1 / (goodLemErrataGrid n : ℝ) ^ 2 ≤ 1 / 2)
    (hquad_le : 2 * (n : ℝ) * (1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ 2 ≤ 1)
    (ij : Fin (goodLemErrataGrid n) × Fin (goodLemErrataGrid n)) :
    Real.exp (-1) / 10321920 * (Real.log (n : ℝ)) ^ 24 *
        Real.exp (-((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2)) ≤
      (sampleMeasure n (fun _ ↦ (1 : ℝ))).real
        (sparseCellEvent n (goodLemErrataGrid n) 9 ij) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  have hf_meas : Measurable f := measurable_const
  have hf_bounds : ∀ x ∈ centeredUnitSquare, (1 : ℝ) ≤ f x ∧ f x ≤ 1 :=
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hf_int : ∫ x in centeredUnitSquare, f x = 1 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_centeredUnitSquare,
      ENNReal.toReal_one, one_mul]
  let _ : IsProbabilityMeasure (sampleMeasure n f) :=
    isProbabilityMeasure_sampleMeasure n hf_meas one_pos hf_bounds hf_int
  have hsub : {ω₀ : Fin n → EuclideanSpace ℝ (Fin 2) | cellNodeCount ω₀ ij = 8} ⊆
      sparseCellEvent n (goodLemErrataGrid n) 9 ij := by
    intro ω₀ hω₀
    rw [mem_sparseCellEvent]
    have h8 : cellNodeCount ω₀ ij = 8 := hω₀
    omega
  have hmono :
      (sampleMeasure n f).real
          {ω₀ : Fin n → EuclideanSpace ℝ (Fin 2) | cellNodeCount ω₀ ij = 8} ≤
        (sampleMeasure n f).real (sparseCellEvent n (goodLemErrataGrid n) 9 ij) :=
    measureReal_mono hsub
  let p : unitInterval :=
    ⟨(nodeMeasure f).real (⋃ x ∈ ({ij} : Finset _), squareCell (goodLemErrataGrid n) x),
      measureReal_nonneg, nodeMeasure_real_le_one hf_meas one_pos hf_bounds hf_int _⟩
  have hlaw := hasLaw_sum_cellNodeCount hf_meas one_pos hf_bounds hf_int
    n (goodLemErrataGrid n) {ij}
  have hmeas8 : MeasurableSet {k : ℕ | k = 8} := by
    simpa only [Set.ofPred_eq_eq_singleton] using measurableSet_singleton (8 : ℕ)
  have hlaw_eq :
      (sampleMeasure n f).real
          {ω₀ : Fin n → EuclideanSpace ℝ (Fin 2) | cellNodeCount ω₀ ij = 8} =
        Bin(n, p).real {8} := by
    have h := hlaw.measureReal_eq (p := fun k : ℕ ↦ k = 8) hmeas8
    simp only [Finset.sum_singleton] at h
    convert h using 2
    ext k; simp
  have hp_eq : (p : ℝ) = 1 / (goodLemErrataGrid n : ℝ) ^ 2 := by
    have hb := nodeMeasure_real_biUnion_squareCell_bounds hf_meas one_pos hf_bounds hf_int
      (goodLemErrataGrid n) {ij}
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hb
    exact le_antisymm hb.2 hb.1
  have hbin : Bin(n, p).real {8} =
      (n.choose 8 : ℝ) * (1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ 8 *
        (1 - 1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ (n - 8) := by
    rw [binomial_real_singleton, hp_eq]
  have hN_pos_r : (0 : ℝ) < (goodLemErrataGrid n : ℝ) := by positivity
  have hchoose_part :
      (1 / 10321920 : ℝ) * (Real.log (n : ℝ)) ^ 24 ≤
        (n.choose 8 : ℝ) * (1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ 8 := by
    have hc := nat_choose_eight_ge hn16
    have hmul : (n : ℝ) ^ 8 / 10321920 * (1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ 8 ≤
        (n.choose 8 : ℝ) * (1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ 8 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have hlog24 : (Real.log (n : ℝ)) ^ 24 ≤ ((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2) ^ 8 := by
      have hpow := pow_le_pow_left₀ (pow_nonneg hlog_nn 3) hdiv_ge 8
      rwa [← pow_mul] at hpow
    have heq : (n : ℝ) ^ 8 / 10321920 * (1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ 8 =
        (1 / 10321920 : ℝ) * ((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2) ^ 8 := by
      ring
    linarith [mul_le_mul_of_nonneg_left hlog24 (by norm_num : (0 : ℝ) ≤ 1 / 10321920)]
  have hexp_part :
      Real.exp (-1) * Real.exp (-((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2)) ≤
        (1 - 1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ (n - 8) := by
    have h1 := one_sub_pow_ge_exp_neg (x := 1 / (goodLemErrataGrid n : ℝ) ^ 2)
      (by positivity) hinv_le (Nat.sub_le n 8)
    have h2 : Real.exp (-1) * Real.exp (-((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2)) ≤
        Real.exp (-((n : ℝ) * (1 / (goodLemErrataGrid n : ℝ) ^ 2)) -
          2 * (n : ℝ) * (1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdiv_eq : (n : ℝ) * (1 / (goodLemErrataGrid n : ℝ) ^ 2) =
          (n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2 := by ring
      linarith
    exact h2.trans h1
  have hprod :
      ((1 / 10321920 : ℝ) * (Real.log (n : ℝ)) ^ 24) *
          (Real.exp (-1) * Real.exp (-((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2))) ≤
        ((n.choose 8 : ℝ) * (1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ 8) *
          (1 - 1 / (goodLemErrataGrid n : ℝ) ^ 2) ^ (n - 8) :=
    mul_le_mul hchoose_part hexp_part (by positivity) (by positivity)
  have hlhs_eq :
      Real.exp (-1) / 10321920 * (Real.log (n : ℝ)) ^ 24 *
          Real.exp (-((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2)) =
        ((1 / 10321920 : ℝ) * (Real.log (n : ℝ)) ^ 24) *
          (Real.exp (-1) * Real.exp (-((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2))) := by
    ring
  rw [hlhs_eq]
  exact hprod.trans (by rw [← hbin, ← hlaw_eq]; exact hmono)

/-- Cell-level reversal of literal Lemma 2 (`good_lem`, `(3.2)`) for every square `ij` under the
uniform density `f ≡ 1`, `L = 9`, `α = 80`, `q = 1`, `γ = 1/2`, and `goodLemErrataOmega`. -/
theorem good_lem_counterexample_cell (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ goodLemErrataGrid n ∧
      ∀ ij : Fin (goodLemErrataGrid n) × Fin (goodLemErrataGrid n),
        C / ((n : ℝ) ^ ((1 : ℕ) / 8 : ℝ) *
            (Real.log (n : ℝ)) ^ (((1 : ℕ) : ℝ) * (80 / 8 - ((9 : ℕ) : ℝ)))) *
          Real.exp (-(((1 : ℕ) : ℝ) * goodLemErrataOmega n / 8)) <
        (sampleMeasure n (fun _ ↦ (1 : ℝ))).real
          (sparseCellEvent n (goodLemErrataGrid n) 9 ij) := by
  obtain ⟨n₁, hn₁⟩ := goodLemErrataGrid_bounds
  let c₁ : ℝ := Real.exp (-1) / 10321920
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  let thresh : ℝ := C * Real.exp (-(1 / 16 : ℝ)) / c₁ + 2
  refine ⟨max n₁ (Nat.ceil (Real.exp thresh) + 1), fun n hn ↦ ?_⟩
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨hn16, hlog4, hN4, hdiv_ge, _, hinv_le, hquad_le⟩ := hn₁ n hn_n1
  have hN1 : 1 ≤ goodLemErrataGrid n := by omega
  refine ⟨hN1, fun ij ↦ ?_⟩
  have hlog_ge : thresh ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp thresh ≤ (n : ℝ) := by
      have : (Nat.ceil (Real.exp thresh) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 1) (le_trans (le_max_right _ _) hn)
      exact le_trans (Nat.le_ceil _) this
    calc thresh = Real.log (Real.exp thresh) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith
  have hpow15 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 15 :=
    le_self_pow₀ hlog_ge1 (by norm_num)
  have hratio_gt : C * Real.exp (-(1 / 16 : ℝ)) / c₁ < (Real.log (n : ℝ)) ^ 15 := by
    dsimp only [thresh] at hlog_ge
    linarith
  have hcoeff_lt : C * Real.exp (-(1 / 16 : ℝ)) < c₁ * (Real.log (n : ℝ)) ^ 15 := by
    rw [div_lt_iff₀ hc₁] at hratio_gt
    linarith
  have hpoly_lt : C * Real.exp (-(1 / 16 : ℝ)) * (Real.log (n : ℝ)) ^ 9 <
      c₁ * (Real.log (n : ℝ)) ^ 24 := by
    have hmul := mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hlog_pos 9)
    calc C * Real.exp (-(1 / 16 : ℝ)) * (Real.log (n : ℝ)) ^ 9
        < c₁ * (Real.log (n : ℝ)) ^ 15 * (Real.log (n : ℝ)) ^ 9 := hmul
      _ = c₁ * (Real.log (n : ℝ)) ^ 24 := by ring
  have hexp_pos : 0 < Real.exp (-((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2)) := Real.exp_pos _
  have hrhs_lt :
      C * Real.exp (-(1 / 16 : ℝ)) * (Real.log (n : ℝ)) ^ 9 *
          Real.exp (-((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2)) <
        c₁ * (Real.log (n : ℝ)) ^ 24 *
          Real.exp (-((n : ℝ) / (goodLemErrataGrid n : ℝ) ^ 2)) :=
    mul_lt_mul_of_pos_right hpoly_lt hexp_pos
  have hlhs := good_lem_lhs_ge hn16 hlog_pos.le (by omega) hdiv_ge hinv_le hquad_le ij
  rw [good_lem_rhs_eq (by omega : 2 ≤ n)]
  exact hrhs_lt.trans_le hlhs

/-- Counterexample showing that literal Lemma 2 (`good_lem`, `(3.2)`) fails without an upper
growth condition such as $\theta_n \le D_2 \log n$, even when every standing hypothesis of
Theorem 1 (`0 < ε₁ ≤ f ≤ ε₂`, `∫_S f = 1`, `9 ≤ L`, `8 * L - 1 ≤ α`, `ω → ∞`), `1 ≤ q`, and
eventually `1 ≤ N_n` with `8 n / N_n^2 = θ_n - γ` for `γ ∈ (0, 1)` hold. -/
theorem good_lem_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ε₁ ε₂ α γ : ℝ) (L q : ℕ)
      (N : ℕ → ℕ) (ω : ℕ → ℝ),
      Measurable f ∧ 0 < ε₁ ∧ (∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂) ∧
      (∫ x in centeredUnitSquare, f x = 1) ∧
      0 < α ∧ 9 ≤ L ∧ 8 * (L : ℝ) - 1 ≤ α ∧ 1 ≤ q ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Filter.Tendsto ω Filter.atTop Filter.atTop ∧
      (∃ n₁ : ℕ, 3 ≤ n₁ ∧ ∀ n ≥ n₁, 1 ≤ N n ∧
        8 * (n : ℝ) * (1 / (N n : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ) ∧
      ∀ C : ℝ, 0 < C → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ S : Finset (Fin (N n) × Fin (N n)), S.card = q →
          C / ((n : ℝ) ^ ((q : ℝ) / 8) *
              (Real.log (n : ℝ)) ^ ((q : ℝ) * (α / 8 - (L : ℝ)))) *
            Real.exp (-((q : ℝ) * ω n / 8)) <
          (sampleMeasure n f).real (⋂ ij ∈ S, sparseCellEvent n (N n) L ij) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  have hf_int : ∫ x in centeredUnitSquare, f x = 1 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_centeredUnitSquare,
      ENNReal.toReal_one, one_mul]
  obtain ⟨n₁, hn₁⟩ := goodLemErrataGrid_bounds
  have hn₁_ge3 : 3 ≤ n₁ := by
    obtain ⟨hn16, _⟩ := hn₁ n₁ le_rfl
    omega
  refine ⟨f, 1, 1, 80, 1 / 2, 9, 1, goodLemErrataGrid, goodLemErrataOmega,
    measurable_const, one_pos, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, hf_int,
    by norm_num, le_rfl, by norm_num, le_rfl, ⟨by norm_num, by norm_num⟩,
    tendsto_goodLemErrataOmega,
    ⟨n₁, hn₁_ge3, fun n hn ↦ by
      obtain ⟨hn16, _, hN4, _, _, _, _⟩ := hn₁ n hn
      exact ⟨by omega, thetaSeq_goodLemErrataOmega n (by omega) (by omega)⟩⟩,
    fun C _ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := good_lem_counterexample_cell C
  refine ⟨n₀, fun n hn S hS ↦ ?_⟩
  obtain ⟨ij, rfl⟩ := Finset.card_eq_one.mp hS
  have hcell := (hn₀ n hn).2 ij
  simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left] using hcell

/-! ### 4. Counterexample to the literal symbolic `(4.2)` formula (`za_def`) vs. `(4.4)` -/

/-- Literal transcription of equation `(4.2)` (`za_def`, `rgg_ham_bridge.tex:399`):
`I^{lit}(A) := F_n ∩ {T(A) ≠ T(B)}` omitting the dense-cell guard `isDenseCell L ω A = true`.
Because `T(A) = ∅` whenever `A` is sparse (`:390`) and `T(B) ≠ ∅` on `F_n` (`:401`), any sparse
square causes `literalInCellEvent` to hold on all of `F_n`. -/
def literalInCellEvent (n N M K L : ℕ) (hN : N = K * M) (A : Fin N × Fin N) :
    Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  {ω | HasBackboneCrossings N M K hN (isDenseCell L ω) ∧
    ∃ B, IsBackboneComp N M K hN (isDenseCell L ω) B ∧ denseComp N (isDenseCell L ω) A ≠ B}

theorem literalInCellEvent_def (n N M K L : ℕ) (hN : N = K * M) (A : Fin N × Fin N) :
    literalInCellEvent n N M K L hN A =
      {ω | HasBackboneCrossings N M K hN (isDenseCell L ω) ∧
        ∃ B, IsBackboneComp N M K hN (isDenseCell L ω) B ∧
          denseComp N (isDenseCell L ω) A ≠ B} := by rfl

@[simp]
theorem mem_literalInCellEvent {n N M K L : ℕ} {hN : N = K * M} {A : Fin N × Fin N}
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ω ∈ literalInCellEvent n N M K L hN A ↔
      HasBackboneCrossings N M K hN (isDenseCell L ω) ∧
        ∃ B, IsBackboneComp N M K hN (isDenseCell L ω) B ∧
          denseComp N (isDenseCell L ω) A ≠ B := by rfl

/-- Union over all cells of the literal symbolic `I^{lit}(A)` event (`(4.3)`). -/
def literalInEvent (n N M K L : ℕ) (hN : N = K * M) :
    Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  ⋃ A : Fin N × Fin N, literalInCellEvent n N M K L hN A

theorem literalInEvent_def (n N M K L : ℕ) (hN : N = K * M) :
    literalInEvent n N M K L hN = ⋃ A : Fin N × Fin N, literalInCellEvent n N M K L hN A := by
  rfl

@[simp]
theorem mem_literalInEvent {n N M K L : ℕ} {hN : N = K * M}
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ω ∈ literalInEvent n N M K L hN ↔ ∃ A : Fin N × Fin N, ω ∈ literalInCellEvent n N M K L hN A :=
  Set.mem_iUnion

private lemma constOne_bounds :
    ∀ x ∈ centeredUnitSquare, (1 : ℝ) ≤ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x ∧
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x ≤ 1 :=
  fun _ _ ↦ ⟨le_rfl, le_rfl⟩

private lemma constOne_setIntegral :
    ∫ _x in centeredUnitSquare, (1 : ℝ) = 1 := by
  rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_centeredUnitSquare,
    ENNReal.toReal_one, one_mul]

private lemma isProbabilityMeasure_constOne (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure n (fun _ ↦ (1 : ℝ))) :=
  isProbabilityMeasure_sampleMeasure n measurable_const one_pos
    constOne_bounds constOne_setIntegral

private lemma empty_finset_prob {n N : ℕ} (S : Finset (Fin N × Fin N)) :
    (sampleMeasure n (fun _ ↦ (1 : ℝ))).real (⋂ ij ∈ S, sparseCellEvent n N 1 ij) =
      (1 - (S.card : ℝ) / (N : ℝ) ^ 2) ^ n := by
  let _ := isProbabilityMeasure_constOne n
  let p : unitInterval :=
    ⟨(nodeMeasure (fun _ ↦ (1 : ℝ))).real (⋃ ij ∈ S, squareCell N ij),
      measureReal_nonneg, nodeMeasure_real_le_one measurable_const one_pos
        constOne_bounds constOne_setIntegral _⟩
  have hlaw := hasLaw_sum_cellNodeCount measurable_const one_pos
    constOne_bounds constOne_setIntegral n N S
  have hmeas0 : MeasurableSet {k : ℕ | k = 0} := by
    simpa only [Set.ofPred_eq_eq_singleton] using measurableSet_singleton (0 : ℕ)
  have hset : (⋂ ij ∈ S, sparseCellEvent n N 1 ij) =
      {ω₀ : Fin n → EuclideanSpace ℝ (Fin 2) | ∑ ij ∈ S, cellNodeCount ω₀ ij = 0} := by
    ext ω₀
    simp only [Set.mem_iInter, mem_sparseCellEvent, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact Finset.sum_eq_zero fun ij hij ↦ by have := h ij hij; omega
    · intro hsum ij hij
      have h0 : cellNodeCount ω₀ ij = 0 := Finset.sum_eq_zero_iff.mp hsum ij hij
      omega
  have hlaw_eq :
      (sampleMeasure n (fun _ ↦ (1 : ℝ))).real
          {ω₀ : Fin n → EuclideanSpace ℝ (Fin 2) | ∑ ij ∈ S, cellNodeCount ω₀ ij = 0} =
        Bin(n, p).real {0} := by
    have hm := hlaw.measureReal_eq (p := fun k : ℕ ↦ k = 0) hmeas0
    convert hm using 2
    ext k; simp
  have hp_eq : (p : ℝ) = (S.card : ℝ) / (N : ℝ) ^ 2 := by
    have hb := nodeMeasure_real_biUnion_squareCell_bounds measurable_const one_pos
      constOne_bounds constOne_setIntegral N S
    simp only [one_mul] at hb
    exact le_antisymm hb.2 hb.1
  rw [hset, hlaw_eq, binomial_real_singleton, hp_eq]
  simp

private lemma empty_cell_prob {n N : ℕ} (A : Fin N × Fin N) :
    (sampleMeasure n (fun _ ↦ (1 : ℝ))).real (sparseCellEvent n N 1 A) =
      (1 - 1 / (N : ℝ) ^ 2) ^ n := by
  have h := empty_finset_prob (n := n) ({A} : Finset (Fin N × Fin N))
  simpa using h

private lemma empty_two_cells_prob {n N : ℕ} (hN : 2 ≤ N) {A B : Fin N × Fin N} (hAB : A ≠ B) :
    (sampleMeasure n (fun _ ↦ (1 : ℝ))).real
        (sparseCellEvent n N 1 A ∩ sparseCellEvent n N 1 B) ≤
      ((1 - 1 / (N : ℝ) ^ 2) ^ n) ^ 2 := by
  have hS : sparseCellEvent n N 1 A ∩ sparseCellEvent n N 1 B =
      ⋂ ij ∈ ({A, B} : Finset (Fin N × Fin N)), sparseCellEvent n N 1 ij := by
    ext ω₀; simp
  rw [hS, empty_finset_prob, Finset.card_pair hAB, Nat.cast_ofNat]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNsq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hx_nonneg : 0 ≤ 1 - 2 / (N : ℝ) ^ 2 := by
    have : 2 / (N : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    linarith
  have hquad : 1 - 2 / (N : ℝ) ^ 2 ≤ (1 - 1 / (N : ℝ) ^ 2) ^ 2 := by
    have hsq : (1 / (N : ℝ) ^ 2) ^ 2 ≥ 0 := sq_nonneg _
    linarith [show (1 - 1 / (N : ℝ) ^ 2) ^ 2 =
      1 - 2 / (N : ℝ) ^ 2 + (1 / (N : ℝ) ^ 2) ^ 2 by ring]
  have hpow := pow_le_pow_left₀ hx_nonneg hquad n
  rwa [← pow_mul, mul_comm 2 n, pow_mul] at hpow

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf' : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd := (hf i (Finset.mem_insert_self i s)).add (ih hf')
    convert hadd using 1
    ext x
    simp [Finset.sum_insert hi]

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf' : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hint_s : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := integrable_finset_sum_fun s f hf'
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; simp [Finset.sum_insert hi]
    rw [heq, integral_add (hf i (Finset.mem_insert_self i s)) hint_s, ih hf', Finset.sum_insert hi]

private lemma measureReal_iUnion_emptyCell_ge_half {n N : ℕ} (hN : 2 ≤ N)
    (hprod : 1 ≤ (N : ℝ) ^ 2 * (1 - 1 / (N : ℝ) ^ 2) ^ n) :
    (1 / 2 : ℝ) ≤
      (sampleMeasure n (fun _ ↦ (1 : ℝ))).real
        (⋃ A : Fin N × Fin N, sparseCellEvent n N 1 A) := by
  classical
  let μ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) := sampleMeasure n (fun _ ↦ 1)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_constOne n
  let E : Fin N × Fin N → Set (Fin n → EuclideanSpace ℝ (Fin 2)) := sparseCellEvent n N 1
  let U : Set (Fin n → EuclideanSpace ℝ (Fin 2)) := ⋃ A : Fin N × Fin N, E A
  have hE_meas : ∀ A, MeasurableSet (E A) := fun A ↦ measurableSet_sparseCellEvent n N 1 A
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hE_meas
  let g : Fin N × Fin N → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun A ↦ (E A).indicator (fun _ ↦ 1)
  let u : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ := U.indicator (fun _ ↦ 1)
  let X : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ := fun ω₀ ↦ ∑ A : Fin N × Fin N, g A ω₀
  have hg_meas : ∀ A, Measurable (g A) := fun A ↦ measurable_const.indicator (hE_meas A)
  have hg_int : ∀ A, Integrable (g A) μ := fun A ↦ by
    refine Integrable.of_bound (hg_meas A).aestronglyMeasurable 1 (ae_of_all _ fun ω₀ ↦ ?_)
    dsimp only [g]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hu_meas : Measurable u := measurable_const.indicator hU_meas
  have hu_int : Integrable u μ := by
    refine Integrable.of_bound hu_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω₀ ↦ ?_)
    dsimp only [u]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hX_meas : Measurable X := Finset.measurable_sum Finset.univ fun A _ ↦ hg_meas A
  have hX_bd : ∀ ω₀, ‖X ω₀‖ ≤ (N : ℝ) ^ 2 := fun ω₀ ↦ by
    calc ‖X ω₀‖ ≤ ∑ A : Fin N × Fin N, ‖g A ω₀‖ := norm_sum_le _ _
      _ ≤ ∑ _A : Fin N × Fin N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun A _ ↦ ?_
            dsimp only [g]; rw [Set.indicator_apply]; split_ifs <;> norm_num
      _ = (N : ℝ) ^ 2 := by
            simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]; ring
  have hX_int : Integrable X μ := integrable_finset_sum_fun Finset.univ g fun A _ ↦ hg_int A
  have hX2_int : Integrable (fun ω₀ ↦ X ω₀ ^ 2) μ := by
    refine Integrable.of_bound (hX_meas.pow_const 2).aestronglyMeasurable ((N : ℝ) ^ 4)
      (ae_of_all _ fun ω₀ ↦ ?_)
    have h1 := hX_bd ω₀
    rw [Real.norm_eq_abs] at h1 ⊢
    rw [abs_pow]
    calc |X ω₀| ^ 2 ≤ ((N : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (N : ℝ) ^ 4 := by ring
  let p₀ : ℝ := (1 - 1 / (N : ℝ) ^ 2) ^ n
  have hp₀_pos : 0 < p₀ := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlt : 1 / (N : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    exact pow_pos (by linarith) n
  let S₁ : ℝ := ∫ ω₀, X ω₀ ∂μ
  let S₂ : ℝ := ∫ ω₀, X ω₀ ^ 2 ∂μ
  have hS₁_eq : S₁ = (N : ℝ) ^ 2 * p₀ := by
    dsimp only [S₁, X]
    rw [integral_finset_sum_fun Finset.univ g fun A _ ↦ hg_int A]
    have hterm : ∀ A : Fin N × Fin N, ∫ ω₀, g A ω₀ ∂μ = p₀ := fun A ↦
      (integral_indicator_one (hE_meas A)).trans (empty_cell_prob A)
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul, sq]
  have hS₁_pos : 0 < S₁ := by
    rw [hS₁_eq]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    positivity
  have hS₁_sq_le : S₁ ^ 2 ≤ S₂ := by
    have h_nn_pt : ∀ ω₀, 0 ≤ X ω₀ ^ 2 - 2 * S₁ * X ω₀ + S₁ ^ 2 := fun ω₀ ↦ by
      have hsq : (X ω₀ - S₁) ^ 2 = X ω₀ ^ 2 - 2 * S₁ * X ω₀ + S₁ ^ 2 := by ring
      linarith [sq_nonneg (X ω₀ - S₁)]
    have h_nn : 0 ≤ ∫ ω₀, (X ω₀ ^ 2 - 2 * S₁ * X ω₀ + S₁ ^ 2) ∂μ :=
      integral_nonneg h_nn_pt
    have h_eval : ∫ ω₀, (X ω₀ ^ 2 - 2 * S₁ * X ω₀ + S₁ ^ 2) ∂μ = S₂ - S₁ ^ 2 := by
      have hsub_int : Integrable (fun ω₀ ↦ X ω₀ ^ 2 - 2 * S₁ * X ω₀) μ :=
        hX2_int.sub (hX_int.const_mul (2 * S₁))
      rw [integral_add hsub_int (integrable_const (S₁ ^ 2)),
        integral_sub hX2_int (hX_int.const_mul (2 * S₁)), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      dsimp only [S₁, S₂]; ring
    linarith
  have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (sq_pos_of_pos hS₁_pos) hS₁_sq_le
  have hgg_eq : ∀ A B, (fun ω₀ ↦ g A ω₀ * g B ω₀) = (E A ∩ E B).indicator (fun _ ↦ 1) := by
    intro A B; ext ω₀
    dsimp only [g]
    by_cases hA : ω₀ ∈ E A <;> by_cases hB : ω₀ ∈ E B <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hA, hB]
  have hgg_int : ∀ A B, Integrable (fun ω₀ ↦ g A ω₀ * g B ω₀) μ := fun A B ↦ by
    rw [hgg_eq A B]
    refine Integrable.of_bound
      ((measurable_const.indicator ((hE_meas A).inter (hE_meas B))).aestronglyMeasurable) 1
      (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hS₂_le : S₂ ≤ S₁ + S₁ ^ 2 := by
    have hX2_eq : (fun ω₀ ↦ X ω₀ ^ 2) =
        fun ω₀ ↦ ∑ A : Fin N × Fin N, ∑ B : Fin N × Fin N, g A ω₀ * g B ω₀ := by
      ext ω₀; dsimp only [X]; rw [sq, Finset.sum_mul_sum]
    dsimp only [S₂]
    rw [hX2_eq, integral_finset_sum_fun Finset.univ _ fun A _ ↦
      integrable_finset_sum_fun Finset.univ _ fun B _ ↦ hgg_int A B]
    have hsum_eq :
        ∑ A : Fin N × Fin N, ∫ ω₀, (∑ B : Fin N × Fin N, g A ω₀ * g B ω₀) ∂μ =
          ∑ A : Fin N × Fin N, (p₀ + ∑ B ∈ Finset.univ.erase A, μ.real (E A ∩ E B)) := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [integral_finset_sum_fun Finset.univ (fun B ω₀ ↦ g A ω₀ * g B ω₀) fun B _ ↦ hgg_int A B,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ A)]
      congr 1
      · rw [hgg_eq A A, Set.inter_self]
        exact (integral_indicator_one (hE_meas A)).trans (empty_cell_prob A)
      · refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [hgg_eq A B]
        exact integral_indicator_one ((hE_meas A).inter (hE_meas B))
    rw [hsum_eq]
    have hbound_A : ∀ A : Fin N × Fin N,
        p₀ + ∑ B ∈ Finset.univ.erase A, μ.real (E A ∩ E B) ≤ p₀ + (N : ℝ) ^ 2 * p₀ ^ 2 := by
      intro A
      refine add_le_add le_rfl ?_
      have hterm : ∀ B ∈ Finset.univ.erase A, μ.real (E A ∩ E B) ≤ p₀ ^ 2 := fun B hB ↦
        empty_two_cells_prob hN (Finset.ne_of_mem_erase hB).symm
      calc ∑ B ∈ Finset.univ.erase A, μ.real (E A ∩ E B)
          ≤ ∑ _B ∈ Finset.univ.erase A, p₀ ^ 2 := Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase A).card : ℝ) * p₀ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) ^ 2 * p₀ ^ 2 := by
            have hcard : (Finset.univ.erase A).card ≤ N * N := by
              calc (Finset.univ.erase A).card ≤ (Finset.univ : Finset (Fin N × Fin N)).card :=
                    Finset.card_erase_le
                _ = N * N := by simp [Fintype.card_prod, Fintype.card_fin]
            have hcard_r : ((Finset.univ.erase A).card : ℝ) ≤ (N : ℝ) ^ 2 := by
              have h := (Nat.cast_le (α := ℝ)).mpr hcard
              simpa [Nat.cast_mul, sq] using h
            exact mul_le_mul_of_nonneg_right hcard_r (sq_nonneg p₀)
    calc ∑ A : Fin N × Fin N, (p₀ + ∑ B ∈ Finset.univ.erase A, μ.real (E A ∩ E B))
        ≤ ∑ _A : Fin N × Fin N, (p₀ + (N : ℝ) ^ 2 * p₀ ^ 2) :=
          Finset.sum_le_sum fun A _ ↦ hbound_A A
      _ = (N : ℝ) ^ 2 * (p₀ + (N : ℝ) ^ 2 * p₀ ^ 2) := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, sq]; ring
      _ = S₁ + S₁ ^ 2 := by rw [hS₁_eq]; ring
  let t : ℝ := S₂ / S₁
  have hcs_pt : ∀ ω₀, (t * u ω₀ - X ω₀) ^ 2 = t ^ 2 * u ω₀ - 2 * t * X ω₀ + X ω₀ ^ 2 := by
    intro ω₀
    by_cases hω : ω₀ ∈ U
    · have hu1 : u ω₀ = 1 := Set.indicator_of_mem hω _
      rw [hu1]; ring
    · have hu0 : u ω₀ = 0 := Set.indicator_of_notMem hω _
      have hX0 : X ω₀ = 0 := by
        dsimp only [X]
        refine Finset.sum_eq_zero fun A _ ↦ ?_
        exact Set.indicator_of_notMem (fun hEA ↦ hω (Set.mem_iUnion.mpr ⟨A, hEA⟩)) _
      rw [hu0, hX0]; ring
  have hcs_nn_pt : ∀ ω₀, 0 ≤ t ^ 2 * u ω₀ - 2 * t * X ω₀ + X ω₀ ^ 2 :=
    fun ω₀ ↦ hcs_pt ω₀ ▸ sq_nonneg _
  have hcs_nn : 0 ≤ ∫ ω₀, (t ^ 2 * u ω₀ - 2 * t * X ω₀ + X ω₀ ^ 2) ∂μ :=
    integral_nonneg hcs_nn_pt
  have hcs_eval :
      ∫ ω₀, (t ^ 2 * u ω₀ - 2 * t * X ω₀ + X ω₀ ^ 2) ∂μ =
        t ^ 2 * μ.real U - 2 * t * S₁ + S₂ := by
    have hsub_int : Integrable (fun ω₀ ↦ t ^ 2 * u ω₀ - 2 * t * X ω₀) μ :=
      (hu_int.const_mul (t ^ 2)).sub (hX_int.const_mul (2 * t))
    have hu_eq : ∫ ω₀, u ω₀ ∂μ = μ.real U := integral_indicator_one hU_meas
    rw [integral_add hsub_int hX2_int,
      integral_sub (hu_int.const_mul (t ^ 2)) (hX_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul, hu_eq]
  have hquad : S₂ ≤ (S₂ / S₁) ^ 2 * μ.real U := by
    have ht_eq : t * S₁ = S₂ := div_mul_cancel₀ S₂ hS₁_pos.ne'
    have h0 : 0 ≤ t ^ 2 * μ.real U - 2 * (t * S₁) + S₂ := by linarith [hcs_nn, hcs_eval]
    linarith
  have hμ_ge : S₁ ^ 2 / S₂ ≤ μ.real U := by
    have hmul := mul_le_mul_of_nonneg_left hquad (div_nonneg (sq_nonneg S₁) hS₂_pos.le)
    have hlhs : S₁ ^ 2 / S₂ * S₂ = S₁ ^ 2 := div_mul_cancel₀ _ hS₂_pos.ne'
    have hrhs : S₁ ^ 2 / S₂ * ((S₂ / S₁) ^ 2 * μ.real U) = S₂ * μ.real U := by
      field_simp [hS₁_pos.ne', hS₂_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact (div_le_iff₀ hS₂_pos).mpr (by linarith)
  have hS1_ge_half : (1 / 2 : ℝ) ≤ S₁ ^ 2 / (S₁ + S₁ ^ 2) := by
    have h1 : (1 : ℝ) ≤ S₁ := by rwa [hS₁_eq]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hratio_le : S₁ ^ 2 / (S₁ + S₁ ^ 2) ≤ S₁ ^ 2 / S₂ :=
    div_le_div_of_nonneg_left (sq_nonneg S₁) hS₂_pos hS₂_le
  exact hS1_ge_half.trans (hratio_le.trans hμ_ge)

private lemma exp_one_le_three_errata : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' zero_le_one le_rfl (by decide : 0 < 2)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Counterexample showing that the literal symbolic definition `(4.2)` (`za_def`,
`rgg_ham_bridge.tex:399`) without restricting `A` to dense squares (`isDenseCell L ω A = true`)
contradicts `(4.4)` (`ei_main_est`, `:407`) even under **all** Theorem 1 standing hypotheses
(`f ≡ 1`, `ε₁ = ε₂ = 1`, `L = 9`, `α = 72`, `M = 96`, `ω_n = log log n → ∞`), the repaired upper
growth bound `θ_n ≤ D₂ log n`, and exact `8 n / (K * M)^2 = θ_n - γ` grid discretization. -/
theorem literal_inEvent_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ε₁ ε₂ D₂ α : ℝ) (L M : ℕ) (ω : ℕ → ℝ),
      Measurable f ∧ 0 < ε₁ ∧ (∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂) ∧
      (∫ x in centeredUnitSquare, f x = 1) ∧
      0 < D₂ ∧ 9 ≤ L ∧ 8 * (L : ℝ) - 1 ≤ α ∧ 2 ≤ M ∧
      Filter.Tendsto ω Filter.atTop Filter.atTop ∧
      ∀ C : ℝ, 0 < C → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (∃ K : ℕ, 1 ≤ K ∧ ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
          8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ ∧
          Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n ∧
          thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ)) ∧
        ∀ K : ℕ, 1 ≤ K → ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
          8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
          C / (Real.log (n : ℝ)) ^ (α - 8 * (L : ℝ) + 1) * Real.exp (-(3 * ω n / 8)) <
            (sampleMeasure n f).real (literalInEvent n (K * M) M K L rfl) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let ω : ℕ → ℝ := fun n ↦ Real.log (Real.log (n : ℝ))
  have hf_bounds : ∀ x ∈ centeredUnitSquare, (1 : ℝ) ≤ f x ∧ f x ≤ 1 := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hf_int : ∫ x in centeredUnitSquare, f x = 1 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_centeredUnitSquare,
      ENNReal.toReal_one, one_mul]
  have hω : Filter.Tendsto ω Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n_lo, hn_lo⟩ := eventually_log_div_le_thetaSeq (ε₁ := 1) (α := 72) one_pos
    (by norm_num) hω
  obtain ⟨n_grid, hn_grid⟩ := exists_perfect_grid_div_of_le_log (ε₁ := 1) (D₂ := 74)
    one_pos (by norm_num) 96 (by decide) 72 ω
  obtain ⟨n_fn, hn_fn_3, hn_fn⟩ := measureReal_fnEvent_ge_one_sub_pow_ten measurable_const
    one_pos hf_bounds hf_int (D₂ := 74) (α := 72) (by norm_num) (L := 9) (by decide)
    (by norm_num) hω
  obtain ⟨n_pow1, hn_pow1⟩ := mul_log_pow_le_rpow_eventually
    (C := Real.exp 1 / 4) (δ := 3 / 4) (by positivity) (by norm_num) 1
  obtain ⟨n_pow2, hn_pow2⟩ := mul_log_pow_le_rpow_eventually
    (C := 1 / 8) (δ := 1) (by norm_num) one_pos 2
  refine ⟨f, 1, 1, 74, 72, 9, 96, ω, measurable_const, one_pos, hf_bounds, hf_int,
    by norm_num, le_rfl, by norm_num, by decide, hω, fun C hC ↦ ?_⟩
  let n_log_hi : ℕ := Nat.ceil (Real.exp 21316) + 1
  let n_C : ℕ := Nat.ceil (Real.exp (4 * C + 1)) + 1
  let n₀ : ℕ := max n_lo (max n_grid (max n_fn (max n_pow1 (max n_pow2 (max n_log_hi n_C)))))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hn_lo' : n_lo ≤ n := le_trans (le_max_left _ _) hn
  have hn_grid' : n_grid ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_fn' : n_fn ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_pow1' : n_pow1 ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hn_pow2' : n_pow2 ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))))
  have hn_log_hi : n_log_hi ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))))
  have hn_C' : n_C ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))))
  have hn3 : 3 ≤ n := le_trans hn_fn_3 hn_fn'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 1 ≤ (n : ℝ) := le_trans exp_one_le_three_errata (by exact_mod_cast hn3)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hω_nn : 0 ≤ ω n := Real.log_nonneg hlog_ge1
  have hlog_hi : 21316 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 21316 ≤ (n : ℝ) := by
      have : (Nat.ceil (Real.exp 21316) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 1) hn_log_hi
      exact le_trans (Nat.le_ceil _) this
    calc (21316 : ℝ) = Real.log (Real.exp 21316) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  have hlog_C : 4 * C + 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp (4 * C + 1) ≤ (n : ℝ) := by
      have : (Nat.ceil (Real.exp (4 * C + 1)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 1) hn_C'
      exact le_trans (Nat.le_ceil _) this
    calc 4 * C + 1 = Real.log (Real.exp (4 * C + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
  have hθ_lo : Real.log (n : ℝ) / 1 ≤ thetaSeq 1 72 ω n := hn_lo n hn_lo'
  have hθ_2log : thetaSeq 1 72 ω n ≤ 2 * Real.log (n : ℝ) := by
    have hloglog : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
      have h := Real.log_le_rpow_div hlog_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h
      linarith [show Real.sqrt (Real.log (n : ℝ)) / (1 / 2 : ℝ) =
        2 * Real.sqrt (Real.log (n : ℝ)) by ring]
    have hsqrt_le : 146 ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 146)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h146 : 146 * Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      calc 146 * Real.sqrt (Real.log (n : ℝ))
          ≤ Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
        _ = Real.log (n : ℝ) := Real.mul_self_sqrt hlog_pos.le
    rw [thetaSeq_def, div_one]
    dsimp only [ω]
    linarith
  have hθ_hi : thetaSeq 1 72 ω n ≤ 74 * Real.log (n : ℝ) := by linarith
  refine ⟨?_, fun K hK γ hγ hgrid ↦ ?_⟩
  · obtain ⟨K, hK, γ, hγ, hgrid⟩ := hn_grid n hn_grid' hθ_lo hθ_hi
    exact ⟨K, hK, γ, hγ, hgrid, hθ_lo, hθ_hi⟩
  · let _ : IsProbabilityMeasure (sampleMeasure n f) :=
      isProbabilityMeasure_sampleMeasure n measurable_const one_pos hf_bounds hf_int
    let N := K * 96
    have hN2 : 2 ≤ N := by dsimp only [N]; omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hFn : 1 - 1 / (n : ℝ) ^ 10 ≤
        (sampleMeasure n f).real (fnEvent n (K * 96) 96 K 9 rfl) :=
      hn_fn n hn_fn' K hK γ hγ hgrid hθ_lo hθ_hi
    have h34 : (3 / 4 : ℝ) ≤ (sampleMeasure n f).real (fnEvent n (K * 96) 96 K 9 rfl) := by
      have hpow10 : (4 : ℝ) ≤ (n : ℝ) ^ 10 := by
        have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h3 10
        linarith [show (3 : ℝ) ^ 10 = 59049 by norm_num]
      have hdiv : 1 / (n : ℝ) ^ 10 ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) hpow10
      linarith
    have h8_eq : 8 * ((n : ℝ) / (N : ℝ) ^ 2) = thetaSeq 1 72 ω n - γ := by
      dsimp only [N]; rw [← hgrid]; ring
    have hdiv_hi : (n : ℝ) / (N : ℝ) ^ 2 ≤ Real.log (n : ℝ) / 4 := by
      linarith [hγ.1]
    have hdiv_lo : (1 / 16 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) / (N : ℝ) ^ 2 := by
      have hlog1 : Real.log (n : ℝ) ≤ thetaSeq 1 72 ω n := by simpa using hθ_lo
      linarith [hγ.2]
    have hNsq_ge : 4 * (n : ℝ) / Real.log (n : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ hlog_pos]
      have h := mul_le_mul_of_nonneg_right hdiv_hi (sq_nonneg (N : ℝ))
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hN_pos).ne'] at h
      have h' : (n : ℝ) ≤ Real.log (n : ℝ) / 4 * (N : ℝ) ^ 2 := h
      linarith
    have hinv_le : 1 / (N : ℝ) ^ 2 ≤ 1 / 2 := by
      have hN_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hsq : (2 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left zero_le_one zero_lt_two hsq
    have hquad_le : 2 * (n : ℝ) * (1 / (N : ℝ) ^ 2) ^ 2 ≤ 1 := by
      have h1 : 1 / (N : ℝ) ^ 2 ≤ Real.log (n : ℝ) / (4 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hN_pos) (by positivity), one_mul]
        have h := mul_le_mul_of_nonneg_left hNsq_ge hlog_pos.le
        rw [mul_div_cancel₀ _ hlog_pos.ne'] at h
        linarith
      have h2 : 2 * (n : ℝ) * (1 / (N : ℝ) ^ 2) ^ 2 ≤
          2 * (n : ℝ) * (Real.log (n : ℝ) / (4 * (n : ℝ))) ^ 2 := by
        gcongr
      have h3 : 2 * (n : ℝ) * (Real.log (n : ℝ) / (4 * (n : ℝ))) ^ 2 =
          (1 / 8 * (Real.log (n : ℝ)) ^ 2) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      have h4 := hn_pow2 n hn_pow2'
      rw [Real.rpow_one] at h4
      have h5 : (1 / 8 * (Real.log (n : ℝ)) ^ 2) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        simpa using h4
      linarith
    have hp₀_ge : Real.exp (-1) * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (1 - 1 / (N : ℝ) ^ 2) ^ n := by
      have hbase := one_sub_pow_ge_exp_neg (x := 1 / (N : ℝ) ^ 2) (by positivity) hinv_le
        (m := n) (n := n) le_rfl
      have hdiv_eq : (n : ℝ) * (1 / (N : ℝ) ^ 2) = (n : ℝ) / (N : ℝ) ^ 2 := by ring
      have hexp_eq : Real.exp (-1) * (n : ℝ) ^ (-(1 / 4 : ℝ)) =
          Real.exp (-1 - Real.log (n : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
        congr 1; ring
      rw [hexp_eq]
      refine (Real.exp_le_exp.mpr (by linarith [hdiv_eq, hdiv_hi, hquad_le])).trans hbase
    have hprod_ge : 1 ≤ (N : ℝ) ^ 2 * (1 - 1 / (N : ℝ) ^ 2) ^ n := by
      have hpow1 := hn_pow1 n hn_pow1'
      rw [pow_one] at hpow1
      have hrpow_split : (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1; norm_num
      have h4_le : Real.exp 1 * Real.log (n : ℝ) ≤ 4 * (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        linarith [hrpow_split, hpow1]
      have hmul := mul_le_mul hNsq_ge hp₀_ge (by positivity) (by positivity)
      have hlhs : 4 * (n : ℝ) / Real.log (n : ℝ) * (Real.exp (-1) * (n : ℝ) ^ (-(1 / 4 : ℝ))) =
          (4 * (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) / (Real.exp 1 * Real.log (n : ℝ)) := by
        rw [Real.exp_neg]; ring
      rw [hlhs] at hmul
      have h1_le :
          1 ≤ (4 * (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) / (Real.exp 1 * Real.log (n : ℝ)) :=
        (one_le_div (by positivity)).mpr h4_le
      exact h1_le.trans hmul
    let U : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      ⋃ A : Fin N × Fin N, sparseCellEvent n N 1 A
    have hU : (1 / 2 : ℝ) ≤ (sampleMeasure n f).real U :=
      measureReal_iUnion_emptyCell_ge_half hN2 hprod_ge
    have hsub : fnEvent n (K * 96) 96 K 9 rfl ∩ U ⊆ literalInEvent n (K * 96) 96 K 9 rfl := by
      intro ω₀ ⟨hF, hU_mem⟩
      rw [mem_fnEvent] at hF
      obtain ⟨B, ⟨A₀, hA₀_d, hB_eq⟩, hB_lr, hB_tb, _⟩ :=
        backbone_component_unique_and_isolated (by decide : 0 < 96) hK rfl hF
      have hB_is : IsBackboneComp (K * 96) 96 K rfl (isDenseCell 9 ω₀) B :=
        (isBackboneComp_def _ _ _ _ _ _).mpr ⟨⟨A₀, hA₀_d, hB_eq⟩, hB_lr, hB_tb⟩
      obtain ⟨A, hA_sp⟩ := Set.mem_iUnion.mp hU_mem
      rw [mem_sparseCellEvent] at hA_sp
      have hA_lt9 : cellNodeCount ω₀ A < 9 := Nat.lt_trans hA_sp (by decide)
      have hA_false : isDenseCell 9 ω₀ A = false :=
        (isDenseCell_eq_false_iff ω₀ A).mpr (mem_sparseCellEvent.mpr hA_lt9)
      have hcomp_empty : denseComp (K * 96) (isDenseCell 9 ω₀) A = ∅ :=
        denseComp_eq_empty_of_false hA_false
      have hB_ne : denseComp (K * 96) (isDenseCell 9 ω₀) A ≠ B := by
        intro hEq
        have hA₀_mem : A₀ ∈ denseComp (K * 96) (isDenseCell 9 ω₀) A := by
          rw [hEq, hB_eq]
          exact self_mem_denseComp hA₀_d
        rw [hcomp_empty] at hA₀_mem
        exact Set.notMem_empty _ hA₀_mem
      exact mem_literalInEvent.mpr ⟨A, hF, B, hB_is, hB_ne⟩
    have hinter_ge : (1 / 4 : ℝ) ≤
        (sampleMeasure n f).real (fnEvent n (K * 96) 96 K 9 rfl ∩ U) := by
      have hmeasU : MeasurableSet U :=
        MeasurableSet.iUnion fun A ↦ measurableSet_sparseCellEvent n N 1 A
      have hun := measureReal_union_add_inter
        (μ := sampleMeasure n f) (s := fnEvent n (K * 96) 96 K 9 rfl) hmeasU
      have hun_le : (sampleMeasure n f).real (fnEvent n (K * 96) 96 K 9 rfl ∪ U) ≤ 1 :=
        measureReal_le_one
      linarith
    have hlit_ge :
        (1 / 4 : ℝ) ≤ (sampleMeasure n f).real (literalInEvent n (K * 96) 96 K 9 rfl) :=
      hinter_ge.trans (measureReal_mono hsub)
    have hrhs_lt : C / (Real.log (n : ℝ)) ^ ((72 : ℝ) - 8 * ((9 : ℕ) : ℝ) + 1) *
        Real.exp (-(3 * ω n / 8)) < 1 / 4 := by
      have hexp_norm : (72 : ℝ) - 8 * ((9 : ℕ) : ℝ) + 1 = 1 := by norm_num
      have hexp_le1 : Real.exp (-(3 * ω n / 8)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hdiv_lt : C / Real.log (n : ℝ) < 1 / 4 := by
        rw [div_lt_div_iff₀ hlog_pos (by norm_num)]
        linarith
      rw [hexp_norm, Real.rpow_one]
      calc C / Real.log (n : ℝ) * Real.exp (-(3 * ω n / 8))
          ≤ C / Real.log (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
        _ = C / Real.log (n : ℝ) := mul_one _
        _ < 1 / 4 := hdiv_lt
    exact lt_of_lt_of_le hrhs_lt hlit_ge

end Papers.arxiv_2112_05641

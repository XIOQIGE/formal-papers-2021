module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.Indistinguishability

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Second-Moment Analysis of the Truncated Likelihood Ratio and Asymptotic Indistinguishability

This module formalizes the second-moment analysis of the truncated averaged likelihood ratio
statistic $\tilde{L}$ and completes the proof of the main indistinguishability theorem from
Section 2 (Theorem 2.1, `main.tex:249–256, 301–329`) of Mingao Yuan and Zuofeng Shang,
*Heterogeneous Dense Subhypergraph Detection* (`arXiv:2104.04047v1`):

1. **Poissonian KL rate decomposition, log-odds tilt bounds, and edge likelihood-ratio moments**:
   - `klRate_sub_two_mul_klRate_div`: exact algebraic decomposition
     $(2 \log \rho - \log \zeta) \zeta + (\zeta - 1) - 2(\rho - 1) =
       h(\zeta - 1) - 2 \rho \, h(\zeta / \rho - 1)$ for $\rho, \zeta > 0$.
   - `logOddsTilt_mul_le`: upper bounds
     $\theta_p(\rho p) \le \log \rho + \frac{(\rho - 1) p}{1 - \rho p} \le
       \bigl(1 + \frac{\rho^2 p}{1 - \rho p}\bigr) \log \rho$
     for $p \in (0, 1)$, $\rho \ge 1$, and $\rho p < 1$.
   - `mul_edgeLRFactor_one_add_mul_edgeLRFactor_zero`,
     `mul_edgeLRFactor_sq_eq_exp_deltaOne`, `exp_deltaOne_le`, and
     `tilted_mul_edgeLRFactor_sq_le_exp`: untitled and tilted single-edge second-moment identities
     and exponential bounds under $\mathrm{Ber}(p)$.
2. **Hypergeometric intersection tail bounds**:
   - `card_filter_inter_eq_le_choose`: for fixed $S_1$ with $|S_1| = n$ and $D \subseteq S_1$, the
     number of $n$-subsets $S_2 \subseteq [N]$ with $S_1 \cap S_2 = D$ is at most
     $\binom{N - n}{n - |D|}$.
   - `card_inter_eq_div_choose_le` and `hypergeom_inter_card_bound`: for $1 \le k \le n \le N$,
     $$\frac{\binom{n}{k} \binom{N - n}{n - k}}{\binom{N}{n}} \le
       \left(\frac{n^2 e}{N k}\right)^k =
       \exp\left(-k \left(\log \frac{N k}{n^2} - 1\right)\right).$$
3. **Second-moment bound $\mathbb{E}_0[\tilde{L}^2] \le 1 + o(1)$ and asymptotic powerlessness**:
   - `thm1_second_moment_truncAvgLR_limsup_le_one`: under Scenario 1 or Scenario 2, the sparsity
     condition, and the indistinguishability boundary condition,
     $\mathbb{E}_0[\tilde{L}_k^2] \le 1 + \eta$ eventually for every $\eta > 0$.
   - `thm1_l2_dist_truncAvgLR_tendsto_zero`: $L^2$ convergence
     $\mathbb{E}_0[(\tilde{L}_k - 1)^2] \to 0$.
   - `thm1_testRisk_eventually_ge`, `thm1_all_tests_asymptotically_powerless`, and
     `thm1_minimax_testRisk_tendsto_one`: every sequence of $\{0, 1\}$-valued tests has
     asymptotic risk $\liminf_{k \to \infty} \phi_{N_k}(T_k) \ge 1$, every test sequence with
     $\limsup_{k \to \infty} \phi_{N_k}(T_k) \le 1$ is asymptotically powerless
     ($\phi_{N_k}(T_k) \to 1$), and the minimax risk $\inf_{T \in \{0, 1\}} \phi_{N_k}(T)$
     converges to $1$.

## Main declarations

- `Papers.arxiv_2104_04047.klRate_sub_two_mul_klRate_div`,
  `Papers.arxiv_2104_04047.logOddsTilt_mul_le`,
  `Papers.arxiv_2104_04047.mul_edgeLRFactor_one_add_mul_edgeLRFactor_zero`,
  `Papers.arxiv_2104_04047.mul_edgeLRFactor_sq_eq_exp_deltaOne`,
  `Papers.arxiv_2104_04047.tilted_mul_edgeLRFactor_sq_le_exp`
- `Papers.arxiv_2104_04047.card_filter_inter_eq_le_choose`,
  `Papers.arxiv_2104_04047.card_inter_eq_div_choose_le`,
  `Papers.arxiv_2104_04047.hypergeom_inter_card_bound`
- `Papers.arxiv_2104_04047.thm1_second_moment_truncAvgLR_limsup_le_one`,
  `Papers.arxiv_2104_04047.thm1_l2_dist_truncAvgLR_tendsto_zero`,
  `Papers.arxiv_2104_04047.thm1_testRisk_eventually_ge`,
  `Papers.arxiv_2104_04047.thm1_all_tests_asymptotically_powerless`,
  `Papers.arxiv_2104_04047.thm1_minimax_testRisk_tendsto_one`

## Source correspondence

- `main.tex`:
  - Section 2 (Proof of Theorem 2.1, `main.tex:301–311`): `mul_edgeLRFactor_sq_eq_exp_deltaOne`,
    `exp_deltaOne_le`, `logOddsTilt_mul_le`.
  - Section 2 (Proof of Theorem 2.1, `main.tex:312`): `card_filter_inter_eq_le_choose`,
    `card_inter_eq_div_choose_le`, `hypergeom_inter_card_bound`.
  - Section 2 (Proof of Theorem 2.1, `main.tex:313–328`): `klRate_sub_two_mul_klRate_div`,
    `tilted_mul_edgeLRFactor_sq_le_exp`, `thm1_second_moment_truncAvgLR_limsup_le_one`,
    `thm1_l2_dist_truncAvgLR_tendsto_zero`.
  - Section 2 (Theorem 2.1, `main.tex:249–256, 328–329`): `thm1_testRisk_eventually_ge`,
    `thm1_all_tests_asymptotically_powerless`, `thm1_minimax_testRisk_tendsto_one`.

## Formalization Notes

- Section 1 (`main.tex:193–194`) defines powerless as $\phi_N(T) \to 1$ while Section 2
  (Theorem 2.1, `main.tex:249–251`) asserts that all tests are asymptotically powerless.
  An inverted test can yield $\phi_{N_k}(T_k) \to 2$
  (`thm1_literal_all_tests_powerless_counterexample` in `Theorem1Counterexample.lean`), so
  `thm1_all_tests_asymptotically_powerless` retains the upper-risk guard
  $\limsup \phi_{N_k}(T_k) \le 1$, whereas `thm1_testRisk_eventually_ge` and
  `thm1_minimax_testRisk_tendsto_one` hold unconditionally.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval ENNReal NNReal

namespace Papers.arxiv_2104_04047

/-! ### 1. Poissonian KL rate decomposition, log-odds tilt bounds, and single-edge moments -/

section KLAndEdgeMoments

/-- **Poissonian KL rate decomposition**: for all $\rho > 0$ and $\zeta > 0$,
$$(2 \log \rho - \log \zeta) \zeta + (\zeta - 1) - 2 (\rho - 1) =
  h(\zeta - 1) - 2 \rho \, h\!\left(\frac{\zeta}{\rho} - 1\right).$$ -/
theorem klRate_sub_two_mul_klRate_div {ρ ζ : ℝ} (hρ : 0 < ρ) (hζ : 0 < ζ) :
    (2 * Real.log ρ - Real.log ζ) * ζ + (ζ - 1) - 2 * (ρ - 1) =
      klRate (ζ - 1) - 2 * ρ * klRate (ζ / ρ - 1) := by
  rw [klRate_apply, klRate_apply, sub_add_cancel, sub_add_cancel, Real.log_div hζ.ne' hρ.ne']
  field_simp [hρ.ne']; ring

/-- For every $\rho \ge 1$, $\rho - 1 \le \rho \log \rho$. -/
theorem sub_one_le_mul_log {ρ : ℝ} (hρ : 1 ≤ ρ) : ρ - 1 ≤ ρ * Real.log ρ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hρ_pos)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hρ_pos.le
  have hsimp : ρ * (ρ⁻¹ - 1) = 1 - ρ := by field_simp [hρ_pos.ne']
  linarith

/-- **Log-odds tilt upper bounds**: for $p \in (0, 1)$ and $\rho \ge 1$ with $\rho p < 1$,
$$\theta_p(\rho p) \le \log \rho + \frac{(\rho - 1) p}{1 - \rho p} \le
  \left(1 + \frac{\rho^2 p}{1 - \rho p}\right) \log \rho.$$ -/
theorem logOddsTilt_mul_le {p ρ : ℝ} (hp : p ∈ Set.Ioo 0 1) (hρ : 1 ≤ ρ) (hρp : ρ * p < 1) :
    logOddsTilt p (ρ * p) ≤ Real.log ρ + (ρ - 1) * p / (1 - ρ * p) ∧
      logOddsTilt p (ρ * p) ≤ (1 + ρ ^ 2 * p / (1 - ρ * p)) * Real.log ρ := by
  rcases hp with ⟨hp0, hp1⟩
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hρp_pos : 0 < ρ * p := mul_pos hρ_pos hp0
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1ρp : 0 < 1 - ρ * p := sub_pos.mpr hρp
  have hinv_log : Real.log ((1 - p) / (1 - ρ * p)) = -Real.log ((1 - ρ * p) / (1 - p)) := by
    rw [← Real.log_inv, inv_div]
  have hdecomp : logOddsTilt p (ρ * p) = Real.log ρ + Real.log ((1 - p) / (1 - ρ * p)) := by
    rw [logOddsTilt_eq_sub_log hp0 hp1 hρp_pos hρp, mul_div_cancel_right₀ ρ hp0.ne', hinv_log]
    ring
  have hlog_le : Real.log ((1 - p) / (1 - ρ * p)) ≤ (ρ - 1) * p / (1 - ρ * p) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos h1p h1ρp)
    have h2 : (1 - p) / (1 - ρ * p) - 1 = (ρ - 1) * p / (1 - ρ * p) := by
      rw [div_sub_one h1ρp.ne']; ring
    linarith
  have hfirst : logOddsTilt p (ρ * p) ≤ Real.log ρ + (ρ - 1) * p / (1 - ρ * p) := by linarith
  refine ⟨hfirst, ?_⟩
  have hρ_sq : ρ ≤ ρ ^ 2 := by nlinarith
  have hρ_log : ρ - 1 ≤ ρ ^ 2 * Real.log ρ :=
    (sub_one_le_mul_log hρ).trans (mul_le_mul_of_nonneg_right hρ_sq (Real.log_nonneg hρ))
  have hdiv_le : (ρ - 1) * p / (1 - ρ * p) ≤ (ρ ^ 2 * p / (1 - ρ * p)) * Real.log ρ := by
    have hmul := mul_le_mul_of_nonneg_right hρ_log (div_nonneg hp0.le h1ρp.le)
    linarith [show (ρ - 1) * (p / (1 - ρ * p)) = (ρ - 1) * p / (1 - ρ * p) by ring,
      show ρ ^ 2 * Real.log ρ * (p / (1 - ρ * p)) = (ρ ^ 2 * p / (1 - ρ * p)) * Real.log ρ by ring]
  linarith

/-- **Single-edge cross-moment identity**: for $p \in (0, 1)$ and any
$\rho_1, \rho_2 \in \mathbb{R}$,
$$p \, \mathrm{edgeLRFactor}(p, \rho_1 p, 1) \, \mathrm{edgeLRFactor}(p, \rho_2 p, 1) +
  (1 - p) \, \mathrm{edgeLRFactor}(p, \rho_1 p, 0) \, \mathrm{edgeLRFactor}(p, \rho_2 p, 0) =
  1 + \frac{p (\rho_1 - 1) (\rho_2 - 1)}{1 - p}.$$ -/
theorem mul_edgeLRFactor_one_add_mul_edgeLRFactor_zero {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (ρ₁ ρ₂ : ℝ) :
    p * edgeLRFactor p (ρ₁ * p) 1 * edgeLRFactor p (ρ₂ * p) 1 +
        (1 - p) * edgeLRFactor p (ρ₁ * p) 0 * edgeLRFactor p (ρ₂ * p) 0 =
      1 + p * (ρ₁ - 1) * (ρ₂ - 1) / (1 - p) := by
  rcases hp with ⟨hp0, hp1⟩
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [edgeLRFactor_one, edgeLRFactor_one, edgeLRFactor_zero, edgeLRFactor_zero]
  field_simp [hp0.ne', h1p]; ring

/-- **Single-edge untitled second-moment identity**: for $p \in [0, 1)$ and any
$\rho \in \mathbb{R}$,
$$p \, \mathrm{edgeLRFactor}(p, \rho p, 1)^2 +
  (1 - p) \, \mathrm{edgeLRFactor}(p, \rho p, 0)^2 =
  1 + \frac{p (\rho - 1)^2}{1 - p} = \exp\bigl(\Delta_p^{(1)}(\rho)\bigr).$$ -/
theorem mul_edgeLRFactor_sq_eq_exp_deltaOne {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ρ : ℝ) :
    p * (edgeLRFactor p (ρ * p) 1) ^ 2 + (1 - p) * (edgeLRFactor p (ρ * p) 0) ^ 2 =
      Real.exp (deltaOne p ρ) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpos : 0 < 1 + p * (ρ - 1) ^ 2 / (1 - p) := by
    have : 0 ≤ p * (ρ - 1) ^ 2 / (1 - p) := div_nonneg (mul_nonneg hp0 (sq_nonneg _)) h1p.le
    linarith
  rw [deltaOne_def, Real.exp_log hpos, edgeLRFactor_one, edgeLRFactor_zero]
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp
  · field_simp [hp_pos.ne', h1p.ne']; ring

/-- For $p \in [0, 1)$ and any $\rho \in \mathbb{R}$,
$\exp\bigl(\Delta_p^{(1)}(\rho)\bigr) \le \exp\bigl(\frac{p (\rho - 1)^2}{1 - p}\bigr)$. -/
theorem exp_deltaOne_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ρ : ℝ) :
    Real.exp (deltaOne p ρ) ≤ Real.exp (p * (ρ - 1) ^ 2 / (1 - p)) :=
  Real.exp_le_exp.mpr (deltaOne_le hp0 hp1)

/-- **Single-edge tilted second-moment upper bound**: for $p \in [0, 1)$, $\rho > 0$, and
$\zeta > 0$, with tilt $t = 2 \log \rho - \log \zeta$,
$$\exp(t \zeta p) \Bigl((1 - p) \, \mathrm{edgeLRFactor}(p, \rho p, 0)^2 +
    p \exp(-t) \, \mathrm{edgeLRFactor}(p, \rho p, 1)^2\Bigr) \le
  \exp\!\left(\left(h(\zeta - 1) - 2 \rho \, h\!\left(\frac{\zeta}{\rho} - 1\right)\right) p +
    \frac{(\rho - 1)^2 p^2}{1 - p}\right).$$ -/
theorem tilted_mul_edgeLRFactor_sq_le_exp {p ρ ζ : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hρ : 0 < ρ) (hζ : 0 < ζ) :
    let t := 2 * Real.log ρ - Real.log ζ
    Real.exp (t * ζ * p) *
        ((1 - p) * (edgeLRFactor p (ρ * p) 0) ^ 2 +
          p * Real.exp (-t) * (edgeLRFactor p (ρ * p) 1) ^ 2) ≤
      Real.exp ((klRate (ζ - 1) - 2 * ρ * klRate (ζ / ρ - 1)) * p +
        (ρ - 1) ^ 2 * p ^ 2 / (1 - p)) := by
  intro t
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hexp_neg_t : Real.exp (-t) = ζ / ρ ^ 2 := by
    dsimp only [t]
    have h1 : -(2 * Real.log ρ - Real.log ζ) = Real.log ζ - Real.log (ρ ^ (2 : ℕ)) := by
      rw [Real.log_pow, Nat.cast_ofNat]; ring
    rw [h1, ← Real.log_div hζ.ne' (sq_pos_of_pos hρ).ne',
      Real.exp_log (div_pos hζ (sq_pos_of_pos hρ))]
  have hterm1 : p * Real.exp (-t) * (edgeLRFactor p (ρ * p) 1) ^ 2 = ζ * p := by
    rcases hp0.eq_or_lt with rfl | hp_pos
    · simp
    · rw [edgeLRFactor_one, mul_div_cancel_right₀ ρ hp_pos.ne', hexp_neg_t]
      field_simp [hρ.ne']
  have hterm0 :
      (1 - p) * (edgeLRFactor p (ρ * p) 0) ^ 2 + ζ * p =
        1 + (ζ - 1 - 2 * (ρ - 1)) * p + (ρ - 1) ^ 2 * p ^ 2 / (1 - p) := by
    rw [edgeLRFactor_zero]; field_simp [h1p.ne']; ring
  rw [hterm1, hterm0]
  have hle_exp :
      1 + (ζ - 1 - 2 * (ρ - 1)) * p + (ρ - 1) ^ 2 * p ^ 2 / (1 - p) ≤
        Real.exp ((ζ - 1 - 2 * (ρ - 1)) * p + (ρ - 1) ^ 2 * p ^ 2 / (1 - p)) := by
    linarith [Real.add_one_le_exp ((ζ - 1 - 2 * (ρ - 1)) * p + (ρ - 1) ^ 2 * p ^ 2 / (1 - p))]
  calc
    Real.exp (t * ζ * p) * (1 + (ζ - 1 - 2 * (ρ - 1)) * p + (ρ - 1) ^ 2 * p ^ 2 / (1 - p)) ≤
        Real.exp (t * ζ * p) *
          Real.exp ((ζ - 1 - 2 * (ρ - 1)) * p + (ρ - 1) ^ 2 * p ^ 2 / (1 - p)) :=
      mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos _).le
    _ = Real.exp (((2 * Real.log ρ - Real.log ζ) * ζ + (ζ - 1) - 2 * (ρ - 1)) * p +
          (ρ - 1) ^ 2 * p ^ 2 / (1 - p)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
    _ = Real.exp ((klRate (ζ - 1) - 2 * ρ * klRate (ζ / ρ - 1)) * p +
          (ρ - 1) ^ 2 * p ^ 2 / (1 - p)) := by
      rw [klRate_sub_two_mul_klRate_div hρ hζ]

end KLAndEdgeMoments

/-! ### 2. Hypergeometric intersection tail bounds -/

section HypergeometricBounds

/-- For a fixed $n$-element vertex subset $S_1 \subseteq [N]$ (`n ≤ N`) and any subset
$D \subseteq S_1$, the number of $n$-element subsets $S_2 \subseteq [N]$ with $S_1 \cap S_2 = D$
is at most $\binom{N - n}{n - |D|}$. -/
theorem card_filter_inter_eq_le_choose {N n : ℕ} {S₁ D : Finset (Fin N)}
    (hS₁ : S₁.card = n) (hDS₁ : D ⊆ S₁) :
    (((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun S₂ ↦ S₁ ∩ S₂ = D)).card ≤
      (N - n).choose (n - D.card) := by
  let F := ((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun S₂ ↦ S₁ ∩ S₂ = D)
  let T := ((Finset.univ : Finset (Fin N)) \ S₁).powersetCard (n - D.card)
  have _ := hDS₁
  have hmaps : Set.MapsTo (fun S₂ : Finset (Fin N) ↦ S₂ \ D) F T := by
    intro S₂ hS₂
    rcases Finset.mem_filter.mp hS₂ with ⟨hS₂_card, hinter⟩
    have hDS₂ : D ⊆ S₂ := hinter ▸ Finset.inter_subset_right
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_sdiff.mp hx with ⟨hxS₂, hxD⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        fun hxS₁ ↦ hxD (hinter ▸ Finset.mem_inter.mpr ⟨hxS₁, hxS₂⟩)⟩
    · rw [Finset.card_sdiff_of_subset hDS₂, (Finset.mem_powersetCard.mp hS₂_card).2]
  have hinj : Set.InjOn (fun S₂ : Finset (Fin N) ↦ S₂ \ D) F := by
    intro S₂ hS₂ S₂' hS₂' heq
    dsimp only at heq
    have hDS₂ : D ⊆ S₂ := (Finset.mem_filter.mp hS₂).2 ▸ Finset.inter_subset_right
    have hDS₂' : D ⊆ S₂' := (Finset.mem_filter.mp hS₂').2 ▸ Finset.inter_subset_right
    calc
      S₂ = S₂ \ D ∪ D := (Finset.sdiff_union_of_subset hDS₂).symm
      _ = S₂' \ D ∪ D := by rw [heq]
      _ = S₂' := Finset.sdiff_union_of_subset hDS₂'
  have hle := Finset.card_le_card_of_injOn (fun S₂ ↦ S₂ \ D) hmaps hinj
  have hT_card : T.card = (N - n).choose (n - D.card) := by
    dsimp only [T]
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S₁),
      Finset.card_univ, Fintype.card_fin, hS₁]
  exact hT_card ▸ hle

private lemma descFactorial_mul_pow_le {n N : ℕ} (hnN : n ≤ N) :
    ∀ k ≤ n, n.descFactorial k * N ^ k ≤ n ^ k * N.descFactorial k
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ']
    have hstep : (n - k) * N ≤ n * (N - k) := by
      rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm n k]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hnN) (n * N)
    calc
      (n - k) * n.descFactorial k * (N * N ^ k) =
          ((n - k) * N) * (n.descFactorial k * N ^ k) := by ring
      _ ≤ (n * (N - k)) * (n ^ k * N.descFactorial k) :=
        Nat.mul_le_mul hstep (descFactorial_mul_pow_le hnN k (Nat.le_of_succ_le hk))
      _ = n * n ^ k * ((N - k) * N.descFactorial k) := by ring

private lemma choose_mul_pow_le {k n N : ℕ} (hkn : k ≤ n) (hnN : n ≤ N) :
    n.choose k * N ^ k ≤ n ^ k * N.choose k := by
  have h := descFactorial_mul_pow_le hnN k hkn
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at h
  exact Nat.le_of_mul_le_mul_left (by linarith) (Nat.factorial_pos k)

private lemma choose_sub_div_choose_le_pow {k n N : ℕ} (hkn : k ≤ n) (hnN : n ≤ N) :
    (((N - n).choose (n - k) : ℝ) / (N.choose n : ℝ)) ≤ ((n : ℝ) / (N : ℝ)) ^ k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hk0 : k = 0 := by omega
    have hn0 : n = 0 := by omega
    simp [hk0, hn0]
  · have hN_cast : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hchN : (0 : ℝ) < (N.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnN)
    have hch_k : 0 < N.choose k := Nat.choose_pos (hkn.trans hnN)
    have hle_sub : (N - n).choose (n - k) ≤ (N - k).choose (n - k) :=
      Nat.choose_le_choose (n - k) (Nat.sub_le_sub_left hkn N)
    have hmul_id : N.choose k * (N - k).choose (n - k) = N.choose n * n.choose k :=
      (Nat.choose_mul hkn).symm
    have hnat : (N - n).choose (n - k) * N ^ k ≤ N.choose n * n ^ k := by
      refine Nat.le_of_mul_le_mul_left ?_ hch_k
      calc
        N.choose k * ((N - n).choose (n - k) * N ^ k) ≤
            N.choose k * ((N - k).choose (n - k) * N ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle_sub)
        _ = (N.choose k * (N - k).choose (n - k)) * N ^ k := by ring
        _ = N.choose n * (n.choose k * N ^ k) := by rw [hmul_id, mul_assoc]
        _ ≤ N.choose n * (n ^ k * N.choose k) :=
          Nat.mul_le_mul_left _ (choose_mul_pow_le hkn hnN)
        _ = N.choose k * (N.choose n * n ^ k) := by ring
    have hreal : ((N - n).choose (n - k) : ℝ) * (N : ℝ) ^ k ≤
        (n : ℝ) ^ k * (N.choose n : ℝ) := by
      rw [mul_comm ((n : ℝ) ^ k)]
      exact_mod_cast hnat
    rw [div_pow, div_le_div_iff₀ hchN (pow_pos hN_cast k)]
    exact hreal

/-- **Hypergeometric intersection tail bound**: for $1 \le k \le n \le N$,
$$\frac{\binom{n}{k} \binom{N - n}{n - k}}{\binom{N}{n}} \le
  \left(\frac{n^2 e}{N k}\right)^k =
  \exp\!\left(-k \left(\log \frac{N k}{n^2} - 1\right)\right).$$ -/
theorem card_inter_eq_div_choose_le {k n N : ℕ} (hk0 : 1 ≤ k) (hkn : k ≤ n) (hnN : n ≤ N) :
    ((n.choose k : ℝ) * ((N - n).choose (n - k) : ℝ)) / (N.choose n : ℝ) ≤
      ((n : ℝ) ^ 2 * Real.exp 1 / ((N : ℝ) * (k : ℝ))) ^ k ∧
    ((n : ℝ) ^ 2 * Real.exp 1 / ((N : ℝ) * (k : ℝ))) ^ k =
      Real.exp (-(k : ℝ) * (Real.log ((N : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have h1 : (n.choose k : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
    calc
      (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
      _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * ((n : ℝ) / (k : ℝ)) ^ k := by
        rw [div_pow]; field_simp [(pow_pos hk_pos k).ne']
      _ ≤ Real.exp (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k)
          (pow_nonneg (div_nonneg hn_pos.le hk_pos.le) k)
      _ = ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
        rw [hexpk, ← mul_pow]; congr 1; ring
  have h2 := choose_sub_div_choose_le_pow hkn hnN
  have hprod :
      ((n.choose k : ℝ) * ((N - n).choose (n - k) : ℝ)) / (N.choose n : ℝ) ≤
        ((n : ℝ) ^ 2 * Real.exp 1 / ((N : ℝ) * (k : ℝ))) ^ k := by
    rw [mul_div_assoc]
    calc
      (n.choose k : ℝ) * (((N - n).choose (n - k) : ℝ) / (N.choose n : ℝ)) ≤
          ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k * ((n : ℝ) / (N : ℝ)) ^ k :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((n : ℝ) ^ 2 * Real.exp 1 / ((N : ℝ) * (k : ℝ))) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [hk_pos.ne', hN_pos.ne']
  refine ⟨hprod, ?_⟩
  have hbase_pos : 0 < (n : ℝ) ^ 2 / ((N : ℝ) * (k : ℝ)) := by positivity
  calc
    ((n : ℝ) ^ 2 * Real.exp 1 / ((N : ℝ) * (k : ℝ))) ^ k =
        ((n : ℝ) ^ 2 / ((N : ℝ) * (k : ℝ))) ^ k * (Real.exp 1) ^ k := by
      rw [← mul_pow]; congr 1; ring
    _ = Real.exp ((k : ℝ) * Real.log ((n : ℝ) ^ 2 / ((N : ℝ) * (k : ℝ)))) *
          Real.exp (k : ℝ) := by
      rw [← hexpk, ← Real.exp_log hbase_pos, ← Real.exp_nat_mul, Real.log_exp]
    _ = Real.exp (-(k : ℝ) * (Real.log ((N : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) - 1)) := by
      rw [← Real.exp_add]
      congr 1
      have hinv : Real.log ((n : ℝ) ^ 2 / ((N : ℝ) * (k : ℝ))) =
          -Real.log ((N : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]; ring

/-- Exponential form of the hypergeometric intersection tail bound for $1 \le k \le n \le N$. -/
theorem hypergeom_inter_card_bound {k n N : ℕ} (hk0 : 1 ≤ k) (hkn : k ≤ n) (hnN : n ≤ N) :
    ((n.choose k : ℝ) * ((N - n).choose (n - k) : ℝ)) / (N.choose n : ℝ) ≤
      Real.exp (-(k : ℝ) * (Real.log ((N : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) - 1)) := by
  rcases card_inter_eq_div_choose_le hk0 hkn hnN with ⟨h1, h2⟩
  exact h1.trans_eq h2

end HypergeometricBounds

/-! ### 3. Pairwise truncated likelihood-ratio correlation and second-moment decomposition -/

section SecondMomentAnalysis

private noncomputable def pairTilt {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ) (ε : ℝ)
    (ρ : Finset (Fin N) → ℝ) (S D : Finset (Fin N)) : ℝ :=
  if D ∈ denseSignalSubsets p n ε ρ S then
    max (2 * Real.log (ρ S) - Real.log (zetaD p ε D)) 0
  else 0

private noncomputable def edgeTiltedFactor {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ε : ℝ) (ρ : Finset (Fin N) → ℝ) (S D : Finset (Fin N)) (e : Hyperedge m N) (a : ℕ) : ℝ :=
  (if e ∈ subHyperedges m S then edgeLRFactor (p e : ℝ) (ρ S * (p e : ℝ)) a else 1) *
    (if e ∈ subHyperedges m D then
      Real.exp ((pairTilt p n ε ρ S D / 2) * (zetaD p ε D * (p e : ℝ) - (a : ℝ)))
    else 1)

private lemma edgeTiltedFactor_nonneg {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ε : ℝ) (ρ : Finset (Fin N) → ℝ) (S D : Finset (Fin N))
    (hρ0 : 0 ≤ ρ S) (hρ1 : ∀ e ∈ subHyperedges m S, ρ S * (p e : ℝ) ≤ 1)
    (e : Hyperedge m N) (a : ℕ) :
    0 ≤ edgeTiltedFactor p n ε ρ S D e a := by
  unfold edgeTiltedFactor
  refine mul_nonneg ?_ ?_
  · split_ifs with heS
    · exact edgeLRFactor_nonneg (unitInterval.nonneg (p e)) (unitInterval.le_one (p e))
        (mul_nonneg hρ0 (unitInterval.nonneg (p e))) (hρ1 e heS) a
    · exact zero_le_one
  · split_ifs
    · exact (Real.exp_pos _).le
    · exact zero_le_one

private lemma indicator_subhypergraphLR_le_prod_edgeTiltedFactor {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (n : ℕ) (ε : ℝ) (ρ : Finset (Fin N) → ℝ)
    (S D : Finset (Fin N)) (hρ0 : 0 ≤ ρ S)
    (hρ1 : ∀ e ∈ subHyperedges m S, ρ S * (p e : ℝ) ≤ 1)
    (ω : HypergraphSample m N) :
    (truncEvent p n ε ρ S).indicator (subhypergraphLR p S (ρ S)) ω ≤
      ∏ e : Hyperedge m N, edgeTiltedFactor p n ε ρ S D e (ω e) := by
  classical
  have hprod_nonneg : 0 ≤ ∏ e : Hyperedge m N, edgeTiltedFactor p n ε ρ S D e (ω e) :=
    Finset.prod_nonneg fun e _ ↦ edgeTiltedFactor_nonneg p n ε ρ S D hρ0 hρ1 e (ω e)
  by_cases hω : ω ∈ truncEvent p n ε ρ S
  · rw [Set.indicator_of_mem hω]
    rw [truncEvent_def, Set.mem_ofPred_eq] at hω
    unfold edgeTiltedFactor
    rw [Finset.prod_mul_distrib]
    have hfirst :
        (∏ e : Hyperedge m N,
          if e ∈ subHyperedges m S then edgeLRFactor (p e : ℝ) (ρ S * (p e : ℝ)) (ω e) else 1) =
          subhypergraphLR p S (ρ S) ω := by
      rw [subhypergraphLR_def, ← Finset.prod_filter]; congr 1; ext e; simp
    have hsecond :
        1 ≤ ∏ e : Hyperedge m N,
          if e ∈ subHyperedges m D then
            Real.exp ((pairTilt p n ε ρ S D / 2) * (zetaD p ε D * (p e : ℝ) - (ω e : ℝ)))
          else 1 := by
      have hfilter :
          (∏ e : Hyperedge m N,
            if e ∈ subHyperedges m D then
              Real.exp ((pairTilt p n ε ρ S D / 2) * (zetaD p ε D * (p e : ℝ) - (ω e : ℝ)))
            else 1) =
            ∏ e ∈ subHyperedges m D,
              Real.exp ((pairTilt p n ε ρ S D / 2) * (zetaD p ε D * (p e : ℝ) - (ω e : ℝ))) := by
        rw [← Finset.prod_filter]; congr 1; ext e; simp
      rw [hfilter, ← Real.exp_sum, Real.one_le_exp_iff]
      have hsum_eq :
          (∑ e ∈ subHyperedges m D,
            (pairTilt p n ε ρ S D / 2) * (zetaD p ε D * (p e : ℝ) - (ω e : ℝ))) =
            (pairTilt p n ε ρ S D / 2) *
              (zetaD p ε D * nullExpectedEdges p D - subEdgeCount D ω) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
          nullExpectedEdges_def, subEdgeCount_def]
      rw [hsum_eq]; unfold pairTilt; split_ifs with hD
      · exact mul_nonneg (div_nonneg (le_max_right _ _) zero_le_two) (sub_nonneg.mpr (hω D hD))
      · simp
    rw [hfirst]
    exact le_mul_of_one_le_right (subhypergraphLR_nonneg p S hρ0 hρ1 ω) hsecond
  · rw [Set.indicator_of_notMem hω]
    exact hprod_nonneg

private noncomputable def subsetSecondMomentFactor {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (n : ℕ) (ε : ℝ) (ρ : Finset (Fin N) → ℝ) (S D : Finset (Fin N)) : ℝ :=
  ∏ e ∈ subHyperedges m D,
    Real.exp (pairTilt p n ε ρ S D * zetaD p ε D * (p e : ℝ)) *
      ((1 - (p e : ℝ)) * (edgeLRFactor (p e : ℝ) (ρ S * (p e : ℝ)) 0) ^ 2 +
        (p e : ℝ) * Real.exp (-pairTilt p n ε ρ S D) *
          (edgeLRFactor (p e : ℝ) (ρ S * (p e : ℝ)) 1) ^ 2)

private lemma prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hfga
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (hfa.trans hfga)

private lemma integral_mul_indicator_subhypergraphLR_le {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (n : ℕ) (ε : ℝ) (ρ : Finset (Fin N) → ℝ)
    {S₁ S₂ : Finset (Fin N)} (hρ₁0 : 0 ≤ ρ S₁) (hρ₂0 : 0 ≤ ρ S₂)
    (hp₁ : ∀ e ∈ subHyperedges m S₁, (p e : ℝ) < 1)
    (hp₂ : ∀ e ∈ subHyperedges m S₂, (p e : ℝ) < 1)
    (hρ₁1 : ∀ e ∈ subHyperedges m S₁, ρ S₁ * (p e : ℝ) ≤ 1)
    (hρ₂1 : ∀ e ∈ subHyperedges m S₂, ρ S₂ * (p e : ℝ) ≤ 1) :
    ∫ ω,
        (truncEvent p n ε ρ S₁).indicator (subhypergraphLR p S₁ (ρ S₁)) ω *
          (truncEvent p n ε ρ S₂).indicator (subhypergraphLR p S₂ (ρ S₂)) ω
        ∂(nullMeasure p) ≤
      (subsetSecondMomentFactor p n ε ρ S₁ (S₁ ∩ S₂) +
        subsetSecondMomentFactor p n ε ρ S₂ (S₁ ∩ S₂)) / 2 := by
  classical
  let D := S₁ ∩ S₂
  let ψ : Hyperedge m N → ℕ → ℝ := fun e a ↦
    edgeTiltedFactor p n ε ρ S₁ D e a * edgeTiltedFactor p n ε ρ S₂ D e a
  have hpt : ∀ ω : HypergraphSample m N,
      (truncEvent p n ε ρ S₁).indicator (subhypergraphLR p S₁ (ρ S₁)) ω *
        (truncEvent p n ε ρ S₂).indicator (subhypergraphLR p S₂ (ρ S₂)) ω ≤
      ∏ e : Hyperedge m N, ψ e (ω e) := by
    intro ω; dsimp only [ψ]; rw [Finset.prod_mul_distrib]
    exact mul_le_mul
      (indicator_subhypergraphLR_le_prod_edgeTiltedFactor p n ε ρ S₁ D hρ₁0 hρ₁1 ω)
      (indicator_subhypergraphLR_le_prod_edgeTiltedFactor p n ε ρ S₂ D hρ₂0 hρ₂1 ω)
      (Set.indicator_nonneg (fun ω' _ ↦ subhypergraphLR_nonneg p S₂ hρ₂0 hρ₂1 ω') ω)
      (Finset.prod_nonneg fun e _ ↦ edgeTiltedFactor_nonneg p n ε ρ S₁ D hρ₁0 hρ₁1 e (ω e))
  have hint :=
    (integral_mono (integrable_nullMeasure p _) (integrable_nullMeasure p _) hpt).trans_eq
      (integral_prod_nullMeasure p ψ)
  have houtside : ∀ e : Hyperedge m N, e ∉ subHyperedges m D →
      (1 - (p e : ℝ)) * ψ e 0 + (p e : ℝ) * ψ e 1 = 1 := by
    intro e heD
    have hnot_both : ¬ (e ∈ subHyperedges m S₁ ∧ e ∈ subHyperedges m S₂) := fun hboth ↦
      heD (mem_subHyperedges_iff.mpr (Finset.subset_inter
        (mem_subHyperedges_iff.mp hboth.1) (mem_subHyperedges_iff.mp hboth.2)))
    dsimp only [ψ, edgeTiltedFactor]
    by_cases he₁ : e ∈ subHyperedges m S₁
    · have he₂ : e ∉ subHyperedges m S₂ := fun h2 ↦ hnot_both ⟨he₁, h2⟩
      split_ifs
      simp only [mul_one, edgeLRFactor_zero, edgeLRFactor_one]
      rw [mul_div_cancel₀ _ (sub_pos.mpr (hp₁ e he₁)).ne']
      by_cases hpe0 : (p e : ℝ) = 0
      · simp [hpe0]
      · rw [mul_div_cancel₀ _ hpe0]; ring
    · by_cases he₂ : e ∈ subHyperedges m S₂
      · split_ifs
        simp only [mul_one, one_mul, edgeLRFactor_zero, edgeLRFactor_one]
        rw [mul_div_cancel₀ _ (sub_pos.mpr (hp₂ e he₂)).ne']
        by_cases hpe0 : (p e : ℝ) = 0
        · simp [hpe0]
        · rw [mul_div_cancel₀ _ hpe0]; ring
      · split_ifs; ring
  have hprod_collapse :
      (∏ e : Hyperedge m N, ((1 - (p e : ℝ)) * ψ e 0 + (p e : ℝ) * ψ e 1)) =
      ∏ e ∈ subHyperedges m D, ((1 - (p e : ℝ)) * ψ e 0 + (p e : ℝ) * ψ e 1) := by
    symm
    exact Finset.prod_subset (Finset.subset_univ _) fun e _ heD ↦ houtside e heD
  rw [hprod_collapse] at hint
  have hedge_sq : ∀ (S : Finset (Fin N)) (hDS : D ⊆ S) (e : Hyperedge m N),
      e ∈ subHyperedges m D →
      (1 - (p e : ℝ)) * (edgeTiltedFactor p n ε ρ S D e 0) ^ 2 +
        (p e : ℝ) * (edgeTiltedFactor p n ε ρ S D e 1) ^ 2 =
      Real.exp (pairTilt p n ε ρ S D * zetaD p ε D * (p e : ℝ)) *
        ((1 - (p e : ℝ)) * (edgeLRFactor (p e : ℝ) (ρ S * (p e : ℝ)) 0) ^ 2 +
          (p e : ℝ) * Real.exp (-pairTilt p n ε ρ S D) *
            (edgeLRFactor (p e : ℝ) (ρ S * (p e : ℝ)) 1) ^ 2) := by
    intro S hDS e heD
    have heS : e ∈ subHyperedges m S := subHyperedges_mono hDS heD
    unfold edgeTiltedFactor; split_ifs
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one]
    have hexp0 :
        (Real.exp ((pairTilt p n ε ρ S D / 2) * (zetaD p ε D * (p e : ℝ)))) ^ 2 =
          Real.exp (pairTilt p n ε ρ S D * zetaD p ε D * (p e : ℝ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp1 :
        (Real.exp ((pairTilt p n ε ρ S D / 2) * (zetaD p ε D * (p e : ℝ) - 1))) ^ 2 =
          Real.exp (pairTilt p n ε ρ S D * zetaD p ε D * (p e : ℝ)) *
            Real.exp (-pairTilt p n ε ρ S D) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, mul_pow, hexp0, hexp1]; ring
  have hcs_prod :
      (∏ e ∈ subHyperedges m D, ((1 - (p e : ℝ)) * ψ e 0 + (p e : ℝ) * ψ e 1)) ^ 2 ≤
      subsetSecondMomentFactor p n ε ρ S₁ D * subsetSecondMomentFactor p n ε ρ S₂ D := by
    rw [← Finset.prod_pow, subsetSecondMomentFactor, subsetSecondMomentFactor,
      ← Finset.prod_mul_distrib]
    apply prod_le_prod_real
    · intro e _; exact sq_nonneg _
    · intro e heD
      rw [← hedge_sq S₁ Finset.inter_subset_left e heD,
        ← hedge_sq S₂ Finset.inter_subset_right e heD]
      dsimp only [ψ]
      have hdiff :
          ((1 - (p e : ℝ)) * (edgeTiltedFactor p n ε ρ S₁ D e 0) ^ 2 +
              (p e : ℝ) * (edgeTiltedFactor p n ε ρ S₁ D e 1) ^ 2) *
            ((1 - (p e : ℝ)) * (edgeTiltedFactor p n ε ρ S₂ D e 0) ^ 2 +
              (p e : ℝ) * (edgeTiltedFactor p n ε ρ S₂ D e 1) ^ 2) -
          ((1 - (p e : ℝ)) * (edgeTiltedFactor p n ε ρ S₁ D e 0 *
                edgeTiltedFactor p n ε ρ S₂ D e 0) +
              (p e : ℝ) * (edgeTiltedFactor p n ε ρ S₁ D e 1 *
                edgeTiltedFactor p n ε ρ S₂ D e 1)) ^ 2 =
          (p e : ℝ) * (1 - (p e : ℝ)) *
            (edgeTiltedFactor p n ε ρ S₁ D e 0 * edgeTiltedFactor p n ε ρ S₂ D e 1 -
              edgeTiltedFactor p n ε ρ S₁ D e 1 * edgeTiltedFactor p n ε ρ S₂ D e 0) ^ 2 := by
        ring
      have hnn :
          0 ≤ (p e : ℝ) * (1 - (p e : ℝ)) *
            (edgeTiltedFactor p n ε ρ S₁ D e 0 * edgeTiltedFactor p n ε ρ S₂ D e 1 -
              edgeTiltedFactor p n ε ρ S₁ D e 1 * edgeTiltedFactor p n ε ρ S₂ D e 0) ^ 2 :=
        mul_nonneg (mul_nonneg (unitInterval.nonneg (p e))
          (sub_nonneg.mpr (unitInterval.le_one (p e)))) (sq_nonneg _)
      linarith
  have hamgm :
      subsetSecondMomentFactor p n ε ρ S₁ D * subsetSecondMomentFactor p n ε ρ S₂ D ≤
        ((subsetSecondMomentFactor p n ε ρ S₁ D +
          subsetSecondMomentFactor p n ε ρ S₂ D) / 2) ^ 2 := by
    have hsq : 0 ≤ (subsetSecondMomentFactor p n ε ρ S₁ D -
      subsetSecondMomentFactor p n ε ρ S₂ D) ^ 2 := sq_nonneg _
    linarith
  have hP₁_nn : 0 ≤ subsetSecondMomentFactor p n ε ρ S₁ D := by
    refine Finset.prod_nonneg fun e heD ↦ ?_
    rw [← hedge_sq S₁ Finset.inter_subset_left e heD]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one (p e))) (sq_nonneg _))
      (mul_nonneg (unitInterval.nonneg (p e)) (sq_nonneg _))
  have hP₂_nn : 0 ≤ subsetSecondMomentFactor p n ε ρ S₂ D := by
    refine Finset.prod_nonneg fun e heD ↦ ?_
    rw [← hedge_sq S₂ Finset.inter_subset_right e heD]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one (p e))) (sq_nonneg _))
      (mul_nonneg (unitInterval.nonneg (p e)) (sq_nonneg _))
  have h1 := Real.sqrt_le_sqrt (hcs_prod.trans hamgm)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
  exact hint.trans ((le_abs_self _).trans h1)

private lemma subsetSecondMomentFactor_eq_one_of_card_lt {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (n : ℕ) (ε : ℝ) (ρ : Finset (Fin N) → ℝ)
    (S : Finset (Fin N)) {D : Finset (Fin N)} (hD : D.card < m) :
    subsetSecondMomentFactor p n ε ρ S D = 1 := by
  simp [subsetSecondMomentFactor, subHyperedges_eq_empty_of_card_lt hD]

private lemma subsetSecondMomentFactor_le_of_notMem_denseSignalSubsets {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (n : ℕ) {ε : ℝ} (ρ : Finset (Fin N) → ℝ)
    {S D : Finset (Fin N)} (hDS : D ⊆ S) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hp_le : ∀ e ∈ subHyperedges m S, (p e : ℝ) ≤ ε / 2)
    (hnot : D ∉ denseSignalSubsets p n ε ρ S) :
    subsetSecondMomentFactor p n ε ρ S D ≤
      Real.exp ((D.card : ℝ) *
        (Real.log ((N : ℝ) * (D.card : ℝ) / ((n : ℝ) ^ 2)) -
          Real.log (Real.log ((N : ℝ) / (n : ℝ))))) := by
  have _ := hε0
  have hpt0 : pairTilt p n ε ρ S D = 0 := by simp [pairTilt, hnot]
  unfold subsetSecondMomentFactor; rw [hpt0]
  have h1ε : 0 < 1 - ε / 2 := by linarith
  have hprod :
      (∏ e ∈ subHyperedges m D,
        Real.exp (0 * zetaD p ε D * (p e : ℝ)) *
          ((1 - (p e : ℝ)) * (edgeLRFactor (p e : ℝ) (ρ S * (p e : ℝ)) 0) ^ 2 +
            (p e : ℝ) * Real.exp (-0) * (edgeLRFactor (p e : ℝ) (ρ S * (p e : ℝ)) 1) ^ 2)) ≤
      ∏ e ∈ subHyperedges m D, Real.exp ((ρ S - 1) ^ 2 * (p e : ℝ) / (1 - ε / 2)) := by
    apply prod_le_prod_real
    · intro e _
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg
        (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one (p e))) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (unitInterval.nonneg (p e)) (Real.exp_pos _).le) (sq_nonneg _)))
    · intro e heD
      have hpe_le : (p e : ℝ) ≤ ε / 2 := hp_le e (subHyperedges_mono hDS heD)
      have hpe_lt1 : (p e : ℝ) < 1 := by linarith
      simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, mul_one]
      rw [add_comm ((1 - (p e : ℝ)) * _),
        mul_edgeLRFactor_sq_eq_exp_deltaOne (unitInterval.nonneg (p e)) hpe_lt1 (ρ S)]
      refine (exp_deltaOne_le (unitInterval.nonneg (p e)) hpe_lt1 (ρ S)).trans ?_
      rw [Real.exp_le_exp, mul_comm (p e : ℝ)]
      exact div_le_div_of_nonneg_left
        (mul_nonneg (sq_nonneg _) (unitInterval.nonneg (p e))) h1ε (by linarith)
  rw [← Real.exp_sum] at hprod
  have hsum_eq :
      (∑ e ∈ subHyperedges m D, (ρ S - 1) ^ 2 * (p e : ℝ) / (1 - ε / 2)) =
        (ρ S - 1) ^ 2 * nullExpectedEdges p D / (1 - ε / 2) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, nullExpectedEdges_def]
  rw [hsum_eq] at hprod
  have hnot_ineq :
      (ρ S - 1) ^ 2 * nullExpectedEdges p D ≤
        (1 - ε / 2) * (D.card : ℝ) *
          (Real.log ((N : ℝ) * (D.card : ℝ) / ((n : ℝ) ^ 2)) -
            Real.log (Real.log ((N : ℝ) / (n : ℝ)))) := by
    by_contra hgt; push Not at hgt
    exact hnot ((mem_denseSignalSubsets_iff p n ε ρ S D).mpr ⟨hDS, hgt⟩)
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  rw [div_le_iff₀ h1ε]; linarith

private lemma sq_sub_one_le_two_mul_klRate {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (ρ - 1) ^ 2 ≤ 2 * ρ * klRate (ρ - 1) := by
  have hx : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ
  have hbern := bernstein_rate_le_klRate hx
  have hden : 0 < 2 * (1 + (ρ - 1) / 3) := by positivity
  have h1 : (ρ - 1) ^ 2 ≤ 2 * (1 + (ρ - 1) / 3) * klRate (ρ - 1) := by
    have := (div_le_iff₀ hden).mp hbern; linarith
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (klRate_nonneg hx))

private lemma subsetSecondMomentFactor_le_of_mem_denseSignalSubsets {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (n : ℕ) {ε : ℝ} (ρ : Finset (Fin N) → ℝ)
    {S D : Finset (Fin N)} (hm : 2 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hρ1 : 1 ≤ ρ S) (hD : D ∈ denseSignalSubsets p n ε ρ S)
    (hDm : m ≤ D.card) (hE_pos : 0 < nullExpectedEdges p D)
    (hρ_le_ζ : ρ S ≤ zetaD p ε D) (hζ_le_ρ2 : zetaD p ε D ≤ (ρ S) ^ 2)
    (hSparse_S : ∀ e ∈ subHyperedges m S, (ρ S) ^ 2 * (p e : ℝ) ≤ ε / 4)
    (hCond_D : ((D.card.choose m : ℝ) / (D.card : ℝ)) *
      (edgeRate p D * klRate (ρ S - 1) / Real.log ((N : ℝ) / (D.card : ℝ))) ≤ 1 - ε)
    (hL_pos : 0 < Real.log ((N : ℝ) / (D.card : ℝ)))
    (hn_pos : 0 < (n : ℝ)) (hN_pos : 0 < (N : ℝ)) :
    subsetSecondMomentFactor p n ε ρ S D ≤
      Real.exp ((D.card : ℝ) * Real.log ((N : ℝ) * (D.card : ℝ) / ((n : ℝ) ^ 2)) -
        2 * (D.card : ℝ) * cTerm p n ε ρ S D) := by
  have _ := hε1
  have hDS : D ⊆ S := (mem_denseSignalSubsets_iff p n ε ρ S D |>.mp hD).1
  have hD0 : 0 < D.card := by omega
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD0
  have hρ_pos : 0 < ρ S := zero_lt_one.trans_le hρ1
  have hζ_pos : 0 < zetaD p ε D := hρ_pos.trans_le hρ_le_ζ
  have ht_nn : 0 ≤ 2 * Real.log (ρ S) - Real.log (zetaD p ε D) := by
    have hlog := Real.log_le_log hζ_pos hζ_le_ρ2
    rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith
  have hpt : pairTilt p n ε ρ S D = 2 * Real.log (ρ S) - Real.log (zetaD p ε D) := by
    unfold pairTilt; split_ifs; exact max_eq_left ht_nn
  unfold subsetSecondMomentFactor; rw [hpt]
  have hprod :
      (∏ e ∈ subHyperedges m D,
        Real.exp ((2 * Real.log (ρ S) - Real.log (zetaD p ε D)) * zetaD p ε D * (p e : ℝ)) *
          ((1 - (p e : ℝ)) * (edgeLRFactor (p e : ℝ) (ρ S * (p e : ℝ)) 0) ^ 2 +
            (p e : ℝ) * Real.exp (-(2 * Real.log (ρ S) - Real.log (zetaD p ε D))) *
              (edgeLRFactor (p e : ℝ) (ρ S * (p e : ℝ)) 1) ^ 2)) ≤
      ∏ e ∈ subHyperedges m D,
        Real.exp (((klRate (zetaD p ε D - 1) - 2 * ρ S * klRate (zetaD p ε D / ρ S - 1)) +
          ε * klRate (ρ S - 1)) * (p e : ℝ)) := by
    apply prod_le_prod_real
    · intro e _
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg
        (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one (p e))) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (unitInterval.nonneg (p e)) (Real.exp_pos _).le) (sq_nonneg _)))
    · intro e heD
      have hsp := hSparse_S e (subHyperedges_mono hDS heD)
      have hpe_le : (p e : ℝ) ≤ 1 / 4 := by
        have : 1 * (p e : ℝ) ≤ (ρ S) ^ 2 * (p e : ℝ) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (unitInterval.nonneg (p e))
        linarith
      have hpe_lt1 : (p e : ℝ) < 1 := by linarith
      refine (tilted_mul_edgeLRFactor_sq_le_exp (unitInterval.nonneg (p e)) hpe_lt1
        hρ_pos hζ_pos).trans (Real.exp_le_exp.mpr ?_)
      have hdiv2 : (ρ S - 1) ^ 2 * (p e : ℝ) ^ 2 / (1 - (p e : ℝ)) ≤
          2 * ((ρ S - 1) ^ 2 * (p e : ℝ)) * (p e : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ (ρ S - 1) ^ 2 * (p e : ℝ) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        nlinarith
      have hsq_kl : 2 * ((ρ S - 1) ^ 2 * (p e : ℝ)) ≤ ε * klRate (ρ S - 1) := by
        have h1 := mul_le_mul_of_nonneg_right (sq_sub_one_le_two_mul_klRate hρ1)
          (unitInterval.nonneg (p e))
        have h2 : ρ S * (p e : ℝ) ≤ (ρ S) ^ 2 * (p e : ℝ) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (unitInterval.nonneg (p e))
        have hkl_nn : 0 ≤ klRate (ρ S - 1) := klRate_nonneg (sub_nonneg.mpr hρ1)
        nlinarith
      have herr := hdiv2.trans (mul_le_mul_of_nonneg_right hsq_kl (unitInterval.nonneg (p e)))
      linarith
  rw [← Real.exp_sum, ← Finset.mul_sum, ← nullExpectedEdges_def] at hprod
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have hED_eq := choose_mul_edgeRate_eq_nullExpectedEdges p hDm
  have hspec := zetaD_spec p hε0 hE_pos hD0
  have hkl_ρ_le :
      nullExpectedEdges p D * klRate (ρ S - 1) ≤
        (1 - ε) * ((1 + ε) * nullExpectedEdges p D * klRate (zetaD p ε D - 1)) := by
    have h1 := mul_le_mul_of_nonneg_right hCond_D (mul_pos hD_pos hL_pos).le
    have hsimp :
        ((D.card.choose m : ℝ) / (D.card : ℝ)) *
          (edgeRate p D * klRate (ρ S - 1) / Real.log ((N : ℝ) / (D.card : ℝ))) *
          ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) =
          nullExpectedEdges p D * klRate (ρ S - 1) := by
      rw [← hED_eq]; field_simp [hD_pos.ne', hL_pos.ne']
    rw [hsimp, ← hspec] at h1; linarith
  have hkl_ζ_nn : 0 ≤ klRate (zetaD p ε D - 1) :=
    klRate_nonneg (sub_nonneg.mpr (one_le_zetaD p ε D))
  have hkl_ρ_le_ζ :
      nullExpectedEdges p D * klRate (ρ S - 1) ≤
        nullExpectedEdges p D * klRate (zetaD p ε D - 1) := by
    have hε2_nn : 0 ≤ ε ^ 2 * (nullExpectedEdges p D * klRate (zetaD p ε D - 1)) :=
      mul_nonneg (sq_nonneg ε) (mul_nonneg hE_pos.le hkl_ζ_nn)
    linarith
  have hε_mul := mul_le_mul_of_nonneg_left hkl_ρ_le_ζ hε0.le
  have hkl_ζ_add :
      (klRate (zetaD p ε D - 1) + ε * klRate (ρ S - 1)) * nullExpectedEdges p D ≤
        (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)) := by
    linarith
  have hc_eq :
      (D.card : ℝ) * cTerm p n ε ρ S D + (D.card : ℝ) * Real.log ((n : ℝ) / (D.card : ℝ)) =
        (1 - ε) * (ρ S * nullExpectedEdges p D * klRate (zetaD p ε D / ρ S - 1)) := by
    rw [cTerm_def]
    have hchoose : (D.card : ℝ) * ((D.card.choose m : ℝ) / (D.card : ℝ)) =
        (D.card.choose m : ℝ) := mul_div_cancel₀ _ hD_pos.ne'
    calc
      (D.card : ℝ) *
            ((1 - ε) * ((D.card.choose m : ℝ) / (D.card : ℝ)) * ρ S * edgeRate p D *
              klRate (zetaD p ε D / ρ S - 1) - Real.log ((n : ℝ) / (D.card : ℝ))) +
          (D.card : ℝ) * Real.log ((n : ℝ) / (D.card : ℝ)) =
          (1 - ε) * ((D.card : ℝ) * ((D.card.choose m : ℝ) / (D.card : ℝ)) * edgeRate p D) *
            (ρ S * klRate (zetaD p ε D / ρ S - 1)) := by ring
      _ = (1 - ε) * (ρ S * nullExpectedEdges p D * klRate (zetaD p ε D / ρ S - 1)) := by
        rw [hchoose, hED_eq]; ring
  have hdiv_nn : 0 ≤ ρ S * nullExpectedEdges p D * klRate (zetaD p ε D / ρ S - 1) :=
    mul_nonneg (mul_nonneg hρ_pos.le hE_pos.le)
      (klRate_nonneg (sub_nonneg.mpr ((one_le_div hρ_pos).mpr hρ_le_ζ)))
  have hε_div_nn : 0 ≤ ε * (ρ S * nullExpectedEdges p D * klRate (zetaD p ε D / ρ S - 1)) :=
    mul_nonneg hε0.le hdiv_nn
  have hlog_id :
      Real.log ((N : ℝ) / (D.card : ℝ)) - 2 * Real.log ((n : ℝ) / (D.card : ℝ)) =
        Real.log ((N : ℝ) * (D.card : ℝ) / ((n : ℝ) ^ 2)) := by
    have h2log : 2 * Real.log ((n : ℝ) / (D.card : ℝ)) =
        Real.log (((n : ℝ) / (D.card : ℝ)) ^ (2 : ℕ)) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    rw [h2log, ← Real.log_div (div_pos hN_pos hD_pos).ne'
      (sq_pos_of_pos (div_pos hn_pos hD_pos)).ne']
    congr 1; field_simp [hD_pos.ne', hn_pos.ne']
  have hlog_D_id :
      (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)) -
        2 * ((D.card : ℝ) * Real.log ((n : ℝ) / (D.card : ℝ))) =
        (D.card : ℝ) * Real.log ((N : ℝ) * (D.card : ℝ) / ((n : ℝ) ^ 2)) := by
    rw [← hlog_id]; ring
  linarith

/-- **Second-moment upper bound $\limsup_{k \to \infty} \mathbb{E}_0[\tilde{L}_k^2] \le 1$**:
under either `Scenario1` or `Scenario2`, `SparsityCondition`, and
`IndistinguishabilityCondition`, for every $\eta > 0$, eventually
$\mathbb{E}_0[\tilde{L}_k^2] \le 1 + \eta$. -/
theorem thm1_second_moment_truncAvgLR_limsup_le_one {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ}
    (hScen : (∃ δ γ, Scenario1 p n δ γ) ∨ Scenario2 p n)
    (hSparse : SparsityCondition p n ρ)
    (hCond : IndistinguishabilityCondition p n ρ ε) :
    ∀ η > (0 : ℝ), ∀ᶠ k in atTop,
      ∫ ω, (truncAvgLR (p k) (n k) (ρ k) (truncEvent (p k) (n k) ε (ρ k)) ω) ^ 2
        ∂(nullMeasure (p k)) ≤ 1 + η := by
  intro η hη
  let M : ℝ := max (2 - Real.log (η / 2)) 4
  have hM4 : 4 ≤ M := le_max_right _ _
  have hM_eta : Real.exp (-(M - 2)) * 2 ≤ η := by
    have h1 : -(M - 2) ≤ Real.log (η / 2) := by
      have := le_max_left (2 - Real.log (η / 2)) 4; linarith
    calc
      Real.exp (-(M - 2)) * 2 ≤ Real.exp (Real.log (η / 2)) * 2 :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (by norm_num)
      _ = η := by rw [Real.exp_log (by positivity)]; ring
  have hCond' := hCond; rw [indistinguishabilityCondition_iff] at hCond'
  rcases hCond' with ⟨hε0, hε1, hInd⟩
  have hSparse' := (sparsityCondition_iff p n ρ).mp hSparse
  filter_upwards [log_div_eventually_ge_of_scenario hScen (max (Real.exp M) 1), hInd,
    hSparse' (ε / 4) (by positivity),
    eventually_denseSignal_bounds p n ρ hScen hSparse hCond M] with k
    ⟨hm, hmn, hnN, hL_expM⟩ hIk hSpk hDbds
  let P := (Finset.univ : Finset (Fin (N k))).powersetCard (n k)
  let Γ := truncEvent (p k) (n k) ε (ρ k)
  let f : Finset (Fin (N k)) → HypergraphSample m (N k) → ℝ :=
    fun S ω ↦ (Γ S).indicator (subhypergraphLR (p k) S (ρ k S)) ω
  let B : ℕ → ℝ := fun d ↦
    if 1 ≤ d then
      Real.exp ((d : ℝ) * (Real.log ((N k : ℝ) * (d : ℝ) / ((n k : ℝ) ^ 2)) - M))
    else 0
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge_expM : Real.exp M ≤ Real.log ((N k : ℝ) / (n k : ℝ)) :=
    (le_max_left _ _).trans hL_expM
  have hll_ge_M : M ≤ Real.log (Real.log ((N k : ℝ) / (n k : ℝ))) := by
    rw [← Real.log_exp M]; exact Real.log_le_log (Real.exp_pos M) hL_ge_expM
  have hfactor_le : ∀ S ∈ P, ∀ D ⊆ S,
      subsetSecondMomentFactor (p k) (n k) ε (ρ k) S D ≤ 1 + B D.card := by
    intro S hSP D hDS
    have hS : S.card = n k := (Finset.mem_powersetCard.mp hSP).2
    rcases hIk S hS with ⟨hρ1, hCond_D⟩
    have hB_nn : 0 ≤ B D.card := by
      dsimp only [B]; split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    by_cases hlt_m : D.card < m
    · rw [subsetSecondMomentFactor_eq_one_of_card_lt (p k) (n k) ε (ρ k) S hlt_m]; linarith
    · push Not at hlt_m
      have hd1 : 1 ≤ D.card := by omega
      have hBd : B D.card =
          Real.exp ((D.card : ℝ) *
            (Real.log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) - M)) := by
        dsimp only [B]; split_ifs; rfl
      by_cases hD_mem : D ∈ denseSignalSubsets (p k) (n k) ε (ρ k) S
      · rcases hDbds S hS D hD_mem with ⟨hDm, hE_pos, hρ_le_ζ, hζ_le_ρ2, hM_c⟩
        have hD_le_n : D.card ≤ n k := hS ▸ Finset.card_le_card hDS
        have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
        have hL_D_pos : 0 < Real.log ((N k : ℝ) / (D.card : ℝ)) := by
          have h1 : Real.log ((N k : ℝ) / (n k : ℝ)) ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) :=
            Real.log_le_log (div_pos hN_pos hn_pos)
              (div_le_div_of_nonneg_left hN_pos.le hD_pos (Nat.cast_le.mpr hD_le_n))
          exact lt_of_lt_of_le (Real.exp_pos M) (hL_ge_expM.trans h1)
        have hle := subsetSecondMomentFactor_le_of_mem_denseSignalSubsets (p k) (n k) (ρ k)
          hm hε0 hε1 hρ1 hD_mem hDm hE_pos hρ_le_ζ hζ_le_ρ2 (hSpk S hS) (hCond_D D hDS)
          hL_D_pos hn_pos hN_pos
        have hexp_le :
            Real.exp ((D.card : ℝ) * Real.log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) -
              2 * (D.card : ℝ) * cTerm (p k) (n k) ε (ρ k) S D) ≤ B D.card := by
          rw [hBd, Real.exp_le_exp]; nlinarith
        linarith [hle.trans hexp_le]
      · have hp_le : ∀ e ∈ subHyperedges m S, (p k e : ℝ) ≤ ε / 2 := fun e heS ↦ by
          have hsp := hSpk S hS e heS
          have : 1 * (p k e : ℝ) ≤ (ρ k S) ^ 2 * (p k e : ℝ) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (unitInterval.nonneg (p k e))
          linarith
        have hle := subsetSecondMomentFactor_le_of_notMem_denseSignalSubsets (p k) (n k) (ρ k)
          hDS hε0 hε1 hp_le hD_mem
        have hexp_le :
            Real.exp ((D.card : ℝ) *
              (Real.log ((N k : ℝ) * (D.card : ℝ) / ((n k : ℝ) ^ 2)) -
                Real.log (Real.log ((N k : ℝ) / (n k : ℝ))))) ≤ B D.card := by
          rw [hBd, Real.exp_le_exp]
          have hD_nn : 0 ≤ (D.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        linarith [hle.trans hexp_le]
  have hpair_le : ∀ S₁ ∈ P, ∀ S₂ ∈ P,
      ∫ ω, f S₁ ω * f S₂ ω ∂(nullMeasure (p k)) ≤ 1 + B (S₁ ∩ S₂).card := by
    intro S₁ hS₁P S₂ hS₂P
    have hS₁ : S₁.card = n k := (Finset.mem_powersetCard.mp hS₁P).2
    have hS₂ : S₂.card = n k := (Finset.mem_powersetCard.mp hS₂P).2
    have hρ₁1 : 1 ≤ ρ k S₁ := (hIk S₁ hS₁).1
    have hρ₂1 : 1 ≤ ρ k S₂ := (hIk S₂ hS₂).1
    have hp₁ : ∀ e ∈ subHyperedges m S₁, (p k e : ℝ) < 1 := fun e he ↦ by
      have := hSpk S₁ hS₁ e he
      have : 1 * (p k e : ℝ) ≤ (ρ k S₁) ^ 2 * (p k e : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (unitInterval.nonneg (p k e))
      linarith
    have hp₂ : ∀ e ∈ subHyperedges m S₂, (p k e : ℝ) < 1 := fun e he ↦ by
      have := hSpk S₂ hS₂ e he
      have : 1 * (p k e : ℝ) ≤ (ρ k S₂) ^ 2 * (p k e : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (unitInterval.nonneg (p k e))
      linarith
    have hρ₁e : ∀ e ∈ subHyperedges m S₁, ρ k S₁ * (p k e : ℝ) ≤ 1 := fun e he ↦ by
      have := hSpk S₁ hS₁ e he
      have : ρ k S₁ * (p k e : ℝ) ≤ (ρ k S₁) ^ 2 * (p k e : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (unitInterval.nonneg (p k e))
      linarith
    have hρ₂e : ∀ e ∈ subHyperedges m S₂, ρ k S₂ * (p k e : ℝ) ≤ 1 := fun e he ↦ by
      have := hSpk S₂ hS₂ e he
      have : ρ k S₂ * (p k e : ℝ) ≤ (ρ k S₂) ^ 2 * (p k e : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (unitInterval.nonneg (p k e))
      linarith
    have hint := integral_mul_indicator_subhypergraphLR_le (p k) (n k) ε (ρ k)
      (zero_le_one.trans hρ₁1) (zero_le_one.trans hρ₂1) hp₁ hp₂ hρ₁e hρ₂e
    have hb₁ := hfactor_le S₁ hS₁P (S₁ ∩ S₂) Finset.inter_subset_left
    have hb₂ := hfactor_le S₂ hS₂P (S₁ ∩ S₂) Finset.inter_subset_right
    linarith
  have hP_card : P.card = (N k).choose (n k) := by
    dsimp only [P]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hch_pos : (0 : ℝ) < ((N k).choose (n k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnN.le)
  have hrow_le : ∀ S₁ ∈ P,
      (((N k).choose (n k) : ℝ)⁻¹ * ∑ S₂ ∈ P, (1 + B (S₁ ∩ S₂).card)) ≤ 1 + η := by
    intro S₁ hS₁P
    have hS₁ : S₁.card = n k := (Finset.mem_powersetCard.mp hS₁P).2
    rw [Finset.sum_add_distrib, Finset.sum_const, hP_card, nsmul_eq_mul, mul_one,
      mul_add, inv_mul_cancel₀ hch_pos.ne']
    have hfiber :
        (∑ S₂ ∈ P, B (S₁ ∩ S₂).card) =
          ∑ D ∈ S₁.powerset, ∑ S₂ ∈ P with S₁ ∩ S₂ = D, B (S₁ ∩ S₂).card := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun _ _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_left) _
    rw [hfiber]
    have hinner : ∀ D ∈ S₁.powerset,
        (∑ S₂ ∈ P with S₁ ∩ S₂ = D, B (S₁ ∩ S₂).card) ≤
          (((N k - n k).choose (n k - D.card) : ℝ) * B D.card) := by
      intro D hD
      have hB_nn : 0 ≤ B D.card := by
        dsimp only [B]; split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl
      have hcongr :
          (∑ S₂ ∈ P with S₁ ∩ S₂ = D, B (S₁ ∩ S₂).card) =
            ((P.filter fun S₂ ↦ S₁ ∩ S₂ = D).card : ℝ) * B D.card := by
        rw [Finset.sum_congr rfl (fun S₂ hS₂ ↦ by rw [(Finset.mem_filter.mp hS₂).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      refine mul_le_mul_of_nonneg_right ?_ hB_nn
      exact_mod_cast card_filter_inter_eq_le_choose hS₁ (Finset.mem_powerset.mp hD)
    have hsum_powerset :
        (∑ D ∈ S₁.powerset, (((N k - n k).choose (n k - D.card) : ℝ) * B D.card)) =
          ∑ d ∈ Finset.range (n k + 1),
            ((n k).choose d : ℝ) * ((N k - n k).choose (n k - d) : ℝ) * B d := by
      rw [Finset.sum_powerset, hS₁]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_congr rfl (fun D hD ↦ by rw [(Finset.mem_powersetCard.mp hD).2]),
        Finset.sum_const, Finset.card_powersetCard, hS₁, nsmul_eq_mul, ← mul_assoc]
    have hsum_B_le :
        (((N k).choose (n k) : ℝ)⁻¹ * ∑ D ∈ S₁.powerset, ∑ S₂ ∈ P with S₁ ∩ S₂ = D,
          B (S₁ ∩ S₂).card) ≤
        ∑ d ∈ Finset.range (n k + 1),
          (((n k).choose d : ℝ) * ((N k - n k).choose (n k - d) : ℝ) /
            ((N k).choose (n k) : ℝ)) * B d := by
      calc
        (((N k).choose (n k) : ℝ)⁻¹ * ∑ D ∈ S₁.powerset, ∑ S₂ ∈ P with S₁ ∩ S₂ = D,
            B (S₁ ∩ S₂).card) ≤
          (((N k).choose (n k) : ℝ)⁻¹ *
            ∑ D ∈ S₁.powerset, (((N k - n k).choose (n k - D.card) : ℝ) * B D.card)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (inv_nonneg.mpr hch_pos.le)
        _ = ∑ d ∈ Finset.range (n k + 1),
              (((n k).choose d : ℝ) * ((N k - n k).choose (n k - d) : ℝ) /
                ((N k).choose (n k) : ℝ)) * B d := by
          rw [hsum_powerset, Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ ↦ by ring
    have hterm_d : ∀ d ∈ Finset.range (n k + 1),
        (((n k).choose d : ℝ) * ((N k - n k).choose (n k - d) : ℝ) /
          ((N k).choose (n k) : ℝ)) * B d ≤
        Real.exp (-(M - 2)) * (1 / 2 : ℝ) ^ d := by
      intro d hd
      have hdn : d ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      dsimp only [B]; split_ifs with hd1
      · have hhyp := hypergeom_inter_card_bound hd1 hdn hnN.le
        have h1d : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
        calc
          (((n k).choose d : ℝ) * ((N k - n k).choose (n k - d) : ℝ) /
              ((N k).choose (n k) : ℝ)) *
              Real.exp ((d : ℝ) *
                (Real.log ((N k : ℝ) * (d : ℝ) / ((n k : ℝ) ^ 2)) - M)) ≤
            Real.exp (-(d : ℝ) *
                (Real.log ((N k : ℝ) * (d : ℝ) / ((n k : ℝ) ^ 2)) - 1)) *
              Real.exp ((d : ℝ) *
                (Real.log ((N k : ℝ) * (d : ℝ) / ((n k : ℝ) ^ 2)) - M)) :=
            mul_le_mul_of_nonneg_right hhyp (Real.exp_pos _).le
          _ = Real.exp (-(d : ℝ) * (M - 1)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(M - 2) - (d : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
          _ = Real.exp (-(M - 2)) * (Real.exp (-1)) ^ d := by
            rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
          _ ≤ Real.exp (-(M - 2)) * (1 / 2 : ℝ) ^ d := by
            refine mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _) (Real.exp_pos _).le
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith [Real.add_one_le_exp (1 : ℝ)]
      · rw [mul_zero]; positivity
    have hgeom_sum :
        (∑ d ∈ Finset.range (n k + 1), Real.exp (-(M - 2)) * (1 / 2 : ℝ) ^ d) ≤ η := by
      rw [← Finset.mul_sum]
      have hgeom := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (n k + 1)
      have hring : ((1 / 2 : ℝ) ^ (n k + 1) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (n k + 1) := by ring
      have hgeom_le : ∑ d ∈ Finset.range (n k + 1), (1 / 2 : ℝ) ^ d ≤ 2 := by
        rw [hgeom, hring]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n k + 1)]
      exact (mul_le_mul_of_nonneg_left hgeom_le (Real.exp_pos _).le).trans hM_eta
    have hsum_le := (Finset.sum_le_sum hterm_d).trans hgeom_sum
    linarith
  have hexpand :
      (∫ ω, (truncAvgLR (p k) (n k) (ρ k) Γ ω) ^ 2 ∂(nullMeasure (p k))) =
        (((N k).choose (n k) : ℝ)⁻¹ *
          ∑ S₁ ∈ P, (((N k).choose (n k) : ℝ)⁻¹ *
            ∑ S₂ ∈ P, ∫ ω, f S₁ ω * f S₂ ω ∂(nullMeasure (p k)))) := by
    have hpt_sq : ∀ ω,
        (truncAvgLR (p k) (n k) (ρ k) Γ ω) ^ 2 =
          ((N k).choose (n k) : ℝ)⁻¹ *
            ∑ S₁ ∈ P, (((N k).choose (n k) : ℝ)⁻¹ * ∑ S₂ ∈ P, f S₁ ω * f S₂ ω) := by
      intro ω; rw [truncAvgLR_def]
      change (((N k).choose (n k) : ℝ)⁻¹ * ∑ S ∈ P, f S ω) ^ 2 = _
      rw [mul_pow, sq (∑ S ∈ P, f S ω), Finset.sum_mul_sum, sq (((N k).choose (n k) : ℝ)⁻¹),
        mul_assoc, Finset.mul_sum]
    simp_rw [hpt_sq]
    rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ integrable_nullMeasure (p k) _)]
    congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ integrable_nullMeasure (p k) _)]
  rw [hexpand]
  have hinner_le : ∀ S₁ ∈ P,
      (((N k).choose (n k) : ℝ)⁻¹ *
        ∑ S₂ ∈ P, ∫ ω, f S₁ ω * f S₂ ω ∂(nullMeasure (p k))) ≤ 1 + η := fun S₁ hS₁P ↦
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun S₂ hS₂P ↦ hpair_le S₁ hS₁P S₂ hS₂P)
      (inv_nonneg.mpr hch_pos.le)).trans (hrow_le S₁ hS₁P)
  calc
    (((N k).choose (n k) : ℝ)⁻¹ *
        ∑ S₁ ∈ P, (((N k).choose (n k) : ℝ)⁻¹ *
          ∑ S₂ ∈ P, ∫ ω, f S₁ ω * f S₂ ω ∂(nullMeasure (p k)))) ≤
      (((N k).choose (n k) : ℝ)⁻¹ * ∑ _S₁ ∈ P, (1 + η)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_le) (inv_nonneg.mpr hch_pos.le)
    _ = 1 + η := by
      rw [Finset.sum_const, hP_card, nsmul_eq_mul, inv_mul_cancel_left₀ hch_pos.ne']

/-- **$L^2$ convergence $\mathbb{E}_0[(\tilde{L}_k - 1)^2] \to 0$** of the truncated averaged
likelihood ratio statistic under the hypotheses of Theorem 2.1. -/
theorem thm1_l2_dist_truncAvgLR_tendsto_zero {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ}
    (hScen : (∃ δ γ, Scenario1 p n δ γ) ∨ Scenario2 p n)
    (hSparse : SparsityCondition p n ρ)
    (hCond : IndistinguishabilityCondition p n ρ ε) :
    Tendsto
      (fun k ↦ ∫ ω,
        (truncAvgLR (p k) (n k) (ρ k) (truncEvent (p k) (n k) ε (ρ k)) ω - 1) ^ 2
        ∂(nullMeasure (p k)))
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro η hη
  have h1st := (Metric.tendsto_atTop.mp
    (thm1_first_moment_truncAvgLR_tendsto_one p n ρ hScen hSparse hCond)) (η / 3) (by positivity)
  have h2nd := eventually_atTop.mp
    (thm1_second_moment_truncAvgLR_limsup_le_one p n ρ hScen hSparse hCond (η / 3) (by positivity))
  rcases h1st with ⟨K₁, hK₁⟩; rcases h2nd with ⟨K₂, hK₂⟩
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  let L := truncAvgLR (p k) (n k) (ρ k) (truncEvent (p k) (n k) ε (ρ k))
  have hk₁ := hK₁ k ((le_max_left K₁ K₂).trans hk)
  have hk₂ := hK₂ k ((le_max_right K₁ K₂).trans hk)
  rw [Real.dist_eq, abs_lt] at hk₁
  have hnn : 0 ≤ ∫ ω, (L ω - 1) ^ 2 ∂(nullMeasure (p k)) := integral_nonneg fun _ ↦ sq_nonneg _
  have hdecomp :
      (∫ ω, (L ω - 1) ^ 2 ∂(nullMeasure (p k))) =
        (∫ ω, (L ω) ^ 2 ∂(nullMeasure (p k))) - 2 * (∫ ω, L ω ∂(nullMeasure (p k))) + 1 := by
    have hpt : (fun ω ↦ (L ω - 1) ^ 2) = fun ω ↦ ((L ω) ^ 2 - 2 * L ω) + 1 := by ext ω; ring
    rw [hpt, integral_add (integrable_nullMeasure (p k) _) (integrable_const _),
      integral_sub (integrable_nullMeasure (p k) _) (integrable_nullMeasure (p k) _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

/-! ### 4. Asymptotic risk lower bound and powerlessness of all tests -/

/-- **Asymptotic risk lower bound**: under Scenario 1 or Scenario 2, the sparsity condition, and
the indistinguishability boundary condition, every sequence of $\{0, 1\}$-valued tests
$T_k : \mathrm{HypergraphSample}\ m\ (N_k) \to \mathbb{N}$ satisfies
$\phi_{N_k}(T_k) \ge 1 - \eta$ eventually for every $\eta > 0$. -/
theorem thm1_testRisk_eventually_ge {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ}
    (hScen : (∃ δ γ, Scenario1 p n δ γ) ∨ Scenario2 p n)
    (hSparse : SparsityCondition p n ρ)
    (hCond : IndistinguishabilityCondition p n ρ ε)
    (T : ∀ k, HypergraphSample m (N k) → ℕ)
    (hT : ∀ k ω, T k ω = 0 ∨ T k ω = 1) :
    ∀ η > (0 : ℝ), ∀ᶠ k in atTop, 1 - η ≤ testRisk (p k) (n k) (ρ k) (T k) := by
  intro η hη
  have h1st := (tendsto_order.mp
    (thm1_first_moment_truncAvgLR_tendsto_one p n ρ hScen hSparse hCond)).1
    (1 - η / 2) (by linarith)
  have h2nd := (tendsto_order.mp
    (thm1_l2_dist_truncAvgLR_tendsto_zero p n ρ hScen hSparse hCond)).2
    ((η / 2) ^ 2) (by positivity)
  have hCond' := hCond; rw [indistinguishabilityCondition_iff] at hCond'
  rcases hCond' with ⟨_, _, hInd⟩
  have hSparse' := (sparsityCondition_iff p n ρ).mp hSparse
  filter_upwards [log_div_eventually_ge_of_scenario hScen 1, hInd,
    hSparse' (1 / 2) (by norm_num), h1st, h2nd] with k ⟨_, _, hnN, _⟩ hIk hSpk hk₁ hk₂
  let L := truncAvgLR (p k) (n k) (ρ k) (truncEvent (p k) (n k) ε (ρ k))
  have hbds :
      (∀ S ∈ (Finset.univ : Finset (Fin (N k))).powersetCard (n k), 0 ≤ ρ k S) ∧
      (∀ S ∈ (Finset.univ : Finset (Fin (N k))).powersetCard (n k), ∀ e ∈ subHyperedges m S,
        (p k e : ℝ) < 1) ∧
      (∀ S ∈ (Finset.univ : Finset (Fin (N k))).powersetCard (n k), ∀ e ∈ subHyperedges m S,
        ρ k S * (p k e : ℝ) ≤ 1) :=
    ⟨fun S hS ↦ zero_le_one.trans (hIk S (Finset.mem_powersetCard.mp hS).2).1,
     fun S hS e he ↦ by
       have h1 := (hIk S (Finset.mem_powersetCard.mp hS).2).1
       have h2 := hSpk S (Finset.mem_powersetCard.mp hS).2 e he
       have : 1 * (p k e : ℝ) ≤ (ρ k S) ^ 2 * (p k e : ℝ) :=
         mul_le_mul_of_nonneg_right (by nlinarith) (unitInterval.nonneg (p k e))
       linarith,
     fun S hS e he ↦ by
       have h1 := (hIk S (Finset.mem_powersetCard.mp hS).2).1
       have h2 := hSpk S (Finset.mem_powersetCard.mp hS).2 e he
       have : ρ k S * (p k e : ℝ) ≤ (ρ k S) ^ 2 * (p k e : ℝ) :=
         mul_le_mul_of_nonneg_right (by nlinarith) (unitInterval.nonneg (p k e))
       linarith⟩
  have hrisk := testRisk_ge_of_second_moment (p k) hnN.le (ρ k) (T k) (hT k) L
    (fun A _ ↦ setIntegral_truncAvgLR_le_avg_plantedMeasure (p k) (n k) (ρ k)
      (truncEvent (p k) (n k) ε (ρ k)) hbds.1 hbds.2.1 hbds.2.2 A)
  have hsqrt_le : Real.sqrt (∫ ω, (L ω - 1) ^ 2 ∂(nullMeasure (p k))) ≤ η / 2 := by
    calc
      Real.sqrt (∫ ω, (L ω - 1) ^ 2 ∂(nullMeasure (p k))) ≤ Real.sqrt ((η / 2) ^ 2) :=
        Real.sqrt_le_sqrt hk₂.le
      _ = η / 2 := Real.sqrt_sq (by positivity)
  linarith

/-- **Asymptotic powerlessness in the indistinguishability regime**: under Scenario 1 or
Scenario 2, the sparsity condition, and the indistinguishability boundary condition, every
sequence of $\{0, 1\}$-valued tests $T_k$ with $\limsup_{k \to \infty} \phi_{N_k}(T_k) \le 1$ is
asymptotically powerless ($\phi_{N_k}(T_k) \to 1$). -/
theorem thm1_all_tests_asymptotically_powerless {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ}
    (hScen : (∃ δ γ, Scenario1 p n δ γ) ∨ Scenario2 p n)
    (hSparse : SparsityCondition p n ρ)
    (hCond : IndistinguishabilityCondition p n ρ ε)
    (T : ∀ k, HypergraphSample m (N k) → ℕ)
    (hT : ∀ k ω, T k ω = 0 ∨ T k ω = 1)
    (hUpper : ∀ η > (0 : ℝ), ∀ᶠ k in atTop, testRisk (p k) (n k) (ρ k) (T k) ≤ 1 + η) :
    IsAsymptoticallyPowerless p n ρ T := by
  rw [isAsymptoticallyPowerless_iff, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [thm1_testRisk_eventually_ge p n ρ hScen hSparse hCond T hT
      ((1 - a) / 2) (by linarith)] with k hk
    linarith
  · filter_upwards [hUpper ((b - 1) / 2) (by linarith)] with k hk
    linarith

/-- **Minimax risk convergence in the indistinguishability regime**: under Scenario 1 or
Scenario 2, the sparsity condition, and the indistinguishability boundary condition, the
minimax testing risk $\inf_{T \in \{0, 1\}} \phi_{N_k}(T)$ converges to $1$. -/
theorem thm1_minimax_testRisk_tendsto_one {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ) {ε : ℝ}
    (hScen : (∃ δ γ, Scenario1 p n δ γ) ∨ Scenario2 p n)
    (hSparse : SparsityCondition p n ρ)
    (hCond : IndistinguishabilityCondition p n ρ ε) :
    Tendsto
      (fun k ↦ sInf ((fun T : HypergraphSample m (N k) → ℕ ↦
        testRisk (p k) (n k) (ρ k) T) '' {T | ∀ ω, T ω = 0 ∨ T ω = 1}))
      atTop (nhds 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlower :
        ∀ η > (0 : ℝ), ∀ᶠ k in atTop,
          1 - η ≤ sInf ((fun T : HypergraphSample m (N k) → ℕ ↦
            testRisk (p k) (n k) (ρ k) T) '' {T | ∀ ω, T ω = 0 ∨ T ω = 1}) := by
      intro η hη
      by_contra hnot
      have hfreq :
          ∃ᶠ k in atTop,
            sInf ((fun T : HypergraphSample m (N k) → ℕ ↦
              testRisk (p k) (n k) (ρ k) T) '' {T | ∀ ω, T ω = 0 ∨ T ω = 1}) < 1 - η := by
        simpa only [Filter.not_eventually, not_le] using hnot
      have hexists :
          ∀ k, ∃ T : HypergraphSample m (N k) → ℕ, (∀ ω, T ω = 0 ∨ T ω = 1) ∧
            (sInf ((fun T : HypergraphSample m (N k) → ℕ ↦
              testRisk (p k) (n k) (ρ k) T) '' {T | ∀ ω, T ω = 0 ∨ T ω = 1}) < 1 - η →
              testRisk (p k) (n k) (ρ k) T < 1 - η / 2) := by
        intro k
        by_cases hk :
            sInf ((fun T : HypergraphSample m (N k) → ℕ ↦
              testRisk (p k) (n k) (ρ k) T) '' {T | ∀ ω, T ω = 0 ∨ T ω = 1}) < 1 - η
        · have hne :
              ((fun T : HypergraphSample m (N k) → ℕ ↦
                testRisk (p k) (n k) (ρ k) T) '' {T | ∀ ω, T ω = 0 ∨ T ω = 1}).Nonempty :=
            ⟨_, ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, rfl⟩⟩
          rcases (csInf_lt_iff ⟨0, by rintro _ ⟨T, _, rfl⟩; exact testRisk_nonneg _ _ _ _⟩ hne).mp
              (hk.trans (by linarith : 1 - η < 1 - η / 2)) with ⟨_, ⟨T, hT, rfl⟩, hTlt⟩
          exact ⟨T, hT, fun _ ↦ hTlt⟩
        · exact ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, fun h ↦ (hk h).elim⟩
      choose T hT hTlt using hexists
      have hge := thm1_testRisk_eventually_ge p n ρ hScen hSparse hCond T hT (η / 2) (by linarith)
      rcases (hfreq.and_eventually hge).exists with ⟨k, hk_lt, hk_ge⟩
      linarith [hTlt k hk_lt]
    filter_upwards [hlower ((1 - a) / 2) (by linarith)] with k hk
    linarith
  · filter_upwards [log_div_eventually_ge_of_scenario hScen 1] with k ⟨_, _, hnN, _⟩
    let T0 : HypergraphSample m (N k) → ℕ := fun _ ↦ 0
    have hT0_mem :
        testRisk (p k) (n k) (ρ k) T0 ∈
          (fun T : HypergraphSample m (N k) → ℕ ↦
            testRisk (p k) (n k) (ρ k) T) '' {T | ∀ ω, T ω = 0 ∨ T ω = 1} :=
      ⟨T0, fun _ ↦ Or.inl rfl, rfl⟩
    have hT0_risk : testRisk (p k) (n k) (ρ k) T0 ≤ 1 := by
      rw [testRisk_def]
      have hnull0 : (nullMeasure (p k)).real {ω | T0 ω = 1} = 0 := by simp [T0]
      rw [hnull0, zero_add]
      exact maxTypeIIError_le_one (p k) (n k) (ρ k) T0
    have hsInf_le :
        sInf ((fun T : HypergraphSample m (N k) → ℕ ↦
            testRisk (p k) (n k) (ρ k) T) '' {T | ∀ ω, T ω = 0 ∨ T ω = 1}) ≤ 1 :=
      (csInf_le ⟨0, by rintro _ ⟨T, _, rfl⟩; exact testRisk_nonneg _ _ _ _⟩ hT0_mem).trans hT0_risk
    linarith

end SecondMomentAnalysis

end Papers.arxiv_2104_04047

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Akshay, D. Rabinovich, E. Campos, J.
   Biamonte, "Parameter Concentration in Quantum Approximate Optimization", arXiv:2103.11976,
   https://arxiv.org/abs/2103.11976, DOI: https://doi.org/10.1103/PhysRevA.104.L010401. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11976.DepthOne
public import Papers.arxiv_2103_11976.DepthTwo

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Discussion: Convergence Threshold $l > 2$ vs. $l \le 2$ and Exact Small-$n$ Witnesses

This module formalizes the analytical claims of Section 5 (`Discussion`, `main.tex:278-290`) of
`arXiv:2103.11976` together with exact non-degenerate small-$n$ witnesses for $p = 1$:

- `exists_limit_of_sqDist_le` and `exists_convergent_seq_of_parameterConcentratesWith`: whenever
  optimal parameters concentrate at rate $O(n^{-l})$ with $l > 2$ (in particular $l = 4$ for
  $p = 1, 2$), every chaining sequence of parameters converges to a finite limit as $n \to \infty$
  (`main.tex:287`).
- `exists_nonconvergent_of_le_two`: conversely, for every $p \ge 1$ and $0 < l \le 2$, there
  exists an in-domain parameter family concentrating at rate $O(n^{-l})$ whose parameter sequences
  diverge (`main.tex:290`).
- `isOptimalParams_one_n1` and `isOptimalParams_one_n2`: exact closed-form global maximizers for
  $p = 1$ at $n = 1$ ($(\pi/2, \pi/4)$, overlap $1$) and $n = 2$
  ($(\pi - 2\arccos\sqrt{2/3}, \arccos\sqrt{2/3})$, overlap $25/36$), providing concrete
  non-degenerate witnesses for `IsOptimalParams`, `\eqref{beta_eq}`, `\eqref{d_gamma}`, and
  `\eqref{d_beta}`.
-/

public section

namespace Papers.arxiv_2103_11976

open Filter Topology
open scoped Real

/-! ### Convergence for $l > 2$ (`main.tex:287`) -/

private lemma coord_cauchy_of_sqDist_le {f : ℕ → ℝ} {l C : ℝ} (hl : 2 < l) (hC : 0 ≤ C)
    (hstep : ∀ᶠ n in atTop, (f (n + 1) - f n) ^ 2 ≤ C / (n : ℝ) ^ l) :
    CauchySeq f := by
  apply cauchySeq_of_summable_dist
  have hsum_rpow : Summable (fun n : ℕ ↦ Real.sqrt C * ((n : ℝ) ^ (l / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left (Real.sqrt C)
  rcases eventually_atTop.mp (hstep.and (eventually_ge_atTop 1)) with ⟨N, hN⟩
  refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    ((summable_nat_add_iff N).mpr hsum_rpow))
  obtain ⟨hn, hn1⟩ := hN (k + N) (Nat.le_add_left N k)
  have hn_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, abs_sub_comm]
  have hnn : 0 ≤ Real.sqrt C * (((k + N : ℕ) : ℝ) ^ (l / 2))⁻¹ := by positivity
  have hsq : |f (k + N + 1) - f (k + N)| ^ 2 ≤
      (Real.sqrt C * (((k + N : ℕ) : ℝ) ^ (l / 2))⁻¹) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hC, inv_pow,
      ← Real.rpow_natCast (((k + N : ℕ) : ℝ) ^ (l / 2)) 2, ← Real.rpow_mul hn_pos.le]
    have hl2 : l / 2 * (2 : ℕ) = l := by push_cast; ring
    rw [hl2, ← div_eq_mul_inv]
    exact hn
  nlinarith [sq_nonneg
      (|f (k + N + 1) - f (k + N)| - Real.sqrt C * (((k + N : ℕ) : ℝ) ^ (l / 2))⁻¹),
    abs_nonneg (f (k + N + 1) - f (k + N))]

/-- Any sequence of $p$-depth QAOA parameters whose consecutive squared distances decay as
$O(n^{-l})$ with $l > 2$ converges coordinatewise to a limit parameter vector as $n \to \infty$
(`main.tex:287`). -/
theorem exists_limit_of_sqDist_le {p : ℕ} {θ : ℕ → QAOAParams p} {l C : ℝ}
    (hl : 2 < l) (hC : 0 ≤ C)
    (hstep : ∀ᶠ n in atTop, QAOAParams.sqDist (θ (n + 1)) (θ n) ≤ C / (n : ℝ) ^ l) :
    ∃ θ_inf : QAOAParams p,
      (∀ k : Fin p, Tendsto (fun n ↦ (θ n).gamma k) atTop (𝓝 (θ_inf.gamma k))) ∧
      (∀ k : Fin p, Tendsto (fun n ↦ (θ n).beta k) atTop (𝓝 (θ_inf.beta k))) := by
  have hgamma : ∀ k : Fin p, ∃ g : ℝ, Tendsto (fun n ↦ (θ n).gamma k) atTop (𝓝 g) := by
    intro k
    refine cauchySeq_tendsto_of_complete (coord_cauchy_of_sqDist_le hl hC ?_)
    filter_upwards [hstep] with n hn
    have hle : ((θ (n + 1)).gamma k - (θ n).gamma k) ^ 2 ≤
        QAOAParams.sqDist (θ (n + 1)) (θ n) := by
      rw [QAOAParams.sqDist_eq_sum]
      have h1 : ((θ (n + 1)).gamma k - (θ n).gamma k) ^ 2 ≤
          ∑ j : Fin p, ((θ (n + 1)).gamma j - (θ n).gamma j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ((θ (n + 1)).gamma j - (θ n).gamma j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      have h2 : 0 ≤ ∑ j : Fin p, ((θ (n + 1)).beta j - (θ n).beta j) ^ 2 :=
        Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
      linarith
    exact le_trans hle hn
  have hbeta : ∀ k : Fin p, ∃ b : ℝ, Tendsto (fun n ↦ (θ n).beta k) atTop (𝓝 b) := by
    intro k
    refine cauchySeq_tendsto_of_complete (coord_cauchy_of_sqDist_le hl hC ?_)
    filter_upwards [hstep] with n hn
    have hle : ((θ (n + 1)).beta k - (θ n).beta k) ^ 2 ≤
        QAOAParams.sqDist (θ (n + 1)) (θ n) := by
      rw [QAOAParams.sqDist_eq_sum]
      have h1 : ((θ (n + 1)).beta k - (θ n).beta k) ^ 2 ≤
          ∑ j : Fin p, ((θ (n + 1)).beta j - (θ n).beta j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ((θ (n + 1)).beta j - (θ n).beta j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      have h2 : 0 ≤ ∑ j : Fin p, ((θ (n + 1)).gamma j - (θ n).gamma j) ^ 2 :=
        Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
      linarith
    exact le_trans hle hn
  choose g hg using hgamma
  choose b hb using hbeta
  exact ⟨⟨g, b⟩, hg, hb⟩

/-- If a parameter family concentrates at rate $O(n^{-l})$ with $l > 2$ (Definition 1), then there
exists a sequence of optimal parameters `θ n ∈ S n` (for all large `n`) converging to a finite
limit as $n \to \infty$ (`main.tex:287`). -/
theorem exists_convergent_seq_of_parameterConcentratesWith {p : ℕ}
    {S : ℕ → Set (QAOAParams p)} {l : ℝ}
    (hconc : ParameterConcentratesWith S l) (hl : 2 < l) :
    ∃ (θ : ℕ → QAOAParams p) (θ_inf : QAOAParams p),
      (∀ᶠ n in atTop, θ n ∈ S n) ∧
      (∀ k : Fin p, Tendsto (fun n ↦ (θ n).gamma k) atTop (𝓝 (θ_inf.gamma k))) ∧
      (∀ k : Fin p, Tendsto (fun n ↦ (θ n).beta k) atTop (𝓝 (θ_inf.beta k))) := by
  classical
  rcases hconc with ⟨_, C, hCev⟩
  rcases eventually_atTop.mp hCev with ⟨N, hN⟩
  set M := max N 1
  have hM_ge : ∀ n, M ≤ n → (S n).Nonempty ∧
      ∀ θ ∈ S n, ∃ θ' ∈ S (n + 1), QAOAParams.sqDist θ' θ ≤ C / (n : ℝ) ^ l :=
    fun n hn ↦ hN n (le_trans (le_max_left N 1) hn)
  have hC0 : 0 ≤ C := by
    rcases (hM_ge M le_rfl).1 with ⟨θ₀, hθ₀⟩
    rcases (hM_ge M le_rfl).2 θ₀ hθ₀ with ⟨θ₁, _, hdist⟩
    have hM_pos : (0 : ℝ) < (M : ℝ) ^ l := by
      have : (1 : ℕ) ≤ M := le_max_right N 1
      positivity
    have h0 : 0 ≤ C / (M : ℝ) ^ l := le_trans (QAOAParams.sqDist_nonneg _ _) hdist
    exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  -- Build a chaining sequence starting at `M`.
  let base : QAOAParams p := (hM_ge M le_rfl).1.some
  let hrec : ∀ k : ℕ, { θ : QAOAParams p // θ ∈ S (M + k) } := fun k ↦
    Nat.rec ⟨base, (hM_ge M le_rfl).1.some_mem⟩
      (fun m prev ↦
        have hstep := (hM_ge (M + m) (Nat.le_add_right M m)).2 prev.1 prev.2
        ⟨hstep.choose, hstep.choose_spec.1⟩) k
  let θ : ℕ → QAOAParams p := fun n ↦ if h : M ≤ n then (hrec (n - M)).1 else base
  have hmem : ∀ᶠ n in atTop, θ n ∈ S n := by
    filter_upwards [eventually_ge_atTop M] with n hn
    simp only [θ, hn, ↓reduceDIte]
    have hadd : M + (n - M) = n := Nat.add_sub_cancel' hn
    simpa [hadd] using (hrec (n - M)).2
  have hstep : ∀ᶠ n in atTop, QAOAParams.sqDist (θ (n + 1)) (θ n) ≤ C / (n : ℝ) ^ l := by
    filter_upwards [eventually_ge_atTop M] with n hn
    have hn' : M ≤ n + 1 := by omega
    simp only [θ, hn, hn', ↓reduceDIte]
    have hsub : n + 1 - M = (n - M) + 1 := by omega
    rw [hsub]
    have hadd : M + (n - M) = n := Nat.add_sub_cancel' hn
    have hspec := ((hM_ge (M + (n - M)) (Nat.le_add_right M (n - M))).2
      (hrec (n - M)).1 (hrec (n - M)).2).choose_spec.2
    simpa [hrec, hadd] using hspec
  rcases exists_limit_of_sqDist_le hl hC0 hstep with ⟨θ_inf, hg, hb⟩
  exact ⟨θ, θ_inf, hmem, hg, hb⟩

/-- Corollary of `parameterConcentratesWith_one` and
`exists_convergent_seq_of_parameterConcentratesWith`:
for depth $p = 1$, there exists a sequence of optimal parameters converging as $n \to \infty$
(`main.tex:287`). -/
theorem exists_convergent_optimal_one (t : (n : ℕ) → (Fin n → Bool)) :
    ∃ (θ : ℕ → QAOAParams 1) (θ_inf : QAOAParams 1),
      (∀ᶠ n in atTop, θ n ∈ optimalParamSet (p := 1) (t n)) ∧
      (∀ k : Fin 1, Tendsto (fun n ↦ (θ n).gamma k) atTop (𝓝 (θ_inf.gamma k))) ∧
      (∀ k : Fin 1, Tendsto (fun n ↦ (θ n).beta k) atTop (𝓝 (θ_inf.beta k))) :=
  exists_convergent_seq_of_parameterConcentratesWith
    (parameterConcentratesWith_one t) (by norm_num)

/-- Corollary of `parameterConcentratesWith_two` and
`exists_convergent_seq_of_parameterConcentratesWith`:
for depth $p = 2$, there exists a sequence of optimal parameters converging as $n \to \infty$
(`main.tex:287`). -/
theorem exists_convergent_optimal_two (t : (n : ℕ) → (Fin n → Bool)) :
    ∃ (θ : ℕ → QAOAParams 2) (θ_inf : QAOAParams 2),
      (∀ᶠ n in atTop, θ n ∈ optimalParamSet (p := 2) (t n)) ∧
      (∀ k : Fin 2, Tendsto (fun n ↦ (θ n).gamma k) atTop (𝓝 (θ_inf.gamma k))) ∧
      (∀ k : Fin 2, Tendsto (fun n ↦ (θ n).beta k) atTop (𝓝 (θ_inf.beta k))) :=
  exists_convergent_seq_of_parameterConcentratesWith
    (parameterConcentratesWith_two t) (by norm_num)

/-! ### Sharpness for $0 < l \le 2$ (`main.tex:290`) -/

private noncomputable def harmonicSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1))

private lemma harmonicSum_succ (n : ℕ) :
    harmonicSum (n + 1) = harmonicSum n + 1 / ((n : ℝ) + 1) := by
  simp [harmonicSum, Finset.sum_range_succ]

private lemma harmonicSum_mono {m n : ℕ} (h : m ≤ n) : harmonicSum m ≤ harmonicSum n := by
  unfold harmonicSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ ↦ by positivity)

private lemma exists_harmonicSum_close (N : ℕ) (hN : 2 ≤ N) (x : ℝ)
    (hx : harmonicSum N ≤ x) :
    ∃ n ≥ N, x ≤ harmonicSum n ∧ harmonicSum n ≤ x + 1 / 2 := by
  classical
  have hinf : ∃ k : ℕ, x ≤ harmonicSum k := by
    have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
    rcases (tendsto_atTop.mp ht x).exists with ⟨k, hk⟩
    exact ⟨k, hk⟩
  let n := Nat.find hinf
  have hn_ge : x ≤ harmonicSum n := Nat.find_spec hinf
  by_cases hle : n ≤ N
  · refine ⟨N, le_rfl, le_trans hn_ge (harmonicSum_mono hle), ?_⟩
    linarith
  · push Not at hle
    have hn1 : 1 ≤ n := by omega
    have hprev : harmonicSum (n - 1) < x := by
      have := Nat.find_min hinf (show n - 1 < n by omega)
      linarith
    have hstep : harmonicSum n = harmonicSum (n - 1) + 1 / ((n - 1 : ℕ) + 1 : ℝ) := by
      have heq : (n - 1) + 1 = n := by omega
      simpa [heq] using harmonicSum_succ (n - 1)
    have hden : (2 : ℝ) ≤ ((n - 1 : ℕ) + 1 : ℝ) := by
      have : 2 ≤ (n - 1) + 1 := by omega
      exact_mod_cast this
    have hinv : 1 / (((n - 1 : ℕ) + 1 : ℝ)) ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) hden
    exact ⟨n, le_of_lt hle, hn_ge, by linarith⟩

/-- Sharpness of the convergence threshold $l > 2$ (`main.tex:290`): for every depth $p \ge 1$ and
every exponent $0 < l \le 2$, there exists a family of in-domain parameter sets concentrating at
rate $O(n^{-l})$ whose sequences do not converge as $n \to \infty$. -/
theorem exists_nonconvergent_of_le_two {p : ℕ} (hp : 1 ≤ p) {l : ℝ}
    (hl0 : 0 < l) (hl2 : l ≤ 2) :
    ∃ S : ℕ → Set (QAOAParams p),
      (∀ n, ∀ θ ∈ S n, θ.InDomain) ∧
      ParameterConcentratesWith S l ∧
      ∀ (φ : ℕ → QAOAParams p), (∀ᶠ n in atTop, φ n ∈ S n) →
        ∀ θ_inf : QAOAParams p,
          ¬ Tendsto (fun n ↦ (φ n).beta ⟨0, by omega⟩) atTop
              (𝓝 (θ_inf.beta ⟨0, by omega⟩)) := by
  let θ : ℕ → QAOAParams p := fun n ↦
    ⟨fun _ ↦ Real.pi, fun _ ↦ Real.pi / 2 + Real.sin (harmonicSum n) / 2⟩
  refine ⟨fun n ↦ {θ n}, ?_, ?_, ?_⟩
  · intro n q hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    refine ⟨fun _ ↦ ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, fun _ ↦ ?_⟩
    have hs1 := Real.neg_one_le_sin (harmonicSum n)
    have hs2 := Real.sin_le_one (harmonicSum n)
    dsimp [θ]
    constructor <;> linarith [Real.pi_gt_three]
  · refine ⟨hl0, (p : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ⟨⟨θ n, Set.mem_singleton _⟩, fun q hq ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hq
    subst hq
    refine ⟨θ (n + 1), Set.mem_singleton _, ?_⟩
    rw [QAOAParams.sqDist_eq_sum]
    have hg0 : ∑ k : Fin p, ((θ (n + 1)).gamma k - (θ n).gamma k) ^ 2 = 0 := by
      simp [θ]
    rw [hg0, add_zero]
    have hdiff : ∀ k : Fin p,
        ((θ (n + 1)).beta k - (θ n).beta k) ^ 2 ≤ 1 / (n : ℝ) ^ l := by
      intro k
      have hsub : (θ (n + 1)).beta k - (θ n).beta k =
          (Real.sin (harmonicSum (n + 1)) - Real.sin (harmonicSum n)) / 2 := by
        simp [θ]; ring
      rw [hsub]
      have habs : |Real.sin (harmonicSum (n + 1)) - Real.sin (harmonicSum n)| ≤
          1 / ((n : ℝ) + 1) := by
        calc |Real.sin (harmonicSum (n + 1)) - Real.sin (harmonicSum n)|
            ≤ |harmonicSum (n + 1) - harmonicSum n| := Real.abs_sin_sub_sin_le _ _
          _ = |1 / ((n : ℝ) + 1)| := by rw [harmonicSum_succ]; ring_nf
          _ = 1 / ((n : ℝ) + 1) := abs_of_pos (by positivity)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsq : ((Real.sin (harmonicSum (n + 1)) - Real.sin (harmonicSum n)) / 2) ^ 2 ≤
          1 / (n : ℝ) ^ (2 : ℝ) := by
        rw [div_pow, ← sq_abs]
        calc |Real.sin (harmonicSum (n + 1)) - Real.sin (harmonicSum n)| ^ 2 / 2 ^ 2
            ≤ (1 / ((n : ℝ) + 1)) ^ 2 / 2 ^ 2 := by gcongr
          _ ≤ (1 / (n : ℝ)) ^ 2 := by
              have hle : (1 / ((n : ℝ) + 1)) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by gcongr; linarith
              linarith [show (0 : ℝ) ≤ (1 / ((n : ℝ) + 1)) ^ 2 by positivity]
          _ = 1 / (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
      have hrpow : (n : ℝ) ^ l ≤ (n : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1_ge hl2
      exact le_trans hsq (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos l) hrpow)
    calc ∑ k : Fin p, ((θ (n + 1)).beta k - (θ n).beta k) ^ 2
        ≤ ∑ _k : Fin p, (1 / (n : ℝ) ^ l) := Finset.sum_le_sum (fun k _ ↦ hdiff k)
      _ = (p : ℝ) / (n : ℝ) ^ l := by simp [div_eq_mul_inv]
  · intro φ hφ θ_inf htend
    rcases eventually_atTop.mp hφ with ⟨N₁, hN₁⟩
    have hc := Metric.tendsto_atTop.mp htend (1 / 4) (by norm_num)
    rcases hc with ⟨N₂, hN₂⟩
    let N := max (max N₁ N₂) 2
    have hN2 : 2 ≤ N := le_max_right _ _
    have hN_N1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hN_N2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    -- Pick integer `m` large enough that `2mπ + π/2 ≥ harmonicSum N`.
    obtain ⟨m, hm⟩ := exists_nat_gt (harmonicSum N / (2 * Real.pi))
    have hx1 : harmonicSum N ≤ 2 * (m : ℝ) * Real.pi + Real.pi / 2 := by
      have h1 : harmonicSum N < (m : ℝ) * (2 * Real.pi) :=
        (div_lt_iff₀ (by positivity)).mp hm
      linarith [Real.pi_pos]
    have hx2 : harmonicSum N ≤ 2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2 := by
      linarith [Real.pi_pos]
    rcases exists_harmonicSum_close N hN2 (2 * (m : ℝ) * Real.pi + Real.pi / 2) hx1 with
      ⟨n₁, hn₁N, hn₁_lo, hn₁_hi⟩
    rcases exists_harmonicSum_close N hN2 (2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2) hx2 with
      ⟨n₂, hn₂N, hn₂_lo, hn₂_hi⟩
    have hφ1 : (φ n₁).beta ⟨0, by omega⟩ = Real.pi / 2 + Real.sin (harmonicSum n₁) / 2 := by
      have := hN₁ n₁ (le_trans hN_N1 hn₁N)
      rw [Set.mem_singleton_iff] at this
      rw [this]
    have hφ2 : (φ n₂).beta ⟨0, by omega⟩ = Real.pi / 2 + Real.sin (harmonicSum n₂) / 2 := by
      have := hN₁ n₂ (le_trans hN_N1 hn₂N)
      rw [Set.mem_singleton_iff] at this
      rw [this]
    have hsin1 : 7 / 8 ≤ Real.sin (harmonicSum n₁) := by
      set δ := harmonicSum n₁ - (2 * (m : ℝ) * Real.pi + Real.pi / 2)
      have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
      have hδ1 : δ ≤ 1 / 2 := by dsimp [δ]; linarith
      have hsin_eq : Real.sin (harmonicSum n₁) = Real.cos δ := by
        have hrew : harmonicSum n₁ = δ + Real.pi / 2 + (m : ℤ) * (2 * Real.pi) := by
          push_cast; dsimp [δ]; ring
        rw [hrew, Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two]
      rw [hsin_eq]
      have hcos := Real.one_sub_sq_div_two_le_cos (x := δ)
      nlinarith
    have hsin2 : Real.sin (harmonicSum n₂) ≤ -(7 / 8) := by
      set δ := harmonicSum n₂ - (2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2)
      have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
      have hδ1 : δ ≤ 1 / 2 := by dsimp [δ]; linarith
      have hsin_eq : Real.sin (harmonicSum n₂) = -Real.cos δ := by
        have hrew : harmonicSum n₂ = (δ + Real.pi / 2) + Real.pi + (m : ℤ) * (2 * Real.pi) := by
          push_cast; dsimp [δ]; ring
        rw [hrew, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_add_pi_div_two]
      rw [hsin_eq]
      have hcos := Real.one_sub_sq_div_two_le_cos (x := δ)
      nlinarith
    have hd1 := hN₂ n₁ (le_trans hN_N2 hn₁N)
    have hd2 := hN₂ n₂ (le_trans hN_N2 hn₂N)
    rw [Real.dist_eq, hφ1] at hd1
    rw [Real.dist_eq, hφ2] at hd2
    have h1 := (abs_lt.mp hd1).2
    have h2 := (abs_lt.mp hd2).1
    linarith

/-! ### Exact non-degenerate small-$n$ witnesses for $p = 1$ -/

/-- Exact $n = 1$, $p = 1$ global maximizer: `θ = (π/2, π/4)` lies in `InDomain`, achieves unit
overlap `qaoaOverlap t θ = 1`, satisfies `IsOptimalParams t θ`, and satisfies `\eqref{beta_eq}`
with `γ = π - 2β` (while `cos γ = 0`, explaining why the tangent form `\eqref{d_gamma}` requires
$n \ge 2$). -/
theorem isOptimalParams_one_n1 (t : Fin 1 → Bool) :
    IsOptimalParams t (QAOAParams.ofOne (Real.pi / 2) (Real.pi / 4)) ∧
    qaoaOverlap t (QAOAParams.ofOne (Real.pi / 2) (Real.pi / 4)) = 1 := by
  have hval : qaoaOverlap t (QAOAParams.ofOne (Real.pi / 2) (Real.pi / 4)) = 1 := by
    rw [qaoaOverlap_ofOne, F1_one]
    have h2b : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2b, Real.sin_pi_div_two]
    norm_num
  refine ⟨?_, hval⟩
  rw [isOptimalParams_iff_max_overlap]
  refine ⟨⟨fun k ↦ by fin_cases k; simp only [QAOAParams.ofOne_gamma]; constructor <;>
        linarith [Real.pi_pos],
      fun k ↦ by fin_cases k; simp only [QAOAParams.ofOne_beta]; constructor <;>
        linarith [Real.pi_pos]⟩, fun θ' _ ↦ ?_⟩
  rw [hval]
  have hθ' : θ' = QAOAParams.ofOne (θ'.gamma 0) (θ'.beta 0) := by
    ext k <;> fin_cases k <;> simp
  rw [hθ', qaoaOverlap_ofOne, F1_one]
  nlinarith [Real.sin_le_one (2 * θ'.beta 0), Real.neg_one_le_sin (2 * θ'.beta 0),
    Real.sin_le_one (θ'.gamma 0), Real.neg_one_le_sin (θ'.gamma 0)]

/-- At $n = 1$, the exact global maximizer `(π/2, π/4)` makes all three denominators in the
tangent stationarity forms `\eqref{d_gamma}` and `\eqref{d_beta}` (`main.tex:141-146`) vanish
simultaneously (`cos γ = 0`, `cos(nβ) - cos^n β = 0`, and
`2 cos^n β sin β - sin((n+1)β) = 0`), witnessing sharpness of the $n \ge 2$ condition in
`tan_gamma_eq_of_isOptimal_one` and `tan_half_gamma_eq_of_isOptimal_one`. -/
theorem denominators_vanish_one_n1 (t : Fin 1 → Bool) :
    let γ : ℝ := Real.pi / 2
    let β : ℝ := Real.pi / 4
    IsOptimalParams t (QAOAParams.ofOne γ β) ∧
      Real.cos γ = 0 ∧
      Real.cos (((1 : ℕ) : ℝ) * β) - Real.cos β ^ (1 : ℕ) = 0 ∧
      2 * Real.cos β ^ (1 : ℕ) * Real.sin β - Real.sin ((((1 : ℕ) : ℝ) + 1) * β) = 0 := by
  refine ⟨(isOptimalParams_one_n1 t).1, Real.cos_pi_div_two, by simp, ?_⟩
  have h1 : ((((1 : ℕ) : ℝ) + 1) * (Real.pi / 4)) = Real.pi / 2 := by norm_num; ring
  rw [pow_one, h1, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_pi_div_two]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Exact $n = 2$, $p = 1$ global maximizer: with `β₀ = arccos √(2/3)` and `γ₀ = π - 2β₀`,
`θ = (γ₀, β₀)` is an interior optimal parameter vector achieving exact global maximum overlap
`25 / 36` for every 2-qubit target state `t : Fin 2 → Bool`, and satisfies `\eqref{beta_eq}`,
`\eqref{d_gamma}`, and `\eqref{d_beta}`. -/
theorem isOptimalParams_one_n2 (t : Fin 2 → Bool) :
    let β₀ : ℝ := Real.arccos (Real.sqrt (2 / 3))
    let γ₀ : ℝ := Real.pi - 2 * β₀
    IsOptimalParams t (QAOAParams.ofOne γ₀ β₀) ∧
    qaoaOverlap t (QAOAParams.ofOne γ₀ β₀) = 25 / 36 := by
  intro β₀ γ₀
  have hsq23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt_one : Real.sqrt (2 / 3) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcos : Real.cos β₀ = Real.sqrt (2 / 3) :=
    Real.cos_arccos (by linarith) hsqrt_lt_one.le
  have hcos_sq : Real.cos β₀ ^ 2 = 2 / 3 := by rw [hcos, hsq23]
  have hβ₀_pos : 0 < β₀ := by
    have hlt := Real.arccos_lt_arccos (by linarith) hsqrt_lt_one le_rfl
    rw [Real.arccos_one] at hlt
    exact hlt
  have hβ₀_lt_half : β₀ < Real.pi / 2 := by
    have hlt := Real.arccos_lt_arccos (by norm_num) hsqrt_pos hsqrt_lt_one.le
    rw [Real.arccos_zero] at hlt
    exact hlt
  have hcos2b : Real.cos (2 * β₀) = 1 / 3 := by
    rw [Real.cos_two_mul, hcos_sq]; ring
  have hcos_g : Real.cos γ₀ = -(1 / 3) := by
    dsimp [γ₀]; rw [Real.cos_pi_sub, hcos2b]
  have hcos_g_sub : Real.cos (γ₀ - 2 * β₀) = 7 / 9 := by
    have heq : γ₀ - 2 * β₀ = Real.pi - 2 * (2 * β₀) := by dsimp [γ₀]; ring
    rw [heq, Real.cos_pi_sub, Real.cos_two_mul, hcos2b]; ring
  have hval : qaoaOverlap t (QAOAParams.ofOne γ₀ β₀) = 25 / 36 := by
    rw [qaoaOverlap_ofOne, F1_eq]
    have hcos4 : Real.cos β₀ ^ (2 * 2) = (Real.cos β₀ ^ 2) ^ 2 := by ring
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl, hcos4, hcos_sq, hcos_g, hcos_g_sub, hcos2b]
    norm_num
  refine ⟨?_, hval⟩
  rw [isOptimalParams_iff_max_overlap]
  refine ⟨⟨fun k ↦ by fin_cases k; simp only [QAOAParams.ofOne_gamma]; constructor <;>
        linarith [Real.pi_pos],
      fun k ↦ by fin_cases k; simp only [QAOAParams.ofOne_beta]; constructor <;>
        linarith [Real.pi_pos]⟩, fun θ' _ ↦ ?_⟩
  rw [hval]
  have hθ' : θ' = QAOAParams.ofOne (θ'.gamma 0) (θ'.beta 0) := by
    ext k <;> fin_cases k <;> simp
  rw [hθ', qaoaOverlap_ofOne]
  -- Algebraic upper bound `F1 2 γ β ≤ 25 / 36` for all `(γ, β) ∈ ℝ²`.
  set γ := θ'.gamma 0
  set β := θ'.beta 0
  set c := Real.cos β ^ 2
  have hc0 : 0 ≤ c := sq_nonneg _
  have hc1 : c ≤ 1 := by
    have := Real.cos_sq_le_one β
    simpa [c] using this
  have hF_norm : F1 2 γ β = (1 / 4 : ℝ) *
      ‖Complex.exp (-Complex.I * (2 * (β : ℂ))) +
        (c : ℂ) * (Complex.exp (-Complex.I * (γ : ℂ)) - 1)‖ ^ 2 := by
    have hamp := qaoaOverlap_ofOne (t := t) γ β
    rw [← hamp, qaoaOverlap_eq_norm_sq, qaoaAmplitude_ofOne, g1_eq]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    have hpow : ((Real.cos β : ℂ) ^ (2 : ℕ)) = (c : ℂ) := by
      dsimp [c]; push_cast; rfl
    have hexp : -Complex.I * ((2 : ℕ) : ℂ) * (β : ℂ) = -Complex.I * (2 * (β : ℂ)) := by
      push_cast; ring
    rw [hpow, hexp]
    norm_num
  rw [hF_norm]
  set z₁ : ℂ := Complex.exp (-Complex.I * (2 * (β : ℂ))) - (c : ℂ)
  set z₂ : ℂ := (c : ℂ) * Complex.exp (-Complex.I * (γ : ℂ))
  have hsum_eq : Complex.exp (-Complex.I * (2 * (β : ℂ))) +
      (c : ℂ) * (Complex.exp (-Complex.I * (γ : ℂ)) - 1) = z₁ + z₂ := by
    dsimp [z₁, z₂]; ring
  rw [hsum_eq]
  have hz₂ : ‖z₂‖ = c := by
    dsimp [z₂]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
    have hexp : ‖Complex.exp (-Complex.I * (γ : ℂ))‖ = 1 := by
      have : -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  have hz₁_sq : ‖z₁‖ ^ 2 = 1 + 2 * c - 3 * c ^ 2 := by
    dsimp [z₁]
    have hre : (Complex.exp (-Complex.I * (2 * (β : ℂ))) - (c : ℂ)).re =
        Real.cos (2 * β) - c := by
      have : -Complex.I * (2 * (β : ℂ)) = ((-(2 * β) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.sub_re, this, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.ofReal_re]
    have him : (Complex.exp (-Complex.I * (2 * (β : ℂ))) - (c : ℂ)).im =
        -Real.sin (2 * β) := by
      have : -Complex.I * (2 * (β : ℂ)) = ((-(2 * β) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.sub_im, this, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.ofReal_im,
        sub_zero]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have htrig : Real.cos (2 * β) ^ 2 + Real.sin (2 * β) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hcos2 : Real.cos (2 * β) = 2 * c - 1 := by
      dsimp [c]; exact Real.cos_two_mul β
    nlinarith
  have hz₁_le : ‖z₁‖ ≤ 5 / 3 - c := by
    have hsq : ‖z₁‖ ^ 2 ≤ (5 / 3 - c) ^ 2 := by
      rw [hz₁_sq]
      nlinarith [sq_nonneg (c - 2 / 3)]
    nlinarith [norm_nonneg z₁, sq_nonneg (‖z₁‖ - (5 / 3 - c))]
  have htri : ‖z₁ + z₂‖ ≤ 5 / 3 := by
    calc ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le z₁ z₂
      _ = ‖z₁‖ + c := by rw [hz₂]
      _ ≤ 5 / 3 := by linarith
  have hsq : ‖z₁ + z₂‖ ^ 2 ≤ (5 / 3) ^ 2 := by gcongr
  nlinarith

end Papers.arxiv_2103_11976

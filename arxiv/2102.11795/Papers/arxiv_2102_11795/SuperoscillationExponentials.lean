module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schr\"odinger evolution of superoscillations
   and supershifts", arXiv:2102.11795, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Supershifts, Superoscillations, and Complex Exponential Convergence

This module formalizes Definition 4.1 (`defi_Supershift`), Example 4.3
(`bsp_varphi_exponentials`), and Remark 4.4 (`superbem`) of Aharonov, Behrndt, Colombo, and
Schlosser (`arXiv:2102.11795`), Section 4 (`CONTSUPS`):

* `supershiftApprox`: The finite linear combination
  $\Phi_n(s) = \sum_{l=0}^n C_l(n) \varphi_{\kappa_l(n)}(s)$.
* `AdmitsSupershift`: Definition 4.1 (`defi_Supershift`), asserting $\mathcal{U} \subsetneqq
  \mathcal{O}$, $\kappa_l(n) \in \mathcal{U}$, and uniform convergence $\Phi_n \to \varphi_\kappa$
  on compact subsets of a metric space $X$ for some $\kappa \in \mathcal{O} \setminus \mathcal{U}$.
* `superoscCoeff` and `superoscFreq`: The canonical superoscillatory coefficients
  $C_l(n) = \binom{n}{l} \bigl(\frac{1+\kappa}{2}\bigr)^{n-l} \bigl(\frac{1-\kappa}{2}\bigr)^l$
  and frequencies $\kappa_l(n) = 1 - \frac{2l}{n} \in [-1, 1]$.
* `superoscExponential_sum_eq_pow`: The binomial identity
  $\sum_{l=0}^n C_l(n) e^{i \kappa_l(n) z} =
  \bigl(\frac{1+\kappa}{2} e^{i z / n} + \frac{1-\kappa}{2} e^{-i z / n}\bigr)^n$.
* `superoscExponential_tendsto_weightedSup`: Equation (`Eq_Superoscillations_convergence`),
  showing $\lim_{n \to \infty} \sup_{z \in \mathbb{C}} |\Phi_n(z) - e^{i \kappa z}| e^{-C|z|} = 0$
  for a constant $C \ge 0$, and deducing `AdmitsSupershift` for every
  $\kappa \in \mathbb{C} \setminus [-1, 1]$.
* `IsSuperoscillating` and `IsSuperoscillating.admitsSupershift`: Remark 4.4 (`superbem`),
  embedding superoscillatory generalized Fourier sequences into `AdmitsSupershift`.

## Source correspondence

* `defi_Supershift` (`main.tex:711-726`): `supershiftApprox`, `AdmitsSupershift`.
* `bsp_varphi_exponentials` (`main.tex:738-761`): `superoscCoeff`, `superoscFreq`,
  `superoscExponential_sum_eq_pow`, `superoscExponential_tendsto_weightedSup`,
  `superoscExponential_admitsSupershift`.
* `superbem` (`main.tex:765-784`): `maxOscillationFreq`, `IsSuperoscillating`,
  `IsSuperoscillating.admitsSupershift`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter Set Topology

/-- The $n$-th supershift approximation
$$\Phi_n(s) = \sum_{l=0}^n C_l(n)\,\varphi_{\kappa_l(n)}(s)$$
associated to a parameterized family $\varphi : \mathbb{C} \to X \to \mathbb{C}$, coefficients
$C_l(n) \in \mathbb{C}$, and nodes $\kappa_l(n) \in \mathbb{C}$. -/
@[expose] def supershiftApprox {X : Type*} (φ : ℂ → X → ℂ) (C : ℕ → ℕ → ℂ)
    (κ_seq : ℕ → ℕ → ℂ) (n : ℕ) (s : X) : ℂ :=
  ∑ l ∈ Finset.range (n + 1), C n l * φ (κ_seq n l) s

/-- Defining equation for `supershiftApprox`. -/
theorem supershiftApprox_def {X : Type*} (φ : ℂ → X → ℂ) (C : ℕ → ℕ → ℂ)
    (κ_seq : ℕ → ℕ → ℂ) :
    supershiftApprox φ C κ_seq =
      fun n s => ∑ l ∈ Finset.range (n + 1), C n l * φ (κ_seq n l) s :=
  rfl

/-- Evaluation of `supershiftApprox` at `(n, s)`. -/
@[simp]
theorem supershiftApprox_apply {X : Type*} (φ : ℂ → X → ℂ) (C : ℕ → ℕ → ℂ)
    (κ_seq : ℕ → ℕ → ℂ) (n : ℕ) (s : X) :
    supershiftApprox φ C κ_seq n s =
      ∑ l ∈ Finset.range (n + 1), C n l * φ (κ_seq n l) s :=
  rfl

/-- **Definition 4.1** (`defi_Supershift`, `main.tex:711-726`):
A sequence of functions $\Phi_n(s) = \sum_{l=0}^n C_l(n) \varphi_{\kappa_l(n)}(s)$ on a metric
space $X$ with $\mathcal{U} \subsetneqq \mathcal{O} \subseteq \mathbb{C}$ and
$\kappa_l(n) \in \mathcal{U}$ *admits a supershift* if there exists
$\kappa \in \mathcal{O} \setminus \mathcal{U}$ such that $\Phi_n \to \varphi_\kappa$ uniformly on
every compact subset $K \subseteq X$. -/
def AdmitsSupershift (X : Type*) [MetricSpace X] (O U : Set ℂ)
    (φ : ℂ → X → ℂ) (C : ℕ → ℕ → ℂ) (κ_seq : ℕ → ℕ → ℂ) : Prop :=
  U ⊂ O ∧
  (∀ n l, l ≤ n → κ_seq n l ∈ U) ∧
  ∃ κ ∈ O \ U, ∀ K : Set X, IsCompact K →
    TendstoUniformlyOn (supershiftApprox φ C κ_seq) (φ κ) atTop K

/-- Defining equivalence for `AdmitsSupershift`. -/
theorem admitsSupershift_iff (X : Type*) [MetricSpace X] (O U : Set ℂ)
    (φ : ℂ → X → ℂ) (C : ℕ → ℕ → ℂ) (κ_seq : ℕ → ℕ → ℂ) :
    AdmitsSupershift X O U φ C κ_seq ↔
      U ⊂ O ∧
      (∀ n l, l ≤ n → κ_seq n l ∈ U) ∧
      ∃ κ ∈ O \ U, ∀ K : Set X, IsCompact K →
        TendstoUniformlyOn (supershiftApprox φ C κ_seq) (φ κ) atTop K :=
  Iff.rfl

/-- **Equation (4.4a)** (`Eq_Coefficients`, `main.tex:745`):
The canonical superoscillation coefficients
$$C_l(n) = \binom{n}{l} \left(\frac{1 + \kappa}{2}\right)^{n-l}
  \left(\frac{1 - \kappa}{2}\right)^l.$$ -/
@[expose] noncomputable def superoscCoeff (κ : ℂ) (n l : ℕ) : ℂ :=
  (Nat.choose n l : ℂ) * ((1 + κ) / 2) ^ (n - l) * ((1 - κ) / 2) ^ l

/-- Defining equation for `superoscCoeff`. -/
theorem superoscCoeff_def (κ : ℂ) (n l : ℕ) :
    superoscCoeff κ n l =
      (Nat.choose n l : ℂ) * ((1 + κ) / 2) ^ (n - l) * ((1 - κ) / 2) ^ l :=
  rfl

/-- **Equation (4.4b)** (`Eq_Coefficients`, `main.tex:746`):
The canonical superoscillation frequencies $\kappa_l(n) = 1 - \frac{2l}{n} \in [-1, 1]$. -/
@[expose] noncomputable def superoscFreq (n l : ℕ) : ℝ :=
  1 - 2 * (l : ℝ) / (n : ℝ)

/-- Defining equation for `superoscFreq`. -/
theorem superoscFreq_def (n l : ℕ) :
    superoscFreq n l = 1 - 2 * (l : ℝ) / (n : ℝ) :=
  rfl

/-- For every $n \in \mathbb{N}$ and $0 \le l \le n$, the frequency $\kappa_l(n) = 1 - 2l/n$ lies
in $[-1, 1]$. -/
theorem superoscFreq_mem_Icc {n l : ℕ} (hl : l ≤ n) :
    superoscFreq n l ∈ Icc (-1 : ℝ) 1 := by
  rw [superoscFreq_def, mem_Icc]
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hl_le : (l : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hl
    have hdiv_nonneg : 0 ≤ 2 * (l : ℝ) / (n : ℝ) := by positivity
    have hdiv_le : 2 * (l : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn_pos]
      linarith
    exact ⟨by linarith, by linarith⟩

/-- **Example 4.3** (`bsp_varphi_exponentials`, binomial representation):
For $n \ge 1$ and $\kappa, z \in \mathbb{C}$,
$$\sum_{l=0}^n C_l(n) e^{i \kappa_l(n) z} =
  \left(\frac{1 + \kappa}{2} e^{i z / n} + \frac{1 - \kappa}{2} e^{-i z / n}\right)^n.$$ -/
theorem superoscExponential_sum_eq_pow (κ z : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    supershiftApprox (fun ω w => Complex.exp (Complex.I * ω * w))
      (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n z =
    (((1 + κ) / 2) * Complex.exp (Complex.I * z / (n : ℂ)) +
      ((1 - κ) / 2) * Complex.exp (-Complex.I * z / (n : ℂ))) ^ n := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a : ℂ := ((1 - κ) / 2) * Complex.exp (-Complex.I * z / (n : ℂ))
  let b : ℂ := ((1 + κ) / 2) * Complex.exp (Complex.I * z / (n : ℂ))
  have hbinom := add_pow a b n
  rw [add_comm] at hbinom
  rw [supershiftApprox_apply, hbinom]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hsub_cast : ((n - l : ℕ) : ℂ) = (n : ℂ) - (l : ℂ) := Nat.cast_sub hln
  have hexp_split :
      Complex.exp (Complex.I * (superoscFreq n l : ℂ) * z) =
        Complex.exp (Complex.I * z / (n : ℂ)) ^ (n - l) *
          Complex.exp (-Complex.I * z / (n : ℂ)) ^ l := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [superoscFreq_def]
    push_cast
    rw [hsub_cast]
    field_simp [hn_ne]
    ring
  rw [superoscCoeff_def, hexp_split]
  dsimp only [a, b]
  rw [mul_pow, mul_pow]
  ring

private lemma norm_pow_sub_pow_le (a b : ℂ) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * max ‖a‖ ‖b‖ ^ (n - 1) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by ring
    have hM_nn : 0 ≤ max ‖a‖ ‖b‖ := le_trans (norm_nonneg a) (le_max_left _ _)
    have ha_le : ‖a‖ ≤ max ‖a‖ ‖b‖ := le_max_left _ _
    have hb_le : ‖b‖ ≤ max ‖a‖ ‖b‖ := le_max_right _ _
    calc
      ‖a ^ (m + 1) - b ^ (m + 1)‖
        ≤ ‖(a - b) * a ^ m‖ + ‖b * (a ^ m - b ^ m)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = ‖a - b‖ * ‖a‖ ^ m + ‖b‖ * ‖a ^ m - b ^ m‖ := by
          rw [norm_mul, norm_pow, norm_mul]
      _ ≤ ‖a - b‖ * max ‖a‖ ‖b‖ ^ m +
            max ‖a‖ ‖b‖ * ((m : ℝ) * max ‖a‖ ‖b‖ ^ (m - 1) * ‖a - b‖) := by
          gcongr
      _ = ((m + 1 : ℕ) : ℝ) * max ‖a‖ ‖b‖ ^ m * ‖a - b‖ := by
          rcases m with _ | k
          · simp
          · have hpow : max ‖a‖ ‖b‖ * max ‖a‖ ‖b‖ ^ k = max ‖a‖ ‖b‖ ^ (k + 1) := by
              rw [pow_succ']
            push_cast
            calc
              ‖a - b‖ * max ‖a‖ ‖b‖ ^ (k + 1) +
                  max ‖a‖ ‖b‖ * ((k + 1 : ℝ) * max ‖a‖ ‖b‖ ^ k * ‖a - b‖)
                = ‖a - b‖ * max ‖a‖ ‖b‖ ^ (k + 1) +
                    (k + 1 : ℝ) * (max ‖a‖ ‖b‖ * max ‖a‖ ‖b‖ ^ k) * ‖a - b‖ := by ring
              _ = ‖a - b‖ * max ‖a‖ ‖b‖ ^ (k + 1) +
                    (k + 1 : ℝ) * max ‖a‖ ‖b‖ ^ (k + 1) * ‖a - b‖ := by rw [hpow]
              _ = ((k : ℝ) + 1 + 1) * max ‖a‖ ‖b‖ ^ (k + 1) * ‖a - b‖ := by ring

private lemma norm_cexp_le_exp_norm (u : ℂ) : ‖Complex.exp u‖ ≤ Real.exp ‖u‖ := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (Complex.re_le_norm u)

private lemma norm_cexp_sub_one_le_mul_exp (u : ℂ) :
    ‖Complex.exp u - 1‖ ≤ ‖u‖ * Real.exp ‖u‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp u 1

private lemma norm_cexp_sub_one_sub_id_le_sq_mul_exp (u : ℂ) :
    ‖Complex.exp u - 1 - u‖ ≤ ‖u‖ ^ 2 * Real.exp ‖u‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp u 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [sub_sub] using h

private lemma sq_mul_exp_neg_le_four {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 * Real.exp (-r) ≤ 4 := by
  have h1 : r / 2 + 1 ≤ Real.exp (r / 2) := Real.add_one_le_exp (r / 2)
  have h2 : r ≤ 2 * Real.exp (r / 2) := by linarith
  have hsq : r ^ 2 ≤ 4 * Real.exp r := by
    calc
      r ^ 2 ≤ (2 * Real.exp (r / 2)) ^ 2 := by nlinarith
      _ = 4 * (Real.exp (r / 2) * Real.exp (r / 2)) := by ring
      _ = 4 * Real.exp (r / 2 + r / 2) := by rw [← Real.exp_add]
      _ = 4 * Real.exp r := by ring_nf
  calc
    r ^ 2 * Real.exp (-r) ≤ (4 * Real.exp r) * Real.exp (-r) := by gcongr
    _ = 4 * (Real.exp r * Real.exp (-r)) := by ring
    _ = 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma superoscStep_norm_le (κ z : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖((1 + κ) / 2) * Complex.exp (Complex.I * z / (n : ℂ)) +
      ((1 - κ) / 2) * Complex.exp (-Complex.I * z / (n : ℂ))‖ ≤
    Real.exp (6 * (‖κ‖ + 1) * ‖z‖ / (n : ℝ)) := by
  set K : ℝ := ‖κ‖ + 1
  set w : ℂ := ((1 + κ) / 2) * Complex.exp (Complex.I * z / (n : ℂ)) +
    ((1 - κ) / 2) * Complex.exp (-Complex.I * z / (n : ℂ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_ge : 1 ≤ K := by dsimp only [K]; linarith [norm_nonneg κ]
  have hK_pos : 0 < K := by linarith
  have hc1 : ‖(1 + κ) / 2‖ ≤ K := by
    rw [norm_div, Complex.norm_ofNat]
    have htri : ‖(1 : ℂ) + κ‖ ≤ 1 + ‖κ‖ := by simpa using norm_add_le (1 : ℂ) κ
    dsimp only [K]; linarith
  have hc2 : ‖(1 - κ) / 2‖ ≤ K := by
    rw [norm_div, Complex.norm_ofNat]
    have htri : ‖(1 : ℂ) - κ‖ ≤ 1 + ‖κ‖ := by simpa using norm_sub_le (1 : ℂ) κ
    dsimp only [K]; linarith
  have hu1 : ‖Complex.I * z / (n : ℂ)‖ = ‖z‖ / (n : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
  have hu2 : ‖-Complex.I * z / (n : ℂ)‖ = ‖z‖ / (n : ℝ) := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_natCast]
  by_cases hzn : ‖z‖ / (n : ℝ) ≤ 1
  · have hw1 : w - 1 =
        ((1 + κ) / 2) * (Complex.exp (Complex.I * z / (n : ℂ)) - 1) +
        ((1 - κ) / 2) * (Complex.exp (-Complex.I * z / (n : ℂ)) - 1) := by
      dsimp only [w]; ring
    have hexp_le : Real.exp (‖z‖ / (n : ℝ)) ≤ 3 := by
      have h1 : Real.exp (‖z‖ / (n : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hzn
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact h1.trans h2
    have hd1 : ‖Complex.exp (Complex.I * z / (n : ℂ)) - 1‖ ≤ 3 * (‖z‖ / (n : ℝ)) := by
      calc
        ‖Complex.exp (Complex.I * z / (n : ℂ)) - 1‖
          ≤ ‖Complex.I * z / (n : ℂ)‖ * Real.exp ‖Complex.I * z / (n : ℂ)‖ :=
            norm_cexp_sub_one_le_mul_exp _
        _ = (‖z‖ / (n : ℝ)) * Real.exp (‖z‖ / (n : ℝ)) := by rw [hu1]
        _ ≤ (‖z‖ / (n : ℝ)) * 3 := by gcongr
        _ = 3 * (‖z‖ / (n : ℝ)) := by ring
    have hd2 : ‖Complex.exp (-Complex.I * z / (n : ℂ)) - 1‖ ≤ 3 * (‖z‖ / (n : ℝ)) := by
      calc
        ‖Complex.exp (-Complex.I * z / (n : ℂ)) - 1‖
          ≤ ‖-Complex.I * z / (n : ℂ)‖ * Real.exp ‖-Complex.I * z / (n : ℂ)‖ :=
            norm_cexp_sub_one_le_mul_exp _
        _ = (‖z‖ / (n : ℝ)) * Real.exp (‖z‖ / (n : ℝ)) := by rw [hu2]
        _ ≤ (‖z‖ / (n : ℝ)) * 3 := by gcongr
        _ = 3 * (‖z‖ / (n : ℝ)) := by ring
    have hdiff_le : ‖w - 1‖ ≤ 6 * K * ‖z‖ / (n : ℝ) := by
      calc
        ‖w - 1‖ ≤ ‖((1 + κ) / 2) * (Complex.exp (Complex.I * z / (n : ℂ)) - 1)‖ +
            ‖((1 - κ) / 2) * (Complex.exp (-Complex.I * z / (n : ℂ)) - 1)‖ := by
          rw [hw1]; exact norm_add_le _ _
        _ = ‖(1 + κ) / 2‖ * ‖Complex.exp (Complex.I * z / (n : ℂ)) - 1‖ +
            ‖(1 - κ) / 2‖ * ‖Complex.exp (-Complex.I * z / (n : ℂ)) - 1‖ := by
          rw [norm_mul, norm_mul]
        _ ≤ K * (3 * (‖z‖ / (n : ℝ))) + K * (3 * (‖z‖ / (n : ℝ))) := by gcongr
        _ = 6 * K * ‖z‖ / (n : ℝ) := by ring
    calc
      ‖w‖ = ‖(1 : ℂ) + (w - 1)‖ := by congr 1; ring
      _ ≤ ‖(1 : ℂ)‖ + ‖w - 1‖ := norm_add_le (1 : ℂ) (w - 1)
      _ ≤ 6 * K * ‖z‖ / (n : ℝ) + 1 := by simp only [norm_one]; linarith
      _ ≤ Real.exp (6 * K * ‖z‖ / (n : ℝ)) := Real.add_one_le_exp (6 * K * ‖z‖ / (n : ℝ))
  · push Not at hzn
    have h2K_exp : 2 * K ≤ Real.exp (2 * K * (‖z‖ / (n : ℝ))) := by
      have h1 : 2 * K ≤ 2 * K + 1 := by linarith
      have h2 : 2 * K + 1 ≤ Real.exp (2 * K) := Real.add_one_le_exp (2 * K)
      have h3 : 2 * K ≤ 2 * K * (‖z‖ / (n : ℝ)) := by nlinarith
      exact (h1.trans h2).trans (Real.exp_le_exp.mpr h3)
    calc
      ‖w‖ ≤ ‖((1 + κ) / 2) * Complex.exp (Complex.I * z / (n : ℂ))‖ +
          ‖((1 - κ) / 2) * Complex.exp (-Complex.I * z / (n : ℂ))‖ := norm_add_le _ _
      _ = ‖(1 + κ) / 2‖ * ‖Complex.exp (Complex.I * z / (n : ℂ))‖ +
          ‖(1 - κ) / 2‖ * ‖Complex.exp (-Complex.I * z / (n : ℂ))‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ K * Real.exp (‖z‖ / (n : ℝ)) + K * Real.exp (‖z‖ / (n : ℝ)) := by
        have he1 := norm_cexp_le_exp_norm (Complex.I * z / (n : ℂ))
        have he2 := norm_cexp_le_exp_norm (-Complex.I * z / (n : ℂ))
        rw [hu1] at he1; rw [hu2] at he2
        gcongr
      _ = (2 * K) * Real.exp (‖z‖ / (n : ℝ)) := by ring
      _ ≤ Real.exp (2 * K * (‖z‖ / (n : ℝ))) * Real.exp (‖z‖ / (n : ℝ)) := by gcongr
      _ = Real.exp ((2 * K + 1) * (‖z‖ / (n : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (6 * K * ‖z‖ / (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h1 : 2 * K + 1 ≤ 6 * K := by linarith
        have h2 : 0 ≤ ‖z‖ / (n : ℝ) := by positivity
        calc
          (2 * K + 1) * (‖z‖ / (n : ℝ)) ≤ (6 * K) * (‖z‖ / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 h2
          _ = 6 * K * ‖z‖ / (n : ℝ) := by ring

private lemma superoscStep_sub_exp_norm_le (κ z : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(((1 + κ) / 2) * Complex.exp (Complex.I * z / (n : ℂ)) +
        ((1 - κ) / 2) * Complex.exp (-Complex.I * z / (n : ℂ))) -
      Complex.exp (Complex.I * κ * z / (n : ℂ))‖ ≤
    3 * (‖κ‖ + 1) ^ 2 * (‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp ((‖κ‖ + 1) * ‖z‖) := by
  set K : ℝ := ‖κ‖ + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hK_ge : 1 ≤ K := by dsimp only [K]; linarith [norm_nonneg κ]
  have hK_pos : 0 < K := by linarith
  have hc1 : ‖(1 + κ) / 2‖ ≤ K := by
    rw [norm_div, Complex.norm_ofNat]
    have htri : ‖(1 : ℂ) + κ‖ ≤ 1 + ‖κ‖ := by simpa using norm_add_le (1 : ℂ) κ
    dsimp only [K]; linarith
  have hc2 : ‖(1 - κ) / 2‖ ≤ K := by
    rw [norm_div, Complex.norm_ofNat]
    have htri : ‖(1 : ℂ) - κ‖ ≤ 1 + ‖κ‖ := by simpa using norm_sub_le (1 : ℂ) κ
    dsimp only [K]; linarith
  have hu1 : ‖Complex.I * z / (n : ℂ)‖ = ‖z‖ / (n : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
  have hu2 : ‖-Complex.I * z / (n : ℂ)‖ = ‖z‖ / (n : ℝ) := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_natCast]
  have hu3 : ‖Complex.I * κ * z / (n : ℂ)‖ ≤ K * (‖z‖ / (n : ℝ)) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    have hκK : ‖κ‖ ≤ K := by dsimp only [K]; linarith
    calc
      ‖κ‖ * ‖z‖ / (n : ℝ) = ‖κ‖ * (‖z‖ / (n : ℝ)) := by ring
      _ ≤ K * (‖z‖ / (n : ℝ)) := by gcongr
  have hdiv_le : K * (‖z‖ / (n : ℝ)) ≤ K * ‖z‖ := by
    have : ‖z‖ / (n : ℝ) ≤ ‖z‖ := div_le_self (norm_nonneg z) hn_ge_one
    exact mul_le_mul_of_nonneg_left this hK_pos.le
  have hr1 : ‖Complex.exp (Complex.I * z / (n : ℂ)) - 1 - Complex.I * z / (n : ℂ)‖ ≤
      (‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖) := by
    calc
      ‖Complex.exp (Complex.I * z / (n : ℂ)) - 1 - Complex.I * z / (n : ℂ)‖
        ≤ ‖Complex.I * z / (n : ℂ)‖ ^ 2 * Real.exp ‖Complex.I * z / (n : ℂ)‖ :=
          norm_cexp_sub_one_sub_id_le_sq_mul_exp _
      _ = (‖z‖ / (n : ℝ)) ^ 2 * Real.exp (‖z‖ / (n : ℝ)) := by rw [hu1]
      _ ≤ (‖z‖ / (n : ℝ)) ^ 2 * Real.exp (K * ‖z‖) := by
          gcongr
          nlinarith [div_nonneg (norm_nonneg z) hn_pos.le]
      _ = (‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖) := by ring
  have hr2 : ‖Complex.exp (-Complex.I * z / (n : ℂ)) - 1 - (-Complex.I * z / (n : ℂ))‖ ≤
      (‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖) := by
    calc
      ‖Complex.exp (-Complex.I * z / (n : ℂ)) - 1 - (-Complex.I * z / (n : ℂ))‖
        ≤ ‖-Complex.I * z / (n : ℂ)‖ ^ 2 * Real.exp ‖-Complex.I * z / (n : ℂ)‖ :=
          norm_cexp_sub_one_sub_id_le_sq_mul_exp _
      _ = (‖z‖ / (n : ℝ)) ^ 2 * Real.exp (‖z‖ / (n : ℝ)) := by rw [hu2]
      _ ≤ (‖z‖ / (n : ℝ)) ^ 2 * Real.exp (K * ‖z‖) := by
          gcongr
          nlinarith [div_nonneg (norm_nonneg z) hn_pos.le]
      _ = (‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖) := by ring
  have hr3 : ‖Complex.exp (Complex.I * κ * z / (n : ℂ)) - 1 - Complex.I * κ * z / (n : ℂ)‖ ≤
      K ^ 2 * (‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖) := by
    calc
      ‖Complex.exp (Complex.I * κ * z / (n : ℂ)) - 1 - Complex.I * κ * z / (n : ℂ)‖
        ≤ ‖Complex.I * κ * z / (n : ℂ)‖ ^ 2 * Real.exp ‖Complex.I * κ * z / (n : ℂ)‖ :=
          norm_cexp_sub_one_sub_id_le_sq_mul_exp _
      _ ≤ (K * (‖z‖ / (n : ℝ))) ^ 2 * Real.exp (K * ‖z‖) := by
          gcongr
          exact hu3.trans hdiv_le
      _ = K ^ 2 * (‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖) := by ring
  have hcancel :
      (((1 + κ) / 2) * Complex.exp (Complex.I * z / (n : ℂ)) +
          ((1 - κ) / 2) * Complex.exp (-Complex.I * z / (n : ℂ))) -
        Complex.exp (Complex.I * κ * z / (n : ℂ)) =
      ((1 + κ) / 2) * (Complex.exp (Complex.I * z / (n : ℂ)) - 1 - Complex.I * z / (n : ℂ)) +
      ((1 - κ) / 2) * (Complex.exp (-Complex.I * z / (n : ℂ)) - 1 - (-Complex.I * z / (n : ℂ))) -
      (Complex.exp (Complex.I * κ * z / (n : ℂ)) - 1 - Complex.I * κ * z / (n : ℂ)) := by
    ring
  rw [hcancel]
  calc
    ‖((1 + κ) / 2) * (Complex.exp (Complex.I * z / (n : ℂ)) - 1 - Complex.I * z / (n : ℂ)) +
        ((1 - κ) / 2) * (Complex.exp (-Complex.I * z / (n : ℂ)) - 1 - (-Complex.I * z / (n : ℂ))) -
        (Complex.exp (Complex.I * κ * z / (n : ℂ)) - 1 - Complex.I * κ * z / (n : ℂ))‖
      ≤ ‖((1 + κ) / 2) * (Complex.exp (Complex.I * z / (n : ℂ)) - 1 - Complex.I * z / (n : ℂ)) +
          ((1 - κ) / 2) *
            (Complex.exp (-Complex.I * z / (n : ℂ)) - 1 - (-Complex.I * z / (n : ℂ)))‖ +
        ‖Complex.exp (Complex.I * κ * z / (n : ℂ)) - 1 - Complex.I * κ * z / (n : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ ‖((1 + κ) / 2) * (Complex.exp (Complex.I * z / (n : ℂ)) - 1 - Complex.I * z / (n : ℂ))‖ +
        ‖((1 - κ) / 2) *
          (Complex.exp (-Complex.I * z / (n : ℂ)) - 1 - (-Complex.I * z / (n : ℂ)))‖ +
        ‖Complex.exp (Complex.I * κ * z / (n : ℂ)) - 1 - Complex.I * κ * z / (n : ℂ)‖ := by
        gcongr
        exact norm_add_le _ _
    _ = ‖(1 + κ) / 2‖ *
          ‖Complex.exp (Complex.I * z / (n : ℂ)) - 1 - Complex.I * z / (n : ℂ)‖ +
        ‖(1 - κ) / 2‖ *
          ‖Complex.exp (-Complex.I * z / (n : ℂ)) - 1 - (-Complex.I * z / (n : ℂ))‖ +
        ‖Complex.exp (Complex.I * κ * z / (n : ℂ)) - 1 - Complex.I * κ * z / (n : ℂ)‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ K * ((‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖)) +
        K * ((‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖)) +
        K ^ 2 * (‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖) := by gcongr
    _ = (2 * K + K ^ 2) * (‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖) := by ring
    _ ≤ 3 * K ^ 2 * (‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖) := by
        have hKK : 2 * K + K ^ 2 ≤ 3 * K ^ 2 := by nlinarith
        gcongr

private lemma superoscExponential_weighted_bound (κ z : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖supershiftApprox (fun ω w => Complex.exp (Complex.I * ω * w))
        (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n z -
      Complex.exp (Complex.I * κ * z)‖ *
    Real.exp (-(7 * (‖κ‖ + 1) + 1) * ‖z‖) ≤
    12 * (‖κ‖ + 1) ^ 2 / (n : ℝ) := by
  set K : ℝ := ‖κ‖ + 1
  set w : ℂ := ((1 + κ) / 2) * Complex.exp (Complex.I * z / (n : ℂ)) +
    ((1 - κ) / 2) * Complex.exp (-Complex.I * z / (n : ℂ))
  set b : ℂ := Complex.exp (Complex.I * κ * z / (n : ℂ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_ge : 1 ≤ K := by dsimp only [K]; linarith [norm_nonneg κ]
  have hb_pow : b ^ n = Complex.exp (Complex.I * κ * z) := by
    dsimp only [b]
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp [hn_ne_c]
  have hb_norm : ‖b‖ ≤ Real.exp (6 * K * ‖z‖ / (n : ℝ)) := by
    calc
      ‖b‖ ≤ Real.exp ‖Complex.I * κ * z / (n : ℂ)‖ := norm_cexp_le_exp_norm _
      _ ≤ Real.exp (6 * K * ‖z‖ / (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
        have hκK : ‖κ‖ ≤ K := by dsimp only [K]; linarith
        have : ‖κ‖ * ‖z‖ ≤ 6 * K * ‖z‖ := by nlinarith [norm_nonneg z]
        exact div_le_div_of_nonneg_right this hn_pos.le
  have hw_norm : ‖w‖ ≤ Real.exp (6 * K * ‖z‖ / (n : ℝ)) :=
    superoscStep_norm_le κ z hn
  have hmax_le : max ‖w‖ ‖b‖ ≤ Real.exp (6 * K * ‖z‖ / (n : ℝ)) :=
    max_le hw_norm hb_norm
  have hmax_pow : max ‖w‖ ‖b‖ ^ (n - 1) ≤ Real.exp (6 * K * ‖z‖) := by
    calc
      max ‖w‖ ‖b‖ ^ (n - 1) ≤ Real.exp (6 * K * ‖z‖ / (n : ℝ)) ^ (n - 1) :=
        pow_le_pow_left₀ (le_trans (norm_nonneg w) (le_max_left _ _)) hmax_le (n - 1)
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * (6 * K * ‖z‖ / (n : ℝ))) := by
        rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (6 * K * ‖z‖) := by
        apply Real.exp_le_exp.mpr
        have hsub_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
        have hnonneg : 0 ≤ 6 * K * ‖z‖ / (n : ℝ) := by positivity
        calc
          ((n - 1 : ℕ) : ℝ) * (6 * K * ‖z‖ / (n : ℝ))
            ≤ (n : ℝ) * (6 * K * ‖z‖ / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hsub_le hnonneg
          _ = 6 * K * ‖z‖ := by field_simp [hn_pos.ne']
  have hdiff_pow : ‖w ^ n - b ^ n‖ ≤
      3 * K ^ 2 * (‖z‖ ^ 2 / (n : ℝ)) * Real.exp (7 * K * ‖z‖) := by
    have h1 := norm_pow_sub_pow_le w b n
    have h2 := superoscStep_sub_exp_norm_le κ z hn
    calc
      ‖w ^ n - b ^ n‖ ≤ (n : ℝ) * max ‖w‖ ‖b‖ ^ (n - 1) * ‖w - b‖ := h1
      _ ≤ (n : ℝ) * Real.exp (6 * K * ‖z‖) *
            (3 * K ^ 2 * (‖z‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (K * ‖z‖)) := by
          gcongr
      _ = 3 * K ^ 2 * (‖z‖ ^ 2 / (n : ℝ)) * (Real.exp (6 * K * ‖z‖) * Real.exp (K * ‖z‖)) := by
          field_simp [hn_pos.ne']
      _ = 3 * K ^ 2 * (‖z‖ ^ 2 / (n : ℝ)) * Real.exp (7 * K * ‖z‖) := by
          rw [← Real.exp_add]
          congr 2
          ring
  rw [superoscExponential_sum_eq_pow κ z hn, ← hb_pow]
  calc
    ‖w ^ n - b ^ n‖ * Real.exp (-(7 * K + 1) * ‖z‖)
      ≤ (3 * K ^ 2 * (‖z‖ ^ 2 / (n : ℝ)) * Real.exp (7 * K * ‖z‖)) *
          Real.exp (-(7 * K + 1) * ‖z‖) := by gcongr
    _ = (3 * K ^ 2 / (n : ℝ)) * (‖z‖ ^ 2 * (Real.exp (7 * K * ‖z‖) *
          Real.exp (-(7 * K + 1) * ‖z‖))) := by ring
    _ = (3 * K ^ 2 / (n : ℝ)) * (‖z‖ ^ 2 * Real.exp (-‖z‖)) := by
        rw [← Real.exp_add]
        congr 3
        ring
    _ ≤ (3 * K ^ 2 / (n : ℝ)) * 4 := by
        gcongr
        exact sq_mul_exp_neg_le_four (norm_nonneg z)
    _ = 12 * K ^ 2 / (n : ℝ) := by ring

/-- **Example 4.3** (`bsp_varphi_exponentials`, `Eq_Superoscillations_convergence`,
`main.tex:757-760`):
For every $\kappa \in \mathbb{C}$, there exists a constant $C \ge 0$ such that the superoscillating
exponential sequence $\Phi_n(z) = \sum_{l=0}^n C_l(n) e^{i \kappa_l(n) z}$ satisfies
$$\lim_{n \to \infty} \sup_{z \in \mathbb{C}} |\Phi_n(z) - e^{i \kappa z}| e^{-C |z|} = 0.$$ -/
theorem superoscExponential_tendsto_weightedSup (κ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : ℂ,
      ‖supershiftApprox (fun ω w => Complex.exp (Complex.I * ω * w))
          (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n z -
        Complex.exp (Complex.I * κ * z)‖ * Real.exp (-C * ‖z‖) < ε := by
  let K : ℝ := ‖κ‖ + 1
  let C : ℝ := 7 * K + 1
  have hC : 0 ≤ C := by dsimp only [C, K]; positivity
  refine ⟨C, hC, fun ε hε => ?_⟩
  have hlim : Tendsto (fun n : ℕ => 12 * K ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₀, hN₀⟩ := hlim ε hε
  refine ⟨max N₀ 1, fun n hn z => ?_⟩
  have hn_ge : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_one : 1 ≤ n := (le_max_right _ _).trans hn
  have hbound := superoscExponential_weighted_bound κ z hn_one
  have hdist := hN₀ n hn_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  exact hbound.trans_lt hdist

/-- **Example 4.3** (`bsp_varphi_exponentials`, `Eq_Fn_convergence2`, `main.tex:753-755`):
For every $\kappa \in \mathbb{C}$, the superoscillating exponential sequence
$\Phi_n(z) = \sum_{l=0}^n C_l(n) e^{i \kappa_l(n) z}$ converges uniformly to $e^{i \kappa z}$ on
every compact subset $K \subseteq \mathbb{C}$. -/
theorem superoscExponential_tendstoUniformlyOn (κ : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (supershiftApprox (fun ω w => Complex.exp (Complex.I * ω * w))
        (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)))
      (fun z : ℂ => Complex.exp (Complex.I * κ * z)) atTop K := by
  obtain ⟨C, hC, hweighted⟩ := superoscExponential_tendsto_weightedSup κ
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hexp_pos : 0 < Real.exp (C * R₀) := Real.exp_pos _
  obtain ⟨N, hN⟩ := hweighted (ε / Real.exp (C * R₀)) (div_pos hε hexp_pos)
  filter_upwards [eventually_ge_atTop N] with n hn z hz
  have hzR₀ : ‖z‖ ≤ R₀ := (hR z hz).trans (le_max_left _ _)
  have h1 := hN n hn z
  have h2 : Real.exp (C * ‖z‖) ≤ Real.exp (C * R₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzR₀ hC)
  rw [dist_comm, dist_eq_norm]
  calc
    ‖supershiftApprox (fun ω w => Complex.exp (Complex.I * ω * w))
        (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n z -
      Complex.exp (Complex.I * κ * z)‖
      = (‖supershiftApprox (fun ω w => Complex.exp (Complex.I * ω * w))
          (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n z -
        Complex.exp (Complex.I * κ * z)‖ * Real.exp (-C * ‖z‖)) * Real.exp (C * ‖z‖) := by
          simp [mul_assoc, ← Real.exp_add]
    _ < (ε / Real.exp (C * R₀)) * Real.exp (C * ‖z‖) :=
        mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
    _ ≤ (ε / Real.exp (C * R₀)) * Real.exp (C * R₀) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ε := div_mul_cancel₀ ε hexp_pos.ne'

/-- **Example 4.3** (`bsp_varphi_exponentials`, `main.tex:755-756`):
For any $\kappa \in \mathbb{C} \setminus [-1, 1]$, the sequence
$\Phi_n(z) = \sum_{l=0}^n C_l(n) e^{i \kappa_l(n) z}$ admits a supershift on $X = \mathbb{C}$
with $\mathcal{O} = \mathbb{C}$ and $\mathcal{U} = [-1, 1]$. -/
theorem superoscExponential_admitsSupershift {κ : ℂ}
    (hκ : κ ∉ (fun x : ℝ => (x : ℂ)) '' Icc (-1 : ℝ) 1) :
    AdmitsSupershift ℂ univ ((fun x : ℝ => (x : ℂ)) '' Icc (-1 : ℝ) 1)
      (fun ω z => Complex.exp (Complex.I * ω * z))
      (superoscCoeff κ) (fun n l => (superoscFreq n l : ℂ)) := by
  refine ⟨⟨subset_univ _, fun hsub => hκ (hsub (mem_univ κ))⟩, ?_, ?_⟩
  · intro n l hl
    exact ⟨superoscFreq n l, superoscFreq_mem_Icc hl, rfl⟩
  · exact ⟨κ, ⟨mem_univ κ, hκ⟩, fun _ hK => superoscExponential_tendstoUniformlyOn κ hK⟩

/-- The maximal frequency bound
$$k' \coloneqq \sup_{n \in \mathbb{N}_0,\, j \in \{0, \dots, n\}} |k_j(n)|$$
of a generalized Fourier sequence with real frequencies $k_j(n) \in \mathbb{R}$. -/
noncomputable def maxOscillationFreq (k : ℕ → ℕ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ n l, l ≤ n ∧ r = |k n l|}

/-- **Remark 4.4** (`superbem`, `main.tex:765-784`):
A generalized Fourier sequence $\Phi_n(x) = \sum_{l=0}^n C_l(n) e^{i k_l(n) x}$ ($x \in \mathbb{R}$)
with $C_l(n) \in \mathbb{C}$ and $k_l(n) \in \mathbb{R}$ is *superoscillating* if the frequencies
$k_l(n)$ are uniformly bounded, there exists $\tilde{k} \in \mathbb{R}$ with
$k' \coloneqq \sup_{n, l \le n} |k_l(n)| < |\tilde{k}|$, and there exists a compact
superoscillation set $K \subseteq \mathbb{R}$ on which $\Phi_n(x) \to e^{i \tilde{k} x}$
uniformly. -/
def IsSuperoscillating (C : ℕ → ℕ → ℂ) (k : ℕ → ℕ → ℝ) : Prop :=
  BddAbove {r : ℝ | ∃ n l, l ≤ n ∧ r = |k n l|} ∧
  ∃ (k_tilde : ℝ) (K : Set ℝ),
    maxOscillationFreq k < |k_tilde| ∧
    IsCompact K ∧
    TendstoUniformlyOn
      (fun n (x : ℝ) =>
        supershiftApprox (fun ω (y : ℝ) => Complex.exp (Complex.I * ω * (y : ℂ)))
          C (fun m l => (k m l : ℂ)) n x)
      (fun x : ℝ => Complex.exp (Complex.I * (k_tilde : ℂ) * (x : ℂ))) atTop K

/-- **Remark 4.4** (`superbem`, `main.tex:778-781`):
Every superoscillating generalized Fourier sequence admits a supershift on its compact
superoscillation set $X = K$ with $\mathcal{O} = \mathbb{R}$ and $\mathcal{U} = [-k', k']$
(embedded in $\mathbb{C}$). -/
theorem IsSuperoscillating.admitsSupershift {C : ℕ → ℕ → ℂ} {k : ℕ → ℕ → ℝ}
    (h : IsSuperoscillating C k) :
    ∃ K : Set ℝ, IsCompact K ∧
      AdmitsSupershift K
        ((fun x : ℝ => (x : ℂ)) '' univ)
        ((fun x : ℝ => (x : ℂ)) '' Icc (-maxOscillationFreq k) (maxOscillationFreq k))
        (fun ω (x : K) => Complex.exp (Complex.I * ω * ((x : ℝ) : ℂ)))
        C (fun n l => (k n l : ℂ)) := by
  obtain ⟨hbdd, k_tilde, K, hk_lt, hK, hconv⟩ := h
  set k' : ℝ := maxOscillationFreq k
  have hk_mem : ∀ n l, l ≤ n → |k n l| ≤ k' := fun n l hl =>
    le_csSup hbdd ⟨n, l, hl, rfl⟩
  have hnot_mem_U : (k_tilde : ℂ) ∉ (fun x : ℝ => (x : ℂ)) '' Icc (-k') k' := by
    rintro ⟨y, hy, hy_eq⟩
    have hyk : y = k_tilde := Complex.ofReal_injective hy_eq
    subst hyk
    have habs : |y| ≤ k' := abs_le.mpr hy
    linarith
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · refine ⟨image_mono (subset_univ _), fun hsub => ?_⟩
    exact hnot_mem_U (hsub ⟨k_tilde, mem_univ _, rfl⟩)
  · intro n l hl
    exact ⟨k n l, abs_le.mp (hk_mem n l hl), rfl⟩
  · refine ⟨(k_tilde : ℂ), ⟨⟨k_tilde, mem_univ _, rfl⟩, hnot_mem_U⟩, fun K' _ => ?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
    intro ε hε
    filter_upwards [hconv ε hε] with n hn x _
    exact hn (x : ℝ) x.2

end Papers.arxiv_2102_11795

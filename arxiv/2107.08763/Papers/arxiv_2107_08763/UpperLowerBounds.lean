module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonious M. Girgis, Deepesh Data, Suhas
   Diggavi, "Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed
   Learning", arXiv:2107.08763 (v1), https://arxiv.org/abs/2107.08763. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_08763.SpecialCaseMoment
public import Papers.arxiv_2107_08763.SamplingReduction
public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Data.Nat.Choose.Basic

/-!
# Rényi Differential Privacy Upper and Lower Bounds for the Subsampled Shuffle Model

This module formalizes the Rényi differential privacy upper and lower bounds for the
$(n, k)$-subsampled shuffle mechanism in Girgis, Data, and Diggavi, *Renyi Differential Privacy
of the Subsampled Shuffle Model in Distributed Learning* (`arXiv:2107.08763v1`).

## Main declarations

- `Papers.arxiv_2107_08763.generalUpsilon`, `Papers.arxiv_2107_08763.generalUpperBound`,
  `Papers.arxiv_2107_08763.generalUpperBound_nonneg`,
  `Papers.arxiv_2107_08763.isRenyiDP_subsampledShuffleMech`:
  upper bound on the $(\lambda, \varepsilon(\lambda))$-RDP of the $(n, k)$-subsampled shuffle
  mechanism $\mathcal{M} = \mathcal{H}_k \circ \mathrm{samp}_k^n \circ \mathcal{R}^{\otimes n}$
  for any $\varepsilon_0$-LDP discrete Markov kernel $\mathcal{R}$, $1 \le k \le n$,
  $\varepsilon_0 \ge 0$, and integer $\lambda \ge 2$.
- `Papers.arxiv_2107_08763.rr2Kernel`, `Papers.arxiv_2107_08763.binomialMass`,
  `Papers.arxiv_2107_08763.lowerBoundMu1`, `Papers.arxiv_2107_08763.generalLowerBound`,
  `Papers.arxiv_2107_08763.lowerBoundMu1_ratio_sub_one`,
  `Papers.arxiv_2107_08763.exists_subsampledShuffleMech_rdp_ge`:
  constructive worst-case RDP lower bound via binary randomized response on
  $\mathcal{X} = \mathrm{Bool}$ and neighboring datasets $(0, \ldots, 0)$ vs. $(1, 0, \ldots, 0)$.

## Source correspondence

From `arXiv:2107.08763v1`:
- `main_results.tex:22-28`, `general_case.tex:32-41` (``, Theorem 1):
  `generalUpsilon`, `generalUpperBound`, `generalUpperBound_nonneg`,
  `isRenyiDP_subsampledShuffleMech`.
- `main_results.tex:31-38`, `app_lower_bound.tex:1-34` (``,
  ``, Theorem 2 / Section 7):
  `rr2Kernel`, `binomialMass`, `lowerBoundMu1`, `generalLowerBound`,
  `lowerBoundMu1_ratio_sub_one`, `exists_subsampledShuffleMech_rdp_ge`.

## Formalization Notes

- `main_results.tex:31-38` (``, Theorem 2): states the lower bound without
  existential qualification over the $\varepsilon_0$-LDP mechanism $\mathcal{R}$ (disproved for
  input-independent $\mathcal{R}$ by `counterexample_thm_lower_bound_universal` in `Errata.lean`);
  `exists_subsampledShuffleMech_rdp_ge` states the worst-case existential lower bound proved in
  Section 7 (`app_lower_bound.tex:1-34`).
- `app_lower_bound.tex:12` (Section 7): prints swapped mixture weights
  $(1 - \gamma)\mu_1(m) + \gamma\mu_0(m)$ instead of $(1 - \gamma)\mu_0(m) + \gamma\mu_1(m)$
  (see `counterexample_app_lower_bound_swapped_mixture` in `Errata.lean`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2107_08763

section UpperBound

/-- Residual exponential tail term $\Upsilon$ in the subsampled shuffle RDP upper bound:
$$\Upsilon = \left(\left(1 + \gamma \frac{e^{2\varepsilon_0} - 1}{e^{\varepsilon_0}}\right)^\lambda
- 1 - \lambda \gamma \frac{e^{2\varepsilon_0} - 1}{e^{\varepsilon_0}}\right)
e^{-\frac{k - 1}{8 e^{\varepsilon_0}}}, \qquad \gamma = \frac{k}{n}.$$ -/
noncomputable def generalUpsilon (n k : ℕ) (ε₀ : ℝ) (lam : ℕ) : ℝ :=
  let γ : ℝ := (k : ℝ) / (n : ℝ)
  let c : ℝ := (Real.exp (2 * ε₀) - 1) / Real.exp ε₀
  ((1 + γ * c) ^ lam - 1 - (lam : ℝ) * γ * c) *
    Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀)))

/-- Unfolding formula for `generalUpsilon`. -/
lemma generalUpsilon_def (n k : ℕ) (ε₀ : ℝ) (lam : ℕ) :
    generalUpsilon n k ε₀ lam =
      let γ : ℝ := (k : ℝ) / (n : ℝ)
      let c : ℝ := (Real.exp (2 * ε₀) - 1) / Real.exp ε₀
      ((1 + γ * c) ^ lam - 1 - (lam : ℝ) * γ * c) *
        Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀))) :=
  rfl

/-- Rényi differential privacy upper bound $\varepsilon(\lambda)$ for the $(n, k)$-subsampled
shuffle mechanism:
$$\frac{1}{\lambda - 1}\log\!\left(1 + 4\binom{\lambda}{2}\gamma^2
\frac{(e^{\varepsilon_0} - 1)^2}{\overline{k}e^{\varepsilon_0}} +
\sum_{j=3}^{\lambda} \binom{\lambda}{j}\gamma^j j\Gamma(j/2)
\left(\frac{2(e^{2\varepsilon_0} - 1)^2}{\overline{k}e^{2\varepsilon_0}}\right)^{j/2}
+ \Upsilon\right).$$ -/
noncomputable def generalUpperBound (n k : ℕ) (ε₀ : ℝ) (lam : ℕ) : ℝ :=
  let γ : ℝ := (k : ℝ) / (n : ℝ)
  (1 / ((lam : ℝ) - 1)) *
    Real.log
      (1 + 4 * (Nat.choose lam 2 : ℝ) * γ ^ 2 *
        ((Real.exp ε₀ - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp ε₀)) +
       (∑ j ∈ Finset.Icc 3 lam,
         (Nat.choose lam j : ℝ) * γ ^ j * (j : ℝ) * Real.Gamma ((j : ℝ) / 2) *
           (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp (2 * ε₀))) ^
             ((j : ℝ) / 2)) +
       generalUpsilon n k ε₀ lam)

/-- Unfolding formula for `generalUpperBound`. -/
lemma generalUpperBound_def (n k : ℕ) (ε₀ : ℝ) (lam : ℕ) :
    generalUpperBound n k ε₀ lam =
      let γ : ℝ := (k : ℝ) / (n : ℝ)
      (1 / ((lam : ℝ) - 1)) *
        Real.log
          (1 + 4 * (Nat.choose lam 2 : ℝ) * γ ^ 2 *
            ((Real.exp ε₀ - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp ε₀)) +
           (∑ j ∈ Finset.Icc 3 lam,
             (Nat.choose lam j : ℝ) * γ ^ j * (j : ℝ) * Real.Gamma ((j : ℝ) / 2) *
               (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp (2 * ε₀))) ^
                 ((j : ℝ) / 2)) +
           generalUpsilon n k ε₀ lam) :=
  rfl

/-- Nonnegativity of `generalUpperBound n k ε₀ lam` for `0 ≤ ε₀` and `2 ≤ lam`. -/
lemma generalUpperBound_nonneg (n k : ℕ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {lam : ℕ} (hlam : 2 ≤ lam) :
    0 ≤ generalUpperBound n k ε₀ lam := by
  unfold generalUpperBound
  have hlam_gt1 : (1 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 1 < lam)
  have hlam1_pos : 0 < (lam : ℝ) - 1 := sub_pos.mpr hlam_gt1
  have hterm1 : 0 ≤ 4 * (Nat.choose lam 2 : ℝ) * ((k : ℝ) / (n : ℝ)) ^ 2 *
      ((Real.exp ε₀ - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp ε₀)) := by
    have : 0 ≤ (kBar k ε₀ : ℝ) := Nat.cast_nonneg _
    positivity
  have hterm2 : 0 ≤ ∑ j ∈ Finset.Icc 3 lam,
      (Nat.choose lam j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j * (j : ℝ) *
        Real.Gamma ((j : ℝ) / 2) *
        (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp (2 * ε₀))) ^
          ((j : ℝ) / 2) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hgam : 0 ≤ Real.Gamma ((j : ℝ) / 2) :=
      (Real.Gamma_pos_of_pos (by have := (Finset.mem_Icc.mp hj).1; positivity)).le
    have hbase : 0 ≤ 2 * (Real.exp (2 * ε₀) - 1) ^ 2 /
        ((kBar k ε₀ : ℝ) * Real.exp (2 * ε₀)) := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (by positivity) _)) (Nat.cast_nonneg _)) hgam)
      (Real.rpow_nonneg hbase _)
  have hups_nn : 0 ≤ generalUpsilon n k ε₀ lam := by
    unfold generalUpsilon
    set c : ℝ := (Real.exp (2 * ε₀) - 1) / Real.exp ε₀
    have hc_nn : 0 ≤ c := by
      dsimp [c]
      refine div_nonneg ?_ (Real.exp_pos _).le
      have : (1 : ℝ) ≤ Real.exp (2 * ε₀) := Real.one_le_exp (by linarith)
      linarith
    have hγc_nn : 0 ≤ ((k : ℝ) / (n : ℝ)) * c := mul_nonneg (by positivity) hc_nn
    have hbern : 1 + (lam : ℝ) * (((k : ℝ) / (n : ℝ)) * c) ≤
        (1 + ((k : ℝ) / (n : ℝ)) * c) ^ lam := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ((k : ℝ) / (n : ℝ)) * c) lam
      linarith
    exact mul_nonneg (by linarith) (Real.exp_nonneg _)
  exact mul_nonneg (one_div_nonneg.mpr hlam1_pos.le) (Real.log_nonneg (by linarith))

/-- For any $1 \le k \le n$, $\varepsilon_0 \ge 0$, integer $\lambda \ge 2$, and $\varepsilon_0$-LDP
discrete Markov kernel $\mathcal{R}$, the $(n, k)$-subsampled shuffle mechanism satisfies
$(\lambda, \mathrm{generalUpperBound}(n, k, \varepsilon_0, \lambda))$-RDP. -/
theorem isRenyiDP_subsampledShuffleMech {X : Type*} {n k B : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {R : X → Fin B → ℝ}
    (hR : IsDiscreteMarkovKernel R) (hLDP : isLocalDP R ε₀)
    (lam : ℕ) (hlam : 2 ≤ lam) :
    isRenyiDP (isDiscreteMarkovKernel_subsampledShuffleMech hkn hR) (lam : ℝ)
      (generalUpperBound n k ε₀ lam) := by
  let ζ : ℝ → ℝ := fun α ↦ (shuffleTernaryBound k ε₀ α) ^ (1 / α)
  have hζ_tern := isTernaryChiDP_shuffleMech hk hε₀ hR hLDP
  have hsub := subsampled_rdp_of_isTernaryChiDP hR (hk.trans hkn) hk hkn hζ_tern hlam
  have hζ_pow : ∀ j : ℕ, 2 ≤ j → ζ (j : ℝ) ^ j = shuffleTernaryBound k ε₀ (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    dsimp only [ζ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul
      (shuffleTernaryBound_nonneg k hε₀ (by exact_mod_cast (by omega : 1 ≤ j))),
      one_div_mul_cancel hj_pos.ne', Real.rpow_one]
  set γ : ℝ := (k : ℝ) / (n : ℝ)
  set c : ℝ := (Real.exp (2 * ε₀) - 1) / Real.exp ε₀
  have hc_eq : Real.exp ε₀ - Real.exp (-ε₀) = c := by
    dsimp only [c]
    rw [Real.exp_neg, show 2 * ε₀ = ε₀ + ε₀ by ring, Real.exp_add]
    have hexp_ne : Real.exp ε₀ ≠ 0 := (Real.exp_pos ε₀).ne'
    field_simp [hexp_ne]
  have hIcc_split :
      (∑ j ∈ Finset.Icc 2 lam, (Nat.choose lam j : ℝ) * γ ^ j * ζ (j : ℝ) ^ j) =
      4 * (Nat.choose lam 2 : ℝ) * γ ^ 2 *
        ((Real.exp ε₀ - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp ε₀)) +
      (∑ j ∈ Finset.Icc 3 lam,
        (Nat.choose lam j : ℝ) * γ ^ j * (j : ℝ) * Real.Gamma ((j : ℝ) / 2) *
          (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp (2 * ε₀))) ^
            ((j : ℝ) / 2)) +
      generalUpsilon n k ε₀ lam := by
    have hrew :
        (∑ j ∈ Finset.Icc 2 lam, (Nat.choose lam j : ℝ) * γ ^ j * ζ (j : ℝ) ^ j) =
        ∑ j ∈ Finset.Icc 2 lam,
          (Nat.choose lam j : ℝ) * γ ^ j * shuffleTernaryBound k ε₀ (j : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hζ_pow j (Finset.mem_Icc.mp hj).1]
    rw [hrew]
    have hsplit_term :
        (∑ j ∈ Finset.Icc 2 lam,
          (Nat.choose lam j : ℝ) * γ ^ j * shuffleTernaryBound k ε₀ (j : ℝ)) =
        (∑ j ∈ Finset.Icc 2 lam,
          (Nat.choose lam j : ℝ) * γ ^ j *
            (if (j : ℝ) = 2 then
              4 * (Real.exp ε₀ - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp ε₀)
            else
              (j : ℝ) * Real.Gamma ((j : ℝ) / 2) *
                (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp (2 * ε₀))) ^
                  ((j : ℝ) / 2))) +
        (∑ j ∈ Finset.Icc 2 lam,
          (Nat.choose lam j : ℝ) * γ ^ j *
            ((Real.exp ε₀ - Real.exp (-ε₀)) ^ (j : ℝ) *
              Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀))))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : ¬ ((j : ℝ) < 2) := not_lt.mpr (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
      rw [shuffleTernaryBound_def]
      simp only [hj2, ↓reduceIte]
      ring
    have hmain_split :
        (∑ j ∈ Finset.Icc 2 lam,
          (Nat.choose lam j : ℝ) * γ ^ j *
            (if (j : ℝ) = 2 then
              4 * (Real.exp ε₀ - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp ε₀)
            else
              (j : ℝ) * Real.Gamma ((j : ℝ) / 2) *
                (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp (2 * ε₀))) ^
                  ((j : ℝ) / 2))) =
        4 * (Nat.choose lam 2 : ℝ) * γ ^ 2 *
          ((Real.exp ε₀ - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp ε₀)) +
        (∑ j ∈ Finset.Icc 3 lam,
          (Nat.choose lam j : ℝ) * γ ^ j * (j : ℝ) * Real.Gamma ((j : ℝ) / 2) *
            (2 * (Real.exp (2 * ε₀) - 1) ^ 2 / ((kBar k ε₀ : ℝ) * Real.exp (2 * ε₀))) ^
              ((j : ℝ) / 2)) := by
      have h2mem : (2 : ℕ) ∈ Finset.Icc 2 lam := Finset.mem_Icc.mpr ⟨le_rfl, hlam⟩
      rw [← Finset.add_sum_erase _ _ h2mem]
      have herase : (Finset.Icc 2 lam).erase 2 = Finset.Icc 3 lam := by
        ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [herase]
      simp only [Nat.cast_ofNat, ↓reduceIte]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjne2 : (j : ℝ) ≠ 2 := by exact_mod_cast (by omega : j ≠ 2)
        simp only [hjne2, ↓reduceIte]
        ring
    have htail_eq :
        (∑ j ∈ Finset.Icc 2 lam,
          (Nat.choose lam j : ℝ) * γ ^ j *
            ((Real.exp ε₀ - Real.exp (-ε₀)) ^ (j : ℝ) *
              Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀))))) =
        generalUpsilon n k ε₀ lam := by
      have hbinom := add_pow (γ * c) (1 : ℝ) lam
      rw [add_comm (γ * c) 1] at hbinom
      have hrange :
          (∑ j ∈ Finset.range (lam + 1), (γ * c) ^ j * (1 : ℝ) ^ (lam - j) * (lam.choose j : ℝ)) =
          1 + (lam : ℝ) * γ * c +
            ∑ j ∈ Finset.Icc 2 lam, (Nat.choose lam j : ℝ) * γ ^ j * c ^ j := by
        have h0mem : 0 ∈ Finset.range (lam + 1) := Finset.mem_range.mpr (by omega)
        have h1mem : 1 ∈ (Finset.range (lam + 1)).erase 0 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
        have herase01 : ((Finset.range (lam + 1)).erase 0).erase 1 = Finset.Icc 2 lam := by
          ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
        rw [herase01]
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
          Nat.choose_one_right]
        rw [← add_assoc]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow]
          ring
      have hsum_icc :
          (∑ j ∈ Finset.Icc 2 lam, (Nat.choose lam j : ℝ) * γ ^ j * c ^ j) =
            (1 + γ * c) ^ lam - 1 - (lam : ℝ) * γ * c := by
        have h1 : (1 + γ * c) ^ lam =
            1 + (lam : ℝ) * γ * c +
              ∑ j ∈ Finset.Icc 2 lam, (Nat.choose lam j : ℝ) * γ ^ j * c ^ j :=
          hbinom.trans hrange
        linarith
      calc
        (∑ j ∈ Finset.Icc 2 lam,
            (Nat.choose lam j : ℝ) * γ ^ j *
              ((Real.exp ε₀ - Real.exp (-ε₀)) ^ (j : ℝ) *
                Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀)))))
          = (∑ j ∈ Finset.Icc 2 lam, (Nat.choose lam j : ℝ) * γ ^ j * c ^ j) *
              Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hc_eq, Real.rpow_natCast]
            ring
        _ = ((1 + γ * c) ^ lam - 1 - (lam : ℝ) * γ * c) *
              Real.exp (-(((k : ℝ) - 1) / (8 * Real.exp ε₀))) := by rw [hsum_icc]
        _ = generalUpsilon n k ε₀ lam := rfl
    rw [hsplit_term, hmain_split, htail_eq]
  have heq_bound :
      (1 / ((lam : ℝ) - 1)) *
        Real.log (1 + ∑ j ∈ Finset.Icc 2 lam, (Nat.choose lam j : ℝ) * γ ^ j * ζ (j : ℝ) ^ j) =
      generalUpperBound n k ε₀ lam := by
    rw [hIcc_split]
    unfold generalUpperBound
    dsimp only [γ]
    ring_nf
  rwa [heq_bound] at hsub

end UpperBound

section LowerBound

/-- Binary randomized response (2RR) kernel `Bool → Fin 2 → ℝ` with privacy parameter `ε₀`,
defined via `bernoulliRandomizedResponse`. -/
noncomputable def rr2Kernel (ε₀ : ℝ) (x : Bool) (b : Fin 2) : ℝ :=
  bernoulliRandomizedResponse (n := 1) true ε₀ (fun _ : Fin 1 ↦ x) (b == 1)

/-- Unfolding formula for `rr2Kernel`. -/
lemma rr2Kernel_def (ε₀ : ℝ) (x : Bool) (b : Fin 2) :
    rr2Kernel ε₀ x b =
      bernoulliRandomizedResponse (n := 1) true ε₀ (fun _ : Fin 1 ↦ x) (b == 1) :=
  rfl

lemma isDiscreteMarkovKernel_rr2Kernel (ε₀ : ℝ) : IsDiscreteMarkovKernel (rr2Kernel ε₀) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x b ↦
    (isDiscreteMarkovKernel_bernoulliRandomizedResponse (n := 1) true ε₀).nonneg _ _, fun x ↦ ?_⟩
  rw [Fin.sum_univ_two]
  have hsum :=
    (isDiscreteMarkovKernel_bernoulliRandomizedResponse (n := 1) true ε₀).sum_eq_one
      (fun _ : Fin 1 ↦ x)
  rw [Fintype.sum_bool] at hsum
  have h0 : ((0 : Fin 2) == (1 : Fin 2)) = false := by decide
  have h1 : ((1 : Fin 2) == (1 : Fin 2)) = true := by decide
  simp only [rr2Kernel, h0, h1]
  linarith

lemma isLocalDP_rr2Kernel {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) : isLocalDP (rr2Kernel ε₀) ε₀ := by
  rw [isLocalDP_iff_pointwise]
  intro x₁ x₂ b
  have hpure := isPureDP_bernoulliRandomizedResponse (n := 1) true hε₀
  rw [isPureDP_iff, isApproxDP_iff] at hpure
  have hadj : AdjacentDatasets (fun _ : Fin 1 ↦ x₁) (fun _ : Fin 1 ↦ x₂) :=
    (adjacentDatasets_iff _ _).mpr ⟨0, fun i hi ↦ absurd (Subsingleton.elim i 0) hi⟩
  have hsing := hpure hadj {(b == 1)}
  simpa [rr2Kernel] using hsing

/-- Binomial probability mass $\binom{k}{m} p^m (1 - p)^{k - m}$. -/
noncomputable def binomialMass (k : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m)

/-- Unfolding formula for `binomialMass`. -/
lemma binomialMass_def (k : ℕ) (p : ℝ) (m : ℕ) :
    binomialMass k p m = (Nat.choose k m : ℝ) * p ^ m * (1 - p) ^ (k - m) :=
  rfl

/-- Shifted single-flip binomial mixture $\mu_1(m)$:
$(1 - p) \binom{k - 1}{m - 1} p^{m - 1} (1 - p)^{k - m} +
p \binom{k - 1}{m} p^m (1 - p)^{k - m - 1}$. -/
noncomputable def lowerBoundMu1 (k : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  (if 1 ≤ m then (1 - p) * binomialMass (k - 1) p (m - 1) else 0) +
  (if m ≤ k - 1 then p * binomialMass (k - 1) p m else 0)

/-- Unfolding formula for `lowerBoundMu1`. -/
lemma lowerBoundMu1_def (k : ℕ) (p : ℝ) (m : ℕ) :
    lowerBoundMu1 k p m =
      (if 1 ≤ m then (1 - p) * binomialMass (k - 1) p (m - 1) else 0) +
      (if m ≤ k - 1 then p * binomialMass (k - 1) p m else 0) :=
  rfl

/-- Rényi differential privacy lower bound for the $(n, k)$-subsampled shuffle mechanism under
binary randomized response:
$$\frac{1}{\lambda - 1}\log\!\left(1 + \binom{\lambda}{2}\gamma^2
\frac{(e^{\varepsilon_0} - 1)^2}{k e^{\varepsilon_0}} +
\sum_{j=3}^{\lambda} \binom{\lambda}{j}\gamma^j
\left(\frac{e^{2\varepsilon_0} - 1}{k e^{\varepsilon_0}}\right)^j
\mathbb{E}_{m \sim \mathrm{Bin}(k, p)}\!\left[\left(m - \frac{k}{e^{\varepsilon_0} + 1}\right)^j
\right]\right).$$ -/
noncomputable def generalLowerBound (n k : ℕ) (ε₀ : ℝ) (lam : ℕ) : ℝ :=
  let γ : ℝ := (k : ℝ) / (n : ℝ)
  let p : ℝ := 1 / (Real.exp ε₀ + 1)
  (1 / ((lam : ℝ) - 1)) *
    Real.log
      (1 + (Nat.choose lam 2 : ℝ) * γ ^ 2 *
        ((Real.exp ε₀ - 1) ^ 2 / ((k : ℝ) * Real.exp ε₀)) +
       ∑ j ∈ Finset.Icc 3 lam,
         (Nat.choose lam j : ℝ) * γ ^ j *
           (((Real.exp (2 * ε₀) - 1) / ((k : ℝ) * Real.exp ε₀)) ^ j *
             ∑ m ∈ Finset.range (k + 1),
               binomialMass k p m * ((m : ℝ) - (k : ℝ) / (Real.exp ε₀ + 1)) ^ j))

/-- Unfolding formula for `generalLowerBound`, with `let` bindings expanded for `rw`. -/
lemma generalLowerBound_def (n k : ℕ) (ε₀ : ℝ) (lam : ℕ) :
    generalLowerBound n k ε₀ lam =
      (1 / ((lam : ℝ) - 1)) *
        Real.log
          (1 + (Nat.choose lam 2 : ℝ) * ((k : ℝ) / (n : ℝ)) ^ 2 *
            ((Real.exp ε₀ - 1) ^ 2 / ((k : ℝ) * Real.exp ε₀)) +
           ∑ j ∈ Finset.Icc 3 lam,
             (Nat.choose lam j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j *
               (((Real.exp (2 * ε₀) - 1) / ((k : ℝ) * Real.exp ε₀)) ^ j *
                 ∑ m ∈ Finset.range (k + 1),
                   binomialMass k (1 / (Real.exp ε₀ + 1)) m *
                     ((m : ℝ) - (k : ℝ) / (Real.exp ε₀ + 1)) ^ j)) :=
  rfl

/-- Likelihood-ratio identity for binary randomized response histograms:
for $1 \le k$, $m \le k$, and $p = \frac{1}{e^{\varepsilon_0} + 1}$,
$$\frac{\mu_1(m)}{\mu_0(m)} - 1 =
\left(\frac{e^{2\varepsilon_0} - 1}{k e^{\varepsilon_0}}\right)
\left(m - \frac{k}{e^{\varepsilon_0} + 1}\right).$$ -/
theorem lowerBoundMu1_ratio_sub_one {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) (ε₀ : ℝ) :
    let p : ℝ := 1 / (Real.exp ε₀ + 1)
    lowerBoundMu1 k p m / binomialMass k p m - 1 =
      ((Real.exp (2 * ε₀) - 1) / ((k : ℝ) * Real.exp ε₀)) *
        ((m : ℝ) - (k : ℝ) / (Real.exp ε₀ + 1)) := by
  intro p
  have hexp_pos : 0 < Real.exp ε₀ := Real.exp_pos ε₀
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have h1mp : 1 - p = Real.exp ε₀ / (Real.exp ε₀ + 1) := by
    dsimp only [p]
    field_simp
    ring
  have h1mp_pos : 0 < 1 - p := by rw [h1mp]; positivity
  have hchoose_pos : (0 : ℝ) < (Nat.choose k m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hmu0_pos : 0 < binomialMass k p m := by
    dsimp only [binomialMass]
    positivity
  have hterm1 :
      (if 1 ≤ m then (1 - p) * binomialMass (k - 1) p (m - 1) else 0) / binomialMass k p m =
        ((m : ℝ) / (k : ℝ)) * Real.exp ε₀ := by
    by_cases hm1 : 1 ≤ m
    · simp only [hm1, ↓reduceIte, binomialMass]
      have hk_sub : (k - 1) - (m - 1) = k - m := by omega
      have hp_pow : p ^ m = p * p ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
      have hch_rel : (m : ℝ) * (Nat.choose k m : ℝ) =
          (k : ℝ) * (Nat.choose (k - 1) (m - 1) : ℝ) := by
        have hnat : k * Nat.choose (k - 1) (m - 1) = Nat.choose k m * m := by
          have := Nat.add_one_mul_choose_eq (k - 1) (m - 1)
          rwa [Nat.sub_add_cancel hk, Nat.sub_add_cancel hm1] at this
        have hcast : (k : ℝ) * (Nat.choose (k - 1) (m - 1) : ℝ) =
            (Nat.choose k m : ℝ) * (m : ℝ) := by exact_mod_cast hnat
        linarith
      have hratio_p : (1 - p) / p = Real.exp ε₀ := by
        rw [h1mp]
        dsimp only [p]
        field_simp
      rw [hk_sub, hp_pow]
      have hch_ne : (Nat.choose k m : ℝ) ≠ 0 := hchoose_pos.ne'
      have hp_pow_ne : p ^ (m - 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
      have h1mp_pow_ne : (1 - p) ^ (k - m) ≠ 0 := pow_ne_zero _ h1mp_pos.ne'
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      calc
        ((1 - p) * ((Nat.choose (k - 1) (m - 1) : ℝ) * p ^ (m - 1) * (1 - p) ^ (k - m))) /
            ((Nat.choose k m : ℝ) * (p * p ^ (m - 1)) * (1 - p) ^ (k - m))
          = ((Nat.choose (k - 1) (m - 1) : ℝ) / (Nat.choose k m : ℝ)) * ((1 - p) / p) := by
            field_simp [hch_ne, hp_pos.ne', hp_pow_ne, h1mp_pow_ne]
        _ = ((m : ℝ) / (k : ℝ)) * Real.exp ε₀ := by
            rw [hratio_p]
            congr 1
            field_simp [hch_ne, hk_ne]
            linarith
    · have hm0 : m = 0 := by omega
      simp [hm0]
  have hterm2 :
      (if m ≤ k - 1 then p * binomialMass (k - 1) p m else 0) / binomialMass k p m =
        (((k : ℝ) - (m : ℝ)) / (k : ℝ)) * Real.exp (-ε₀) := by
    by_cases hmk1 : m ≤ k - 1
    · simp only [hmk1, ↓reduceIte, binomialMass]
      have hk_sub : k - m = (k - 1 - m) + 1 := by omega
      have h1mp_pow : (1 - p) ^ (k - m) = (1 - p) * (1 - p) ^ (k - 1 - m) := by
        rw [hk_sub, pow_succ']
      have hch_rel : ((k : ℝ) - (m : ℝ)) * (Nat.choose k m : ℝ) =
          (k : ℝ) * (Nat.choose (k - 1) m : ℝ) := by
        have hnat : (k - m) * Nat.choose k m = k * Nat.choose (k - 1) m := by
          have h1 := Nat.choose_succ_right_eq k m
          have h3 := Nat.add_one_mul_choose_eq (k - 1) m
          rw [Nat.sub_add_cancel hk] at h3
          linarith
        have hcast : (((k - m : ℕ) : ℝ)) * (Nat.choose k m : ℝ) =
            (k : ℝ) * (Nat.choose (k - 1) m : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub hm] at hcast
      have hratio_p : p / (1 - p) = Real.exp (-ε₀) := by
        rw [h1mp, Real.exp_neg]
        dsimp only [p]
        field_simp
      rw [h1mp_pow]
      have hch_ne : (Nat.choose k m : ℝ) ≠ 0 := hchoose_pos.ne'
      have hp_pow_ne : p ^ m ≠ 0 := pow_ne_zero _ hp_pos.ne'
      have h1mp_pow_ne : (1 - p) ^ (k - 1 - m) ≠ 0 := pow_ne_zero _ h1mp_pos.ne'
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      calc
        (p * ((Nat.choose (k - 1) m : ℝ) * p ^ m * (1 - p) ^ (k - 1 - m))) /
            ((Nat.choose k m : ℝ) * p ^ m * ((1 - p) * (1 - p) ^ (k - 1 - m)))
          = ((Nat.choose (k - 1) m : ℝ) / (Nat.choose k m : ℝ)) * (p / (1 - p)) := by
            field_simp [hch_ne, h1mp_pos.ne', hp_pow_ne, h1mp_pow_ne]
        _ = (((k : ℝ) - (m : ℝ)) / (k : ℝ)) * Real.exp (-ε₀) := by
            rw [hratio_p]
            congr 1
            field_simp [hch_ne, hk_ne]
            linarith
    · have hmk : m = k := by omega
      rw [ite_eq_right hmk1, zero_div, hmk, sub_self, zero_div, zero_mul]
  unfold lowerBoundMu1
  rw [add_div, hterm1, hterm2, Real.exp_neg, show 2 * ε₀ = ε₀ + ε₀ by ring, Real.exp_add]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hexp1_ne : Real.exp ε₀ + 1 ≠ 0 := by positivity
  field_simp [hk_ne, hexp_pos.ne', hexp1_ne]
  ring

private lemma sum_binomialMass_eq_one (k : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (k + 1), binomialMass k p m = 1 := by
  calc
    ∑ m ∈ Finset.range (k + 1), binomialMass k p m
      = ∑ m ∈ Finset.range (k + 1), p ^ m * (1 - p) ^ (k - m) * (Nat.choose k m : ℝ) :=
        Finset.sum_congr rfl fun m _ ↦ by dsimp only [binomialMass]; ring
    _ = (p + (1 - p)) ^ k := (add_pow p (1 - p) k).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

private lemma sum_binomialMass_mul_sub_mean_eq_zero (k : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (k + 1), binomialMass k p m * ((m : ℝ) - (k : ℝ) * p) = 0 := by
  cases k with
  | zero => simp [binomialMass]
  | succ k' =>
    have hsum_m :
        (∑ m ∈ Finset.range (k' + 2), binomialMass (k' + 1) p m * (m : ℝ)) =
          ((k' + 1 : ℕ) : ℝ) * p := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hterm : ∀ m ∈ Finset.range (k' + 1),
          binomialMass (k' + 1) p (m + 1) * ((m + 1 : ℕ) : ℝ) =
            ((k' + 1 : ℕ) : ℝ) * p * binomialMass k' p m := by
        intro m _
        dsimp only [binomialMass]
        have hch : (Nat.choose (k' + 1) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
            ((k' + 1 : ℕ) : ℝ) * (Nat.choose k' m : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq k' m).symm
        have hsub : k' + 1 - (m + 1) = k' - m := by omega
        rw [hsub, pow_succ']
        calc
          (Nat.choose (k' + 1) (m + 1) : ℝ) * (p * p ^ m) * (1 - p) ^ (k' - m) *
              ((m + 1 : ℕ) : ℝ)
            = ((Nat.choose (k' + 1) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) * p * p ^ m *
                (1 - p) ^ (k' - m) := by ring
          _ = ((k' + 1 : ℕ) : ℝ) * p * ((Nat.choose k' m : ℝ) * p ^ m * (1 - p) ^ (k' - m)) := by
              rw [hch]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomialMass_eq_one, mul_one]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_binomialMass_eq_one, one_mul]
    linarith

private lemma sum_binomialMass_mul_sub_mean_sq (k : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (k + 1), binomialMass k p m * ((m : ℝ) - (k : ℝ) * p) ^ 2 =
      (k : ℝ) * p * (1 - p) := by
  have hsum_m :
      (∑ m ∈ Finset.range (k + 1), binomialMass k p m * (m : ℝ)) = (k : ℝ) * p := by
    have h0 := sum_binomialMass_mul_sub_mean_eq_zero k p
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_binomialMass_eq_one,
      one_mul] at h0
    linarith
  have hsum_mm1 :
      (∑ m ∈ Finset.range (k + 1), binomialMass k p m * ((m : ℝ) * ((m : ℝ) - 1))) =
        (k : ℝ) * ((k : ℝ) - 1) * p ^ 2 := by
    cases k with
    | zero => simp [binomialMass]
    | succ k' =>
      cases k' with
      | zero =>
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [binomialMass]
      | succ k'' =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, Nat.cast_one, sub_self]
        have hterm : ∀ m ∈ Finset.range (k'' + 1),
            binomialMass (k'' + 2) p (m + 2) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) =
              ((k'' + 2 : ℕ) : ℝ) * (((k'' + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
                binomialMass k'' p m := by
          intro m _
          dsimp only [binomialMass]
          have hch1 : (Nat.choose (k'' + 2) (m + 2) : ℝ) * ((m + 2 : ℕ) : ℝ) =
              ((k'' + 2 : ℕ) : ℝ) * (Nat.choose (k'' + 1) (m + 1) : ℝ) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq (k'' + 1) (m + 1)).symm
          have hch2 : (Nat.choose (k'' + 1) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
              ((k'' + 1 : ℕ) : ℝ) * (Nat.choose k'' m : ℝ) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq k'' m).symm
          have hsub : k'' + 2 - (m + 2) = k'' - m := by omega
          have hm1 : (((m + 2 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
          have hk1 : (((k'' + 2 : ℕ) : ℝ) - 1) = ((k'' + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hsub, hm1, hk1, pow_succ', pow_succ']
          calc
            (Nat.choose (k'' + 2) (m + 2) : ℝ) * (p * (p * p ^ m)) * (1 - p) ^ (k'' - m) *
                (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))
              = ((Nat.choose (k'' + 2) (m + 2) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
                  ((m + 1 : ℕ) : ℝ) * p ^ 2 * p ^ m * (1 - p) ^ (k'' - m) := by ring
            _ = ((k'' + 2 : ℕ) : ℝ) *
                  ((Nat.choose (k'' + 1) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
                  p ^ 2 * p ^ m * (1 - p) ^ (k'' - m) := by rw [hch1]; ring
            _ = ((k'' + 2 : ℕ) : ℝ) * ((k'' + 1 : ℕ) : ℝ) * p ^ 2 *
                  ((Nat.choose k'' m : ℝ) * p ^ m * (1 - p) ^ (k'' - m)) := by rw [hch2]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomialMass_eq_one, mul_one]
  have hsq_expand :
      (∑ m ∈ Finset.range (k + 1), binomialMass k p m * ((m : ℝ) - (k : ℝ) * p) ^ 2) =
      (∑ m ∈ Finset.range (k + 1), binomialMass k p m * ((m : ℝ) * ((m : ℝ) - 1))) +
      (1 - 2 * (k : ℝ) * p) *
        (∑ m ∈ Finset.range (k + 1), binomialMass k p m * (m : ℝ)) +
      ((k : ℝ) * p) ^ 2 * (∑ m ∈ Finset.range (k + 1), binomialMass k p m) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsq_expand, hsum_mm1, hsum_m, sum_binomialMass_eq_one]
  ring

/-- On the all-zeros dataset, `shuffleMech (rr2Kernel ε₀)` produces `Bin(k, p)` ones. -/
private lemma shuffleMech_rr2_zeros {k : ℕ} (ε₀ : ℝ) (h : histogramSet 2 k) :
    shuffleMech (rr2Kernel ε₀) (fun _ : Fin k ↦ false) h =
      binomialMass k (1 / (Real.exp ε₀ + 1)) (h.1 1) := by
  have hsum_h : h.1 0 + h.1 1 = k := by
    simpa [Fin.sum_univ_two] using mem_histogramSet_iff.mp h.2
  have hm_le : h.1 1 ≤ k := by omega
  have h0_eq : h.1 0 = k - h.1 1 := by omega
  have h01 : ((0 : Fin 2) == (1 : Fin 2)) = false := by decide
  have h11 : ((1 : Fin 2) == (1 : Fin 2)) = true := by decide
  have hr0 : rr2Kernel ε₀ false 0 = 1 - 1 / (Real.exp ε₀ + 1) := by
    dsimp only [rr2Kernel]
    rw [h01, bernoulliRandomizedResponse_eq_ite]
    simp only [Bool.false_eq_true, decide_false, ↓reduceIte]
    have hexp_ne : Real.exp ε₀ + 1 ≠ 0 := by positivity
    field_simp [hexp_ne]
    ring
  have hr1 : rr2Kernel ε₀ false 1 = 1 / (Real.exp ε₀ + 1) := by
    dsimp only [rr2Kernel]
    rw [h11, bernoulliRandomizedResponse_eq_ite]
    simp only [Bool.false_eq_true, decide_false, Bool.true_eq_false, ↓reduceIte]
    ring
  have hmw := TauCeti.Probability.multinomialWeightReal_def
    (fun j : Fin 2 ↦ (⟨rr2Kernel ε₀ false j,
      (isDiscreteMarkovKernel_rr2Kernel ε₀).nonneg false j⟩ : NNReal)) h.1
  rw [shuffleMech_const_eq_multinomialWeightReal (isDiscreteMarkovKernel_rr2Kernel ε₀) false h,
    hmw, Fin.prod_univ_two]
  have hmult_choose : Nat.multinomial Finset.univ h.1 = Nat.choose k (h.1 1) := by
    have hs := Nat.multinomial_spec (Finset.univ : Finset (Fin 2)) h.1
    rw [Fin.sum_univ_two, hsum_h, Fin.prod_univ_two, h0_eq] at hs
    have hc := Nat.choose_mul_factorial_mul_factorial hm_le
    have hfac_pos : 0 < (k - h.1 1).factorial * (h.1 1).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hfac_pos
    calc
      Nat.multinomial Finset.univ h.1 * ((k - h.1 1).factorial * (h.1 1).factorial)
        = ((k - h.1 1).factorial * (h.1 1).factorial) * Nat.multinomial Finset.univ h.1 :=
          mul_comm _ _
      _ = k.factorial := hs
      _ = Nat.choose k (h.1 1) * (h.1 1).factorial * (k - h.1 1).factorial := hc.symm
      _ = Nat.choose k (h.1 1) * ((k - h.1 1).factorial * (h.1 1).factorial) := by ring
  change (Nat.multinomial Finset.univ h.1 : ℝ) *
      (rr2Kernel ε₀ false 0 ^ h.1 0 * rr2Kernel ε₀ false 1 ^ h.1 1) = _
  rw [hmult_choose, h0_eq, hr0, hr1]
  dsimp only [binomialMass]
  ring

/-- On a dataset of length `m + 1` with a single `true` at `Fin.last m` and `false` elsewhere,
`shuffleMech (rr2Kernel ε₀)` equals `lowerBoundMu1 (m + 1) (1 / (e^{ε₀} + 1)) (h.1 1)`. -/
private lemma shuffleMech_rr2_single_last_succ (m : ℕ) (ε₀ : ℝ) (h : histogramSet 2 (m + 1)) :
    shuffleMech (rr2Kernel ε₀) (specialDataset m false true) h =
      lowerBoundMu1 (m + 1) (1 / (Real.exp ε₀ + 1)) (h.1 1) := by
  have hsum_h : h.1 0 + h.1 1 = m + 1 := by
    simpa [Fin.sum_univ_two] using mem_histogramSet_iff.mp h.2
  let p : ℝ := 1 / (Real.exp ε₀ + 1)
  have h01 : ((0 : Fin 2) == (1 : Fin 2)) = false := by decide
  have h11 : ((1 : Fin 2) == (1 : Fin 2)) = true := by decide
  have hr0 : rr2Kernel ε₀ true 0 = p := by
    dsimp only [rr2Kernel, p]
    rw [h01, bernoulliRandomizedResponse_eq_ite]
    simp only [decide_true, Bool.false_eq_true, ↓reduceIte]
    ring
  have hr1 : rr2Kernel ε₀ true 1 = 1 - p := by
    dsimp only [rr2Kernel, p]
    rw [h11, bernoulliRandomizedResponse_eq_ite]
    simp only [decide_true, ↓reduceIte]
    have hexp_ne : Real.exp ε₀ + 1 ≠ 0 := by positivity
    field_simp [hexp_ne]
    ring
  rw [shuffleMech_special_eq_sum_last (isDiscreteMarkovKernel_rr2Kernel ε₀) false true h,
    Fin.sum_univ_two, hr0, hr1]
  have hterm1 :
      (if 1 ≤ h.1 1 then
        TauCeti.Probability.multinomialWeightReal
          (fun j : Fin 2 ↦ ⟨rr2Kernel ε₀ false j, (isDiscreteMarkovKernel_rr2Kernel ε₀).nonneg _ _⟩)
          (fun j : Fin 2 ↦ h.1 j - if j = 1 then 1 else 0)
      else 0) =
      if 1 ≤ h.1 1 then binomialMass m p (h.1 1 - 1) else 0 := by
    by_cases hb : 1 ≤ h.1 1
    · simp only [hb, ↓reduceIte]
      let h' : histogramSet 2 m :=
        ⟨fun j : Fin 2 ↦ h.1 j - if j = 1 then 1 else 0, by
          rw [mem_histogramSet_iff, Fin.sum_univ_two]
          simp only [zero_ne_one, ↓reduceIte]
          omega⟩
      have heq := shuffleMech_rr2_zeros ε₀ h'
      rw [shuffleMech_const_eq_multinomialWeightReal (isDiscreteMarkovKernel_rr2Kernel ε₀) false h']
        at heq
      have h1' : h'.1 1 = h.1 1 - 1 := by simp [h']
      rw [h1'] at heq
      exact heq
    · simp [hb]
  have hterm0 :
      (if 1 ≤ h.1 0 then
        TauCeti.Probability.multinomialWeightReal
          (fun j : Fin 2 ↦ ⟨rr2Kernel ε₀ false j, (isDiscreteMarkovKernel_rr2Kernel ε₀).nonneg _ _⟩)
          (fun j : Fin 2 ↦ h.1 j - if j = 0 then 1 else 0)
      else 0) =
      if h.1 1 ≤ m then binomialMass m p (h.1 1) else 0 := by
    by_cases hb : 1 ≤ h.1 0
    · have hb' : h.1 1 ≤ m := by omega
      simp only [hb, hb', ↓reduceIte]
      let h' : histogramSet 2 m :=
        ⟨fun j : Fin 2 ↦ h.1 j - if j = 0 then 1 else 0, by
          rw [mem_histogramSet_iff, Fin.sum_univ_two]
          simp only [one_ne_zero, ↓reduceIte]
          omega⟩
      have heq := shuffleMech_rr2_zeros ε₀ h'
      rw [shuffleMech_const_eq_multinomialWeightReal (isDiscreteMarkovKernel_rr2Kernel ε₀) false h']
        at heq
      have h1' : h'.1 1 = h.1 1 := by simp [h']
      rw [h1'] at heq
      exact heq
    · have hb' : ¬ h.1 1 ≤ m := by omega
      simp [hb, hb']
  rw [hterm0, hterm1]
  unfold lowerBoundMu1
  simp only [Nat.add_sub_cancel]
  dsimp only [p]
  split_ifs <;> ring

/-- Worst-case Rényi differential privacy lower bound for the $(n, k)$-subsampled shuffle
mechanism: for any $1 \le k \le n$, $\varepsilon_0 \ge 0$, and integer $\lambda \ge 2$, there
exist an $\varepsilon_0$-LDP discrete Markov kernel
$\mathcal{R} : \mathrm{Bool} \to \mathrm{Fin}\,2 \to \mathbb{R}$ (binary randomized response) and
neighboring datasets $\mathcal{D}', \mathcal{D} \in \mathrm{Bool}^n$ such that the Rényi divergence
of order $\lambda$ between the $(n, k)$-subsampled shuffle mechanism outputs on $\mathcal{D}'$ and
$\mathcal{D}$ is at least $\mathrm{generalLowerBound}(n, k, \varepsilon_0, \lambda)$, and
consequently every $(\lambda, \varepsilon)$-RDP bound for $\mathcal{M}$ satisfies
$\mathrm{generalLowerBound}(n, k, \varepsilon_0, \lambda) \le \varepsilon$. -/
theorem exists_subsampledShuffleMech_rdp_ge {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (lam : ℕ) (hlam : 2 ≤ lam) :
    ∃ (R : Bool → Fin 2 → ℝ) (hR : IsDiscreteMarkovKernel R),
      isLocalDP R ε₀ ∧
      ∃ D' D : Fin n → Bool, HammingDistOne D' D ∧
        ENNReal.ofReal (generalLowerBound n k ε₀ lam) ≤
          @renyiDiv (histogramSet 2 k) ⊤ (ENNReal.ofReal (lam : ℝ))
            (@IsDiscreteMarkovKernel.toMeasure _ (histogramSet 2 k) _ ⊤ _
              (isDiscreteMarkovKernel_subsampledShuffleMech hkn hR) D')
            (@IsDiscreteMarkovKernel.toMeasure _ (histogramSet 2 k) _ ⊤ _
              (isDiscreteMarkovKernel_subsampledShuffleMech hkn hR) D) ∧
        ∀ ε : ℝ,
          isRenyiDP (isDiscreteMarkovKernel_subsampledShuffleMech hkn hR) (lam : ℝ) ε →
            generalLowerBound n k ε₀ lam ≤ ε := by
  classical
  refine ⟨rr2Kernel ε₀, isDiscreteMarkovKernel_rr2Kernel ε₀, isLocalDP_rr2Kernel hε₀, ?_⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let D : Fin n → Bool := fun _ ↦ false
  let D' : Fin n → Bool := Function.update D i₀ true
  have hAdj : HammingDistOne D' D := by
    rw [hammingDistOne_iff]
    refine ⟨i₀, ?_, fun i hi ↦ Function.update_of_ne hi _ _⟩
    simp [D', D]
  refine ⟨D', D, hAdj, ?_⟩
  let p : ℝ := 1 / (Real.exp ε₀ + 1)
  let γ : ℝ := (k : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < Real.exp ε₀ := Real.exp_pos ε₀
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have h1mp : 1 - p = Real.exp ε₀ / (Real.exp ε₀ + 1) := by
    dsimp only [p]; field_simp; ring
  have h1mp_pos : 0 < 1 - p := by rw [h1mp]; positivity
  -- Evaluate `subsampledShuffleMech` on `D` and `D'`.
  have hMD : ∀ h : histogramSet 2 k,
      subsampledShuffleMech n k (rr2Kernel ε₀) D h = binomialMass k p (h.1 1) := by
    intro h
    rw [subsampledShuffleMech_def]
    have hconst : ∀ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
        shuffleMech (rr2Kernel ε₀)
          (fun i : Fin k ↦ D (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) h =
        binomialMass k p (h.1 1) := fun S _ ↦ shuffleMech_rr2_zeros ε₀ h
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hch_ne : (Nat.choose n k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    field_simp [hch_ne]
  have hMD' : ∀ h : histogramSet 2 k,
      subsampledShuffleMech n k (rr2Kernel ε₀) D' h =
        (1 - γ) * binomialMass k p (h.1 1) + γ * lowerBoundMu1 k p (h.1 1) := by
    intro h
    rw [subsampledShuffleMech_def,
      ← Finset.sum_filter_add_sum_filter_not _ (fun S : {S : Finset (Fin n) //
        S ∈ (Finset.univ : Finset (Fin n)).powersetCard k} ↦ i₀ ∈ S.1)]
    have hno_i0 :
        ∀ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard k).attach).filter
            (fun S ↦ i₀ ∉ S.1),
          shuffleMech (rr2Kernel ε₀)
            (fun i : Fin k ↦ D' (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) h =
          binomialMass k p (h.1 1) := by
      intro S hS
      have hni0 : i₀ ∉ S.1 := (Finset.mem_filter.mp hS).2
      have hScard : #S.1 = k := (Finset.mem_powersetCard.mp S.2).2
      have heq_ds : (fun u : Fin k ↦ D' (S.1.orderEmbOfFin hScard u)) = fun _ : Fin k ↦ false := by
        funext u
        have hne : S.1.orderEmbOfFin hScard u ≠ i₀ := fun heq ↦
          hni0 (heq ▸ S.1.orderEmbOfFin_mem hScard u)
        simp [D', D, Function.update_of_ne hne]
      rw [heq_ds]
      exact shuffleMech_rr2_zeros ε₀ h
    have hyes_i0 :
        ∀ S ∈ (((Finset.univ : Finset (Fin n)).powersetCard k).attach).filter
            (fun S ↦ i₀ ∈ S.1),
          shuffleMech (rr2Kernel ε₀)
            (fun i : Fin k ↦ D' (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) h =
          lowerBoundMu1 k p (h.1 1) := by
      intro S hS
      have hyi0 : i₀ ∈ S.1 := (Finset.mem_filter.mp hS).2
      have hScard : #S.1 = k := (Finset.mem_powersetCard.mp S.2).2
      let u₀ : Fin k := (S.1.orderIsoOfFin hScard).symm ⟨i₀, hyi0⟩
      have hu₀ : S.1.orderEmbOfFin hScard u₀ = i₀ :=
        congrArg Subtype.val ((S.1.orderIsoOfFin hScard).apply_symm_apply ⟨i₀, hyi0⟩)
      have hk1 : (k - 1) + 1 = k := by omega
      let σ : Equiv.Perm (Fin k) := Equiv.swap u₀ ⟨k - 1, by omega⟩
      have hperm :
          shuffleMech (rr2Kernel ε₀) (fun u : Fin k ↦ D' (S.1.orderEmbOfFin hScard u)) h =
            shuffleMech (rr2Kernel ε₀)
              (fun u : Fin k ↦ D' (S.1.orderEmbOfFin hScard (σ u))) h := by
        simp only [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def]
        refine Finset.sum_bij (fun (y : Fin k → Fin 2) _ ↦ y ∘ σ)
          (fun y hy ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, msgHistogram_comp_perm] at hy ⊢
            exact hy)
          (fun y₁ _ y₂ _ heq ↦ by funext i; simpa using congrFun heq (σ.symm i))
          (fun y' hy' ↦ ⟨y' ∘ σ.symm, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              msgHistogram_comp_perm] at hy' ⊢
            exact hy', by funext i; simp⟩)
          (fun y _ ↦ (Fintype.prod_equiv σ _ _ fun u ↦ rfl).symm)
      rw [hperm]
      have heq_spec :
          (fun u : Fin k ↦ D' (S.1.orderEmbOfFin hScard (σ u))) =
            specialDataset (k - 1) false true ∘ (finCongr hk1.symm) := by
        funext u
        by_cases hu : u = ⟨k - 1, by omega⟩
        · subst hu
          have hσu : σ ⟨k - 1, by omega⟩ = u₀ := Equiv.swap_apply_right _ _
          simp only [Function.comp_apply, hσu, hu₀, D', Function.update_self]
          have hlast : finCongr hk1.symm ⟨k - 1, by omega⟩ = Fin.last (k - 1) := by
            ext; simp
          rw [hlast]
          simp [specialDataset_def, Fin.lastCases_last]
        · have hσu : σ u ≠ u₀ := by
            intro heq
            apply hu
            exact σ.injective (heq.trans (Equiv.swap_apply_right _ _).symm)
          have hne_i0 : S.1.orderEmbOfFin hScard (σ u) ≠ i₀ := fun heq ↦
            hσu ((S.1.orderEmbOfFin hScard).injective (heq.trans hu₀.symm))
          simp only [Function.comp_apply, D', D, Function.update_of_ne hne_i0]
          have hne_last : finCongr hk1.symm u ≠ Fin.last (k - 1) := by
            intro heq
            apply hu
            ext
            simpa using congrArg Fin.val heq
          obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne_last
          rw [← hj]
          simp [specialDataset_def]
      let h_succ : histogramSet 2 ((k - 1) + 1) :=
        ⟨h.1, by rw [mem_histogramSet_iff, hk1]; exact mem_histogramSet_iff.mp h.2⟩
      have hcong_eq :
          shuffleMech (rr2Kernel ε₀)
              (specialDataset (k - 1) false true ∘ (finCongr hk1.symm)) h =
            shuffleMech (rr2Kernel ε₀) (specialDataset (k - 1) false true) h_succ := by
        simp only [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def]
        refine Finset.sum_bij
          (fun (y : Fin k → Fin 2) _ ↦ y ∘ finCongr hk1)
          (fun y hy ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_succ] at hy ⊢
            ext j
            rw [msgHistogram_apply, ← congrFun hy j, msgHistogram_apply]
            exact Finset.card_bij (fun (u : Fin (k - 1 + 1)) _ ↦ finCongr hk1 u)
              (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
              (fun _ _ _ _ h ↦ (finCongr hk1).injective h)
              (fun i hi ↦ ⟨(finCongr hk1).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa using (Finset.mem_filter.mp hi).2⟩, by simp⟩))
          (fun y₁ _ y₂ _ heq ↦ by
            funext i
            simpa using congrFun heq ((finCongr hk1).symm i))
          (fun y' hy' ↦ ⟨y' ∘ (finCongr hk1).symm,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              ext j
              rw [msgHistogram_apply,
                ← congrFun (Finset.mem_filter.mp hy').2 j, msgHistogram_apply]
              exact Finset.card_bij (fun (u : Fin k) _ ↦ (finCongr hk1).symm u)
                (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ _ _ h ↦ (finCongr hk1).symm.injective h)
                (fun i hi ↦ ⟨finCongr hk1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa using (Finset.mem_filter.mp hi).2⟩, by simp⟩)⟩,
            by funext i; simp⟩)
          (fun y _ ↦
            (Fintype.prod_equiv (finCongr hk1)
              (fun u ↦ rr2Kernel ε₀ (specialDataset (k - 1) false true u) (y (finCongr hk1 u)))
              (fun i ↦ rr2Kernel ε₀ ((specialDataset (k - 1) false true ∘ (finCongr hk1.symm)) i)
                (y i))
              (fun u ↦ by simp)).symm)
      rw [heq_spec, hcong_eq, shuffleMech_rr2_single_last_succ (k - 1) ε₀ h_succ]
      change lowerBoundMu1 (k - 1 + 1) p (h.1 1) = lowerBoundMu1 k p (h.1 1)
      rw [hk1]
    -- Count attached subsets containing `i₀` vs not containing `i₀`.
    have hcard_yes :
        #((((Finset.univ : Finset (Fin n)).powersetCard k).attach).filter
          (fun S ↦ i₀ ∈ S.1)) = Nat.choose (n - 1) (k - 1) := by
      have himg :
          ((Finset.univ.erase i₀ : Finset (Fin n)).powersetCard (k - 1)).image (insert i₀) =
            ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ i₀ ∈ S) := by
        ext S
        simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_erase,
          Finset.mem_filter]
        constructor
        · rintro ⟨T, ⟨⟨_, hni0⟩, hTcard⟩, rfl⟩
          exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hni0, hTcard]; omega⟩,
            Finset.mem_insert_self _ _⟩
        · rintro ⟨⟨_, hScard⟩, hi0S⟩
          refine ⟨S.erase i₀, ⟨⟨Finset.subset_univ _, Finset.notMem_erase _ _⟩, ?_⟩,
            Finset.insert_erase hi0S⟩
          rw [Finset.card_erase_of_mem hi0S, hScard]
      have hattach_card :
          #((((Finset.univ : Finset (Fin n)).powersetCard k).attach).filter
            (fun S ↦ i₀ ∈ S.1)) =
          #(((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ i₀ ∈ S)) := by
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
        congr 1
        ext S
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right,
          Finset.mem_powersetCard, Finset.subset_univ]
        tauto
      rw [hattach_card, ← himg, Finset.card_image_of_injOn, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : i₀ ∉ T₁ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hT₁).1).2
      have h2 : i₀ ∉ T₂ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hT₂).1).2
      have h1' : (insert i₀ T₁).erase i₀ = T₁ := Finset.erase_insert h1
      have h2' : (insert i₀ T₂).erase i₀ = T₂ := Finset.erase_insert h2
      rw [← h1', ← h2', heq]
    have hcard_no :
        #((((Finset.univ : Finset (Fin n)).powersetCard k).attach).filter
          (fun S ↦ i₀ ∉ S.1)) = Nat.choose n k - Nat.choose (n - 1) (k - 1) := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := ((Finset.univ : Finset (Fin n)).powersetCard k).attach) (p := fun S ↦ i₀ ∈ S.1)
      rw [hcard_yes, Finset.card_attach, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hgamma_eq :
        (Nat.choose (n - 1) (k - 1) : ℝ) / (Nat.choose n k : ℝ) = γ := by
      have hnat : n * Nat.choose (n - 1) (k - 1) = Nat.choose n k * k := by
        have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        rwa [Nat.sub_add_cancel (hk.trans hkn), Nat.sub_add_cancel hk] at this
      have hcast : (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) =
          (Nat.choose n k : ℝ) * (k : ℝ) := by exact_mod_cast hnat
      have hch_ne : (Nat.choose n k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      dsimp only [γ]
      field_simp [hn_pos.ne', hch_ne]
      linarith
    have h1mgamma_eq :
        ((Nat.choose n k - Nat.choose (n - 1) (k - 1) : ℕ) : ℝ) / (Nat.choose n k : ℝ) =
          1 - γ := by
      have hle_ch : Nat.choose (n - 1) (k - 1) ≤ Nat.choose n k := by
        have h1 : Nat.choose (n - 1) (k - 1) + Nat.choose (n - 1) k = Nat.choose n k := by
          have := Nat.choose_succ_succ' (n - 1) (k - 1)
          rw [Nat.sub_add_cancel (hk.trans hkn), Nat.sub_add_cancel hk] at this
          exact this.symm
        omega
      rw [Nat.cast_sub hle_ch, sub_div, div_self
        (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'), hgamma_eq]
    rw [Finset.sum_congr rfl hyes_i0, Finset.sum_congr rfl hno_i0,
      Finset.sum_const, Finset.sum_const, hcard_yes, hcard_no, nsmul_eq_mul, nsmul_eq_mul]
    have hch_ne : (Nat.choose n k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    calc
      ((Nat.choose n k : ℝ)⁻¹) *
          ((Nat.choose (n - 1) (k - 1) : ℝ) * lowerBoundMu1 k p (h.1 1) +
           ((Nat.choose n k - Nat.choose (n - 1) (k - 1) : ℕ) : ℝ) * binomialMass k p (h.1 1))
        = (((Nat.choose n k - Nat.choose (n - 1) (k - 1) : ℕ) : ℝ) / (Nat.choose n k : ℝ)) *
            binomialMass k p (h.1 1) +
          ((Nat.choose (n - 1) (k - 1) : ℝ) / (Nat.choose n k : ℝ)) *
            lowerBoundMu1 k p (h.1 1) := by
          field_simp [hch_ne]
          ring
      _ = (1 - γ) * binomialMass k p (h.1 1) + γ * lowerBoundMu1 k p (h.1 1) := by
          rw [h1mgamma_eq, hgamma_eq]
  have hlam_gt1 : (1 : ℝ) < (lam : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 1 < 2) hlam)
  have hlam0 : (0 : ℝ) < (lam : ℝ) := zero_lt_one.trans hlam_gt1
  have hlam1_pos : 0 < (lam : ℝ) - 1 := sub_pos.mpr hlam_gt1
  have hpos_MD : ∀ h : histogramSet 2 k, 0 < subsampledShuffleMech n k (rr2Kernel ε₀) D h := by
    intro h
    rw [hMD]
    have hm_le : h.1 1 ≤ k := by
      have hsum_h : h.1 0 + h.1 1 = k := by
        simpa [Fin.sum_univ_two] using mem_histogramSet_iff.mp h.2
      omega
    dsimp only [binomialMass]
    have hch : (0 : ℝ) < (Nat.choose k (h.1 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le)
    positivity
  have hpos_mu1 : ∀ h : histogramSet 2 k, 0 < lowerBoundMu1 k p (h.1 1) := by
    intro h
    have hm_le : h.1 1 ≤ k := by
      have hsum_h : h.1 0 + h.1 1 = k := by
        simpa [Fin.sum_univ_two] using mem_histogramSet_iff.mp h.2
      omega
    unfold lowerBoundMu1 binomialMass
    by_cases hm1 : 1 ≤ h.1 1
    · have hch : (0 : ℝ) < (Nat.choose (k - 1) (h.1 1 - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h1_pos : 0 < (1 - p) * ((Nat.choose (k - 1) (h.1 1 - 1) : ℝ) *
          p ^ (h.1 1 - 1) * (1 - p) ^ (k - 1 - (h.1 1 - 1))) := by positivity
      have h2_nn : 0 ≤ if h.1 1 ≤ k - 1 then p * ((Nat.choose (k - 1) (h.1 1) : ℝ) *
          p ^ (h.1 1) * (1 - p) ^ (k - 1 - h.1 1)) else 0 := by
        split_ifs <;> positivity
      simp only [hm1, ↓reduceIte]
      linarith
    · have hm0 : h.1 1 = 0 := by omega
      rw [ite_eq_right hm1, zero_add, ite_eq_left (by omega)]
      simp only [hm0, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
      positivity
  have hpos_MD' : ∀ h : histogramSet 2 k, 0 < subsampledShuffleMech n k (rr2Kernel ε₀) D' h := by
    intro h
    rw [hMD']
    have hμ0_pos : 0 < binomialMass k p (h.1 1) := by rw [← hMD h]; exact hpos_MD h
    have hμ1_pos : 0 < lowerBoundMu1 k p (h.1 1) := hpos_mu1 h
    have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
    have hγ_le1 : γ ≤ 1 := by
      dsimp only [γ]
      rw [div_le_one hn_pos]
      exact_mod_cast hkn
    rcases lt_or_eq_of_le hγ_le1 with hγ_lt1 | hγ_eq1
    · have : 0 < (1 - γ) * binomialMass k p (h.1 1) := mul_pos (sub_pos.mpr hγ_lt1) hμ0_pos
      have : 0 ≤ γ * lowerBoundMu1 k p (h.1 1) := mul_nonneg hγ_nn hμ1_pos.le
      linarith
    · rw [hγ_eq1, sub_self, zero_mul, zero_add, one_mul]
      exact hμ1_pos
  -- Reindex the Hellinger sum over `histogramSet 2 k` by `m = h.1 1 ∈ Finset.range (k + 1)`.
  have hsum_range :
      (∑ h : histogramSet 2 k,
        subsampledShuffleMech n k (rr2Kernel ε₀) D' h ^ (lam : ℝ) *
          subsampledShuffleMech n k (rr2Kernel ε₀) D h ^ (1 - (lam : ℝ))) =
      ∑ m ∈ Finset.range (k + 1),
        binomialMass k p m *
          (1 + γ * (lowerBoundMu1 k p m / binomialMass k p m - 1)) ^ lam := by
    refine Finset.sum_bij
      (fun (h : histogramSet 2 k) _ ↦ h.1 1)
      (fun h _ ↦ by
        have hsum_h : h.1 0 + h.1 1 = k := by
          simpa [Fin.sum_univ_two] using mem_histogramSet_iff.mp h.2
        exact Finset.mem_range.mpr (by omega))
      (fun h₁ _ h₂ _ heq ↦ by
        have hs1 : h₁.1 0 + h₁.1 1 = k := by
          simpa [Fin.sum_univ_two] using mem_histogramSet_iff.mp h₁.2
        have hs2 : h₂.1 0 + h₂.1 1 = k := by
          simpa [Fin.sum_univ_two] using mem_histogramSet_iff.mp h₂.2
        ext j
        fin_cases j <;> simp <;> omega)
      (fun m hm ↦ by
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        refine ⟨⟨fun j : Fin 2 ↦ if j = 0 then k - m else m, by
          rw [mem_histogramSet_iff, Fin.sum_univ_two]; simp; omega⟩,
          Finset.mem_univ _, by simp⟩)
      (fun h _ ↦ by
        rw [hMD' h, hMD h]
        have hμ0_pos : 0 < binomialMass k p (h.1 1) := by
          rw [← hMD h]; exact hpos_MD h
        have hmix :
            (1 - γ) * binomialMass k p (h.1 1) + γ * lowerBoundMu1 k p (h.1 1) =
              binomialMass k p (h.1 1) *
                (1 + γ * (lowerBoundMu1 k p (h.1 1) / binomialMass k p (h.1 1) - 1)) := by
          field_simp [hμ0_pos.ne']
          ring
        rw [hmix, Real.rpow_natCast, mul_pow]
        have hrpow :
            binomialMass k p (h.1 1) ^ lam *
              binomialMass k p (h.1 1) ^ (1 - (lam : ℝ)) = binomialMass k p (h.1 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hμ0_pos, add_sub_cancel, Real.rpow_one]
        calc
          binomialMass k p (h.1 1) ^ lam *
              (1 + γ * (lowerBoundMu1 k p (h.1 1) / binomialMass k p (h.1 1) - 1)) ^ lam *
              binomialMass k p (h.1 1) ^ (1 - (lam : ℝ))
            = (binomialMass k p (h.1 1) ^ lam *
                binomialMass k p (h.1 1) ^ (1 - (lam : ℝ))) *
              (1 + γ * (lowerBoundMu1 k p (h.1 1) / binomialMass k p (h.1 1) - 1)) ^ lam := by ring
          _ = binomialMass k p (h.1 1) *
              (1 + γ * (lowerBoundMu1 k p (h.1 1) / binomialMass k p (h.1 1) - 1)) ^ lam := by
              rw [hrpow])
  -- Expand `(1 + γ * (μ₁(m)/μ₀(m) - 1))^lam` by the Binomial Theorem.
  have hbinom_expand :
      (∑ m ∈ Finset.range (k + 1),
        binomialMass k p m *
          (1 + γ * (lowerBoundMu1 k p m / binomialMass k p m - 1)) ^ lam) =
      1 + (Nat.choose lam 2 : ℝ) * γ ^ 2 *
        ((Real.exp ε₀ - 1) ^ 2 / ((k : ℝ) * Real.exp ε₀)) +
      ∑ j ∈ Finset.Icc 3 lam,
        (Nat.choose lam j : ℝ) * γ ^ j *
          (((Real.exp (2 * ε₀) - 1) / ((k : ℝ) * Real.exp ε₀)) ^ j *
            ∑ m ∈ Finset.range (k + 1),
              binomialMass k p m * ((m : ℝ) - (k : ℝ) / (Real.exp ε₀ + 1)) ^ j) := by
    have hrew_m :
        (∑ m ∈ Finset.range (k + 1),
          binomialMass k p m *
            (1 + γ * (lowerBoundMu1 k p m / binomialMass k p m - 1)) ^ lam) =
        ∑ j ∈ Finset.range (lam + 1),
          (Nat.choose lam j : ℝ) * γ ^ j *
            (((Real.exp (2 * ε₀) - 1) / ((k : ℝ) * Real.exp ε₀)) ^ j *
              ∑ m ∈ Finset.range (k + 1),
                binomialMass k p m * ((m : ℝ) - (k : ℝ) / (Real.exp ε₀ + 1)) ^ j) := by
      have hinner : ∀ m ∈ Finset.range (k + 1),
          binomialMass k p m *
            (1 + γ * (lowerBoundMu1 k p m / binomialMass k p m - 1)) ^ lam =
          ∑ j ∈ Finset.range (lam + 1),
            (Nat.choose lam j : ℝ) * γ ^ j *
              (((Real.exp (2 * ε₀) - 1) / ((k : ℝ) * Real.exp ε₀)) ^ j *
                (binomialMass k p m * ((m : ℝ) - (k : ℝ) / (Real.exp ε₀ + 1)) ^ j)) := by
        intro m hm
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [lowerBoundMu1_ratio_sub_one hk hmk ε₀, add_comm (1 : ℝ), add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [one_pow, mul_one, mul_pow]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← Finset.mul_sum]
    rw [hrew_m]
    have h0mem : 0 ∈ Finset.range (lam + 1) := Finset.mem_range.mpr (by omega)
    have h1mem : 1 ∈ (Finset.range (lam + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have h2mem : 2 ∈ ((Finset.range (lam + 1)).erase 0).erase 1 :=
      Finset.mem_erase.mpr
        ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem,
      ← Finset.add_sum_erase _ _ h2mem]
    have herase012 : (((Finset.range (lam + 1)).erase 0).erase 1).erase 2 = Finset.Icc 3 lam := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    rw [herase012]
    have ht0 :
        (Nat.choose lam 0 : ℝ) * γ ^ 0 *
          (((Real.exp (2 * ε₀) - 1) / ((k : ℝ) * Real.exp ε₀)) ^ 0 *
            ∑ m ∈ Finset.range (k + 1),
              binomialMass k p m * ((m : ℝ) - (k : ℝ) / (Real.exp ε₀ + 1)) ^ 0) = 1 := by
      simp [sum_binomialMass_eq_one]
    have ht1 :
        (Nat.choose lam 1 : ℝ) * γ ^ 1 *
          (((Real.exp (2 * ε₀) - 1) / ((k : ℝ) * Real.exp ε₀)) ^ 1 *
            ∑ m ∈ Finset.range (k + 1),
              binomialMass k p m * ((m : ℝ) - (k : ℝ) / (Real.exp ε₀ + 1)) ^ 1) = 0 := by
      have hkp : (k : ℝ) / (Real.exp ε₀ + 1) = (k : ℝ) * p := by dsimp only [p]; ring
      simp only [pow_one, hkp, sum_binomialMass_mul_sub_mean_eq_zero, mul_zero]
    have ht2 :
        (Nat.choose lam 2 : ℝ) * γ ^ 2 *
          (((Real.exp (2 * ε₀) - 1) / ((k : ℝ) * Real.exp ε₀)) ^ 2 *
            ∑ m ∈ Finset.range (k + 1),
              binomialMass k p m * ((m : ℝ) - (k : ℝ) / (Real.exp ε₀ + 1)) ^ 2) =
        (Nat.choose lam 2 : ℝ) * γ ^ 2 *
          ((Real.exp ε₀ - 1) ^ 2 / ((k : ℝ) * Real.exp ε₀)) := by
      have hkp : (k : ℝ) / (Real.exp ε₀ + 1) = (k : ℝ) * p := by dsimp only [p]; ring
      simp only [hkp, sum_binomialMass_mul_sub_mean_sq]
      congr 1
      rw [h1mp]
      dsimp only [p]
      rw [show 2 * ε₀ = ε₀ + ε₀ by ring, Real.exp_add]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hexp1_ne : Real.exp ε₀ + 1 ≠ 0 := by positivity
      field_simp [hk_ne, hexp_pos.ne', hexp1_ne]
      ring
    rw [ht0, ht1, ht2]
    ring
  -- Compute the exact `renyiDiv` on `(D', D)` and match it with `generalLowerBound`.
  let : MeasurableSpace (histogramSet 2 k) := ⊤
  have : MeasurableSingletonClass (histogramSet 2 k) := ⟨fun _ ↦ trivial⟩
  let hM := isDiscreteMarkovKernel_subsampledShuffleMech hkn (isDiscreteMarkovKernel_rr2Kernel ε₀)
  have hsing_eq : ∀ (E : Fin n → Bool) (h : histogramSet 2 k),
      hM.toMeasure E {h} = ENNReal.ofReal (subsampledShuffleMech n k (rr2Kernel ε₀) E h) :=
    fun E h ↦ by rw [hM.toMeasure_apply, (hM E).toMeasure_toPMF_singleton]
  have hdom : ∀ h : histogramSet 2 k, hM.toMeasure D {h} = 0 → hM.toMeasure D' {h} = 0 := by
    intro h h0
    rw [hsing_eq D h, ENNReal.ofReal_eq_zero] at h0
    exact absurd (hpos_MD h) (not_lt.mpr h0)
  have hfilter_all :
      Finset.univ.filter (fun h : histogramSet 2 k ↦ 0 < hM.toMeasure D {h}) = Finset.univ := by
    ext h
    simp [hpos_MD h]
  set Xsum : ℝ :=
    ∑ h : histogramSet 2 k,
      subsampledShuffleMech n k (rr2Kernel ε₀) D' h ^ (lam : ℝ) *
        subsampledShuffleMech n k (rr2Kernel ε₀) D h ^ (1 - (lam : ℝ))
  have hH_eq :
      hellingerIntegral (lam : ℝ) (hM.toMeasure D') (hM.toMeasure D) = ENNReal.ofReal Xsum := by
    rw [hellingerIntegral_fintype_of_one_lt _ hlam_gt1, ite_eq_left hdom, hfilter_all,
      ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hsing_eq D' h, hsing_eq D h,
        ENNReal.ofReal_rpow_of_nonneg (hpos_MD' h).le hlam0.le,
        ENNReal.ofReal_rpow_of_pos (hpos_MD h),
        ENNReal.ofReal_mul (Real.rpow_nonneg (hpos_MD' h).le _)]
    · intro h _
      exact mul_nonneg (Real.rpow_nonneg (hpos_MD' h).le _)
        (Real.rpow_nonneg (hpos_MD h).le _)
  have hX_nn : 0 ≤ Xsum := Finset.sum_nonneg fun h _ ↦
    mul_nonneg (Real.rpow_nonneg (hpos_MD' h).le _) (Real.rpow_nonneg (hpos_MD h).le _)
  have hX_ge_one : 1 ≤ Xsum := by
    have h1 := one_le_hellingerIntegral (μ := hM.toMeasure D') (ν := hM.toMeasure D) hlam_gt1
    rw [hH_eq] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hX_nn).mp (by simpa using h1)
  have hX_pos : 0 < Xsum := zero_lt_one.trans_le hX_ge_one
  have hrenyi_eq :
      renyiDiv (ENNReal.ofReal (lam : ℝ)) (hM.toMeasure D') (hM.toMeasure D) =
        ENNReal.ofReal (generalLowerBound n k ε₀ lam) := by
    rw [renyiDiv_ofReal hlam0 hlam_gt1.ne', hH_eq, ENNReal.log_ofReal_of_pos hX_pos,
      ← EReal.coe_mul, EReal.real_coe_toENNReal]
    congr 1
    unfold generalLowerBound
    dsimp only
    dsimp only [γ, p] at hbinom_expand hsum_range
    rw [← hbinom_expand, ← hsum_range, one_div]
  refine ⟨hrenyi_eq.symm.le, fun ε hRDP ↦ ?_⟩
  have hle : ((ENNReal.ofReal (generalLowerBound n k ε₀ lam) : ℝ≥0∞) : EReal) ≤ (ε : EReal) := by
    rw [← hrenyi_eq]
    exact hRDP hAdj
  rw [EReal.coe_ennreal_ofReal, EReal.coe_le_coe_iff] at hle
  exact (le_max_left _ _).trans hle

end LowerBound

end Papers.arxiv_2107_08763

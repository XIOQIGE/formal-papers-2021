module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2108_04112.Counterexample

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Probability.Independence.Integration

/-!
# Section 5 (Continued): Logarithmic Compartment Sizes, Conjecture 5.3, and Percolation

This module formalizes Remarks 5.2 and 5.4 and Conjecture 5.3 (``,
L1898–1912) of Ivan Kryven and Rik Versendaal, *Giant component in the configuration model under
geometric constraints* (`arXiv:2108.04112`), under standard Lean axioms:

1. **Remark 5.2 (``, L1898–1900)**:
   `tendsto_largestComponent_div_zero_circle_log`,
   `tendstoInMeasure_largestComponent_div_zero_circle_log`, and
   `tendsto_largestComponent_div_zero_circleLogSize` showing `L₁(G_n)/n → 0` in probability on
   the circle (`d = 1`) whenever `m n ≤ λ log n` with `λ < -1 / log p` (`0 < p < 1`).
2. **Conjecture 5.3 (``, L1904–1908)**:
   `IsCircleLogCompartmentSeq`, `IsCircleLogPhaseTransitionAt`, and
   `HasCircleLogPhaseTransition` formalizing the conjectured phase transition at `m(n) ≈ λ log n`,
   the lower bound `neg_inv_log_le_of_hasCircleLogPhaseTransition` (`-1 / log p ≤ λ*`), and the
   degenerate counterexample `not_exists_hasCircleLogPhaseTransition_dirac_zero` (`D = δ₀`).
3. **Remark 5.4 (`Remark (Percolation)`, L1910–1912)**:
   both the thinned residual degree law `bondThinnedMeasure` with `binomial_real_Iic_one_pos` and
   `tendsto_bondThinned_largestComponent_div_zero_circle`, and true edge-level independent bond
   percolation `bondPercolatedGraph` on `toCompartmentGraph σ` with
   `tendsto_percolated_largestComponent_div_zero_circle` and
   `tendstoInMeasure_percolated_largestComponent_div_zero_circle` (`p* = 1`).

## Main declarations

- `Papers.arxiv_2108_04112.circleLogSize`,
  `Papers.arxiv_2108_04112.tendsto_largestComponent_div_zero_circle_log`,
  `Papers.arxiv_2108_04112.tendstoInMeasure_largestComponent_div_zero_circle_log`
- `Papers.arxiv_2108_04112.IsCircleLogCompartmentSeq`,
  `Papers.arxiv_2108_04112.IsCircleLogPhaseTransitionAt`,
  `Papers.arxiv_2108_04112.HasCircleLogPhaseTransition`,
  `Papers.arxiv_2108_04112.neg_inv_log_le_of_hasCircleLogPhaseTransition`,
  `Papers.arxiv_2108_04112.not_exists_hasCircleLogPhaseTransition_dirac_zero`
- `Papers.arxiv_2108_04112.bondThinnedMeasure`,
  `Papers.arxiv_2108_04112.binomial_real_Iic_one_pos`,
  `Papers.arxiv_2108_04112.tendsto_bondThinned_largestComponent_div_zero_circle`
- `Papers.arxiv_2108_04112.bondPercolatedGraph`,
  `Papers.arxiv_2108_04112.percolatedLargestComponentSize`,
  `Papers.arxiv_2108_04112.percolatedLargestComponentMeasure`,
  `Papers.arxiv_2108_04112.percolatedSeqMeasure`,
  `Papers.arxiv_2108_04112.tendsto_percolated_largestComponent_div_zero_circle`,
  `Papers.arxiv_2108_04112.tendstoInMeasure_percolated_largestComponent_div_zero_circle`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 5 ``, L1898–1912):
- Remark 5.2 (``, L1898–1900):
  `tendsto_largestComponent_div_zero_circle_log`,
  `tendstoInMeasure_largestComponent_div_zero_circle_log`,
  `tendsto_largestComponent_div_zero_circleLogSize`.
- Conjecture 5.3 (``, L1904–1908):
  `IsCircleLogPhaseTransitionAt`, `HasCircleLogPhaseTransition`,
  `neg_inv_log_le_of_hasCircleLogPhaseTransition`,
  `not_exists_hasCircleLogPhaseTransition_dirac_zero`.
- Remark 5.4 (`Remark (Percolation)`, L1910–1912): `bondThinnedMeasure`,
  `binomial_real_Iic_one_pos`, `tendsto_bondThinned_largestComponent_div_zero_circle`,
  `bondPercolatedGraph`, `percolatedLargestComponentMeasure`,
  `tendsto_percolated_largestComponent_div_zero_circle`,
  `tendstoInMeasure_percolated_largestComponent_div_zero_circle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter Graph MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal Sym2

/-! ### 1. Remark 5.2: logarithmic compartment sizes below `-1 / log p` -/

/-- Canonical integer compartment size `max 1 ⌊λ log n⌋` for logarithmic growth `m(n) ≈ λ log n`
on the circle. -/
noncomputable def circleLogSize (lam : ℝ) (n : ℕ) : ℕ :=
  max 1 (Nat.floor (lam * Real.log (n : ℝ)))

theorem circleLogSize_def (lam : ℝ) (n : ℕ) :
    circleLogSize lam n = max 1 (Nat.floor (lam * Real.log (n : ℝ))) := by rfl

theorem one_le_circleLogSize (lam : ℝ) (n : ℕ) : 1 ≤ circleLogSize lam n :=
  le_max_left 1 _

theorem eventually_circleLogSize_le {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ n : ℕ in atTop, (circleLogSize lam n : ℝ) ≤ lam * Real.log (n : ℝ) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 / lam ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / lam)
  filter_upwards [hlog] with n hn
  have h1 : 1 ≤ lam * Real.log (n : ℝ) := (div_le_iff₀' hlam).mp hn
  have hfl : 1 ≤ Nat.floor (lam * Real.log (n : ℝ)) := Nat.le_floor (by simpa using h1)
  rw [circleLogSize_def, max_eq_right hfl]
  exact Nat.floor_le (by linarith)

theorem eventually_half_mul_log_le_circleLogSize {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ n : ℕ in atTop, (lam / 2) * Real.log (n : ℝ) ≤ (circleLogSize lam n : ℝ) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 2 / lam ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 / lam)
  filter_upwards [hlog] with n hn
  have h1 : 1 ≤ (lam / 2) * Real.log (n : ℝ) := by
    have := (div_le_iff₀' hlam).mp hn
    linarith
  calc (lam / 2) * Real.log (n : ℝ)
    _ ≤ lam * Real.log (n : ℝ) - 1 := by linarith
    _ ≤ (Nat.floor (lam * Real.log (n : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (lam * Real.log (n : ℝ))]
    _ ≤ (circleLogSize lam n : ℝ) := by exact_mod_cast le_max_right 1 _

private lemma circle_sublinear_of_log_le {m k : ℕ → ℕ} [∀ n, NeZero (k n)]
    (D : Measure ℕ) [IsProbabilityMeasure D]
    (hk_lb : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ≤ ((k n * m n : ℕ) : ℝ))
    (hk_ub : ∃ c₂ : ℝ, ∀ᶠ n : ℕ in atTop, ((k n * m n : ℕ) : ℝ) ≤ c₂ * (n : ℝ))
    (hm_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ m n)
    (hp0 : 0 < D.real {r : ℕ | r ≤ 1}) (hp1 : D.real {r : ℕ | r ≤ 1} < 1)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_lt : lam < -1 / Real.log (D.real {r : ℕ | r ≤ 1}))
    (hm_le : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ lam * Real.log (n : ℝ)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (annealedLargestComponentMeasure 1 (k n) (m n) D).real {L : ℕ | ε < (L : ℝ) / (n : ℝ)})
      atTop (𝓝 0) := by
  let p := D.real {r : ℕ | r ≤ 1}
  have hlogp_neg : Real.log p < 0 := Real.log_neg hp0 hp1
  have hneg_logp : 0 < -Real.log p := neg_pos.mpr hlogp_neg
  let γ := -lam * Real.log p
  have hγ0 : 0 ≤ γ := mul_nonneg hlam0 hneg_logp.le |>.trans_eq (by dsimp [γ]; ring)
  have hγ1 : γ < 1 := by
    have hlt : lam < 1 / (-Real.log p) := by simpa [div_neg, neg_div] using hlam_lt
    calc γ = lam * (-Real.log p) := by dsimp [γ]; ring
      _ < 1 := (lt_div_iff₀ hneg_logp).mp hlt
  have hm_div : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ lam * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul lam
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hm_le, eventually_ge_atTop 1] with n hmn hn1
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (m n : ℝ) / (n : ℝ)
      _ ≤ (lam * Real.log (n : ℝ)) / (n : ℝ) := by gcongr
      _ = lam * (Real.log (n : ℝ) / (n : ℝ)) := mul_div_assoc _ _ _
  have hp_lb : ∀ᶠ n : ℕ in atTop, (1 : ℝ) * (n : ℝ) ^ (-γ) ≤ p ^ m n := by
    filter_upwards [hm_le, eventually_ge_atTop 1] with n hmn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (1 : ℝ) * (n : ℝ) ^ (-γ) = Real.exp ((-γ) * Real.log (n : ℝ)) := by
          rw [one_mul, Real.rpow_def_of_pos hn_pos, mul_comm]
      _ = Real.exp ((lam * Real.log (n : ℝ)) * Real.log p) := by dsimp [γ]; ring_nf
      _ ≤ Real.exp ((m n : ℝ) * Real.log p) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hmn hlogp_neg.le)
      _ = p ^ m n := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp0, mul_comm]
  exact circle_sublinear_of_barrier_tail D hk_lb hk_ub hm_pos hm_div one_pos hγ0 hγ1 hp_lb

/-- **Remark 5.2 (``, L1898–1900)**: on the discrete
circle (`d = 1`) with `0 < p := D.real {r | r ≤ 1} < 1`, `1 ≤ m n ≤ λ log n` where
`0 ≤ λ < -1 / log p`, and `k n * m n / n → 1`, `L₁(G_n)/n → 0` in probability. -/
theorem tendsto_largestComponent_div_zero_circle_log {m k : ℕ → ℕ} [∀ n, NeZero (k n)]
    (D : Measure ℕ) [IsProbabilityMeasure D]
    (hp0 : 0 < D.real {r : ℕ | r ≤ 1}) (hp1 : D.real {r : ℕ | r ≤ 1} < 1)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_lt : lam < -1 / Real.log (D.real {r : ℕ | r ≤ 1}))
    (hm_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ m n)
    (hm_le : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ lam * Real.log (n : ℝ))
    (hk : Tendsto (fun n : ℕ ↦ ((k n * m n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (annealedLargestComponentMeasure 1 (k n) (m n) D).real {L : ℕ | ε < (L : ℝ) / (n : ℝ)})
      atTop (𝓝 0) := by
  have hk_lb : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ≤ ((k n * m n : ℕ) : ℝ) :=
    ⟨1 / 2, by norm_num, (hk.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (eventually_ge_atTop 1) |>.mono fun n ⟨hn, hn1⟩ ↦
        ((lt_div_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).mp hn).le⟩
  have hk_ub : ∃ c₂ : ℝ, ∀ᶠ n : ℕ in atTop, ((k n * m n : ℕ) : ℝ) ≤ c₂ * (n : ℝ) :=
    ⟨2, (hk.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
      (eventually_ge_atTop 1) |>.mono fun n ⟨hn, hn1⟩ ↦
        ((div_lt_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).mp hn).le⟩
  exact circle_sublinear_of_log_le D hk_lb hk_ub hm_pos hp0 hp1 hlam0 hlam_lt hm_le

/-- **Remark 5.2 (`TendstoInMeasure` form)**: under the hypotheses of
`tendsto_largestComponent_div_zero_circle_log`, `(largestComponentSize (ω n).2 : ℝ) / n → 0`
in probability under `annealedSeqMeasure 1 k m D`. -/
theorem tendstoInMeasure_largestComponent_div_zero_circle_log {m k : ℕ → ℕ} [∀ n, NeZero (k n)]
    (D : Measure ℕ) [IsProbabilityMeasure D]
    (hp0 : 0 < D.real {r : ℕ | r ≤ 1}) (hp1 : D.real {r : ℕ | r ≤ 1} < 1)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_lt : lam < -1 / Real.log (D.real {r : ℕ | r ≤ 1}))
    (hm_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ m n)
    (hm_le : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ lam * Real.log (n : ℝ))
    (hk : Tendsto (fun n : ℕ ↦ ((k n * m n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1)) :
    TendstoInMeasure (annealedSeqMeasure 1 k m D)
      (fun n ω ↦ (largestComponentSize (ω n).2 : ℝ) / (n : ℝ)) atTop 0 :=
  tendstoInMeasure_largestComponent_div_zero_of_real
    (tendsto_largestComponent_div_zero_circle_log D hp0 hp1 hlam0 hlam_lt hm_pos hm_le hk)

/-! ### 2. Conjecture 5.3: phase transition for `m(n) ≈ λ log n` and `D = δ₀` counterexample -/

/-- Compatibility of compartment counts `k n` on the circle with logarithmic compartment sizes
(`k n * log n ≍ n`). -/
def IsCircleLogCompartmentSeq (k : ℕ → ℕ) : Prop :=
  ∃ a₁ > 0, ∃ a₂ : ℝ, ∀ᶠ n : ℕ in atTop,
    a₁ * (n : ℝ) ≤ (k n : ℝ) * Real.log (n : ℝ) ∧
      (k n : ℝ) * Real.log (n : ℝ) ≤ a₂ * (n : ℝ)

theorem isCircleLogCompartmentSeq_def (k : ℕ → ℕ) :
    IsCircleLogCompartmentSeq k =
      (∃ a₁ > 0, ∃ a₂ : ℝ, ∀ᶠ n : ℕ in atTop,
        a₁ * (n : ℝ) ≤ (k n : ℝ) * Real.log (n : ℝ) ∧
          (k n : ℝ) * Real.log (n : ℝ) ≤ a₂ * (n : ℝ)) := by rfl

@[simp, grind =]
theorem isCircleLogCompartmentSeq_iff {k : ℕ → ℕ} :
    IsCircleLogCompartmentSeq k ↔
      ∃ a₁ > 0, ∃ a₂ : ℝ, ∀ᶠ n : ℕ in atTop,
        a₁ * (n : ℝ) ≤ (k n : ℝ) * Real.log (n : ℝ) ∧
          (k n : ℝ) * Real.log (n : ℝ) ≤ a₂ * (n : ℝ) := by rfl

theorem isCircleLogCompartmentSeq_of_tendsto {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 c)) :
    IsCircleLogCompartmentSeq k := by
  refine ⟨c / 2, by positivity, 2 * c, ?_⟩
  filter_upwards [hk.eventually (Ioo_mem_nhds (by linarith : c / 2 < c)
    (by linarith : c < 2 * c)), eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨((lt_div_iff₀ hn_pos).mp hn.1).le, ((div_lt_iff₀ hn_pos).mp hn.2).le⟩

/-- **Remark 5.2 (`circleLogSize` form)**: for any compatible sequence `k`
(`IsCircleLogCompartmentSeq k`) and any `0 < λ < -1 / log p`, `circleLogSize lam n` yields
`L₁(G_n)/n → 0` in probability. -/
theorem tendsto_largestComponent_div_zero_circleLogSize {k : ℕ → ℕ} [∀ n, NeZero (k n)]
    (hk : IsCircleLogCompartmentSeq k) (D : Measure ℕ) [IsProbabilityMeasure D]
    (hp0 : 0 < D.real {r : ℕ | r ≤ 1}) (hp1 : D.real {r : ℕ | r ≤ 1} < 1)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < -1 / Real.log (D.real {r : ℕ | r ≤ 1})) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (annealedLargestComponentMeasure 1 (k n) (circleLogSize lam n) D).real
        {L : ℕ | ε < (L : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  rcases hk with ⟨a₁, ha₁, a₂, hk_ev⟩
  have hk_lb : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ≤ ((k n * circleLogSize lam n : ℕ) : ℝ) := by
    refine ⟨a₁ * lam / 2, by positivity, ?_⟩
    filter_upwards [hk_ev, eventually_half_mul_log_le_circleLogSize hlam,
      eventually_ge_atTop 2] with n hkn hm_lb hn2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    calc (a₁ * lam / 2) * (n : ℝ) = (lam / 2) * (a₁ * (n : ℝ)) := by ring
      _ ≤ (lam / 2) * ((k n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hkn.1 (by positivity)
      _ = (k n : ℝ) * ((lam / 2) * Real.log (n : ℝ)) := by ring
      _ ≤ (k n : ℝ) * (circleLogSize lam n : ℝ) :=
          mul_le_mul_of_nonneg_left hm_lb (Nat.cast_nonneg _)
      _ = ((k n * circleLogSize lam n : ℕ) : ℝ) := by push_cast; rfl
  have hk_ub : ∃ c₂ : ℝ, ∀ᶠ n : ℕ in atTop,
      ((k n * circleLogSize lam n : ℕ) : ℝ) ≤ c₂ * (n : ℝ) := by
    refine ⟨max a₂ 0 * lam, ?_⟩
    filter_upwards [hk_ev, eventually_circleLogSize_le hlam] with n hkn hm_ub
    calc ((k n * circleLogSize lam n : ℕ) : ℝ) = (k n : ℝ) * (circleLogSize lam n : ℝ) := by
          push_cast; rfl
      _ ≤ (k n : ℝ) * (lam * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_ub (Nat.cast_nonneg _)
      _ = lam * ((k n : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ lam * (a₂ * (n : ℝ)) := mul_le_mul_of_nonneg_left hkn.2 hlam.le
      _ ≤ (max a₂ 0 * lam) * (n : ℝ) := by
          rw [mul_comm (max a₂ 0) lam, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hlam.le
  exact circle_sublinear_of_log_le D hk_lb hk_ub
    (Eventually.of_forall fun n ↦ one_le_circleLogSize lam n) hp0 hp1 hlam.le hlam_lt
    (eventually_circleLogSize_le hlam)

/-- Critical threshold predicate for Conjecture 5.3 (``):
`lamStar > 0` separates subcritical `0 < λ < lamStar` (`L₁(G_n)/n → 0` in probability) from
supercritical `lamStar < λ` (`L₁(G_n)/n` bounded away from `0` with non-vanishing probability). -/
def IsCircleLogPhaseTransitionAt (D : Measure ℕ) (k : ℕ → ℕ) [∀ n, NeZero (k n)]
    (lamStar : ℝ) : Prop :=
  0 < lamStar ∧
    (∀ lam : ℝ, 0 < lam → lam < lamStar →
      ∀ ε > 0, Tendsto (fun n : ℕ ↦
        (annealedLargestComponentMeasure 1 (k n) (circleLogSize lam n) D).real
          {L : ℕ | ε < (L : ℝ) / (n : ℝ)}) atTop (𝓝 0)) ∧
    (∀ lam : ℝ, lamStar < lam →
      ∃ δ > 0, ∃ η > 0, ∀ᶠ n : ℕ in atTop,
        η ≤ (annealedLargestComponentMeasure 1 (k n) (circleLogSize lam n) D).real
          {L : ℕ | δ < (L : ℝ) / (n : ℝ)})

theorem isCircleLogPhaseTransitionAt_def (D : Measure ℕ) (k : ℕ → ℕ) [∀ n, NeZero (k n)]
    (lamStar : ℝ) :
    IsCircleLogPhaseTransitionAt D k lamStar =
      (0 < lamStar ∧
        (∀ lam : ℝ, 0 < lam → lam < lamStar →
          ∀ ε > 0, Tendsto (fun n : ℕ ↦
            (annealedLargestComponentMeasure 1 (k n) (circleLogSize lam n) D).real
              {L : ℕ | ε < (L : ℝ) / (n : ℝ)}) atTop (𝓝 0)) ∧
        (∀ lam : ℝ, lamStar < lam →
          ∃ δ > 0, ∃ η > 0, ∀ᶠ n : ℕ in atTop,
            η ≤ (annealedLargestComponentMeasure 1 (k n) (circleLogSize lam n) D).real
              {L : ℕ | δ < (L : ℝ) / (n : ℝ)})) := by rfl

@[simp, grind =]
theorem isCircleLogPhaseTransitionAt_iff {D : Measure ℕ} {k : ℕ → ℕ} [∀ n, NeZero (k n)]
    {lamStar : ℝ} :
    IsCircleLogPhaseTransitionAt D k lamStar ↔
      0 < lamStar ∧
        (∀ lam : ℝ, 0 < lam → lam < lamStar →
          ∀ ε > 0, Tendsto (fun n : ℕ ↦
            (annealedLargestComponentMeasure 1 (k n) (circleLogSize lam n) D).real
              {L : ℕ | ε < (L : ℝ) / (n : ℝ)}) atTop (𝓝 0)) ∧
        (∀ lam : ℝ, lamStar < lam →
          ∃ δ > 0, ∃ η > 0, ∀ᶠ n : ℕ in atTop,
            η ≤ (annealedLargestComponentMeasure 1 (k n) (circleLogSize lam n) D).real
              {L : ℕ | δ < (L : ℝ) / (n : ℝ)}) := by rfl

/-- **Conjecture 5.3 (``, L1904–1908)**: existence of a
critical value `λ* > 0` for a giant component on the circle when `m(n) ≈ λ log n`. -/
def HasCircleLogPhaseTransition (D : Measure ℕ) (k : ℕ → ℕ) [∀ n, NeZero (k n)] : Prop :=
  ∃ lamStar : ℝ, IsCircleLogPhaseTransitionAt D k lamStar

theorem hasCircleLogPhaseTransition_def (D : Measure ℕ) (k : ℕ → ℕ) [∀ n, NeZero (k n)] :
    HasCircleLogPhaseTransition D k =
      (∃ lamStar : ℝ, IsCircleLogPhaseTransitionAt D k lamStar) := by rfl

@[simp, grind =]
theorem hasCircleLogPhaseTransition_iff {D : Measure ℕ} {k : ℕ → ℕ} [∀ n, NeZero (k n)] :
    HasCircleLogPhaseTransition D k ↔
      ∃ lamStar : ℝ, IsCircleLogPhaseTransitionAt D k lamStar := by rfl

/-- Any phase-transition threshold `lamStar` for a compatible circle sequence `k` and degree law
`D` with `0 < p := D.real {r | r ≤ 1} < 1` must satisfy `-1 / Real.log p ≤ lamStar` by
Remark 5.2. -/
theorem neg_inv_log_le_of_isCircleLogPhaseTransitionAt {D : Measure ℕ} [IsProbabilityMeasure D]
    {k : ℕ → ℕ} [∀ n, NeZero (k n)] (hk : IsCircleLogCompartmentSeq k)
    (hp0 : 0 < D.real {r : ℕ | r ≤ 1}) (hp1 : D.real {r : ℕ | r ≤ 1} < 1)
    {lamStar : ℝ} (hpt : IsCircleLogPhaseTransitionAt D k lamStar) :
    -1 / Real.log (D.real {r : ℕ | r ≤ 1}) ≤ lamStar := by
  by_contra hlt
  push Not at hlt
  let lam := (lamStar + (-1 / Real.log (D.real {r : ℕ | r ≤ 1}))) / 2
  have hlam_gt : lamStar < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < -1 / Real.log (D.real {r : ℕ | r ≤ 1}) := by dsimp [lam]; linarith
  have hlam_pos : 0 < lam := hpt.1.trans hlam_gt
  obtain ⟨δ, hδ, η, hη, hgiant⟩ := hpt.2.2 lam hlam_gt
  have hsub := tendsto_largestComponent_div_zero_circleLogSize hk D hp0 hp1 hlam_pos hlam_lt δ hδ
  obtain ⟨n, hn1, hn2⟩ := (hgiant.and (hsub.eventually (Iio_mem_nhds hη))).exists
  linarith

/-- Conjecture 5.3 lower bound: if `HasCircleLogPhaseTransition D k` holds for compatible `k` and
`0 < p := D.real {r | r ≤ 1} < 1`, its critical threshold satisfies
`-1 / Real.log p ≤ lamStar`. -/
theorem neg_inv_log_le_of_hasCircleLogPhaseTransition {D : Measure ℕ} [IsProbabilityMeasure D]
    {k : ℕ → ℕ} [∀ n, NeZero (k n)] (hk : IsCircleLogCompartmentSeq k)
    (hp0 : 0 < D.real {r : ℕ | r ≤ 1}) (hp1 : D.real {r : ℕ | r ≤ 1} < 1)
    (hpt : HasCircleLogPhaseTransition D k) :
    ∃ lamStar : ℝ, IsCircleLogPhaseTransitionAt D k lamStar ∧
      -1 / Real.log (D.real {r : ℕ | r ≤ 1}) ≤ lamStar :=
  let ⟨lamStar, h⟩ := hpt
  ⟨lamStar, h, neg_inv_log_le_of_isCircleLogPhaseTransitionAt hk hp0 hp1 h⟩

/-- Counterexample to an unrestricted Conjecture 5.3 (matching L1908): for `D = Measure.dirac 0`,
every vertex has degree `0` a.s., so `L₁(G_n) ≤ 1` a.s. and no giant component appears for any
`lam > 0`. -/
theorem not_exists_hasCircleLogPhaseTransition_dirac_zero (k : ℕ → ℕ) [∀ n, NeZero (k n)] :
    ¬ HasCircleLogPhaseTransition (Measure.dirac 0) k := by
  rintro ⟨lamStar, hlamStar, -, hsuper⟩
  obtain ⟨δ, hδ, η, hη, hgiant⟩ := hsuper (lamStar + 1) (by linarith)
  have hzero : ∀ᶠ n : ℕ in atTop,
      (annealedLargestComponentMeasure 1 (k n) (circleLogSize (lamStar + 1) n)
        (Measure.dirac 0)).real {L : ℕ | δ < (L : ℝ) / (n : ℝ)} = 0 := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (1 / δ) + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1_le : (1 : ℝ) ≤ δ * (n : ℝ) := by
      have hceil : 1 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ n))
      exact (div_le_iff₀' hδ).mp hceil
    let E : Set (CompartmentVertex 1 (k n) (circleLogSize (lamStar + 1) n) → ℕ) :=
      {deg | ∀ x, deg x = 0}
    have hle := annealedLargestComponentMeasure_real_le_of_forall (d := 1) (k := k n)
      (m := circleLogSize (lamStar + 1) n) (D := Measure.dirac 0) (E := E)
      (S := {L : ℕ | δ < (L : ℝ) / (n : ℝ)}) fun deg hdeg σ _ hL ↦ by
      have hsz : largestComponentSize σ ≤ 1 := by
        rw [largestComponentSize_def]
        refine Finset.sup_le fun x _ ↦ ?_
        have hsub : componentFinset σ x ⊆ {x} := fun y hy ↦ by
          rw [mem_componentFinset] at hy
          obtain ⟨p, _⟩ := hy.exists_isPath
          cases p with
          | nil => exact Finset.mem_singleton_self x
          | @cons _ w _ e h _ =>
            rw [toCompartmentGraph_isLink] at h
            rcases h with ⟨⟨v, ⟨r, hr⟩⟩, -⟩
            rw [hdeg v] at hr
            exact (Nat.not_lt_zero _ hr).elim
        exact (Finset.card_le_card hsub).trans (by simp)
      have hsz' : (largestComponentSize σ : ℝ) ≤ δ * (n : ℝ) :=
        (by exact_mod_cast hsz : (largestComponentSize σ : ℝ) ≤ 1).trans h1_le
      exact absurd hL (not_lt.mpr ((div_le_iff₀ hn_pos).mpr hsz'))
    have hE1 : (degSampleMeasure 1 (k n) (circleLogSize (lamStar + 1) n) (Measure.dirac 0)).real
        E = 1 := by
      have hset : E = (Set.univ : Set _).pi fun _ ↦ ({0} : Set ℕ) := by ext deg; simp [E]
      rw [measureReal_def, hset, degSampleMeasure_def, Measure.pi_pi]
      simp
    have hEc : (degSampleMeasure 1 (k n) (circleLogSize (lamStar + 1) n) (Measure.dirac 0)).real
        Eᶜ = 0 := by
      rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, hE1, sub_self]
    exact le_antisymm (hle.trans hEc.le) measureReal_nonneg
  obtain ⟨n, hn1, hn2⟩ := (hgiant.and hzero).exists
  linarith

/-! ### 3. Remark 5.4: bond percolation on the fixed-compartment circle model (`p* = 1`) -/

/-- Independent bond-percolated residual degree law (`binomial r p` averaged over `r ~ D`). -/
noncomputable def bondThinnedMeasure (D : Measure ℕ) (p : unitInterval) : Measure ℕ :=
  D.bind fun r : ℕ ↦ ProbabilityTheory.binomial r p

theorem bondThinnedMeasure_def (D : Measure ℕ) (p : unitInterval) :
    bondThinnedMeasure D p = D.bind fun r : ℕ ↦ ProbabilityTheory.binomial r p := by rfl

instance instIsProbabilityMeasureBondThinnedMeasure (D : Measure ℕ) [IsProbabilityMeasure D]
    (p : unitInterval) : IsProbabilityMeasure (bondThinnedMeasure D p) := by
  rw [bondThinnedMeasure_def]
  exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun _ ↦ inferInstance)

/-- **Remark 5.4 degree-thinning lemma**: for every retention probability `p < 1` and any degree
distribution `D`, a vertex in the percolated graph has degree `≤ 1` with strictly positive
probability. -/
theorem binomial_real_Iic_one_pos {p : unitInterval} (hp : (p : ℝ) < 1) (D : Measure ℕ)
    [IsProbabilityMeasure D] :
    0 < (bondThinnedMeasure D p).real {r : ℕ | r ≤ 1} := by
  refine measureReal_nonneg.lt_of_ne' fun hzero ↦ ?_
  have hmeas0 : (bondThinnedMeasure D p) {r : ℕ | r ≤ 1} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hzero
  rw [bondThinnedMeasure_def,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    lintegral_eq_zero_iff Measurable.of_discrete] at hmeas0
  have : (ae D).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero D)
  obtain ⟨r, hr0⟩ := hmeas0.exists
  have hr0' : ProbabilityTheory.binomial r p {s : ℕ | s ≤ 1} = 0 := hr0
  have hr_real : (ProbabilityTheory.binomial r p).real {s : ℕ | s ≤ 1} = 0 := by
    rw [measureReal_def, hr0', ENNReal.toReal_zero]
  have h0_le : (1 - (p : ℝ)) ^ r ≤ (ProbabilityTheory.binomial r p).real {s : ℕ | s ≤ 1} := by
    rw [← ProbabilityTheory.binomial_real_zero r p]
    exact measureReal_mono fun s hs ↦ by simp only [Set.mem_singleton_iff] at hs; simp [hs]
  have hpos : 0 < (1 - (p : ℝ)) ^ r := pow_pos (sub_pos.mpr hp) r
  linarith

/-- **Remark 5.4 (thinned-degree formulation)**: for every retention probability `p < 1` on the
fixed-compartment circle model, `L₁(G_n)/n → 0` under `bondThinnedMeasure D p`. -/
theorem tendsto_bondThinned_largestComponent_div_zero_circle {k : ℕ → ℕ} [∀ n, NeZero (k n)]
    {lam : ℕ} (hlam : 1 ≤ lam)
    (hk : Tendsto (fun n : ℕ ↦ ((k n * lam : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (D : Measure ℕ) [IsProbabilityMeasure D] {p : unitInterval} (hp : (p : ℝ) < 1) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (annealedLargestComponentMeasure 1 (k n) lam (bondThinnedMeasure D p)).real
        {L : ℕ | ε < (L : ℝ) / (n : ℝ)}) atTop (𝓝 0) :=
  tendsto_largestComponent_div_zero_circle_const hlam hk (bondThinnedMeasure D p)
    (binomial_real_Iic_one_pos hp D)

/-- `TendstoInMeasure` form of `tendsto_bondThinned_largestComponent_div_zero_circle`. -/
theorem tendstoInMeasure_bondThinned_largestComponent_div_zero_circle {k : ℕ → ℕ}
    [∀ n, NeZero (k n)] {lam : ℕ} (hlam : 1 ≤ lam)
    (hk : Tendsto (fun n : ℕ ↦ ((k n * lam : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (D : Measure ℕ) [IsProbabilityMeasure D] {p : unitInterval} (hp : (p : ℝ) < 1) :
    TendstoInMeasure (annealedSeqMeasure 1 k (fun _ ↦ lam) (bondThinnedMeasure D p))
      (fun n ω ↦ (largestComponentSize (ω n).2 : ℝ) / (n : ℝ)) atTop 0 :=
  tendstoInMeasure_largestComponent_div_zero_of_real
    (tendsto_bondThinned_largestComponent_div_zero_circle hlam hk D hp)

/-- Edge-level bond percolation subgraph `G_n(p)` obtained from `toCompartmentGraph σ` by deleting
every edge `e` with `keep e = false`. -/
def bondPercolatedGraph {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (keep : Sym2 (SimpleGraph.HalfEdge deg) → Bool) :
    Graph (CompartmentVertex d k m) (Sym2 (SimpleGraph.HalfEdge deg)) :=
  (toCompartmentGraph σ).deleteEdges {e | keep e = false}

theorem bondPercolatedGraph_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (keep : Sym2 (SimpleGraph.HalfEdge deg) → Bool) :
    bondPercolatedGraph σ keep = (toCompartmentGraph σ).deleteEdges {e | keep e = false} := by rfl

theorem bondPercolatedGraph_le {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (keep : Sym2 (SimpleGraph.HalfEdge deg) → Bool) :
    bondPercolatedGraph σ keep ≤ toCompartmentGraph σ := by
  rw [bondPercolatedGraph_def]; exact Graph.deleteEdges_le

theorem vertexSet_bondPercolatedGraph {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (keep : Sym2 (SimpleGraph.HalfEdge deg) → Bool) :
    V(bondPercolatedGraph σ keep) = Set.univ := by
  rw [bondPercolatedGraph_def, Graph.vertexSet_deleteEdges, vertexSet_toCompartmentGraph]

theorem bondPercolatedGraph_inc {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (keep : Sym2 (SimpleGraph.HalfEdge deg) → Bool)
    (e : Sym2 (SimpleGraph.HalfEdge deg)) (x : CompartmentVertex d k m) :
    (bondPercolatedGraph σ keep).Inc e x ↔ (toCompartmentGraph σ).Inc e x ∧ keep e = true := by
  rw [bondPercolatedGraph_def, Graph.deleteEdges_inc]; simp

/-- Largest connected component size `L₁(G_n(p))` of the bond-percolated compartment graph
`bondPercolatedGraph σ keep`. -/
noncomputable def percolatedLargestComponentSize {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (keep : Sym2 (SimpleGraph.HalfEdge deg) → Bool) : ℕ :=
  Finset.univ.sup fun x ↦
    @Finset.card _ (@Finset.filter _ ((bondPercolatedGraph σ keep).Reachable x)
      (Classical.decPred _) Finset.univ)

theorem percolatedLargestComponentSize_def {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (keep : Sym2 (SimpleGraph.HalfEdge deg) → Bool) :
    percolatedLargestComponentSize σ keep =
      Finset.univ.sup fun x ↦
        @Finset.card _ (@Finset.filter _ ((bondPercolatedGraph σ keep).Reachable x)
          (Classical.decPred _) Finset.univ) := by rfl

/-- Product i.i.d. `Bernoulli(p)` edge-retention measure on unordered half-edge pairs. -/
noncomputable def bondKeepMeasure {d k m : ℕ} [NeZero k] (deg : CompartmentVertex d k m → ℕ)
    (p : unitInterval) : Measure (Sym2 (SimpleGraph.HalfEdge deg) → Bool) :=
  Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p

theorem bondKeepMeasure_def {d k m : ℕ} [NeZero k] (deg : CompartmentVertex d k m → ℕ)
    (p : unitInterval) :
    bondKeepMeasure deg p =
      Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p := by rfl

instance instIsProbabilityMeasureBondKeepMeasure {d k m : ℕ} [NeZero k]
    (deg : CompartmentVertex d k m → ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bondKeepMeasure deg p) := by
  rw [bondKeepMeasure_def]; infer_instance

private lemma discreteMeasurableSpace_perm_prod {d k m : ℕ} [NeZero k]
    (deg : CompartmentVertex d k m → ℕ) :
    DiscreteMeasurableSpace
      (Equiv.Perm (SimpleGraph.HalfEdge deg) × (Sym2 (SimpleGraph.HalfEdge deg) → Bool)) :=
  ⟨fun s ↦ (Set.toFinite s).measurableSet⟩

private lemma measurable_of_sigma_perm_prod {d k m : ℕ} [NeZero k] {γ : Type*} [MeasurableSpace γ]
    (f : (Σ deg : CompartmentVertex d k m → ℕ,
      Equiv.Perm (SimpleGraph.HalfEdge deg) × (Sym2 (SimpleGraph.HalfEdge deg) → Bool)) → γ) :
    Measurable f :=
  fun _ _ ↦ MeasurableSpace.measurableSet_iInf.mpr
    fun deg ↦ @MeasurableSet.of_discrete _ _ (discreteMeasurableSpace_perm_prod deg) _

private lemma measurable_sigmaMk_perm_prod {d k m : ℕ} [NeZero k]
    (deg : CompartmentVertex d k m → ℕ) :
    Measurable (fun q :
        Equiv.Perm (SimpleGraph.HalfEdge deg) × (Sym2 (SimpleGraph.HalfEdge deg) → Bool) ↦
      (⟨deg, q⟩ : Σ d' : CompartmentVertex d k m → ℕ,
        Equiv.Perm (SimpleGraph.HalfEdge d') × (Sym2 (SimpleGraph.HalfEdge d') → Bool))) :=
  fun _ _ ↦ @MeasurableSet.of_discrete _ _ (discreteMeasurableSpace_perm_prod deg) _

/-- Joint annealed law of `(deg, σ, keep)` for the bond-percolated compartment model `G_n(p)`. -/
noncomputable def percolatedGraphMeasure (d k m : ℕ) [NeZero k] (D : Measure ℕ)
    (p : unitInterval) :
    Measure (Σ deg : CompartmentVertex d k m → ℕ,
      Equiv.Perm (SimpleGraph.HalfEdge deg) × (Sym2 (SimpleGraph.HalfEdge deg) → Bool)) :=
  (degSampleMeasure d k m D).bind fun deg ↦
    ((compartmentModelMeasure deg).prod (bondKeepMeasure deg p)).map fun q ↦ ⟨deg, q⟩

theorem percolatedGraphMeasure_def (d k m : ℕ) [NeZero k] (D : Measure ℕ) (p : unitInterval) :
    percolatedGraphMeasure d k m D p = (degSampleMeasure d k m D).bind fun deg ↦
      ((compartmentModelMeasure deg).prod (bondKeepMeasure deg p)).map fun q ↦ ⟨deg, q⟩ := by rfl

instance instIsProbabilityMeasurePercolatedGraphMeasure (d k m : ℕ) [NeZero k] (D : Measure ℕ)
    [IsProbabilityMeasure D] (p : unitInterval) :
    IsProbabilityMeasure (percolatedGraphMeasure d k m D p) := by
  rw [percolatedGraphMeasure_def]
  exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun deg ↦
      (Measure.isProbabilityMeasure_map_iff (measurable_sigmaMk_perm_prod deg).aemeasurable).mpr
        inferInstance)

/-- Annealed law of `L₁(G_n(p))` under i.i.d. degrees from `D`, uniform matching
`compartmentModelMeasure`, and independent `p`-bond retention `bondKeepMeasure`. -/
noncomputable def percolatedLargestComponentMeasure (d k m : ℕ) [NeZero k] (D : Measure ℕ)
    (p : unitInterval) : Measure ℕ :=
  (degSampleMeasure d k m D).bind fun deg ↦
    ((compartmentModelMeasure deg).prod (bondKeepMeasure deg p)).map
      fun q ↦ percolatedLargestComponentSize q.1 q.2

theorem percolatedLargestComponentMeasure_def (d k m : ℕ) [NeZero k] (D : Measure ℕ)
    (p : unitInterval) :
    percolatedLargestComponentMeasure d k m D p = (degSampleMeasure d k m D).bind fun deg ↦
      ((compartmentModelMeasure deg).prod (bondKeepMeasure deg p)).map
        fun q ↦ percolatedLargestComponentSize q.1 q.2 := by rfl

instance instIsProbabilityMeasurePercolatedLargestComponentMeasure (d k m : ℕ) [NeZero k]
    (D : Measure ℕ) [IsProbabilityMeasure D] (p : unitInterval) :
    IsProbabilityMeasure (percolatedLargestComponentMeasure d k m D p) := by
  rw [percolatedLargestComponentMeasure_def]
  exact isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun deg ↦
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
        inferInstance)

@[simp]
theorem percolatedGraphMeasure_map_percolatedLargestComponentSize (d k m : ℕ) [NeZero k]
    (D : Measure ℕ) (p : unitInterval) :
    (percolatedGraphMeasure d k m D p).map
        (fun q ↦ percolatedLargestComponentSize q.2.1 q.2.2) =
      percolatedLargestComponentMeasure d k m D p := by
  ext s hs
  rw [Measure.map_apply (measurable_of_sigma_perm_prod _) hs, percolatedGraphMeasure_def,
    percolatedLargestComponentMeasure_def,
    Measure.bind_apply ((measurable_of_sigma_perm_prod _) hs) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  refine lintegral_congr_ae (Eventually.of_forall fun deg ↦ ?_)
  dsimp only
  rw [Measure.map_apply (measurable_sigmaMk_perm_prod deg)
    ((measurable_of_sigma_perm_prod (fun q ↦ percolatedLargestComponentSize q.2.1 q.2.2)) hs),
    Measure.map_apply Measurable.of_discrete hs]; rfl

/-- Common sequence probability space carrying `(deg_n, σ_n, keep_n)` for all `n : ℕ`. -/
abbrev PercolatedSampleSpace (d : ℕ) (k m : ℕ → ℕ) : Type :=
  ∀ n : ℕ, Σ deg : CompartmentVertex d (k n) (m n) → ℕ,
    Equiv.Perm (SimpleGraph.HalfEdge deg) × (Sym2 (SimpleGraph.HalfEdge deg) → Bool)

/-- Product probability measure on `PercolatedSampleSpace d k m`. -/
noncomputable def percolatedSeqMeasure (d : ℕ) (k m : ℕ → ℕ) [∀ n, NeZero (k n)]
    (D : Measure ℕ) (p : unitInterval) :
    Measure (PercolatedSampleSpace d k m) :=
  Measure.infinitePi fun n ↦ percolatedGraphMeasure d (k n) (m n) D p

theorem percolatedSeqMeasure_def (d : ℕ) (k m : ℕ → ℕ) [∀ n, NeZero (k n)] (D : Measure ℕ)
    (p : unitInterval) :
    percolatedSeqMeasure d k m D p =
      Measure.infinitePi fun n ↦ percolatedGraphMeasure d (k n) (m n) D p := by rfl

instance instIsProbabilityMeasurePercolatedSeqMeasure (d : ℕ) (k m : ℕ → ℕ)
    [∀ n, NeZero (k n)] (D : Measure ℕ) [IsProbabilityMeasure D] (p : unitInterval) :
    IsProbabilityMeasure (percolatedSeqMeasure d k m D p) := by
  rw [percolatedSeqMeasure_def]; infer_instance

private noncomputable def incidentEdgeFinset {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (i : CompartmentIdx d k) : Finset (Sym2 (SimpleGraph.HalfEdge deg)) :=
  (compartmentFinset d k m i).biUnion fun x ↦
    (Finset.univ : Finset (Fin (deg x))).image fun r ↦
      s((⟨x, r⟩ : SimpleGraph.HalfEdge deg), σ ⟨x, r⟩)

private lemma mem_incidentEdgeFinset_of_inc {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {x : CompartmentVertex d k m} {e : Sym2 (SimpleGraph.HalfEdge deg)}
    (he : (toCompartmentGraph σ).Inc e x) :
    e ∈ incidentEdgeFinset σ x.1 := by
  rcases he with ⟨y, hlink⟩
  rw [toCompartmentGraph_isLink] at hlink
  rcases hlink with ⟨h₁, h₂, -, h12, h21, rfl, ⟨hx1, -⟩ | ⟨-, hx2⟩⟩
  · rcases h₁ with ⟨v, r⟩
    subst hx1
    exact Finset.mem_biUnion.mpr ⟨v, mem_compartmentFinset.mpr rfl,
      Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by simp [h12]⟩⟩
  · rcases h₂ with ⟨v, r⟩
    subst hx2
    exact Finset.mem_biUnion.mpr ⟨v, mem_compartmentFinset.mpr rfl,
      Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by simp [h21, Sym2.eq_swap]⟩⟩

private lemma card_incidentEdgeFinset_le {d k m M : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    {i : CompartmentIdx d k} (hbdd : ∀ x ∈ compartmentFinset d k m i, deg x ≤ M) :
    #(incidentEdgeFinset σ i) ≤ m * M := by
  calc #(incidentEdgeFinset σ i)
    _ ≤ ∑ x ∈ compartmentFinset d k m i,
          #((Finset.univ : Finset (Fin (deg x))).image fun r ↦
            s((⟨x, r⟩ : SimpleGraph.HalfEdge deg), σ ⟨x, r⟩)) := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ compartmentFinset d k m i, deg x :=
        Finset.sum_le_sum fun x _ ↦ Finset.card_image_le.trans_eq (by simp)
    _ ≤ ∑ _x ∈ compartmentFinset d k m i, M := Finset.sum_le_sum fun x hx ↦ hbdd x hx
    _ = m * M := by simp [card_compartmentFinset]

private lemma disjoint_incidentEdgeFinset {k m : ℕ}
    {deg : CompartmentVertex 1 k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : IsAllowedPartialMatching σ) {i j : CompartmentIdx 1 k}
    (hdist : 1 < ProbabilityTheory.torusLeeDist i j) :
    Disjoint (incidentEdgeFinset σ i) (incidentEdgeFinset σ j) := by
  refine Finset.disjoint_left.mpr fun e hei hej ↦ ?_
  rcases Finset.mem_biUnion.mp hei with ⟨x, hx, hxi⟩
  rcases Finset.mem_image.mp hxi with ⟨r, -, rfl⟩
  rcases Finset.mem_biUnion.mp hej with ⟨y, hy, hyj⟩
  rcases Finset.mem_image.mp hyj with ⟨s, -, heq⟩
  rw [mem_compartmentFinset] at hx hy
  have hij : i ≠ j := fun h ↦ by rw [h, ProbabilityTheory.torusDist_self] at hdist; omega
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hxy, -⟩ | ⟨-, hxy⟩
  · have : x = y := (congrArg Sigma.fst hxy).symm
    exact hij (hx.symm.trans (this ▸ hy))
  · have hne : σ ⟨y, s⟩ ≠ ⟨y, s⟩ := fun heq ↦ by
      have h1 : x = y := by simpa using congrArg Sigma.fst (hxy.symm.trans heq)
      exact hij (hx.symm.trans ((congrArg Prod.fst h1).trans hy))
    have hall := ((isAllowedPartialMatching_iff).mp hσ).2 ⟨y, s⟩ hne
    rw [hxy] at hall
    rw [areAllowedCompartments_iff, hy, hx, ProbabilityTheory.torusDist_comm] at hall
    omega

private lemma one_lt_torusDist_two_mul_step {k R : ℕ} [NeZero k] (hRk : 2 * R ≤ k)
    (i₀ : CompartmentIdx 1 k) {a b : ℕ} (ha : a < R) (hb : b < R) (hab : a ≠ b) :
    1 < ProbabilityTheory.torusLeeDist (i₀ + (2 * a) • (fun _ ↦ 1))
      (i₀ + (2 * b) • (fun _ ↦ 1)) := by
  wlog hlt : a < b with H
  · rw [ProbabilityTheory.torusDist_comm]
    exact H hRk i₀ hb ha hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  by_contra hle
  push Not at hle
  let e₁ : CompartmentIdx 1 k := fun _ ↦ 1
  have hmem := (torusDist_le_one_iff_circle _ _).mp hle
  have h0 : ((2 * b : ℕ) : ZMod k) = ((2 * a : ℕ) : ZMod k) ∨
      ((2 * b : ℕ) : ZMod k) = ((2 * a : ℕ) : ZMod k) + 1 ∨
      ((2 * b : ℕ) : ZMod k) = ((2 * a : ℕ) : ZMod k) - 1 := by
    rcases hmem with h | h | h
    · have h' : i₀ 0 + ((2 * b : ℕ) : ZMod k) = i₀ 0 + ((2 * a : ℕ) : ZMod k) := by
        simpa [e₁] using congrFun h 0
      exact Or.inl (add_left_cancel h')
    · have h' : i₀ 0 + ((2 * b : ℕ) : ZMod k) = i₀ 0 + (((2 * a : ℕ) : ZMod k) + 1) := by
        simpa [e₁, add_assoc] using congrFun h 0
      exact Or.inr (Or.inl (add_left_cancel h'))
    · have h' : i₀ 0 + ((2 * b : ℕ) : ZMod k) = i₀ 0 + (((2 * a : ℕ) : ZMod k) - 1) := by
        simpa [e₁, sub_eq_add_neg, add_assoc] using congrFun h 0
      exact Or.inr (Or.inr (add_left_cancel h'))
  have hdiff : 2 ≤ 2 * (b - a) ∧ 2 * (b - a) ≤ k - 2 := by omega
  have hval : ((2 * (b - a) : ℕ) : ZMod k).val = 2 * (b - a) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hsub_cast : ((2 * (b - a) : ℕ) : ZMod k) =
      ((2 * b : ℕ) : ZMod k) - ((2 * a : ℕ) : ZMod k) := by
    rw [Nat.mul_sub, Nat.cast_sub (by omega)]
  rcases h0 with h | h | h
  · have hv := congrArg ZMod.val (hsub_cast.trans (sub_eq_zero.mpr h))
    rw [hval, ZMod.val_zero] at hv; omega
  · have h1 : ((2 * b : ℕ) : ZMod k) - ((2 * a : ℕ) : ZMod k) = 1 := by rw [h]; ring
    have hv := congrArg ZMod.val (hsub_cast.trans h1)
    rw [hval, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have h1 : ((2 * b : ℕ) : ZMod k) - ((2 * a : ℕ) : ZMod k) = -1 := by rw [h]; ring
    have hv := congrArg ZMod.val (hsub_cast.trans h1)
    have h10 : (1 : ZMod k) ≠ 0 := fun hz ↦ by
      have hz' := congrArg ZMod.val hz
      rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hz'; omega
    have hneg1 : (-1 : ZMod k).val = k - 1 := by
      rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ (h10 h).elim, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (by omega)]
    rw [hval, hneg1] at hv; omega

private lemma exists_inc_of_walk_ne {V E : Type*} {G : Graph V E} {u w v : V}
    {p : G.Walk u w} (hv : v ∈ p.support) (hvu : v ≠ u) : ∃ e, G.Inc e v := by
  induction p with
  | nil => exact (hvu (by simpa using hv)).elim
  | @cons a b c e h p' ih =>
    by_cases hvb : v = b
    · subst hvb; exact ⟨e, a, h.symm⟩
    · have hv_mem : v = a ∨ v ∈ p'.support := by simpa [Graph.Walk.support_cons] using hv
      exact ih (hv_mem.elim (fun h1 ↦ (hvu h1).elim) id) hvb

private lemma pi_bernoulli_inter_exists_true_eq {ι β : Type*} [Fintype ι]
    (p : unitInterval) (S : β → Finset ι) (T : Finset β)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j)) :
    (Measure.pi fun _ : ι ↦ ProbabilityTheory.bernoulliMeasure true false p)
        (⋂ i ∈ T, {keep : ι → Bool | ∃ e ∈ S i, keep e = true}) =
      ∏ i ∈ T, (Measure.pi fun _ : ι ↦ ProbabilityTheory.bernoulliMeasure true false p)
        {keep : ι → Bool | ∃ e ∈ S i, keep e = true} := by
  classical
  let μ : Measure (ι → Bool) :=
    Measure.pi fun _ : ι ↦ ProbabilityTheory.bernoulliMeasure true false p
  let m : ι → MeasurableSpace (ι → Bool) := fun e ↦
    MeasurableSpace.comap (fun keep : ι → Bool ↦ keep e) inferInstance
  have hm_le : ∀ e, m e ≤ (inferInstance : MeasurableSpace (ι → Bool)) :=
    fun e ↦ (measurable_pi_apply e).comap_le
  have h_indep : iIndep m μ := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hm_set : ∀ (U : Set ι) (i : β), (S i : Set ι) ⊆ U →
      MeasurableSet[⨆ e ∈ U, m e] {keep : ι → Bool | ∃ e ∈ S i, keep e = true} := by
    intro U i hiU
    have heq : {keep : ι → Bool | ∃ e ∈ S i, keep e = true} =
        ⋃ e ∈ S i, (fun keep : ι → Bool ↦ keep e) ⁻¹' {true} := by ext; simp
    rw [heq]
    refine Finset.measurableSet_biUnion (S i) fun e he ↦ ?_
    exact (le_iSup_of_le e (le_iSup_of_le (hiU he) le_rfl) : m e ≤ ⨆ e' ∈ U, m e') _
      ⟨{true}, MeasurableSet.of_discrete, rfl⟩
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T' ha ih =>
    have hT'_disj : ∀ i ∈ T', ∀ j ∈ T', i ≠ j → Disjoint (S i) (S j) :=
      fun i hi j hj hij ↦
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hST_disj : Disjoint (S a : Set ι) (T'.biUnion S : Set ι) := by
      rw [Finset.coe_biUnion, Set.disjoint_iUnion₂_right]
      intro j hj
      exact Finset.disjoint_coe.mpr (hdisj a (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj)))
    have hind := ProbabilityTheory.indep_iSup_of_disjoint hm_le h_indep hST_disj
    have hA : MeasurableSet[⨆ e ∈ (S a : Set ι), m e]
        {keep : ι → Bool | ∃ e ∈ S a, keep e = true} := hm_set _ a Set.Subset.rfl
    have hB : MeasurableSet[⨆ e ∈ (T'.biUnion S : Set ι), m e]
        (⋂ i ∈ T', {keep : ι → Bool | ∃ e ∈ S i, keep e = true}) := by
      refine Finset.measurableSet_biInter T' fun i hi ↦ hm_set _ i ?_
      exact Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem S hi)
    rw [Finset.set_biInter_insert, (ProbabilityTheory.Indep_iff _ _ _).mp hind _ _ hA hB,
      ih hT'_disj, Finset.prod_insert ha]

private lemma pi_bernoulli_exists_true_eq {ι : Type*} [Fintype ι] (p : unitInterval)
    (s : Finset ι) :
    ((Measure.pi fun _ : ι ↦ ProbabilityTheory.bernoulliMeasure true false p).real
        {keep : ι → Bool | ∃ e ∈ s, keep e = true}) =
      1 - (1 - (p : ℝ)) ^ #s := by
  have hcompl : {keep : ι → Bool | ∃ e ∈ s, keep e = true} =
      ((s : Set ι).pi fun _ ↦ ({false} : Set Bool))ᶜ := by
    ext keep
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Finset.mem_coe,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨e, he, h⟩ h' ↦ Bool.noConfusion (h.symm.trans (h' e he)), fun h ↦ ?_⟩
    by_contra hcon; push Not at hcon
    exact h fun e he ↦ Bool.eq_false_iff.mpr (hcon e he)
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_def,
    Measure.pi_pi_finset, Finset.prod_const, ENNReal.toReal_pow]
  congr 2
  rw [← measureReal_def, ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
    MeasurableSet.of_discrete (by simp) (by simp)]

private lemma lintegral_finset_sum_simple {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_right _
        (Finset.measurable_sum s' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_ite_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (P : α → Prop) [DecidablePred P]
    (hs : MeasurableSet {x | P x}) (a : ℝ≥0∞) (ha : a ≤ 1) :
    ∫⁻ x, (if P x then 1 - a else 1) ∂μ = 1 - a * μ {x | P x} := by
  let s : Set α := {x | P x}
  have heq : (fun x ↦ if P x then 1 - a else (1 : ℝ≥0∞)) =
      fun x ↦ s.indicator (fun _ ↦ 1 - a) x + sᶜ.indicator (fun _ ↦ 1) x := by
    ext x; by_cases hx : P x <;> simp [s, hx]
  rw [heq, lintegral_add_right _ (measurable_const.indicator hs.compl),
    lintegral_indicator_const hs, lintegral_indicator_const hs.compl,
    measure_compl hs (measure_ne_top _ _), measure_univ]
  have hμs : μ s ≤ 1 := prob_le_one
  refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le hμs ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le ((mul_le_of_le_one_left' ha).trans hμs) ENNReal.one_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_one]
  ring

private def IsCompartmentDegBdd (k lam M : ℕ) (deg : CompartmentVertex 1 k lam → ℕ)
    (i : CompartmentIdx 1 k) : Prop :=
  ∀ x ∈ compartmentFinset 1 k lam i, deg x ≤ M

private lemma isCompartmentDegBdd_iff {k lam M : ℕ} {deg : CompartmentVertex 1 k lam → ℕ}
    {i : CompartmentIdx 1 k} :
    IsCompartmentDegBdd k lam M deg i ↔ ∀ x ∈ compartmentFinset 1 k lam i, deg x ≤ M :=
  Iff.rfl

private lemma isCompartmentDegBdd_iff_forall {k lam M : ℕ} {deg : CompartmentVertex 1 k lam → ℕ}
    {i : CompartmentIdx 1 k} :
    IsCompartmentDegBdd k lam M deg i ↔ ∀ s : Fin lam, deg (i, s) ≤ M :=
  ⟨fun h s ↦ h (i, s) (mem_compartmentFinset.mpr rfl),
    fun h ⟨j, s⟩ hj ↦ by rw [mem_compartmentFinset] at hj; subst hj; exact h s⟩

private lemma percolated_largestComponent_tail_le {k lam M R n : ℕ} [NeZero k]
    (hR1 : 1 ≤ R) (hRk2 : 2 * R ≤ k) (hn_pos : 0 < n) {ε : ℝ}
    (hRm_ε : ((2 * R + 1 : ℕ) : ℝ) * (lam : ℝ) ≤ ε * (n : ℝ))
    (D : Measure ℕ) [IsProbabilityMeasure D] {p : unitInterval} (hp : (p : ℝ) < 1) :
    (percolatedLargestComponentMeasure 1 k lam D p).real {L : ℕ | ε < (L : ℝ) / (n : ℝ)} ≤
      (k : ℝ) * (1 - (D.real {r : ℕ | r ≤ M}) ^ lam * (1 - (p : ℝ)) ^ (lam * M)) ^ R := by
  classical
  have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let q₀ : ℝ := (D.real {r : ℕ | r ≤ M}) ^ lam
  let α : ℝ := (1 - (p : ℝ)) ^ (lam * M)
  have hα : 0 ≤ α := pow_nonneg (sub_nonneg.mpr hp.le) _
  have hα1 : α ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp.le) (by linarith [p.2.1])
  let q : ℝ := q₀ * α
  have hq : 0 ≤ q := mul_nonneg (pow_nonneg measureReal_nonneg _) hα
  have hq1 : q ≤ 1 :=
    (mul_le_of_le_one_left hα (pow_le_one₀ measureReal_nonneg measureReal_le_one)).trans hα1
  let e₁ : CompartmentIdx 1 k := fun _ ↦ 1
  let αE : ℝ≥0∞ := ENNReal.ofReal α
  have hαE1 : αE ≤ 1 := ENNReal.ofReal_le_one.mpr hα1
  have hmeas_per : (percolatedLargestComponentMeasure 1 k lam D p)
      {L : ℕ | ε < (L : ℝ) / (n : ℝ)} ≤
      ∑ i₀ : CompartmentIdx 1 k, ∏ t : Fin R,
        ∫⁻ deg : CompartmentVertex 1 k lam → ℕ,
          (if IsCompartmentDegBdd k lam M deg (i₀ + (2 * t.1) • e₁) then 1 - αE else 1)
          ∂(degSampleMeasure 1 k lam D) := by
    rw [percolatedLargestComponentMeasure_def,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    have hdeg_le : ∀ deg : CompartmentVertex 1 k lam → ℕ,
        ((compartmentModelMeasure deg).prod (bondKeepMeasure deg p))
          {q | ε < (percolatedLargestComponentSize q.1 q.2 : ℝ) / (n : ℝ)} ≤
        ∑ i₀ : CompartmentIdx 1 k, ∏ t : Fin R,
          (if IsCompartmentDegBdd k lam M deg (i₀ + (2 * t.1) • e₁) then 1 - αE else 1) := by
      intro deg
      rw [Measure.prod_apply MeasurableSet.of_discrete]
      have hae : ∀ᵐ σ ∂compartmentModelMeasure deg,
          (bondKeepMeasure deg p)
            {keep | ε < (percolatedLargestComponentSize σ keep : ℝ) / (n : ℝ)} ≤
          ∑ i₀ : CompartmentIdx 1 k, ∏ t : Fin R,
            (if IsCompartmentDegBdd k lam M deg (i₀ + (2 * t.1) • e₁) then 1 - αE else 1) := by
        filter_upwards [compartmentModelMeasure_ae_isMaximalAllowedMatching deg] with σ hmax
        have hσ : IsAllowedPartialMatching σ := ((isMaximalAllowedMatching_iff).mp hmax).1
        let IsIso : (Sym2 (SimpleGraph.HalfEdge deg) → Bool) → CompartmentIdx 1 k → Prop :=
          fun keep i ↦ IsCompartmentDegBdd k lam M deg i ∧
            ∀ e ∈ incidentEdgeFinset σ i, keep e = false
        have hdet : ∀ keep : Sym2 (SimpleGraph.HalfEdge deg) → Bool,
            (∀ i₀ : CompartmentIdx 1 k, ∃ t < R, IsIso keep (i₀ + (2 * t) • e₁)) →
            ¬ ε < (percolatedLargestComponentSize σ keep : ℝ) / (n : ℝ) := by
          intro keep harc hL
          have harc' : ∀ i₀ : CompartmentIdx 1 k, ∃ r < 2 * R, IsIso keep (i₀ + r • e₁) := by
            intro i₀; obtain ⟨t, ht, hiso⟩ := harc i₀; exact ⟨2 * t, by omega, hiso⟩
          have hsz : percolatedLargestComponentSize σ keep ≤ (2 * R + 1) * lam := by
            rw [percolatedLargestComponentSize_def]
            refine Finset.sup_le fun x _ ↦ ?_
            have hcard_eq : @Finset.card _ (@Finset.filter _
                ((bondPercolatedGraph σ keep).Reachable x) (Classical.decPred _) Finset.univ) =
                {y | (bondPercolatedGraph σ keep).Reachable x y}.ncard := by
              rw [← Set.ncard_coe_finset]; congr 1; ext y; simp
            rw [hcard_eq]
            refine ncard_reach_le_of_forall_arc_blocked (by omega : 1 ≤ 2 * R) hσ
              (bondPercolatedGraph_le σ keep) (vertexSet_bondPercolatedGraph σ keep)
              (IsIso keep) ?_ ?_ harc' x
            · intro u w v p hp hv hvu hvw hiso
              obtain ⟨e, he⟩ := exists_inc_of_walk_ne hv hvu
              have he' := (bondPercolatedGraph_inc σ keep e v).mp he
              exact Bool.noConfusion
                ((hiso.2 e (mem_incidentEdgeFinset_of_inc he'.1)).symm.trans he'.2)
            · intro y hy
              have hemp : (bondPercolatedGraph σ keep).incidenceSet y = ∅ := by
                ext e; simp only [Set.mem_empty_iff_false, iff_false]
                rintro ⟨z, hz⟩
                have he' := (bondPercolatedGraph_inc σ keep e y).mp ⟨z, hz⟩
                exact Bool.noConfusion
                  ((hy.2 e (mem_incidentEdgeFinset_of_inc he'.1)).symm.trans he'.2)
              rw [hemp, Set.ncard_empty]; exact Nat.zero_le 1
          have hsz' : (percolatedLargestComponentSize σ keep : ℝ) ≤
              ((2 * R + 1 : ℕ) : ℝ) * (lam : ℝ) := by exact_mod_cast hsz
          exact absurd hL (not_lt.mpr ((div_le_iff₀ hn_pos').mpr (hsz'.trans hRm_ε)))
        have hsub : {keep : Sym2 (SimpleGraph.HalfEdge deg) → Bool |
              ε < (percolatedLargestComponentSize σ keep : ℝ) / (n : ℝ)} ⊆
            ⋃ i₀ : CompartmentIdx 1 k,
              {keep | ∀ t : Fin R, ¬ IsIso keep (i₀ + (2 * t.1) • e₁)} := by
          intro keep hkeep
          by_contra hcon
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_forall, not_not] at hcon
          exact hdet keep (fun i₀ ↦ let ⟨t, ht⟩ := hcon i₀; ⟨t.1, t.2, ht⟩) hkeep
        refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
        refine Finset.sum_le_sum fun i₀ _ ↦ ?_
        let i_map : Fin R → CompartmentIdx 1 k := fun t ↦ i₀ + (2 * t.1) • e₁
        let U₀ : Finset (Fin R) :=
          Finset.univ.filter fun t ↦ IsCompartmentDegBdd k lam M deg (i_map t)
        have heq_set : {keep : Sym2 (SimpleGraph.HalfEdge deg) → Bool |
              ∀ t : Fin R, ¬ IsIso keep (i_map t)} =
            ⋂ t ∈ U₀, {keep | ∃ e ∈ incidentEdgeFinset σ (i_map t), keep e = true} := by
          ext keep
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, U₀, Finset.mem_filter, Finset.mem_univ,
            true_and, IsIso, not_and, not_forall, Bool.not_eq_false]
          exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by simp
        rw [heq_set]
        have hdisj_U₀ : ∀ t₁ ∈ U₀, ∀ t₂ ∈ U₀, t₁ ≠ t₂ →
            Disjoint (incidentEdgeFinset σ (i_map t₁)) (incidentEdgeFinset σ (i_map t₂)) :=
          fun t₁ _ t₂ _ hne ↦ disjoint_incidentEdgeFinset hσ
            (one_lt_torusDist_two_mul_step hRk2 i₀ t₁.2 t₂.2 (fun h ↦ hne (Fin.ext h)))
        rw [bondKeepMeasure_def, pi_bernoulli_inter_exists_true_eq p
          (fun t ↦ incidentEdgeFinset σ (i_map t)) U₀ hdisj_U₀]
        calc ∏ t ∈ U₀, (Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p)
                {keep | ∃ e ∈ incidentEdgeFinset σ (i_map t), keep e = true}
          _ ≤ ∏ _t ∈ U₀, (1 - αE) := by
              refine Finset.prod_le_prod fun t ht ↦ ?_
              have hbdd : IsCompartmentDegBdd k lam M deg (i_map t) :=
                (Finset.mem_filter.mp ht).2
              have hcard_le : #(incidentEdgeFinset σ (i_map t)) ≤ lam * M :=
                card_incidentEdgeFinset_le σ hbdd
              have hreal : ((Measure.pi fun _ ↦
                  ProbabilityTheory.bernoulliMeasure true false p).real
                  {keep | ∃ e ∈ incidentEdgeFinset σ (i_map t), keep e = true}) ≤ 1 - α := by
                rw [pi_bernoulli_exists_true_eq]
                have hpow_ge : α ≤ (1 - (p : ℝ)) ^ #(incidentEdgeFinset σ (i_map t)) :=
                  pow_le_pow_of_le_one (sub_nonneg.mpr hp.le) (by linarith [p.2.1]) hcard_le
                linarith
              rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi fun _ ↦
                  ProbabilityTheory.bernoulliMeasure true false p)
                {keep | ∃ e ∈ incidentEdgeFinset σ (i_map t), keep e = true}), ← measureReal_def]
              calc ENNReal.ofReal ((Measure.pi fun _ ↦
                    ProbabilityTheory.bernoulliMeasure true false p).real _)
                _ ≤ ENNReal.ofReal (1 - α) := ENNReal.ofReal_le_ofReal hreal
                _ = 1 - αE := by rw [ENNReal.ofReal_sub 1 hα, ENNReal.ofReal_one]
          _ = ∏ t : Fin R, (if IsCompartmentDegBdd k lam M deg (i_map t) then 1 - αE else 1) := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
                (fun t ↦ IsCompartmentDegBdd k lam M deg (i_map t))]
              have h1 : ∏ t ∈ Finset.univ.filter
                  (fun t ↦ IsCompartmentDegBdd k lam M deg (i_map t)),
                  (if IsCompartmentDegBdd k lam M deg (i_map t) then 1 - αE else 1) =
                  ∏ _t ∈ U₀, (1 - αE) :=
                Finset.prod_congr rfl fun t ht ↦
                  ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp ht).2).elim
              have h2 : ∏ t ∈ Finset.univ.filter
                  (fun t ↦ ¬ IsCompartmentDegBdd k lam M deg (i_map t)),
                  (if IsCompartmentDegBdd k lam M deg (i_map t) then 1 - αE else 1) = 1 :=
                Finset.prod_eq_one fun t ht ↦
                  ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp ht).2 h).elim
              rw [h1, h2, mul_one]
      calc ∫⁻ σ, (bondKeepMeasure deg p)
            {keep | ε < (percolatedLargestComponentSize σ keep : ℝ) / (n : ℝ)}
            ∂compartmentModelMeasure deg
        _ ≤ ∫⁻ _σ, (∑ i₀ : CompartmentIdx 1 k, ∏ t : Fin R,
              (if IsCompartmentDegBdd k lam M deg (i₀ + (2 * t.1) • e₁) then 1 - αE else 1))
            ∂compartmentModelMeasure deg := lintegral_mono_ae hae
        _ = ∑ i₀ : CompartmentIdx 1 k, ∏ t : Fin R,
              (if IsCompartmentDegBdd k lam M deg (i₀ + (2 * t.1) • e₁) then 1 - αE else 1) := by
            rw [lintegral_const, measure_univ, mul_one]
    have hmap : ∀ deg : CompartmentVertex 1 k lam → ℕ,
        (((compartmentModelMeasure deg).prod (bondKeepMeasure deg p)).map
          fun q ↦ percolatedLargestComponentSize q.1 q.2) {L : ℕ | ε < (L : ℝ) / (n : ℝ)} =
        ((compartmentModelMeasure deg).prod (bondKeepMeasure deg p))
          {q | ε < (percolatedLargestComponentSize q.1 q.2 : ℝ) / (n : ℝ)} := fun deg ↦
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete
    simp_rw [hmap]
    refine (lintegral_mono hdeg_le).trans_eq ?_
    rw [lintegral_finset_sum_simple _ _ _ fun i₀ _ ↦ Measurable.of_discrete]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    let i_map : Fin R → CompartmentIdx 1 k := fun t ↦ i₀ + (2 * t.1) • e₁
    have hinj : Function.Injective i_map := fun t₁ t₂ h ↦ by
      by_contra hne
      have hd := one_lt_torusDist_two_mul_step hRk2 i₀ t₁.2 t₂.2 (fun h' ↦ hne (Fin.ext h'))
      dsimp [i_map] at h; rw [h, ProbabilityTheory.torusDist_self] at hd; omega
    have hfun_eq : ∀ (t : Fin R) (deg : CompartmentVertex 1 k lam → ℕ),
        (if IsCompartmentDegBdd k lam M deg (i₀ + (2 * t.1) • e₁) then (1 - αE : ℝ≥0∞) else 1) =
          (if ∀ s : Fin lam, deg (i_map t, s) ≤ M then (1 - αE : ℝ≥0∞) else 1) :=
      fun t deg ↦ if_congr isCompartmentDegBdd_iff_forall rfl rfl
    simp_rw [hfun_eq]
    have hcomp_indep : iIndepFun
        (fun (t : Fin R) (deg : CompartmentVertex 1 k lam → ℕ) ↦
          if ∀ s : Fin lam, deg (i_map t, s) ≤ M then (1 - αE : ℝ≥0∞) else 1)
        (degSampleMeasure 1 k lam D) :=
      ((iIndepFun_compartmentDeg_degSampleMeasure 1 k lam D).precomp hinj).comp
        (fun _ (g : Fin lam → ℕ) ↦ if ∀ s : Fin lam, g s ≤ M then (1 - αE : ℝ≥0∞) else 1)
        (fun _ ↦ Measurable.of_discrete)
    exact ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
      hcomp_indep (fun _ ↦ Measurable.of_discrete)
  have hsingle : ∀ i : CompartmentIdx 1 k,
      (∫⁻ deg : CompartmentVertex 1 k lam → ℕ,
        (if IsCompartmentDegBdd k lam M deg i then 1 - αE else 1) ∂degSampleMeasure 1 k lam D) =
      1 - αE * ENNReal.ofReal q₀ := fun i ↦ by
    have hs : MeasurableSet
        {deg : CompartmentVertex 1 k lam → ℕ | IsCompartmentDegBdd k lam M deg i} :=
      MeasurableSet.of_discrete
    rw [lintegral_ite_prob (degSampleMeasure 1 k lam D)
      (fun deg ↦ IsCompartmentDegBdd k lam M deg i) hs αE hαE1]
    have hset : {deg : CompartmentVertex 1 k lam → ℕ | IsCompartmentDegBdd k lam M deg i} =
        ((compartmentFinset 1 k lam i : Set _).pi fun _ ↦ {r : ℕ | r ≤ M}) := by
      ext deg; simp [isCompartmentDegBdd_iff]
    have hprob : (degSampleMeasure 1 k lam D)
        {deg : CompartmentVertex 1 k lam → ℕ | IsCompartmentDegBdd k lam M deg i} =
        ENNReal.ofReal q₀ := by
      rw [hset, degSampleMeasure_def, Measure.pi_pi_finset, Finset.prod_const,
        card_compartmentFinset, show q₀ = (D.real {r : ℕ | r ≤ M}) ^ lam from rfl,
        ENNReal.ofReal_pow measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hprob]
  rw [measureReal_def]
  calc ((percolatedLargestComponentMeasure 1 k lam D p)
        {L : ℕ | ε < (L : ℝ) / (n : ℝ)}).toReal
    _ ≤ (∑ i₀ : CompartmentIdx 1 k, ∏ t : Fin R,
          ∫⁻ deg : CompartmentVertex 1 k lam → ℕ,
            (if IsCompartmentDegBdd k lam M deg (i₀ + (2 * t.1) • e₁) then 1 - αE else 1)
            ∂degSampleMeasure 1 k lam D).toReal :=
        ENNReal.toReal_mono (by
          refine ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.prod_ne_top fun _ _ ↦ ?_
          exact (lintegral_mono (g := fun _ ↦ 1) fun _ ↦ by split_ifs <;> simp).trans_lt
            (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.one_lt_top) |>.ne)
          hmeas_per
    _ = (k : ℝ) * (1 - q) ^ R := by
        simp_rw [hsingle, Finset.prod_const, Finset.card_fin, Finset.sum_const, Finset.card_univ,
          card_compartmentIdx, pow_one, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_pow]
        have h1 : (1 - αE * ENNReal.ofReal q₀).toReal = 1 - q := by
          have hqE : αE * ENNReal.ofReal q₀ = ENNReal.ofReal q := by
            dsimp [q, αE]; rw [← ENNReal.ofReal_mul hα, mul_comm α q₀]
          rw [hqE, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hq1) ENNReal.one_ne_top,
            ENNReal.toReal_one, ENNReal.toReal_ofReal hq]
        rw [h1]

/-- **Remark 5.4 (`Remark (Percolation)`, L1910–1912, edge-level formulation)**: for every edge
retention probability `p < 1` on the fixed-compartment circle model (`d = 1`, `m n = lam ≥ 1`,
`k n * lam / n → 1`) and any degree law `D : Measure ℕ`, `L₁(G_n(p))/n → 0` in probability,
establishing percolation threshold `p* = 1`. -/
theorem tendsto_percolated_largestComponent_div_zero_circle {k : ℕ → ℕ} [∀ n, NeZero (k n)]
    {lam : ℕ} (hlam : 1 ≤ lam)
    (hk : Tendsto (fun n : ℕ ↦ ((k n * lam : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (D : Measure ℕ) [IsProbabilityMeasure D] {p : unitInterval} (hp : (p : ℝ) < 1) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (percolatedLargestComponentMeasure 1 (k n) lam D p).real {L : ℕ | ε < (L : ℝ) / (n : ℝ)})
      atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 / 2 < D.real {r : ℕ | r ≤ M} := by
    have hmono : Monotone (fun M : ℕ ↦ {r : ℕ | r ≤ M}) := fun a b hab r hr ↦ hr.trans hab
    have huni : (⋃ M : ℕ, {r : ℕ | r ≤ M}) = Set.univ := by
      ext r
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨r, le_rfl⟩
    have ht : Tendsto (fun M : ℕ ↦ D.real {r : ℕ | r ≤ M}) atTop (𝓝 1) := by
      have h1 := MeasureTheory.tendsto_measure_iUnion_atTop (μ := D) hmono
      rw [huni, measure_univ] at h1
      simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_one] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
    exact (ht.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  let q₀ : ℝ := (D.real {r : ℕ | r ≤ M}) ^ lam
  have hq₀ : 0 < q₀ := pow_pos (by linarith) lam
  let α : ℝ := (1 - (p : ℝ)) ^ (lam * M)
  have hα : 0 < α := pow_pos (sub_pos.mpr hp) (lam * M)
  have hα1 : α ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp.le) (by linarith [p.2.1])
  let q : ℝ := q₀ * α
  have hq : 0 < q := mul_pos hq₀ hα
  have hq1 : q ≤ 1 :=
    (mul_le_of_le_one_left hα.le (pow_le_one₀ measureReal_nonneg measureReal_le_one)).trans hα1
  have hk_ub : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ 2 * (n : ℝ) := by
    filter_upwards [hk.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_ge_atTop 1] with n hn hn1
    have h2 : (k n : ℝ) * (lam : ℝ) < 2 * (n : ℝ) := by
      simpa [Nat.cast_mul] using (div_lt_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).mp hn
    nlinarith [show (1 : ℝ) ≤ (lam : ℝ) from by exact_mod_cast hlam,
      show (0 : ℝ) ≤ (k n : ℝ) from Nat.cast_nonneg _]
  have hk_lb : ∀ᶠ n : ℕ in atTop, (1 / (2 * (lam : ℝ))) * (n : ℝ) ≤ (k n : ℝ) := by
    filter_upwards [hk.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop 1] with n hn hn1
    have h2 : (1 / 2 : ℝ) * (n : ℝ) ≤ (k n : ℝ) * (lam : ℝ) := by
      simpa [Nat.cast_mul] using
        ((lt_div_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).mp hn).le
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
    calc (1 / (2 * (lam : ℝ))) * (n : ℝ) = ((1 / 2 : ℝ) * (n : ℝ)) / (lam : ℝ) := by ring
      _ ≤ ((k n : ℝ) * (lam : ℝ)) / (lam : ℝ) := by gcongr
      _ = (k n : ℝ) := mul_div_cancel_right₀ _ hlam_pos.ne'
  let R : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (1 / 2 : ℝ))
  have hR_div : Tendsto (fun n : ℕ ↦ ((2 * R n + 1 : ℕ) : ℝ) * (lam : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    have h_top : Tendsto (fun n : ℕ ↦
        (4 * (lam : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) + (lam : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul (4 * (lam : ℝ))).add
        ((tendsto_const_nhds (x := (lam : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_top
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hpow1 : 1 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1' (by norm_num)
    have hR_le : (R n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) by positivity)
      linarith
    have hpow_eq : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
    calc ((2 * R n + 1 : ℕ) : ℝ) * (lam : ℝ) / (n : ℝ)
      _ ≤ (2 * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) + 1) * (lam : ℝ) / (n : ℝ) := by push_cast; gcongr
      _ = (4 * (lam : ℝ)) * ((n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ)) + (lam : ℝ) / (n : ℝ) := by ring
      _ = _ := by rw [hpow_eq]
  have htail : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (1 - q) ^ R n) atTop (𝓝 0) :=
    tendsto_mul_one_sub_pow_zero hq (Eventually.of_forall fun _ ↦ hq.le)
      (Eventually.of_forall fun _ ↦ hq1) le_rfl zero_lt_one (Eventually.of_forall fun _ ↦ by simp)
      (by norm_num) hk_ub zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (Eventually.of_forall fun n ↦
        (by simpa only [one_mul] using Nat.le_ceil ((n : ℝ) ^ (1 / 2 : ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hR_div.eventually (Iio_mem_nhds hε),
    hR_div.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), hk_lb,
    eventually_ge_atTop 1] with n hε_n hhalf_n hk_lb_n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRm_ε : ((2 * R n + 1 : ℕ) : ℝ) * (lam : ℝ) ≤ ε * (n : ℝ) :=
    ((div_lt_iff₀ hn_pos).mp hε_n).le
  have hR1 : 1 ≤ R n := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hn_pos _)
  have hRk2 : 2 * R n ≤ k n := by
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
    have h1 : (2 * R n : ℝ) * (lam : ℝ) ≤ ((2 * R n + 1 : ℕ) : ℝ) * (lam : ℝ) := by
      push_cast; gcongr; linarith
    have h3 : (2 * R n : ℝ) * (lam : ℝ) ≤ (k n : ℝ) * (lam : ℝ) := by
      have hhalf : ((2 * R n + 1 : ℕ) : ℝ) * (lam : ℝ) < (1 / 2 : ℝ) * (n : ℝ) :=
        (div_lt_iff₀ hn_pos).mp hhalf_n
      have h4 : (1 / 2 : ℝ) * (n : ℝ) ≤ (k n : ℝ) * (lam : ℝ) := by
        calc (1 / 2 : ℝ) * (n : ℝ) = ((1 / (2 * (lam : ℝ))) * (n : ℝ)) * (lam : ℝ) := by
              field_simp [hlam_pos.ne']
          _ ≤ (k n : ℝ) * (lam : ℝ) := by gcongr
      exact h1.trans (hhalf.le.trans h4)
    exact_mod_cast (mul_le_mul_iff_left₀ hlam_pos).mp h3
  exact percolated_largestComponent_tail_le (M := M) hR1 hRk2 (by omega) hRm_ε D hp

/-- **Remark 5.4 (`TendstoInMeasure` form)**: under the hypotheses of
`tendsto_percolated_largestComponent_div_zero_circle`,
`(percolatedLargestComponentSize q.1 q.2 : ℝ) / n → 0` in probability under
`percolatedSeqMeasure 1 k (fun _ ↦ lam) D p`. -/
theorem tendstoInMeasure_percolated_largestComponent_div_zero_circle {k : ℕ → ℕ}
    [∀ n, NeZero (k n)] {lam : ℕ} (hlam : 1 ≤ lam)
    (hk : Tendsto (fun n : ℕ ↦ ((k n * lam : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (D : Measure ℕ) [IsProbabilityMeasure D] {p : unitInterval} (hp : (p : ℝ) < 1) :
    TendstoInMeasure (percolatedSeqMeasure 1 k (fun _ ↦ lam) D p)
      (fun n ω ↦ (percolatedLargestComponentSize (ω n).2.1 (ω n).2.2 : ℝ) / (n : ℝ))
      atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_percolated_largestComponent_div_zero_circle hlam hk D hp (ε / 2) (by positivity))
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hmp : (percolatedSeqMeasure 1 k (fun _ ↦ lam) D p).map
      (fun ω : PercolatedSampleSpace 1 k (fun _ ↦ lam) ↦
        percolatedLargestComponentSize (ω n).2.1 (ω n).2.2) =
      percolatedLargestComponentMeasure 1 (k n) lam D p := by
    have hev : (percolatedSeqMeasure 1 k (fun _ ↦ lam) D p).map (fun ω ↦ ω n) =
        percolatedGraphMeasure 1 (k n) lam D p :=
      (measurePreserving_eval_infinitePi
        (fun j ↦ percolatedGraphMeasure 1 (k j) lam D p) n).map_eq
    change ((percolatedSeqMeasure 1 k (fun _ ↦ lam) D p).map
      ((fun q ↦ percolatedLargestComponentSize q.2.1 q.2.2) ∘ (fun ω ↦ ω n))) = _
    rw [← Measure.map_map (measurable_of_sigma_perm_prod _) (measurable_pi_apply n), hev,
      percolatedGraphMeasure_map_percolatedLargestComponentSize]
  have hf_meas : Measurable (fun ω : PercolatedSampleSpace 1 k (fun _ ↦ lam) ↦
      percolatedLargestComponentSize (ω n).2.1 (ω n).2.2) :=
    (measurable_of_sigma_perm_prod (fun q ↦ percolatedLargestComponentSize q.2.1 q.2.2)).comp
      (measurable_pi_apply n)
  rw [← hmp, map_measureReal_apply hf_meas MeasurableSet.of_discrete]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
  rw [abs_of_nonneg (by positivity)] at hω; exact lt_of_lt_of_le (by linarith) hω

end Papers.arxiv_2108_04112

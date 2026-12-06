module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, Fei Xu, Fengquan Li, "The
   singularities for a periodic transport equation", arXiv:2108.11741,
   https://arxiv.org/abs/2108.11741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11741.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Auxiliary Sobolev Constants, Commutator Weights, and Riccati Lifespan Bound

This module establishes the `ℓ¹` Sobolev embedding constant (`sobolevL1Const`), an auxiliary
positive constant (`h3EnergyConst`), the `H¹` transport commutator weight inequality
(`abs_weight_one_sq_commutator_le`), and the Riccati differential inequality comparison bound
(`riccati_h3_norm_bound`, Eq. (2.3)) for the periodic nonlocal transport equation

`u_t - (H u)_x u_x + κ Λ^α u = 0` on `AddCircle (2 * π)` (`κ ≥ 0`, `0 < α ≤ 1`).

Note that the claimed `H³` energy inequality Eq. (2.2) (`d/dt ‖u(t)‖_{H³}^2 ≤ c ‖u(t)‖_{H³}^3`)
does not hold for any `c : ℝ` and is refuted in `Papers.arxiv_2108_11741.EnergyCounterexample`;
`riccati_h3_norm_bound` formalizes the standalone Riccati ODE comparison step Eq. (2.3).

## Main declarations

* `Papers.arxiv_2108_11741.sobolevL1Const`: Cauchy--Schwarz embedding constant
  `√(∑_{k ∈ ℤ} (1 + |k|)^{-2}) > 0`.
* `Papers.arxiv_2108_11741.h3EnergyConst`: auxiliary positive constant `64 * sobolevL1Const`
  (unused in the refutation of Eq. (2.2); see `Papers.arxiv_2108_11741.EnergyCounterexample`).
* `Papers.arxiv_2108_11741.abs_weight_one_sq_commutator_le`: commutator weight bound
  `|(1 + |n|)^2 m - (1 + |m|)^2 n| ≤ 6 |n - m| (1 + |n|)(1 + |m|)`.
* `Papers.arxiv_2108_11741.riccati_h3_norm_bound`: Riccati differential inequality comparison
  `‖u(t)‖_{H³} ≤ ‖u(0)‖_{H³} / (1 - c ‖u(0)‖_{H³} t)` (Eq. (2.3)).

## Source correspondence

* `main.tex`:
  - Eq. (2.3) (lines 159–162): `Papers.arxiv_2108_11741.riccati_h3_norm_bound`.
  - For the refutation of Eq. (2.1)–(2.2) (lines 147–157), see
    `Papers.arxiv_2108_11741.EnergyCounterexample`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev InnerProductSpace

namespace Papers.arxiv_2108_11741

open scoped Papers.arxiv_2108_11741

/-- The `ℓ¹` tail weight constant `√(∑_{k ∈ ℤ} (1 + |k|)^{-2}) > 0` controlling `∑ |k|^2 |v_k|` by
`‖v‖_{H³}` via Cauchy--Schwarz. -/
def sobolevL1Const : ℝ :=
  Real.sqrt (∑' k : ℤ, weight (-2) k)

/-- Positivity of `sobolevL1Const`. -/
theorem sobolevL1Const_pos : 0 < sobolevL1Const := by
  unfold sobolevL1Const
  refine Real.sqrt_pos.2 ?_
  have hsumm : Summable fun k : ℤ ↦ weight (-2) k := summable_weight (by norm_num : (-2 : ℝ) < -1)
  have h0 : 0 < weight (-2) 0 := weight_pos (-2) 0
  exact lt_of_lt_of_le h0 (hsumm.le_tsum 0 fun k _ ↦ weight_nonneg (-2) k)

/-- Auxiliary positive constant `64 * sobolevL1Const` (the claimed `H³` energy inequality
Eq. (2.2) is false for every `c : ℝ`; see `Papers.arxiv_2108_11741.EnergyCounterexample`). -/
def h3EnergyConst : ℝ :=
  64 * sobolevL1Const

/-- Positivity of `h3EnergyConst`. -/
theorem h3EnergyConst_pos : 0 < h3EnergyConst :=
  mul_pos (by norm_num) sobolevL1Const_pos

/-- Elementary `H¹` transport commutator weight inequality:
`|(1 + |n|)^2 m - (1 + |m|)^2 n| ≤ 6 |n - m| (1 + |n|)(1 + |m|)` for all `n, m : ℤ`. -/
lemma abs_weight_one_sq_commutator_le (n m : ℤ) :
    |((1 + |(n : ℝ)|) ^ 2 * (m : ℝ) - (1 + |(m : ℝ)|) ^ 2 * (n : ℝ))| ≤
      6 * |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|) := by
  have hn0 : 0 ≤ |(n : ℝ)| := abs_nonneg _
  have hm0 : 0 ≤ |(m : ℝ)| := abs_nonneg _
  have h1n : 1 ≤ 1 + |(n : ℝ)| := le_add_of_nonneg_right hn0
  have h1m : 1 ≤ 1 + |(m : ℝ)| := le_add_of_nonneg_right hm0
  have hdiff : |((n - m : ℤ) : ℝ)| = |(n : ℝ) - (m : ℝ)| := by simp
  have hdecomp : (1 + |(n : ℝ)|) ^ 2 * (m : ℝ) - (1 + |(m : ℝ)|) ^ 2 * (n : ℝ) =
      ((m : ℝ) - (n : ℝ)) + 2 * (|(n : ℝ)| * (m : ℝ) - |(m : ℝ)| * (n : ℝ)) +
        ((n : ℝ) * (m : ℝ) * ((n : ℝ) - (m : ℝ))) := by
    have hsqn : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
    have hsqm : |(m : ℝ)| ^ 2 = (m : ℝ) ^ 2 := sq_abs _
    linear_combination (m : ℝ) * hsqn - (n : ℝ) * hsqm
  have h1 : |((m : ℝ) - (n : ℝ))| ≤ |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|) := by
    rw [abs_sub_comm, ← hdiff]
    calc |((n - m : ℤ) : ℝ)|
        = |((n - m : ℤ) : ℝ)| * 1 * 1 := by ring
      _ ≤ |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|) := by gcongr
  have h2 : |(|(n : ℝ)| * (m : ℝ) - |(m : ℝ)| * (n : ℝ))| ≤
      2 * |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|) := by
    rcases le_total 0 (n : ℝ) with hn | hn <;> rcases le_total 0 (m : ℝ) with hm | hm
    · have hnn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg hn
      have hmm : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg hm
      have hzero : |(n : ℝ)| * (m : ℝ) - |(m : ℝ)| * (n : ℝ) = 0 := by rw [hnn, hmm]; ring
      rw [hzero, abs_zero]
      positivity
    · have hnn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg hn
      have hmm : |(m : ℝ)| = -(m : ℝ) := abs_of_nonpos hm
      have heq : |(n : ℝ)| * (m : ℝ) - |(m : ℝ)| * (n : ℝ) = -(2 * |(n : ℝ)| * |(m : ℝ)|) := by
        rw [hnn, hmm]
        ring
      have hsum : |(n : ℝ)| + |(m : ℝ)| ≤ |((n - m : ℤ) : ℝ)| := by
        rw [hdiff, hnn, hmm, abs_of_nonneg (by linarith)]
        linarith
      have hprod : |(n : ℝ)| * |(m : ℝ)| ≤ (|(n : ℝ)| + |(m : ℝ)|) * (1 + |(m : ℝ)|) := by
        nlinarith [sq_nonneg |(m : ℝ)|]
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      calc 2 * |(n : ℝ)| * |(m : ℝ)|
          = 2 * (|(n : ℝ)| * |(m : ℝ)|) := by ring
        _ ≤ 2 * ((|(n : ℝ)| + |(m : ℝ)|) * (1 + |(m : ℝ)|)) := by gcongr
        _ ≤ 2 * (|((n - m : ℤ) : ℝ)| * (1 + |(m : ℝ)|)) := by gcongr
        _ = 2 * |((n - m : ℤ) : ℝ)| * 1 * (1 + |(m : ℝ)|) := by ring
        _ ≤ 2 * |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|) := by gcongr
    · have hnn : |(n : ℝ)| = -(n : ℝ) := abs_of_nonpos hn
      have hmm : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg hm
      have heq : |(n : ℝ)| * (m : ℝ) - |(m : ℝ)| * (n : ℝ) = 2 * |(n : ℝ)| * |(m : ℝ)| := by
        rw [hnn, hmm]
        ring
      have hsum : |(n : ℝ)| + |(m : ℝ)| ≤ |((n - m : ℤ) : ℝ)| := by
        rw [hdiff, hnn, hmm, abs_of_nonpos (by linarith)]
        linarith
      have hprod : |(n : ℝ)| * |(m : ℝ)| ≤ (|(n : ℝ)| + |(m : ℝ)|) * (1 + |(m : ℝ)|) := by
        nlinarith [sq_nonneg |(m : ℝ)|]
      rw [heq, abs_of_nonneg (by positivity)]
      calc 2 * |(n : ℝ)| * |(m : ℝ)|
          = 2 * (|(n : ℝ)| * |(m : ℝ)|) := by ring
        _ ≤ 2 * ((|(n : ℝ)| + |(m : ℝ)|) * (1 + |(m : ℝ)|)) := by gcongr
        _ ≤ 2 * (|((n - m : ℤ) : ℝ)| * (1 + |(m : ℝ)|)) := by gcongr
        _ = 2 * |((n - m : ℤ) : ℝ)| * 1 * (1 + |(m : ℝ)|) := by ring
        _ ≤ 2 * |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|) := by gcongr
    · have hnn : |(n : ℝ)| = -(n : ℝ) := abs_of_nonpos hn
      have hmm : |(m : ℝ)| = -(m : ℝ) := abs_of_nonpos hm
      have hzero : |(n : ℝ)| * (m : ℝ) - |(m : ℝ)| * (n : ℝ) = 0 := by rw [hnn, hmm]; ring
      rw [hzero, abs_zero]
      positivity
  have h3 : |((n : ℝ) * (m : ℝ) * ((n : ℝ) - (m : ℝ)))| ≤
      |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|) := by
    rw [abs_mul, abs_mul, ← hdiff]
    calc |(n : ℝ)| * |(m : ℝ)| * |((n - m : ℤ) : ℝ)|
        = |((n - m : ℤ) : ℝ)| * |(n : ℝ)| * |(m : ℝ)| := by ring
      _ ≤ |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|) := by
          gcongr <;> linarith
  calc |((1 + |(n : ℝ)|) ^ 2 * (m : ℝ) - (1 + |(m : ℝ)|) ^ 2 * (n : ℝ))|
      = |((m : ℝ) - (n : ℝ)) + 2 * (|(n : ℝ)| * (m : ℝ) - |(m : ℝ)| * (n : ℝ)) +
          ((n : ℝ) * (m : ℝ) * ((n : ℝ) - (m : ℝ)))| := by rw [hdecomp]
    _ ≤ |((m : ℝ) - (n : ℝ)) + 2 * (|(n : ℝ)| * (m : ℝ) - |(m : ℝ)| * (n : ℝ))| +
          |((n : ℝ) * (m : ℝ) * ((n : ℝ) - (m : ℝ)))| := abs_add_le _ _
    _ ≤ |((m : ℝ) - (n : ℝ))| + |2 * (|(n : ℝ)| * (m : ℝ) - |(m : ℝ)| * (n : ℝ))| +
          |((n : ℝ) * (m : ℝ) * ((n : ℝ) - (m : ℝ)))| := by gcongr; exact abs_add_le _ _
    _ = |((m : ℝ) - (n : ℝ))| + 2 * |(|(n : ℝ)| * (m : ℝ) - |(m : ℝ)| * (n : ℝ))| +
          |((n : ℝ) * (m : ℝ) * ((n : ℝ) - (m : ℝ)))| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|) +
          2 * (2 * |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|)) +
          |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|) := by linarith
    _ = 6 * |((n - m : ℤ) : ℝ)| * (1 + |(n : ℝ)|) * (1 + |(m : ℝ)|) := by ring

/-- Riccati comparison inequality (Eq. (2.3)): if `E : ℝ → ℝ` is continuous on `[0, T₀]`,
nonnegative, and satisfies `E'(t) ≤ c * E(t) ^ (3 / 2)` (equivalently
`HasDerivWithinAt E (dE t) (Set.Icc 0 T₀) t` with `dE t ≤ c * E t * Real.sqrt (E t)`), then for
every `t ∈ [0, T₀]` with `c * Real.sqrt (E 0) * t < 1`,
`Real.sqrt (E t) ≤ Real.sqrt (E 0) / (1 - c * Real.sqrt (E 0) * t)`. -/
theorem riccati_h3_norm_bound {c T₀ : ℝ} (hc : 0 < c) (hT₀ : 0 ≤ T₀)
    {E dE : ℝ → ℝ} (hE_nonneg : ∀ t ∈ Set.Icc 0 T₀, 0 ≤ E t)
    (hE_cont : ContinuousOn E (Set.Icc 0 T₀))
    (hE_deriv : ∀ t ∈ Set.Icc 0 T₀, HasDerivWithinAt E (dE t) (Set.Icc 0 T₀) t)
    (hE_le : ∀ t ∈ Set.Icc 0 T₀, dE t ≤ c * E t * Real.sqrt (E t)) :
    ∀ t ∈ Set.Icc 0 T₀, c * Real.sqrt (E 0) * t < 1 →
      Real.sqrt (E t) ≤ Real.sqrt (E 0) / (1 - c * Real.sqrt (E 0) * t) := by
  intro t ht hlt
  let a₀ : ℝ := c * Real.sqrt (E 0)
  have ha₀ : 0 ≤ a₀ := mul_nonneg hc.le (Real.sqrt_nonneg _)
  have htpos₀ : 0 < 1 - a₀ * t := by dsimp [a₀]; linarith
  have hhalf_pos : 0 < 1 - (a₀ / 2) * t := by
    have : (a₀ / 2) * t ≤ a₀ * t := mul_le_mul_of_nonneg_right (half_le_self ha₀) ht.1
    linarith
  have hmain_eps : ∀ ε : ℝ, 0 < ε → ((c + ε) * (Real.sqrt (E 0) + ε) / 2) * t < 1 →
      Real.sqrt (E t) ≤
        (Real.sqrt (E 0) + ε) / (1 - ((c + ε) * (Real.sqrt (E 0) + ε) / 2) * t) := by
    intro ε hε0 hsmall
    let R₀ : ℝ := Real.sqrt (E 0) + ε
    have hR₀ : 0 < R₀ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε0
    let a : ℝ := (c + ε) * R₀ / 2
    have ha_pos : 0 < a := by positivity
    have hpos_factor : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 < 1 - a * s := by
      intro s hs
      have has : a * s ≤ a * t := mul_le_mul_of_nonneg_left hs.2 ha_pos.le
      dsimp [a, R₀] at has ⊢
      linarith
    let B : ℝ → ℝ := fun s ↦ R₀ ^ 2 / (1 - a * s) ^ 2
    have hB_strict : E 0 < B 0 := by
      simp only [B, mul_zero, sub_zero, one_pow, div_one, R₀]
      have h0 : 0 ≤ E 0 := hE_nonneg 0 ⟨le_rfl, hT₀⟩
      calc E 0 = Real.sqrt (E 0) ^ 2 := (Real.sq_sqrt h0).symm
        _ < (Real.sqrt (E 0) + ε) ^ 2 := by nlinarith [Real.sqrt_nonneg (E 0)]
    by_contra hnot
    push Not at hnot
    have hB_t : B t < E t := by
      have htpos : 0 < 1 - a * t := hpos_factor t ⟨ht.1, le_rfl⟩
      have hEt0 : 0 ≤ E t := hE_nonneg t ht
      have hsq : ((R₀ / (1 - a * t)) ^ 2) < Real.sqrt (E t) ^ 2 := by
        nlinarith [div_pos hR₀ htpos]
      rw [Real.sq_sqrt hEt0, div_pow] at hsq
      exact hsq
    let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) t | B s ≤ E s}
    have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hB_t.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let s₀ : ℝ := sInf S
    have hs₀_mem_Icc : s₀ ∈ Set.Icc (0 : ℝ) t :=
      ⟨le_csInf hS_ne fun _ hs ↦ hs.1.1, csInf_le hS_bdd ⟨⟨ht.1, le_rfl⟩, hB_t.le⟩⟩
    have hs₀_T₀ : s₀ ∈ Set.Icc 0 T₀ := ⟨hs₀_mem_Icc.1, hs₀_mem_Icc.2.trans ht.2⟩
    have hB_cont : ContinuousOn B (Set.Icc (0 : ℝ) t) := by
      refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦ pow_ne_zero 2 (hpos_factor s hs).ne'
      fun_prop
    have hS_closed : IsClosed S := by
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T₀ := Set.Icc_subset_Icc_right ht.2
      exact isClosed_Icc.isClosed_le hB_cont (hE_cont.mono hsub)
    have hs₀_in_S : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hs₀_pos : 0 < s₀ := by
      refine lt_of_le_of_ne hs₀_mem_Icc.1 fun h0 ↦ ?_
      have hBE := hs₀_in_S.2
      rw [← h0] at hBE
      linarith
    have hEB_eq : E s₀ = B s₀ := by
      refine le_antisymm ?_ hs₀_in_S.2
      have hlt_left : ∀ s ∈ Set.Ico (0 : ℝ) s₀, E s ≤ B s := by
        intro s hs
        by_contra hgt
        push Not at hgt
        have hs_in : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hs₀_mem_Icc.2⟩, hgt.le⟩
        exact not_lt.2 (csInf_le hS_bdd hs_in) hs.2
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T₀ := Set.Icc_subset_Icc_right ht.2
      have hsub2 : Set.Ico (0 : ℝ) s₀ ⊆ Set.Icc (0 : ℝ) t :=
        fun x hx ↦ ⟨hx.1, hx.2.le.trans hs₀_mem_Icc.2⟩
      let seq : ℕ → ℝ := fun k ↦ s₀ - s₀ / ((k : ℝ) + 2)
      have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Ico (0 : ℝ) s₀ := by
        intro k
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hdiv_pos : 0 < s₀ / ((k : ℝ) + 2) := div_pos hs₀_pos (by linarith)
        have hdiv_lt : s₀ / ((k : ℝ) + 2) < s₀ := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have hseq_lim : Tendsto seq atTop (𝓝 s₀) := by
        have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hterm : Tendsto (fun k : ℕ ↦ s₀ * ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
          simpa using hinv.const_mul s₀
        simpa [seq, div_eq_mul_inv] using tendsto_const_nhds.sub hterm
      have hE_lim : Tendsto (fun k ↦ E (seq k)) atTop (𝓝 (E s₀)) :=
        (hE_cont.mono hsub s₀ hs₀_mem_Icc).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
            (Eventually.of_forall fun k ↦ hsub2 (hseq_mem k)))
      have hB_lim : Tendsto (fun k ↦ B (seq k)) atTop (𝓝 (B s₀)) :=
        (hB_cont s₀ hs₀_mem_Icc).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
            (Eventually.of_forall fun k ↦ hsub2 (hseq_mem k)))
      exact le_of_tendsto_of_tendsto hE_lim hB_lim
        (Eventually.of_forall fun k ↦ hlt_left (seq k) (hseq_mem k))
    have hpos_s₀ : 0 < 1 - a * s₀ := hpos_factor s₀ hs₀_mem_Icc
    have hB_deriv : HasDerivAt B (2 * a * R₀ ^ 2 / (1 - a * s₀) ^ 3) s₀ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - a * s) (-a) s₀ := by
        simpa using ((hasDerivAt_id s₀).const_mul a).const_sub 1
      have hpow : HasDerivAt (fun s : ℝ ↦ (1 - a * s) ^ 2) (2 * (1 - a * s₀) * (-a)) s₀ := by
        convert hlin.pow 2 using 1
        ring
      have hdiv := (hasDerivAt_const s₀ (R₀ ^ 2)).div hpow (pow_ne_zero 2 hpos_s₀.ne')
      convert hdiv using 1
      field_simp [hpos_s₀.ne']
      ring
    have hsqrt_s₀ : Real.sqrt (E s₀) = R₀ / (1 - a * s₀) := by
      rw [hEB_eq]
      simp only [B]
      rw [Real.sqrt_div (sq_nonneg R₀), Real.sqrt_sq hR₀.le, Real.sqrt_sq hpos_s₀.le]
    have hdE_lt_dB : dE s₀ < 2 * a * R₀ ^ 2 / (1 - a * s₀) ^ 3 := by
      have hle1 := hE_le s₀ hs₀_T₀
      rw [hsqrt_s₀, hEB_eq] at hle1
      simp only [B] at hle1
      have hpos_rhs : 0 < R₀ ^ 2 / (1 - a * s₀) ^ 2 * (R₀ / (1 - a * s₀)) := by positivity
      have hrewrite : 2 * a * R₀ ^ 2 / (1 - a * s₀) ^ 3 =
          (c + ε) * (R₀ ^ 2 / (1 - a * s₀) ^ 2 * (R₀ / (1 - a * s₀))) := by
        dsimp only [a]
        field_simp [hpos_s₀.ne']
      have hmul_strict := mul_lt_mul_of_pos_right (lt_add_of_pos_right c hε0) hpos_rhs
      linarith
    have hdiff_deriv : HasDerivWithinAt (fun s ↦ E s - B s)
        (dE s₀ - 2 * a * R₀ ^ 2 / (1 - a * s₀) ^ 3) (Set.Icc 0 T₀) s₀ :=
      (hE_deriv s₀ hs₀_T₀).sub hB_deriv.hasDerivWithinAt
    have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hdiff_deriv
    have hneg_slope : ∀ᶠ s in 𝓝[Set.Icc 0 T₀ \ {s₀}] s₀,
        slope (fun x ↦ E x - B x) s₀ s < 0 :=
      hslope.eventually (gt_mem_nhds (sub_neg.2 hdE_lt_dB))
    have hIoo_sub : Set.Ioo 0 s₀ ⊆ Set.Icc 0 T₀ \ {s₀} := by
      intro s hs
      exact ⟨⟨hs.1.le, hs.2.le.trans hs₀_T₀.2⟩, ne_of_lt hs.2⟩
    have hIoo_mem : Set.Ioo 0 s₀ ∈ 𝓝[<] s₀ := Ioo_mem_nhdsLT hs₀_pos
    have hnhds_left : ∀ᶠ s in 𝓝[<] s₀, slope (fun x ↦ E x - B x) s₀ s < 0 := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hs₀_pos]
      exact nhdsWithin_mono s₀ hIoo_sub hneg_slope
    obtain ⟨s₁, hs₁_slope, hs₁_Ioo⟩ := (Filter.Eventually.and hnhds_left hIoo_mem).exists
    rw [slope_def_field, hEB_eq, sub_self, div_neg_iff] at hs₁_slope
    have hs₁_sub_neg : s₁ - s₀ < 0 := sub_neg.2 hs₁_Ioo.2
    have hEs₁_gt : B s₁ < E s₁ := by
      rcases hs₁_slope with ⟨hnum_pos, _⟩ | ⟨_, hden_pos⟩
      · linarith
      · linarith
    have hs₁_in : s₁ ∈ S := ⟨⟨hs₁_Ioo.1.le, hs₁_Ioo.2.le.trans hs₀_mem_Icc.2⟩, hEs₁_gt.le⟩
    exact not_lt.2 (csInf_le hS_bdd hs₁_in) hs₁_Ioo.2
  -- Pass to the limit `ε → 0⁺` along `1 / (k + 1)`.
  let eps : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ inv_pos.2 (by positivity)
  have heps_lim : Tendsto eps atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let den : ℝ → ℝ := fun ε ↦ 1 - ((c + ε) * (Real.sqrt (E 0) + ε) / 2) * t
  have hden_cont : Continuous den := by fun_prop
  have hden0 : den 0 = 1 - (a₀ / 2) * t := by simp [den, a₀]
  have hden_lim : Tendsto (fun k ↦ den (eps k)) atTop (𝓝 (1 - (a₀ / 2) * t)) := by
    rw [← hden0]
    exact hden_cont.continuousAt.tendsto.comp heps_lim
  have hnum_lim : Tendsto (fun k ↦ Real.sqrt (E 0) + eps k) atTop (𝓝 (Real.sqrt (E 0))) := by
    simpa using tendsto_const_nhds.add heps_lim
  have hquot_lim : Tendsto (fun k ↦ (Real.sqrt (E 0) + eps k) / den (eps k)) atTop
      (𝓝 (Real.sqrt (E 0) / (1 - (a₀ / 2) * t))) :=
    hnum_lim.div hden_lim hhalf_pos.ne'
  have hev_small : ∀ᶠ k in atTop, ((c + eps k) * (Real.sqrt (E 0) + eps k) / 2) * t < 1 := by
    have hpos_ev := hden_lim.eventually (lt_mem_nhds hhalf_pos)
    refine hpos_ev.mono fun k hk ↦ ?_
    dsimp [den] at hk
    linarith
  have hle_half : Real.sqrt (E t) ≤ Real.sqrt (E 0) / (1 - (a₀ / 2) * t) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hquot_lim
      (hev_small.mono fun k hk ↦ hmain_eps (eps k) (heps_pos k) hk)
  refine hle_half.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) htpos₀ ?_)
  have : (a₀ / 2) * t ≤ a₀ * t := mul_le_mul_of_nonneg_right (half_le_self ha₀) ht.1
  dsimp [a₀] at this ⊢
  linarith

end Papers.arxiv_2108_11741

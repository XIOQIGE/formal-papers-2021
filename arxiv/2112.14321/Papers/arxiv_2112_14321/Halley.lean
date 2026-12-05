module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos F. Borges,
   "A Correctly Rounded Newton Step for the Reciprocal Square Root",
   arXiv:2112.14321v1, https://arxiv.org/abs/2112.14321. Original paper copyright (c) 2021
   Carlos F. Borges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14321.NewtonFaithful

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Halley's Method Compensation and Correct-Rounding Analysis (`arXiv:2112.14321v1`)

Formalization of Subsection 2.3 (`lines 211–245`) and the Halley conjecture from Section 3
(`line 314`) of Carlos F. Borges, *A Correctly Rounded Newton Step for the Reciprocal Square Root*
(`arXiv:2112.14321v1`):

- **Halley's method compensation (Eq. `(2.10)`, `\ref{ohyeah}`) and Algorithm 3
  (`rsqrtHalley`)**: exact cubic residual identities (`nu_eq_halley_cubic_rem`,
  `nu_eq_halleyCorrection_add`), asymptotic $O(\mathbf{u}^3)$ estimate
  (`isBigO_nu_sub_halleyCorrection`), $4^k$ scaling equivariance (`rsqrtHalley_mul_four_zpow`),
  resolution of $(1 - 2\mathbf{u}_p) 4^k$ for all $p \ge 3$
  (`rsqrtHalley_one_sub_two_unitRoundoff_mul_four_zpow_eq`), relative error bound
  $\le \mathbf{u} + O(\mathbf{u}^2)$ (`abs_rsqrtHalley_sub_sqrt_inv_rel_le`), and
  precision-general faithfulness (`isFaithfulRound_rsqrtHalley`,
  `binary64_rsqrtHalley_isFaithfulRound`).
- **Disproof of the general-precision Halley correct-rounding conjecture**: defining
  `RsqrtHalleyCorrectlyRounded p` (`lines 245, 314`), we exhibit explicit verified counterexamples
  at $p = 6$ ($x = 13/16$) and $p = 8$ ($x = 155/256$), while keeping the IEEE-754 binary64 case
  `RsqrtHalleyCorrectlyRounded 53` cleanly isolated.

## Main declarations

- `Papers.arxiv_2112_14321.halleyCorrection`,
  `Papers.arxiv_2112_14321.rsqrtHalleyApprox`,
  `Papers.arxiv_2112_14321.rsqrtHalley`,
  `Papers.arxiv_2112_14321.RsqrtHalleyCorrectlyRounded`.
- `Papers.arxiv_2112_14321.nu_eq_halley_cubic_rem`,
  `Papers.arxiv_2112_14321.nu_eq_halleyCorrection_add`,
  `Papers.arxiv_2112_14321.isBigO_nu_sub_halleyCorrection`,
  `Papers.arxiv_2112_14321.rsqrtHalley_mul_four_zpow`,
  `Papers.arxiv_2112_14321.rsqrtHalley_one_sub_two_unitRoundoff_mul_four_zpow_eq`,
  `Papers.arxiv_2112_14321.abs_rsqrtHalley_sub_sqrt_inv_rel_le`,
  `Papers.arxiv_2112_14321.isFaithfulRound_rsqrtHalley`,
  `Papers.arxiv_2112_14321.binary64_rsqrtHalley_isFaithfulRound`.
- `Papers.arxiv_2112_14321.not_rsqrtHalleyCorrectlyRounded_six`,
  `Papers.arxiv_2112_14321.not_rsqrtHalleyCorrectlyRounded_eight`.

## Source correspondence

- `main.tex` (`arXiv:2112.14321v1`):
  - Subsection 2.3 (`lines 213–245`,  Eq. `(2.10)`, Algorithm 3
    ):
    `halleyCorrection`, `rsqrtHalleyApprox`, `rsqrtHalley`, `nu_eq_halley_cubic_rem`,
    `nu_eq_halleyCorrection_add`, `isBigO_nu_sub_halleyCorrection`, `rsqrtHalley_mul_four_zpow`,
    `rsqrtHalley_one_sub_two_unitRoundoff_mul_four_zpow_eq`,
    `abs_rsqrtHalley_sub_sqrt_inv_rel_le`, `isFaithfulRound_rsqrtHalley`,
    `binary64_rsqrtHalley_isFaithfulRound`.
  - Subsection 2.3 (`line 245`) & Section 3 (`line 314`):
    `RsqrtHalleyCorrectlyRounded`, `not_rsqrtHalleyCorrectlyRounded_six`,
    `not_rsqrtHalleyCorrectlyRounded_eight`.

## Formalization notes

- Subsection 2.3 (`line 245`) & Section 3 (`line 314`): Algorithm 3 (`rsqrtHalley`) is not
  universally correctly rounded across low IEEE-754 precisions (`p = 6` at `x = 13/16` and `p = 8`
  at `x = 155/256`); the double-precision (`p = 53`) statement `RsqrtHalleyCorrectlyRounded 53`
  remains open. See `Papers/arxiv_2112_14321/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2112_14321

open Filter Topology FloatingPoint

/-! ### Definitions: Halley's compensation, Algorithm 3, and correct-rounding predicate -/

section Defs

/-- Exact Halley relative-error compensation $\bar{\nu} (1 + \frac{3}{2}\bar{\nu})$. -/
noncomputable def halleyCorrection (x y : ℝ) : ℝ :=
  newtonCorrection x y * (1 + (3 / 2 : ℝ) * newtonCorrection x y)

/-- Definitional expansion of `halleyCorrection`. -/
theorem halleyCorrection_def (x y : ℝ) :
    halleyCorrection x y = newtonCorrection x y * (1 + (3 / 2 : ℝ) * newtonCorrection x y) := by
  rfl

/-- Exact unrounded Halley-compensated approximation
$y + y\,\bar{\nu}(1 + \frac{3}{2}\bar{\nu})$. -/
noncomputable def rsqrtHalleyApprox (x y : ℝ) : ℝ :=
  y + y * halleyCorrection x y

/-- Definitional expansion of `rsqrtHalleyApprox`. -/
theorem rsqrtHalleyApprox_def (x y : ℝ) :
    rsqrtHalleyApprox x y = y + y * halleyCorrection x y := by rfl

/-- IEEE-754 precision-$p$ round-to-nearest-even Halley-compensated reciprocal square root extending
`rsqrtNewton` with `1.5 * nubar` and two FMA steps. -/
noncomputable def rsqrtHalley (p : ℕ) (x : ℝ) : ℝ :=
  let r := rnDiv p 1 x
  let y := rnSqrt p r
  let mxhalf := rnBinade p (-0.5 * x)
  let sigma := fma p mxhalf r 0.5
  let tau := fma p y y (-r)
  let nubar := fma p mxhalf tau sigma
  let nu := fma p (rnBinade p ((3 / 2 : ℝ) * nubar)) nubar nubar
  fma p y nu y

/-- Definitional expansion of `rsqrtHalley`. -/
theorem rsqrtHalley_def (p : ℕ) (x : ℝ) :
    rsqrtHalley p x =
      let r := rnDiv p 1 x
      let y := rnSqrt p r
      let mxhalf := rnBinade p (-0.5 * x)
      let sigma := fma p mxhalf r 0.5
      let tau := fma p y y (-r)
      let nubar := fma p mxhalf tau sigma
      let nu := fma p (rnBinade p ((3 / 2 : ℝ) * nubar)) nubar nubar
      fma p y nu y := by rfl

/-- Correct-rounding predicate for `rsqrtHalley` at radix-2 precision `p`:
for every positive `x ∈ IsBinaryFloat p`, `rsqrtHalley p x = rnSqrt p (1 / x)`. -/
def RsqrtHalleyCorrectlyRounded (p : ℕ) : Prop :=
  ∀ x : ℝ, IsBinaryFloat p x → 0 < x → rsqrtHalley p x = rnSqrt p (1 / x)

/-- Definitional expansion of `RsqrtHalleyCorrectlyRounded`. -/
theorem rsqrtHalleyCorrectlyRounded_def (p : ℕ) :
    RsqrtHalleyCorrectlyRounded p =
      (∀ x : ℝ, IsBinaryFloat p x → 0 < x → rsqrtHalley p x = rnSqrt p (1 / x)) := by rfl

/-- Equivalence characterization of `RsqrtHalleyCorrectlyRounded`. -/
@[simp, grind =]
theorem rsqrtHalleyCorrectlyRounded_iff (p : ℕ) :
    RsqrtHalleyCorrectlyRounded p ↔
      ∀ x : ℝ, IsBinaryFloat p x → 0 < x → rsqrtHalley p x = rnSqrt p (1 / x) := by rfl

end Defs

/-! ### Halley's method identities, Algorithm 3, scaling, error bound, and faithfulness -/

section HalleyAnalysis

/-- Exact cubic remainder identity for Halley's method in terms of `ν` and `newtonCorrection x y`:
`ν - newtonCorrection x y * (1 + (3 / 2 : ℝ) * ν) = ν ^ 3 / (4 * (1 + ν) ^ 2)`. -/
theorem nu_eq_halley_cubic_rem {x y ν : ℝ} (hx : 0 < x) (h1ν : 1 + ν ≠ 0)
    (h : Real.sqrt (1 / x) = y * (1 + ν)) :
    ν - newtonCorrection x y * (1 + (3 / 2 : ℝ) * ν) = ν ^ 3 / (4 * (1 + ν) ^ 2) := by
  have hxy2 := mul_sq_eq_inv_one_add_sq hx h1ν h
  rw [newtonCorrection_def, hxy2]
  field_simp [h1ν]; ring

/-- Exact cubic remainder identity for `halleyCorrection`:
`ν - halleyCorrection x y = (ν ^ 3 * (20 + 25 * ν + 8 * ν ^ 2)) / (8 * (1 + ν) ^ 4)`. -/
theorem nu_eq_halleyCorrection_add {x y ν : ℝ} (hx : 0 < x) (h1ν : 1 + ν ≠ 0)
    (h : Real.sqrt (1 / x) = y * (1 + ν)) :
    ν - halleyCorrection x y =
      (ν ^ 3 * (20 + 25 * ν + 8 * ν ^ 2)) / (8 * (1 + ν) ^ 4) := by
  have hxy2 := mul_sq_eq_inv_one_add_sq hx h1ν h
  rw [halleyCorrection_def, newtonCorrection_def, hxy2]
  field_simp [h1ν]; ring

/-- Asymptotic cubic estimate `|ν - halleyCorrection x y| = O(ν ^ 3)`:
the remainder `(ν ^ 3 * (20 + 25 * ν + 8 * ν ^ 2)) / (8 * (1 + ν) ^ 4)` is
`=O[𝓝 0] (fun ν ↦ ν ^ 3)`. -/
theorem isBigO_nu_sub_halleyCorrection :
    (fun ν : ℝ ↦ (ν ^ 3 * (20 + 25 * ν + 8 * ν ^ 2)) / (8 * (1 + ν) ^ 4))
      =O[𝓝 (0 : ℝ)] fun ν : ℝ ↦ ν ^ 3 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨75, ?_⟩
  have hmem : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
  filter_upwards [hmem] with ν hν
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hν
  have hle := hν.le
  have h1ν : 1 / 2 ≤ 1 + ν := by linarith [(abs_le.mp hle).1]
  have hquad_nn : 0 ≤ 20 + 25 * ν + 8 * ν ^ 2 := by nlinarith [(abs_le.mp hle).1]
  have hquad_le : 20 + 25 * ν + 8 * ν ^ 2 ≤ 69 / 2 := by nlinarith [(abs_le.mp hle).2]
  have hden : 1 / 2 ≤ 8 * (1 + ν) ^ 4 := by
    have hsq : 1 / 4 ≤ (1 + ν) ^ 2 := by nlinarith
    have h4 : 1 / 16 ≤ (1 + ν) ^ 4 := by
      calc (1 / 16 : ℝ) = (1 / 4) ^ 2 := by norm_num
        _ ≤ ((1 + ν) ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hsq 2
        _ = (1 + ν) ^ 4 := by ring
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_nonneg hquad_nn, abs_of_nonneg (by positivity : 0 ≤ 8 * (1 + ν) ^ 4)]
  calc |ν| ^ 3 * (20 + 25 * ν + 8 * ν ^ 2) / (8 * (1 + ν) ^ 4)
      ≤ (|ν| ^ 3 * (69 / 2)) / (1 / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hquad_le (by positivity))
          (by norm_num) hden
    _ ≤ 75 * |ν| ^ 3 := by linarith [pow_nonneg (abs_nonneg ν) 3]

/-- `rsqrtHalley p x` always lies in `IsBinaryFloat p` for `1 ≤ p`. -/
theorem isBinaryFloat_rsqrtHalley {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsBinaryFloat p (rsqrtHalley p x) := by
  rw [rsqrtHalley_def]; exact isBinaryFloat_fma hp _ _ _

/-- Exact scaling equivariance for `rsqrtHalley` under powers of four (`4 ^ k`) when `0 < x`. -/
theorem rsqrtHalley_mul_four_zpow (p : ℕ) {x : ℝ} (hx : 0 < x) (k : ℤ) :
    rsqrtHalley p (x * (4 : ℝ) ^ k) = rsqrtHalley p x * (2 : ℝ) ^ (-k) := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h4eq : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
  have h4neg : (4 : ℝ) ^ (-k) = (2 : ℝ) ^ (-2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, mul_neg, neg_mul]
  have hpow_add : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-2 * k) = 1 := by
    rw [← zpow_add₀ h2ne, show 2 * k + -2 * k = 0 by ring, zpow_zero]
  have hr_eq : rnDiv p 1 (x * (4 : ℝ) ^ k) = rnDiv p 1 x * (2 : ℝ) ^ (-2 * k) := by
    rw [rnDiv_def, rnDiv_def, show 1 / (x * (4 : ℝ) ^ k) = (1 / x) * (4 : ℝ) ^ (-k) by
      rw [zpow_neg]; field_simp [hx.ne', h4pos.ne'], h4neg, rnBinade_mul_zpow_two]
  have hy_eq : rnSqrt p (rnDiv p 1 (x * (4 : ℝ) ^ k)) =
      rnSqrt p (rnDiv p 1 x) * (2 : ℝ) ^ (-k) := by
    simpa [rsqrtNaive_def] using rsqrtNaive_mul_four_zpow p hx k
  have hm_eq : rnBinade p (-0.5 * (x * (4 : ℝ) ^ k)) =
      rnBinade p (-0.5 * x) * (2 : ℝ) ^ (2 * k) := by
    rw [h4eq, show -0.5 * (x * (2 : ℝ) ^ (2 * k)) = (-0.5 * x) * (2 : ℝ) ^ (2 * k) by ring,
      rnBinade_mul_zpow_two]
  have hsig_eq : fma p (rnBinade p (-0.5 * (x * (4 : ℝ) ^ k)))
      (rnDiv p 1 (x * (4 : ℝ) ^ k)) 0.5 =
      fma p (rnBinade p (-0.5 * x)) (rnDiv p 1 x) 0.5 := by
    rw [fma_def, fma_def, hm_eq, hr_eq]
    congr 1; linear_combination (rnBinade p (-0.5 * x) * rnDiv p 1 x) * hpow_add
  have htau_eq : fma p (rnSqrt p (rnDiv p 1 (x * (4 : ℝ) ^ k)))
      (rnSqrt p (rnDiv p 1 (x * (4 : ℝ) ^ k))) (-rnDiv p 1 (x * (4 : ℝ) ^ k)) =
      fma p (rnSqrt p (rnDiv p 1 x)) (rnSqrt p (rnDiv p 1 x)) (-rnDiv p 1 x) *
        (2 : ℝ) ^ (-2 * k) := by
    have h2neg : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ (-k) = (2 : ℝ) ^ (-2 * k) := by
      rw [← zpow_add₀ h2ne]; congr 1; ring
    rw [hy_eq, hr_eq, fma_def, fma_def, ← rnBinade_mul_zpow_two]
    congr 1; linear_combination (rnSqrt p (rnDiv p 1 x) ^ 2) * h2neg
  have hnubar_eq : fma p (rnBinade p (-0.5 * (x * (4 : ℝ) ^ k)))
      (fma p (rnSqrt p (rnDiv p 1 (x * (4 : ℝ) ^ k)))
        (rnSqrt p (rnDiv p 1 (x * (4 : ℝ) ^ k))) (-rnDiv p 1 (x * (4 : ℝ) ^ k)))
      (fma p (rnBinade p (-0.5 * (x * (4 : ℝ) ^ k))) (rnDiv p 1 (x * (4 : ℝ) ^ k)) 0.5) =
      fma p (rnBinade p (-0.5 * x))
        (fma p (rnSqrt p (rnDiv p 1 x)) (rnSqrt p (rnDiv p 1 x)) (-rnDiv p 1 x))
        (fma p (rnBinade p (-0.5 * x)) (rnDiv p 1 x) 0.5) := by
    rw [hsig_eq, htau_eq, hm_eq, fma_def]
    conv_rhs => rw [fma_def]
    congr 1
    linear_combination (rnBinade p (-0.5 * x) *
      fma p (rnSqrt p (rnDiv p 1 x)) (rnSqrt p (rnDiv p 1 x)) (-rnDiv p 1 x)) * hpow_add
  rw [rsqrtHalley_def, rsqrtHalley_def]
  dsimp only
  rw [hnubar_eq, hy_eq]
  exact fma_mul_zpow_two p _ _ _ (-k)

/-- Resolution of the `1 - 2u` failure case: for every precision `p ≥ 3` and every `k : ℤ`,
`rsqrtHalley p ((1 - 2 * unitRoundoff p) * 4 ^ k)` equals the exact correctly rounded reciprocal
square root `rnSqrt p (1 / x) = (1 + 2 * unitRoundoff p) * 2 ^ (-k)`. -/
theorem rsqrtHalley_one_sub_two_unitRoundoff_mul_four_zpow_eq {p : ℕ} (hp : 3 ≤ p) (k : ℤ) :
    let x : ℝ := (1 - 2 * unitRoundoff p) * (4 : ℝ) ^ k
    rsqrtHalley p x = rnSqrt p (1 / x) := by
  set u := unitRoundoff p
  set x₀ := 1 - 2 * u
  obtain ⟨hx₀_bin, hx₀_pos, _, hy_eq, _, _, _, hnubar_eq, hcr_eq⟩ := trace_one_sub_two_u_unit hp
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_le : u ≤ 1 / 8 := by
    rw [show u = unitRoundoff p by rfl, unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-3 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 8 := by norm_num
  have ht32 : rnBinade p ((3 / 2 : ℝ) * u) = (3 / 2 : ℝ) * u := by
    have h32 : IsBinaryFloat p (3 / 2 : ℝ) := isBinaryFloat_three_halves (by omega)
    have hbin : IsBinaryFloat p ((3 / 2 : ℝ) * u) := by
      rw [show u = (2 : ℝ) ^ (-(p : ℤ)) from unitRoundoff_def p]
      exact h32.mul_zpow_two (by omega) (-(p : ℤ))
    exact rnBinade_eq_self_of_isBinaryFloat (by omega) hbin
  have hnu_eq : fma p ((3 / 2 : ℝ) * u) u u = u + 2 * u ^ 2 := by
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hval : (3 / 2 : ℝ) * u * u + u = u + 3 / 2 * u ^ 2 := by ring
    have hu_exp : binadeExponent (u + 3 / 2 * u ^ 2) = -(p : ℤ) := by
      rw [binadeExponent_eq_iff (by positivity), abs_of_pos (by positivity)]
      refine ⟨?_, ?_⟩
      · have hu_eq : (2 : ℝ) ^ (-(p : ℤ)) = u := (unitRoundoff_def p).symm
        rw [hu_eq]; linarith [sq_pos_of_pos hu_pos]
      · have h2p : (2 : ℝ) ^ (-(p : ℤ) + 1) = 2 * u := by
          rw [zpow_add₀ h2ne, zpow_one, ← unitRoundoff_def]; ring
        nlinarith [hu_pos, hu_le]
    have hulp : binadeUlp p (u + 3 / 2 * u ^ 2) = 2 * u ^ 2 := by
      rw [binadeUlp_of_ne_zero p (by positivity), hu_exp,
        show -(p : ℤ) + 1 - (p : ℤ) = (-2 * (p : ℤ)) + 1 by ring,
        zpow_add₀ h2ne, zpow_one]
      have hu2 : (2 : ℝ) ^ (-2 * (p : ℤ)) = u ^ 2 := by
        rw [show u = (2 : ℝ) ^ (-(p : ℤ)) from unitRoundoff_def p, ← zpow_natCast, ← zpow_mul]
        congr 1; ring
      rw [hu2]; ring
    have hpow_u : (2 : ℝ) ^ (p - 1) * (2 * u ^ 2) = u := by
      have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have h1 : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 - 2 * (p : ℤ)) = u := by
        rw [← zpow_natCast, hp1, ← zpow_add₀ h2ne,
          show (p : ℤ) - 1 + (1 - 2 * (p : ℤ)) = -(p : ℤ) by ring, ← unitRoundoff_def]
      have h2 : (2 : ℝ) ^ (1 - 2 * (p : ℤ)) = 2 * u ^ 2 := by
        rw [show (1 : ℤ) - 2 * (p : ℤ) = (-2 * (p : ℤ)) + 1 by ring, zpow_add₀ h2ne, zpow_one]
        have hu2 : (2 : ℝ) ^ (-2 * (p : ℤ)) = u ^ 2 := by
          rw [show u = (2 : ℝ) ^ (-(p : ℤ)) from unitRoundoff_def p, ← zpow_natCast, ← zpow_mul]
          congr 1; ring
        rw [hu2]; ring
      rw [← h2]; exact h1
    set m : ℤ := (2 ^ (p - 1) : ℤ) + 1
    have hm_mul : (m : ℝ) * (2 * u ^ 2) = u + 2 * u ^ 2 := by
      push_cast [m]; rw [add_mul, one_mul, hpow_u]
    have hdist : |(u + 3 / 2 * u ^ 2) / (2 * u ^ 2) - (m : ℝ)| < 1 / 2 := by
      have hdiv : (u + 3 / 2 * u ^ 2) / (2 * u ^ 2) - (m : ℝ) = -(1 / 4) := by
        field_simp [hu_pos.ne']
        have hm_eq : (m : ℝ) * (2 * u ^ 2) = u + 2 * u ^ 2 := hm_mul
        nlinarith [hm_eq, hu_pos]
      rw [hdiv]; norm_num
    rw [fma_def, hval, rnBinade_of_ne_zero p (by positivity), hulp,
      roundEven_eq_of_abs_sub_lt_half hdist, hm_mul]
  have h1_eq : rsqrtHalley p x₀ = 1 + 2 * u := by
    rw [rsqrtHalley_def]; dsimp only
    rw [← rsqrtNaive_def, hnubar_eq, ht32, hnu_eq, hy_eq, fma_def, one_mul, add_comm]
    have hpos : 0 < 1 + (u + 2 * u ^ 2) := by positivity
    have hlt2 : 1 + (u + 2 * u ^ 2) < 2 := by nlinarith [hu_pos, hu_le]
    have hexp : binadeExponent (1 + (u + 2 * u ^ 2)) = 0 := by
      rw [binadeExponent_eq_iff hpos.ne', abs_of_pos hpos, zpow_zero, zero_add, zpow_one]
      exact ⟨by linarith [sq_nonneg u], hlt2⟩
    have hulp : binadeUlp p (1 + (u + 2 * u ^ 2)) = 2 * u := by
      rw [binadeUlp_of_ne_zero p hpos.ne', hexp, zero_add, ← machineEps_def,
        machineEps_eq_two_mul_unitRoundoff]
    have hpow_u : (2 : ℝ) ^ (p - 1) * (2 * u) = 1 := by
      have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have h1 : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 - (p : ℤ)) = 1 := by
        rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show (p : ℤ) - 1 + (1 - (p : ℤ)) = 0 by ring, zpow_zero]
      rwa [← machineEps_def, machineEps_eq_two_mul_unitRoundoff] at h1
    set m : ℤ := (2 ^ (p - 1) : ℤ) + 1
    have hm_mul : (m : ℝ) * (2 * u) = 1 + 2 * u := by
      push_cast [m]; rw [add_mul, one_mul, hpow_u]
    have hdist : |(1 + (u + 2 * u ^ 2)) / (2 * u) - (m : ℝ)| < 1 / 2 := by
      have hdiv : (1 + (u + 2 * u ^ 2)) / (2 * u) - (m : ℝ) = u - 1 / 2 := by
        field_simp [hu_pos.ne']
        have : ((m : ℝ) * (2 * u)) = 1 + 2 * u := hm_mul
        linarith
      rw [hdiv, abs_lt]; constructor <;> linarith [hu_pos, hu_le]
    rw [rnBinade_of_ne_zero p hpos.ne', hulp, roundEven_eq_of_abs_sub_lt_half hdist, hm_mul]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hinv : 1 / (x₀ * (4 : ℝ) ^ k) = (1 / x₀) * (4 : ℝ) ^ (-k) := by
    rw [zpow_neg]; field_simp [hx₀_pos.ne', h4pos.ne']
  dsimp only
  rw [rsqrtHalley_mul_four_zpow p hx₀_pos k, h1_eq, hinv,
    rnSqrt_mul_four_zpow p (one_div_pos.mpr hx₀_pos).le (-k), hcr_eq]

private lemma rsqrtHalley_setup {p : ℕ} (hp : 4 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (hx0 : 0 < x) :
    let u := unitRoundoff p
    let z := Real.sqrt (1 / x)
    let y := rsqrtNaive p x
    let ν := invSqrtRelErr x y
    let nuBar := newtonCorrection x y
    let nubar := rnBinade p nuBar
    let t32 := rnBinade p ((3 / 2 : ℝ) * nubar)
    let nu := fma p t32 nubar nubar
    let w := y * nu + y
    0 < u ∧ u ≤ 1 / 16 ∧ 0 < y ∧ 0 < z ∧ z = y * (1 + ν) ∧ rsqrtHalley p x = rnBinade p w ∧
      |ν| ≤ 25 / 16 * u ∧ 7 / 8 < 1 + ν ∧ |nuBar| ≤ 125 / 64 * u ∧
      |nu - halleyCorrection x y| ≤ 25 * u ^ 2 ∧
      |w - z| ≤ 8 / 7 * z * (25 * u ^ 2 + 25 * |ν| ^ 3) := by
  intro u z y ν nuBar nubar t32 nu w
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_le : u ≤ 1 / 16 := by
    rw [show u = unitRoundoff p by rfl, unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 16 := by norm_num
  have hy0 : 0 < y := rsqrtNaive_pos (by omega) hx0
  have hz0 : 0 < z := Real.sqrt_pos.mpr (one_div_pos.mpr hx0)
  have hrel : z = y * (1 + ν) := sqrt_inv_eq_mul_one_add_invSqrtRelErr x hy0.ne'
  have hν_lt := abs_invSqrtRelErr_rsqrtNaive_lt (by omega : 1 ≤ p) hx0
  have hu_sq : u ^ 2 ≤ 1 / 16 * u := by nlinarith only [hu_pos, hu_le]
  have hν_abs : |ν| ≤ 25 / 16 * u := by linarith only [hν_lt, hu_sq]
  have h1ν_lo : 7 / 8 < 1 + ν := by
    have hlo := (abs_le.mp hν_abs).1
    linarith [hlo, hu_le]
  have h1ν_ne : 1 + ν ≠ 0 := by linarith only [h1ν_lo]
  have hnubar_eq := rsqrtNewton_nubar_eq (by omega : 1 ≤ p) hx hx0
  have hrn_w : rsqrtHalley p x = rnBinade p w := by
    rw [rsqrtHalley_def]; dsimp only; dsimp only at hnubar_eq
    dsimp only [w, nu, t32, nubar, nuBar, y]
    rw [hnubar_eq, rsqrtNaive_def, fma_def]
  have hnuBar_le : |nuBar| ≤ 125 / 64 * u := by
    have hxy2 := mul_sq_eq_inv_one_add_sq hx0 h1ν_ne hrel
    have hnc_eq : nuBar = ν * ((2 + ν) / (2 * (1 + ν) ^ 2)) := by
      dsimp only [nuBar]; rw [newtonCorrection_def, hxy2]; field_simp [h1ν_ne]; ring
    have hfrac2 : (2 + ν) / (2 * (1 + ν) ^ 2) ≤ 5 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hlin : 0 ≤ 10 * ν ^ 2 + 16 * ν + 2 := by nlinarith only [sq_nonneg ν, h1ν_lo]
      linarith only [hlin]
    have h2ν_nn : 0 ≤ 2 + ν := by linarith only [h1ν_lo]
    rw [hnc_eq, abs_mul, abs_div, abs_of_nonneg h2ν_nn,
      abs_of_nonneg (show 0 ≤ 2 * (1 + ν) ^ 2 by positivity)]
    calc |ν| * ((2 + ν) / (2 * (1 + ν) ^ 2)) ≤ |ν| * (5 / 4) :=
          mul_le_mul_of_nonneg_left hfrac2 (abs_nonneg _)
      _ ≤ (25 / 16 * u) * (5 / 4) := by linarith only [hν_abs]
      _ = 125 / 64 * u := by ring
  have h_nubar_err : |nubar - nuBar| ≤ u * (125 / 64 * u) :=
    le_trans (isFloatRound_rnBinade p nuBar).abs_sub_le
      (mul_le_mul_of_nonneg_left hnuBar_le hu_pos.le)
  have h_nubar_le : |nubar| ≤ 3 * u := by
    have h1 : |nubar| ≤ |nuBar| + |nubar - nuBar| := by
      calc |nubar| = |nuBar + (nubar - nuBar)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h2 : |nubar - nuBar| ≤ 125 / 64 * u ^ 2 := by
      calc |nubar - nuBar| ≤ u * (125 / 64 * u) := h_nubar_err
        _ = 125 / 64 * u ^ 2 := by ring
    linarith [h1, hnuBar_le, h2, hu_sq]
  have ht32_err : |t32 - (3 / 2 : ℝ) * nubar| ≤ u * (9 / 2 * u) := by
    have h := (isFloatRound_rnBinade p ((3 / 2 : ℝ) * nubar)).abs_sub_le
    have h32n : |(3 / 2 : ℝ) * nubar| ≤ 9 / 2 * u := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [h_nubar_le]
    exact le_trans h (mul_le_mul_of_nonneg_left h32n hu_pos.le)
  have ht32_le : |t32| ≤ 5 * u := by
    have h32n : |(3 / 2 : ℝ) * nubar| ≤ 9 / 2 * u := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [h_nubar_le]
    have h1 : |t32| ≤ |(3 / 2 : ℝ) * nubar| + |t32 - (3 / 2 : ℝ) * nubar| := by
      calc |t32| = |(3 / 2 : ℝ) * nubar + (t32 - (3 / 2 : ℝ) * nubar)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h2 : |t32 - (3 / 2 : ℝ) * nubar| ≤ 9 / 2 * u ^ 2 := by
      calc |t32 - (3 / 2 : ℝ) * nubar| ≤ u * (9 / 2 * u) := ht32_err
        _ = 9 / 2 * u ^ 2 := by ring
    linarith [h1, h32n, h2, hu_sq]
  have h_in_le : |t32 * nubar + nubar| ≤ 4 * u := by
    calc |t32 * nubar + nubar| ≤ |t32| * |nubar| + |nubar| := by
          calc _ ≤ |t32 * nubar| + |nubar| := abs_add_le _ _
            _ = _ := by rw [abs_mul]
      _ ≤ (5 * u) * (3 * u) + 3 * u := add_le_add
          (mul_le_mul ht32_le h_nubar_le (abs_nonneg _) (by positivity)) h_nubar_le
      _ = 15 * u ^ 2 + 3 * u := by ring
      _ ≤ 4 * u := by linarith only [hu_sq, hu_pos]
  have h_nu_round : |nu - (t32 * nubar + nubar)| ≤ 4 * u ^ 2 := by
    have h := (isFloatRound_rnBinade p (t32 * nubar + nubar)).abs_sub_le
    rw [← fma_def] at h
    calc |nu - (t32 * nubar + nubar)| ≤ u * |t32 * nubar + nubar| := h
      _ ≤ u * (4 * u) := mul_le_mul_of_nonneg_left h_in_le hu_pos.le
      _ = 4 * u ^ 2 := by ring
  have h_halley_err : |nu - halleyCorrection x y| ≤ 25 * u ^ 2 := by
    have h_alg : t32 * nubar + nubar - halleyCorrection x y =
        (t32 - 3 / 2 * nubar) * nubar +
          (nubar - nuBar) * (1 + 3 / 2 * (nubar + nuBar)) := by
      rw [halleyCorrection_def]; ring
    have hsum_nb : |1 + 3 / 2 * (nubar + nuBar)| ≤ 2 := by
      have hnb1 : |nubar + nuBar| ≤ 5 * u := by
        calc |nubar + nuBar| ≤ |nubar| + |nuBar| := abs_add_le _ _
          _ ≤ 3 * u + 125 / 64 * u := add_le_add h_nubar_le hnuBar_le
          _ ≤ 5 * u := by linarith only [hu_pos]
      calc |1 + 3 / 2 * (nubar + nuBar)| ≤ |1| + |3 / 2 * (nubar + nuBar)| := abs_add_le _ _
        _ = 1 + 3 / 2 * |nubar + nuBar| := by
          rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        _ ≤ 1 + 3 / 2 * (5 * u) := by linarith only [hnb1]
        _ ≤ 2 := by linarith only [hu_le]
    have h_diff_t : |t32 * nubar + nubar - halleyCorrection x y| ≤
        (9 / 2 * u ^ 2) * (3 * u) + (125 / 64 * u ^ 2) * 2 := by
      calc |t32 * nubar + nubar - halleyCorrection x y|
          ≤ |(t32 - 3 / 2 * nubar) * nubar| +
              |(nubar - nuBar) * (1 + 3 / 2 * (nubar + nuBar))| := by
            rw [h_alg]; exact abs_add_le _ _
        _ = |t32 - 3 / 2 * nubar| * |nubar| +
              |nubar - nuBar| * |1 + 3 / 2 * (nubar + nuBar)| := by
            rw [abs_mul, abs_mul]
        _ ≤ (u * (9 / 2 * u)) * (3 * u) + (u * (125 / 64 * u)) * 2 :=
            add_le_add (mul_le_mul ht32_err h_nubar_le (abs_nonneg _) (by positivity))
              (mul_le_mul h_nubar_err hsum_nb (abs_nonneg _) (by positivity))
        _ = _ := by ring
    have hu3 : u ^ 3 ≤ 1 / 16 * u ^ 2 := by nlinarith only [hu_pos, hu_le, sq_nonneg u]
    have htri : |nu - halleyCorrection x y| ≤
        |nu - (t32 * nubar + nubar)| + |t32 * nubar + nubar - halleyCorrection x y| := by
      have heq : nu - halleyCorrection x y =
          (nu - (t32 * nubar + nubar)) + (t32 * nubar + nubar - halleyCorrection x y) := by ring
      rw [heq]; exact abs_add_le _ _
    have h_diff_t2 : (9 / 2 * u ^ 2) * (3 * u) + (125 / 64 * u ^ 2) * 2 =
        27 / 2 * u ^ 3 + 125 / 32 * u ^ 2 := by ring
    rw [h_diff_t2] at h_diff_t
    calc |nu - halleyCorrection x y|
        ≤ |nu - (t32 * nubar + nubar)| + |t32 * nubar + nubar - halleyCorrection x y| := htri
      _ ≤ 4 * u ^ 2 + (27 / 2 * u ^ 3 + 125 / 32 * u ^ 2) := add_le_add h_nu_round h_diff_t
      _ ≤ 4 * u ^ 2 + (27 / 2 * (1 / 16 * u ^ 2) + 125 / 32 * u ^ 2) := by gcongr
      _ = 280 / 32 * u ^ 2 := by ring
      _ ≤ 25 * u ^ 2 := by linarith [sq_nonneg u]
  have h_rem_err : |ν - halleyCorrection x y| ≤ 25 * |ν| ^ 3 := by
    rw [nu_eq_halleyCorrection_add hx0 h1ν_ne hrel]
    have hν_le_half : |ν| ≤ 1 / 2 := by linarith only [hν_abs, hu_le]
    have hquad_nn : 0 ≤ 20 + 25 * ν + 8 * ν ^ 2 := by nlinarith only [(abs_le.mp hν_le_half).1]
    have hquad_le : 20 + 25 * ν + 8 * ν ^ 2 ≤ 35 := by
      have h1 : ν ≤ 1 / 2 := (abs_le.mp hν_le_half).2
      have h2 : ν ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hν_le_half]
      linarith
    have hden_ge : 4 ≤ 8 * (1 + ν) ^ 4 := by
      have hsq2 : 7 / 8 * (7 / 8) ≤ (1 + ν) ^ 2 := by nlinarith only [h1ν_lo]
      have h4_2 : (7 / 8 * (7 / 8)) * (7 / 8 * (7 / 8)) ≤ (1 + ν) ^ 4 := by
        calc (7 / 8 * (7 / 8)) * (7 / 8 * (7 / 8)) = (7 / 8 * (7 / 8)) ^ 2 := by ring
          _ ≤ ((1 + ν) ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hsq2 2
          _ = (1 + ν) ^ 4 := by ring
      linarith only [h4_2]
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hquad_nn,
      abs_of_nonneg (by positivity : 0 ≤ 8 * (1 + ν) ^ 4)]
    calc |ν| ^ 3 * (20 + 25 * ν + 8 * ν ^ 2) / (8 * (1 + ν) ^ 4)
        ≤ (|ν| ^ 3 * 35) / 4 :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hquad_le (by positivity))
            (by norm_num) hden_ge
      _ ≤ 25 * |ν| ^ 3 := by linarith only [pow_nonneg (abs_nonneg ν) 3]
  have hw_bound : |w - z| ≤ 8 / 7 * z * (25 * u ^ 2 + 25 * |ν| ^ 3) := by
    have hw_eq : w - z = y * ((nu - halleyCorrection x y) - (ν - halleyCorrection x y)) := by
      dsimp only [w]; rw [hrel]; ring
    have hy_lt : y < 8 / 7 * z := by nlinarith only [hrel, mul_lt_mul_of_pos_left h1ν_lo hy0]
    have hsub_le : |(nu - halleyCorrection x y) - (ν - halleyCorrection x y)| ≤
        25 * u ^ 2 + 25 * |ν| ^ 3 := by
      calc _ ≤ |nu - halleyCorrection x y| + |ν - halleyCorrection x y| := abs_sub _ _
        _ ≤ _ := add_le_add h_halley_err h_rem_err
    rw [hw_eq, abs_mul, abs_of_pos hy0]
    exact mul_le_mul hy_lt.le hsub_le (abs_nonneg _) (by positivity)
  exact ⟨hu_pos, hu_le, hy0, hz0, hrel, hrn_w, hν_abs, h1ν_lo, hnuBar_le, h_halley_err, hw_bound⟩

/-- Relative-error bound for `rsqrtHalley`: for every precision `p ≥ 4`, `x ∈ IsBinaryFloat p`,
and `0 < x`, `|rsqrtHalley p x - √(1 / x)| / √(1 / x) ≤ unitRoundoff p + 64 * (unitRoundoff p) ^ 2`.
-/
theorem abs_rsqrtHalley_sub_sqrt_inv_rel_le {p : ℕ} (hp : 4 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : 0 < x) :
    |rsqrtHalley p x - Real.sqrt (1 / x)| / Real.sqrt (1 / x) ≤
      unitRoundoff p + 64 * (unitRoundoff p) ^ 2 := by
  set u := unitRoundoff p
  set z := Real.sqrt (1 / x)
  set y := rsqrtNaive p x
  set ν := invSqrtRelErr x y
  set nuBar := newtonCorrection x y
  set nubar := rnBinade p nuBar
  set t32 := rnBinade p ((3 / 2 : ℝ) * nubar)
  set nu := fma p t32 nubar nubar
  set w := y * nu + y
  obtain ⟨hu_pos, hu_le, _, hz0, _, hrn_w, hν_abs, _, _, _, hw_bound⟩ := rsqrtHalley_setup hp hx hx0
  have hν3 : |ν| ^ 3 ≤ (25 / 16 * u) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hν_abs 3
  have hu3 : u ^ 3 ≤ 1 / 16 * u ^ 2 := by nlinarith only [hu_pos, hu_le, sq_nonneg u]
  have hw_le : |w - z| ≤ 36 * u ^ 2 * z := by
    have hν_cu : |ν| ^ 3 ≤ 1 / 4 * u ^ 2 := by nlinarith only [hν3, hu3, hu_pos]
    have hcoeff : 8 / 7 * (25 * u ^ 2 + 25 * |ν| ^ 3) ≤ 36 * u ^ 2 := by
      calc 8 / 7 * (25 * u ^ 2 + 25 * |ν| ^ 3)
          ≤ 8 / 7 * (25 * u ^ 2 + 25 * (1 / 4 * u ^ 2)) := by gcongr
        _ = 250 / 7 * u ^ 2 := by ring
        _ ≤ 36 * u ^ 2 := by linarith [sq_nonneg u]
    calc |w - z| ≤ 8 / 7 * z * (25 * u ^ 2 + 25 * |ν| ^ 3) := hw_bound
      _ = z * (8 / 7 * (25 * u ^ 2 + 25 * |ν| ^ 3)) := by ring
      _ ≤ z * (36 * u ^ 2) := mul_le_mul_of_nonneg_left hcoeff hz0.le
      _ = 36 * u ^ 2 * z := by ring
  have hrnd_err : |rnBinade p w - w| ≤ u * |w| := (isFloatRound_rnBinade p w).abs_sub_le
  have hw_abs_le : |w| ≤ (1 + 36 * u ^ 2) * z := by
    have htri : |w| ≤ |z| + |w - z| := by
      calc |w| = |z + (w - z)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_pos hz0] at htri; linarith only [htri, hw_le]
  have htri : |rsqrtHalley p x - z| ≤ |rnBinade p w - w| + |w - z| := by
    rw [hrn_w]
    calc |rnBinade p w - z| = |(rnBinade p w - w) + (w - z)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hu3' : u * (36 * u ^ 2) ≤ 3 * u ^ 2 := by nlinarith only [hu_pos, hu_le, sq_nonneg u]
  have htot : |rsqrtHalley p x - z| ≤ (u + 64 * u ^ 2) * z := by
    have h1 : |rnBinade p w - w| ≤ u * ((1 + 36 * u ^ 2) * z) :=
      le_trans hrnd_err (mul_le_mul_of_nonneg_left hw_abs_le hu_pos.le)
    nlinarith only [htri, h1, hw_le, hu3', hz0]
  exact (div_le_iff₀ hz0).mpr htot

private lemma isFaithfulRound_rsqrtHalley_of_eight_le_unit {p : ℕ} (hp : 8 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx_lo : 1 / 2 ≤ x) (hx_hi : x < 2) (hx_ne1 : x ≠ 1) :
    IsFaithfulRound p (Real.sqrt (1 / x)) (rsqrtHalley p x) := by
  have hx0 : 0 < x := by linarith only [hx_lo]
  set u := unitRoundoff p
  set z := Real.sqrt (1 / x)
  set y := rsqrtNaive p x
  set ν := invSqrtRelErr x y
  set nuBar := newtonCorrection x y
  set nubar := rnBinade p nuBar
  set t32 := rnBinade p ((3 / 2 : ℝ) * nubar)
  set nu := fma p t32 nubar nubar
  set w := y * nu + y
  obtain ⟨hu_pos, _, _, hz0, _, hrn_w, hν_abs, _, _, _, hw_bound⟩ :=
    rsqrtHalley_setup (by omega) hx hx0
  have hu_le7 : u ≤ 1 / 256 := by
    rw [show u = unitRoundoff p by rfl, unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-8 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 256 := by norm_num
  have hν3 : |ν| ^ 3 ≤ (25 / 16 * u) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hν_abs 3
  have hu3 : u ^ 3 ≤ 1 / 256 * u ^ 2 := by nlinarith only [hu_pos, hu_le7, sq_nonneg u]
  have hw_le : |w - z| ≤ 30 * u ^ 2 * z := by
    have hν_cu : |ν| ^ 3 ≤ 1 / 32 * u ^ 2 := by nlinarith only [hν3, hu3, hu_pos]
    have hcoeff : 8 / 7 * (25 * u ^ 2 + 25 * |ν| ^ 3) ≤ 30 * u ^ 2 := by
      calc 8 / 7 * (25 * u ^ 2 + 25 * |ν| ^ 3)
          ≤ 8 / 7 * (25 * u ^ 2 + 25 * (1 / 32 * u ^ 2)) := by gcongr
        _ = 825 / 28 * u ^ 2 := by ring
        _ ≤ 30 * u ^ 2 := by linarith [sq_nonneg u]
    calc |w - z| ≤ 8 / 7 * z * (25 * u ^ 2 + 25 * |ν| ^ 3) := hw_bound
      _ = z * (8 / 7 * (25 * u ^ 2 + 25 * |ν| ^ 3)) := by ring
      _ ≤ z * (30 * u ^ 2) := mul_le_mul_of_nonneg_left hcoeff hz0.le
      _ = 30 * u ^ 2 * z := by ring
  have hw_lt : |w - z| < 1 / 4 * u := by
    have hz_le : z ≤ 3 / 2 := by
      rw [show z = Real.sqrt (1 / x) by rfl, Real.sqrt_le_iff]
      exact ⟨by norm_num, by rw [one_div_le hx0 (by norm_num)]; linarith only [hx_lo]⟩
    have hu_sq7 : u ^ 2 ≤ 1 / 256 * u := by nlinarith only [hu_pos, hu_le7]
    calc |w - z| ≤ 30 * u ^ 2 * z := hw_le
      _ ≤ 30 * (1 / 256 * u) * (3 / 2) := by nlinarith only [hu_sq7, hz_le, hu_pos, hz0]
      _ < 1 / 4 * u := by linarith only [hu_pos]
  rcases lt_or_gt_of_ne hx_ne1 with hx_lt1 | hx_gt1
  · obtain ⟨m, _, hm_hi, hm_pos, hx_repr⟩ := isBinaryFloat_pos_repr (by omega : 1 ≤ p) hx hx0
    have hexp1 : binadeExponent x = -1 := by
      rw [binadeExponent_eq_iff hx0.ne', abs_of_pos hx0, zpow_neg_one, ← one_div, neg_add_cancel,
        zpow_zero]
      exact ⟨hx_lo, hx_lt1⟩
    rw [hexp1, neg_add_cancel, zero_sub] at hx_repr
    have hm_le : m ≤ (2 ^ p : ℤ) - 1 := by
      have hma : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
      have h1 : (m.natAbs : ℤ) < ((2 ^ p : ℕ) : ℤ) := Int.ofNat_lt.mpr hm_hi
      rw [Nat.cast_pow, Nat.cast_ofNat, hma] at h1; omega
    have hx_le_u : x ≤ 1 - u := by
      have hpow : (2 : ℝ) ^ p * u = 1 := by
        rw [show u = unitRoundoff p by rfl, unitRoundoff_def, ← zpow_natCast,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
      have hmul := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hm_le : (m : ℝ) ≤ (2 : ℝ) ^ p - 1)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p : ℤ)))
      rw [← hx_repr, sub_mul, ← unitRoundoff_def] at hmul; linarith only [hmul, hpow]
    have hz_lo : 1 + u / 2 < z := by
      have hsq : (1 + u / 2) ^ 2 < z ^ 2 := by
        rw [show z = Real.sqrt (1 / x) by rfl, Real.sq_sqrt (one_div_nonneg.mpr hx0.le),
          lt_div_iff₀ hx0]
        have h1 : (1 + u / 2) ^ 2 * x ≤ (1 + u / 2) ^ 2 * (1 - u) :=
          mul_le_mul_of_nonneg_left hx_le_u (sq_nonneg _)
        have h2 : (1 + u / 2) ^ 2 * (1 - u) = 1 - 3 / 4 * u ^ 2 - 1 / 4 * u ^ 3 := by ring
        have h3 : 0 < 3 / 4 * u ^ 2 + 1 / 4 * u ^ 3 := by positivity
        linarith only [h1, h2, h3]
      exact lt_of_pow_lt_pow_left₀ 2 hz0.le hsq
    have hz_le2 : z ≤ 3 / 2 := by
      rw [show z = Real.sqrt (1 / x) by rfl, Real.sqrt_le_iff]
      exact ⟨by norm_num, by rw [one_div_le hx0 (by norm_num)]; linarith only [hx_lo]⟩
    have hw_abs := abs_lt.mp hw_lt
    rw [hrn_w]
    exact isFaithfulRound_rnBinade_of_dist_lt_half_ulp (by omega) 0
      (by rw [zpow_zero]; linarith only [hz_lo, hu_pos])
      (by rw [zero_add, zpow_one]; linarith only [hz_le2])
      (by rw [zpow_zero]; linarith only [hz_lo, hw_abs.1, hu_pos])
      (by rw [zero_add, zpow_one]; linarith only [hz_le2, hw_abs.2, hu_le7])
      (by rw [zero_sub, ← unitRoundoff_def]; linarith only [hw_lt, hu_pos])
  · obtain ⟨m, hm_lo, _, hm_pos, hx_repr⟩ := isBinaryFloat_pos_repr (by omega : 1 ≤ p) hx hx0
    have hexp0 : binadeExponent x = 0 := by
      rw [binadeExponent_eq_iff hx0.ne', abs_of_pos hx0, zpow_zero, zero_add, zpow_one]
      exact ⟨hx_gt1.le, hx_hi⟩
    rw [hexp0, zero_add] at hx_repr
    have hm_ge : (2 ^ (p - 1) : ℤ) + 1 ≤ m := by
      have hma : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
      have h1 : ((2 ^ (p - 1) : ℕ) : ℤ) ≤ (m.natAbs : ℤ) := Int.ofNat_le.mpr hm_lo
      rw [Nat.cast_pow, Nat.cast_ofNat, hma] at h1
      rcases h1.eq_or_lt with heq | hlt
      · exfalso; have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        have hx1 : x = 1 := by
          rw [hx_repr, ← heq]; push_cast
          rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
        linarith only [hx_gt1, hx1]
      · omega
    have hx_ge_u : 1 + 2 * u ≤ x := by
      have hpow : ((2 ^ (p - 1) : ℤ) : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) = 1 := by
        push_cast; have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
      have hpow_u : (2 : ℝ) ^ (1 - (p : ℤ)) = 2 * u := by
        rw [show (1 - (p : ℤ)) = -(p : ℤ) + 1 by ring,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, ← unitRoundoff_def]; ring
      have hmul := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hm_ge : ((2 ^ (p - 1) : ℤ) : ℝ) + 1 ≤ (m : ℝ))
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (p : ℤ)))
      rw [← hx_repr, add_mul, one_mul, hpow, hpow_u] at hmul; exact hmul
    have hz_lo : 2 / 3 < z := by
      rw [show z = Real.sqrt (1 / x) by rfl, Real.lt_sqrt (by norm_num),
        show (2 / 3 : ℝ) ^ 2 = 4 / 9 by norm_num, lt_div_iff₀ hx0]
      linarith only [hx_hi]
    have hz_hi : z < 1 - u / 2 := by
      have hsq : z ^ 2 < (1 - u / 2) ^ 2 := by
        rw [show z = Real.sqrt (1 / x) by rfl, Real.sq_sqrt (one_div_nonneg.mpr hx0.le),
          div_lt_iff₀ hx0]
        have h1 : (1 - u / 2) ^ 2 * (1 + 2 * u) ≤ (1 - u / 2) ^ 2 * x :=
          mul_le_mul_of_nonneg_left hx_ge_u (sq_nonneg _)
        have h2 : (1 - u / 2) ^ 2 * (1 + 2 * u) = 1 + u - 7 / 4 * u ^ 2 + 1 / 2 * u ^ 3 := by ring
        have hu_sq : 7 / 4 * u ^ 2 ≤ 7 / 1024 * u := by nlinarith only [hu_pos, hu_le7]
        have h3 : 0 < u - 7 / 4 * u ^ 2 + 1 / 2 * u ^ 3 := by
          nlinarith only [hu_pos, hu_sq, mul_pos (sq_pos_of_pos hu_pos) hu_pos]
        linarith only [h1, h2, h3]
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith only [hu_le7]) hsq
    have hw_abs := abs_lt.mp hw_lt
    rw [hrn_w]
    refine isFaithfulRound_rnBinade_of_dist_lt_half_ulp (by omega) (-1)
      (by rw [zpow_neg_one, ← one_div]; linarith only [hz_lo])
      (by rw [neg_add_cancel, zpow_zero]; linarith only [hz_hi, hu_pos])
      (by change (2 : ℝ) ^ (-1 : ℤ) < w; rw [zpow_neg_one, ← one_div]
          linarith only [hz_lo, hw_abs.1, hu_le7])
      (by change w < (2 : ℝ) ^ (-1 + 1 : ℤ); rw [neg_add_cancel, zpow_zero]
          linarith only [hz_hi, hw_abs.2, hu_pos])
      (by change |w - z| < (2 : ℝ) ^ ((-1 : ℤ) - (p : ℤ))
          rw [show (-1 : ℤ) - (p : ℤ) = -(p : ℤ) + (-1 : ℤ) by ring,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, ← unitRoundoff_def]
          linarith only [hw_lt, hu_pos])

/-- General-precision faithfulness theorem for `rsqrtHalley`: for every precision `p ≥ 8` and
every positive `x ∈ IsBinaryFloat p`, `rsqrtHalley p x` is a faithful precision-`p` rounding of
`√(1 / x)`. -/
theorem isFaithfulRound_rsqrtHalley {p : ℕ} (hp : 8 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (hx0 : 0 < x) :
    IsFaithfulRound p (Real.sqrt (1 / x)) (rsqrtHalley p x) := by
  by_cases hpow4 : ∃ k : ℤ, x = (4 : ℝ) ^ k
  · obtain ⟨k, rfl⟩ := hpow4
    have h1 : rsqrtHalley p 1 = 1 := by
      have hnubar :=
        rsqrtNewton_nubar_eq (p := p) (by omega) (isBinaryFloat_one (by omega)) one_pos
      dsimp only at hnubar
      have hr : rnDiv p 1 1 = 1 := by
        rw [rnDiv_def, div_one]; exact rnBinade_one (by omega)
      have hy : rnSqrt p 1 = 1 := by
        rw [rnSqrt_def, Real.sqrt_one]; exact rnBinade_one (by omega)
      rw [rsqrtHalley_def]; dsimp only
      rw [hnubar, rsqrtNaive_def, hr, hy, newtonCorrection_def]
      norm_num [rnBinade_zero, fma_def, rnBinade_one (by omega : 1 ≤ p)]
    have h4eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul, mul_comm,
        zpow_mul, zpow_natCast]
    have hsqrt : Real.sqrt (1 / (4 : ℝ) ^ k) = (2 : ℝ) ^ (-k) := by
      rw [h4eq, one_div, ← inv_pow, Real.sqrt_sq (by positivity), zpow_neg]
    have hrn : rsqrtHalley p ((4 : ℝ) ^ k) = (2 : ℝ) ^ (-k) := by
      have hsc := rsqrtHalley_mul_four_zpow p one_pos k
      rwa [one_mul, h1, one_mul] at hsc
    rw [hsqrt, hrn]
    have hfix := rnBinade_eq_self_of_isBinaryFloat (by omega : 1 ≤ p)
      (isBinaryFloat_zpow_two (by omega) (-k))
    conv_rhs => rw [← hfix]
    exact isFaithfulRound_rnBinade (by omega) _
  · set ex : ℤ := binadeExponent x
    set k : ℤ := (ex + 1) / 2
    set x' : ℝ := x * (4 : ℝ) ^ (-k)
    have h4neg : (4 : ℝ) ^ (-k) = (2 : ℝ) ^ (-2 * k) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, mul_neg, neg_mul]
    have hx'0 : 0 < x' := mul_pos hx0 (by positivity)
    have hx'_bin : IsBinaryFloat p x' := by
      rw [show x' = x * (4 : ℝ) ^ (-k) by rfl, h4neg]
      exact hx.mul_zpow_two (by omega) (-2 * k)
    have hrem : -1 ≤ ex - 2 * k ∧ ex - 2 * k ≤ 0 := by
      have h1 := int_ediv_two_rem (ex + 1); omega
    have hexp_x' : binadeExponent x' = ex - 2 * k := by
      rw [show x' = x * (4 : ℝ) ^ (-k) by rfl, h4neg,
        binadeExponent_mul_zpow_two hx0.ne']; ring
    have hx'_lo : 1 / 2 ≤ x' := by
      have hle := zpow_binadeExponent_le_abs hx'0.ne'
      rw [abs_of_pos hx'0, hexp_x'] at hle
      have h1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (ex - 2 * k) := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hrem.1
      linarith
    have hx'_hi : x' < 2 := by
      have hlt := abs_lt_zpow_binadeExponent_add_one hx'0.ne'
      rw [abs_of_pos hx'0, hexp_x'] at hlt
      have h1 : (2 : ℝ) ^ (ex - 2 * k + 1) ≤ 2 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : ex - 2 * k + 1 ≤ 1)
      linarith
    have hx_eq_mul : x = x' * (4 : ℝ) ^ k := by
      rw [show x' = x * (4 : ℝ) ^ (-k) by rfl, mul_assoc,
        ← zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
    have hx'_ne1 : x' ≠ 1 := fun heq ↦ hpow4 ⟨k, by rw [hx_eq_mul, heq, one_mul]⟩
    have hfaith' :=
      isFaithfulRound_rsqrtHalley_of_eight_le_unit hp hx'_bin hx'_lo hx'_hi hx'_ne1
    have hsqrt_scale : Real.sqrt (1 / x) = Real.sqrt (1 / x') * (2 : ℝ) ^ (-k) := by
      have h4posk : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have hinv : 1 / x = (1 / x') * (4 : ℝ) ^ (-k) := by
        rw [hx_eq_mul, zpow_neg]; field_simp [hx'0.ne', h4posk.ne']
      have h2sq : (2 : ℝ) ^ (-2 * k) = ((2 : ℝ) ^ (-k)) ^ 2 := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      rw [hinv, h4neg, h2sq, Real.sqrt_mul (one_div_nonneg.mpr hx'0.le),
        Real.sqrt_sq (by positivity)]
    have hrn_scale : rsqrtHalley p x = rsqrtHalley p x' * (2 : ℝ) ^ (-k) := by
      calc rsqrtHalley p x = rsqrtHalley p (x' * (4 : ℝ) ^ k) := by rw [← hx_eq_mul]
        _ = rsqrtHalley p x' * (2 : ℝ) ^ (-k) := rsqrtHalley_mul_four_zpow p hx'0 k
    rw [hsqrt_scale, hrn_scale]
    have hkneg : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
    rw [isFaithfulRound_iff] at hfaith' ⊢
    refine ⟨hfaith'.1.mul_zpow_two (by omega) (-k), ?_⟩
    rintro ⟨u, hu, hbet⟩
    refine hfaith'.2 ⟨u * (2 : ℝ) ^ k, hu.mul_zpow_two (by omega) k, ?_⟩
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ k)
        rwa [mul_assoc, hkneg, mul_one] at this
      · have := mul_lt_mul_of_pos_right h2 (by positivity : 0 < (2 : ℝ) ^ k)
        rwa [mul_assoc, hkneg, mul_one] at this
    · refine Or.inr ⟨?_, ?_⟩
      · have := mul_lt_mul_of_pos_right h1 (by positivity : 0 < (2 : ℝ) ^ k)
        rwa [mul_assoc, hkneg, mul_one] at this
      · have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (2 : ℝ) ^ k)
        rwa [mul_assoc, hkneg, mul_one] at this

/-- Concrete IEEE-754 `Binary64` ($p = 53$) faithfulness and relative-error theorem for
`rsqrtHalley` on every positive normal `Binary64` input `x`. -/
theorem binary64_rsqrtHalley_isFaithfulRound {x : Binary64} (hx : x.isPosNormal) :
    IsFaithfulRound 53 (Real.sqrt (1 / x.toReal)) (rsqrtHalley 53 x.toReal) ∧
      |rsqrtHalley 53 x.toReal - Real.sqrt (1 / x.toReal)| / Real.sqrt (1 / x.toReal) ≤
        binary64UnitRoundoff + 64 * binary64UnitRoundoff ^ 2 := by
  have hx_bin := Binary64.isBinaryFloat_toReal_of_isNormal ((Binary64.isPosNormal_iff x).mp hx).2
  have hx_pos : 0 < x.toReal :=
    lt_of_lt_of_le (by positivity) (Binary64.toReal_bounds_of_isPosNormal hx).1
  refine ⟨isFaithfulRound_rsqrtHalley (by omega) hx_bin hx_pos, ?_⟩
  rw [binary64UnitRoundoff_def]
  exact abs_rsqrtHalley_sub_sqrt_inv_rel_le (by omega) hx_bin hx_pos

end HalleyAnalysis

/-! ### Verified disproofs of the general-precision Halley correct-rounding conjecture -/

section HalleyConjectureDisproofs

private lemma rnBinade_eq_of_rat_bounds (p : ℕ) (q res : ℝ) (e k m : ℤ)
    (h : k = e + 1 - (p : ℤ) ∧ (2 : ℝ) ^ e ≤ q ∧ q < (2 : ℝ) ^ (e + 1) ∧
      |q / (2 : ℝ) ^ k - (m : ℝ)| < 1 / 2 ∧
      (m : ℝ) * (2 : ℝ) ^ k = res) :
    rnBinade p q = res := by
  obtain ⟨hk, he1, he2, hdist, hres⟩ := h
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) he1
  have hexp : binadeExponent q = e := by
    rw [binadeExponent_eq_iff hq_pos.ne', abs_of_pos hq_pos]; exact ⟨he1, he2⟩
  rw [rnBinade_of_ne_zero p hq_pos.ne', binadeUlp_of_ne_zero p hq_pos.ne', hexp, ← hk,
    roundEven_eq_of_abs_sub_lt_half hdist, hres]

private lemma rnSqrt_eq_of_rat_bracket (p : ℕ) (r y lo hi : ℝ) (e k m : ℤ)
    (h : k = e + 1 - (p : ℤ) ∧ 0 < hi ∧ lo ^ 2 < r ∧ r < hi ^ 2 ∧
      (2 : ℝ) ^ e ≤ lo ∧ hi ≤ (2 : ℝ) ^ (e + 1) ∧
      (m : ℝ) - 1 / 2 < lo / (2 : ℝ) ^ k ∧
      hi / (2 : ℝ) ^ k < (m : ℝ) + 1 / 2 ∧
      (m : ℝ) * (2 : ℝ) ^ k = y) :
    rnSqrt p r = y := by
  rcases h with ⟨hk, hhi0, hlo_sq, hhi_sq, he_lo, he_hi, hd_lo, hd_hi, hy⟩
  have hlo : lo < Real.sqrt r := Real.lt_sqrt_of_sq_lt hlo_sq
  have hhi : Real.sqrt r < hi := (Real.sqrt_lt' hhi0).mpr hhi_sq
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm_dist : |Real.sqrt r / (2 : ℝ) ^ k - (m : ℝ)| < 1 / 2 := by
    have h1 := div_lt_div_of_pos_right hlo hpow_pos
    have h2 := div_lt_div_of_pos_right hhi hpow_pos
    rw [abs_lt]; constructor <;> linarith
  rw [rnSqrt_def]
  exact rnBinade_eq_of_rat_bounds p (Real.sqrt r) y e k m
    ⟨hk, le_trans he_lo hlo.le, lt_of_lt_of_le hhi he_hi, hm_dist, hy⟩

/-- Exact computation of `rnBinade 6` at `x = 13 / 16` showing `rsqrtHalley 6 (13 / 16) = 35 / 32`
whereas `rnSqrt 6 (16 / 13) = 9 / 8`, refuting `RsqrtHalleyCorrectlyRounded 6`. -/
theorem not_rsqrtHalleyCorrectlyRounded_six : ¬ RsqrtHalleyCorrectlyRounded 6 := by
  intro hconj
  have hx_bin : IsBinaryFloat 6 (13 / 16 : ℝ) := by
    rw [show (13 / 16 : ℝ) = (((13 * 4 : ℤ) : ℝ) * (2 : ℝ) ^ (-6 : ℤ)) by norm_num]
    exact isBinaryFloat_int_mul_zpow (by omega) (M := 13 * 4) (-6) (by norm_num)
  have h_eq := hconj (13 / 16) hx_bin (by norm_num)
  have hr : rnDiv 6 1 (13 / 16) = 39 / 32 := by
    rw [rnDiv_def]
    refine rnBinade_eq_of_rat_bounds 6 (1 / (13 / 16)) (39 / 32) 0 (-5) 39 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩; norm_num
  have hy : rnSqrt 6 (39 / 32) = 35 / 32 := by
    refine rnSqrt_eq_of_rat_bracket 6 (39 / 32) (35 / 32) (141 / 128) (1419 / 1280) 0 (-5) 35 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  have hm : rnBinade 6 (-0.5 * (13 / 16)) = -13 / 32 := by
    have hb : IsBinaryFloat 6 (-13 / 32 : ℝ) := by
      rw [show (-13 / 32 : ℝ) = ((-52 : ℤ) : ℝ) * (2 : ℝ) ^ (-7 : ℤ) by norm_num]
      exact isBinaryFloat_int_mul_zpow (by omega) (M := -52) (-7) (by norm_num)
    rw [show (-0.5 : ℝ) * (13 / 16) = -13 / 32 by norm_num]
    exact rnBinade_eq_self_of_isBinaryFloat (by omega) hb
  have hsig : fma 6 (-13 / 32) (39 / 32) 0.5 = 5 / 1024 := by
    rw [fma_def]
    refine rnBinade_eq_of_rat_bounds 6 ((-13 / 32) * (39 / 32) + 0.5) (5 / 1024) (-8) (-13) 40 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have htau : fma 6 (35 / 32) (35 / 32) (-(39 / 32)) = -23 / 1024 := by
    rw [fma_def, show (35 / 32 : ℝ) * (35 / 32) + -(39 / 32) = -(23 / 1024) by norm_num,
      rnBinade_neg]
    have hpos : rnBinade 6 (23 / 1024) = 23 / 1024 := by
      refine rnBinade_eq_of_rat_bounds 6 (23 / 1024) (23 / 1024) (-6) (-11) 46 ?_
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    rw [hpos]; norm_num
  have hnubar : fma 6 (-13 / 32) (-23 / 1024) (5 / 1024) = 57 / 4096 := by
    rw [fma_def]
    refine rnBinade_eq_of_rat_bounds 6 ((-13 / 32) * (-23 / 1024) + 5 / 1024)
      (57 / 4096) (-7) (-12) 57 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have ht32 : rnBinade 6 ((3 / 2 : ℝ) * (57 / 4096)) = 43 / 2048 := by
    refine rnBinade_eq_of_rat_bounds 6 ((3 / 2 : ℝ) * (57 / 4096)) (43 / 2048) (-6) (-11) 43 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hnu : fma 6 (43 / 2048) (57 / 4096) (57 / 4096) = 29 / 2048 := by
    rw [fma_def]
    refine rnBinade_eq_of_rat_bounds 6 ((43 / 2048) * (57 / 4096) + 57 / 4096)
      (29 / 2048) (-7) (-12) 58 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hres : fma 6 (35 / 32) (29 / 2048) (35 / 32) = 35 / 32 := by
    rw [fma_def]
    refine rnBinade_eq_of_rat_bounds 6 ((35 / 32) * (29 / 2048) + 35 / 32) (35 / 32) 0 (-5) 35 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hhalley : rsqrtHalley 6 (13 / 16) = 35 / 32 := by
    rw [rsqrtHalley_def]; dsimp only
    rw [hr, hy, hm, hsig, htau, hnubar, ht32, hnu, hres]
  have hcr : rnSqrt 6 (1 / (13 / 16)) = 9 / 8 := by
    rw [show (1 / (13 / 16 : ℝ)) = 16 / 13 by norm_num]
    refine rnSqrt_eq_of_rat_bracket 6 (16 / 13) (9 / 8)
      (110939 / 100000) (11095 / 10000) 0 (-5) 36 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  rw [hhalley, hcr] at h_eq
  norm_num at h_eq

/-- Exact computation of `rnBinade 8` at `x = 155 / 256` showing
`rsqrtHalley 8 (155 / 256) = 165 / 128` whereas `rnSqrt 8 (256 / 155) = 41 / 32`, refuting
`RsqrtHalleyCorrectlyRounded 8`. -/
theorem not_rsqrtHalleyCorrectlyRounded_eight : ¬ RsqrtHalleyCorrectlyRounded 8 := by
  intro hconj
  have hx_bin : IsBinaryFloat 8 (155 / 256 : ℝ) := by
    rw [show (155 / 256 : ℝ) = ((155 : ℤ) : ℝ) * (2 : ℝ) ^ (-8 : ℤ) by norm_num]
    exact isBinaryFloat_int_mul_zpow (by omega) (M := 155) (-8) (by norm_num)
  have h_eq := hconj (155 / 256) hx_bin (by norm_num)
  have hr : rnDiv 8 1 (155 / 256) = 211 / 128 := by
    rw [rnDiv_def]
    refine rnBinade_eq_of_rat_bounds 8 (1 / (155 / 256)) (211 / 128) 0 (-7) 211 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hy : rnSqrt 8 (211 / 128) = 41 / 32 := by
    refine rnSqrt_eq_of_rat_bracket 8 (211 / 128) (41 / 32) (657 / 512) (1284 / 1000) 0 (-7) 164 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  have hm : rnBinade 8 (-0.5 * (155 / 256)) = -155 / 512 := by
    have hb : IsBinaryFloat 8 (-155 / 512 : ℝ) := by
      rw [show (-155 / 512 : ℝ) = ((-155 : ℤ) : ℝ) * (2 : ℝ) ^ (-9 : ℤ) by norm_num]
      exact isBinaryFloat_int_mul_zpow (by omega) (M := -155) (-9) (by norm_num)
    rw [show (-0.5 : ℝ) * (155 / 256) = -155 / 512 by norm_num]
    exact rnBinade_eq_self_of_isBinaryFloat (by omega) hb
  have hsig : fma 8 (-155 / 512) (211 / 128) 0.5 = 63 / 65536 := by
    rw [fma_def]
    refine rnBinade_eq_of_rat_bounds 8 ((-155 / 512) * (211 / 128) + 0.5)
      (63 / 65536) (-11) (-18) 252 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have htau : fma 8 (41 / 32) (41 / 32) (-(211 / 128)) = -7 / 1024 := by
    rw [fma_def, show (41 / 32 : ℝ) * (41 / 32) + -(211 / 128) = -(7 / 1024) by norm_num,
      rnBinade_neg]
    have hpos : rnBinade 8 (7 / 1024) = 7 / 1024 := by
      refine rnBinade_eq_of_rat_bounds 8 (7 / 1024) (7 / 1024) (-8) (-15) 224 ?_
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    rw [hpos]; norm_num
  have hnubar : fma 8 (-155 / 512) (-7 / 1024) (63 / 65536) = 199 / 65536 := by
    rw [fma_def]
    refine rnBinade_eq_of_rat_bounds 8 ((-155 / 512) * (-7 / 1024) + 63 / 65536)
      (199 / 65536) (-9) (-16) 199 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have ht32 : rnBinade 8 ((3 / 2 : ℝ) * (199 / 65536)) = 149 / 32768 := by
    refine rnBinade_eq_of_rat_bounds 8 ((3 / 2 : ℝ) * (199 / 65536))
      (149 / 32768) (-8) (-15) 149 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hnu : fma 8 (149 / 32768) (199 / 65536) (199 / 65536) = 25 / 8192 := by
    rw [fma_def]
    refine rnBinade_eq_of_rat_bounds 8 ((149 / 32768) * (199 / 65536) + 199 / 65536)
      (25 / 8192) (-9) (-16) 200 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hres : fma 8 (41 / 32) (25 / 8192) (41 / 32) = 165 / 128 := by
    rw [fma_def]
    refine rnBinade_eq_of_rat_bounds 8 ((41 / 32) * (25 / 8192) + 41 / 32)
      (165 / 128) 0 (-7) 165 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hhalley : rsqrtHalley 8 (155 / 256) = 165 / 128 := by
    rw [rsqrtHalley_def]; dsimp only
    rw [hr, hy, hm, hsig, htau, hnubar, ht32, hnu, hres]
  have hcr : rnSqrt 8 (1 / (155 / 256)) = 41 / 32 := by
    rw [show (1 / (155 / 256 : ℝ)) = 256 / 155 by norm_num]
    refine rnSqrt_eq_of_rat_bracket 8 (256 / 155) (41 / 32)
      (32899 / 25600) (328999 / 256000) 0 (-7) 164 ?_
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  rw [hhalley, hcr] at h_eq
  norm_num at h_eq

end HalleyConjectureDisproofs

end Papers.arxiv_2112_14321

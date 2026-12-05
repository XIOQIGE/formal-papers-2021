module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15063.ActionAreaIsochrony
public import Papers.arxiv_2112_15063.Elfimov
public import Papers.arxiv_2112_15063.IsochronicityEquivalence

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Isochronicity Theorem, Examples 1–2, Non-Vacuity Witness, and `(1.7)` Erratum

Synthesis of D. Treschev, *Isochronicity in 1 DOF* (`arXiv:2112.15063v1`), proved under standard
Lean axioms:
- `isIsochronousWithPeriod_one_equivalences` (`Theorem \ref{theo:main}`, §1.2 + §2.1 + §3): full
  6-way equivalence connecting local period-1 isochronicity of `H`, `IsochronicityConditions c`,
  `WOp c = 0`, `∀ b, WComponent c b = 0`, `∀ d ≥ 1, pCoeff c d = 0`, and
  `∀ N, NormedSpace.exp (adJet N (H2 + HStar c)) = 1`.
- §1.3 Example 1: real-valuedness (`existsUnique_radialSeries_isIsochronous_im_eq_zero`) and
  existence/uniqueness over `ℝ` (`existsUnique_radialSeries_isIsochronous_real`).
- §1.3 Example 2 (Elfimov): period-`π` and `π`-rescaled period-`1` synthesis alongside the
  unscaled period-`1` obstruction (`elfimov_period_pi_and_rescaled_one`).
- Genuine non-trivial intended-domain witness (`shearPullbackHam`, `shearPullbackCoeff`,
  `shearPullbackHam_nonvacuous_witness`).
- Counterexample to the printed upper summation limit `1 ≤ s ≤ d` in `(1.7)`:
  `cubicErratumHam` satisfies all printed `(1.7)` equations while failing `IsochronicityConditions`
  and local period-1 isochronicity (`cubicErratumHam_counterexample`).

## Main declarations

- `Papers.arxiv_2112_15063.isIsochronousWithPeriod_one_equivalences`,
  `Papers.arxiv_2112_15063.isIsochronousWithPeriod_one_iff_WOp_eq_zero`,
  `Papers.arxiv_2112_15063.isIsochronousWithPeriod_one_iff_forall_WComponent_eq_zero`,
  `Papers.arxiv_2112_15063.isIsochronousWithPeriod_one_iff_forall_pCoeff_eq_zero`,
  `Papers.arxiv_2112_15063.isIsochronousWithPeriod_one_iff_forall_exp_adJet_eq_one`
- `Papers.arxiv_2112_15063.existsUnique_radialSeries_isIsochronous_im_eq_zero`,
  `Papers.arxiv_2112_15063.existsUnique_radialSeries_isIsochronous_real`
- `Papers.arxiv_2112_15063.elfimov_period_pi_and_rescaled_one`
- `Papers.arxiv_2112_15063.shearPullbackHam`,
  `Papers.arxiv_2112_15063.shearPullbackCoeff`,
  `Papers.arxiv_2112_15063.shearPullbackHam_nonvacuous_witness`
- `Papers.arxiv_2112_15063.cubicErratumHam`,
  `Papers.arxiv_2112_15063.cubicErratumHam_counterexample`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- `Theorem \ref{theo:main}` (§1.2, lines 223–231; §2.1, lines 313–326; §3, lines 761–778):
  `isIsochronousWithPeriod_one_equivalences`.
- §1.3 Example 1 (lines 257–266): `existsUnique_radialSeries_isIsochronous_im_eq_zero`,
  `existsUnique_radialSeries_isIsochronous_real`.
- §1.3 Example 2 (lines 269–278): `elfimov_period_pi_and_rescaled_one`.

## Formalization Notes

See `README.md#formalization-notes` for `(1.7)` `1 ≤ s ≤ d` vs `1 ≤ s ≤ 2d`
(`cubicErratumHam_counterexample`) and §1.3 Example 2 missing `π` factor
(`elfimov_period_pi_and_rescaled_one`).
-/

public section

namespace Papers.arxiv_2112_15063

open Finset

/-! ### 1. Main Theorem: 6-Way Isochronicity Equivalence -/

/-- **Main Theorem (`Theorem \ref{theo:main}`, §1.2 + §2.1 + §3).** If `H : ℝ × ℝ → ℝ` agrees
on `Metric.ball 0 r` (`r > 0`) with `π (x ^ 2 + y ^ 2) + ∑_{|β| ≥ 3} c_β z^{β₁} z̄^{β₂}` for a
convergent series `c`, then the six following characterizations of local period-1 isochronicity are
mutually equivalent:
1. `IsIsochronousWithPeriod H 1` (period-1 local flow around `(0, 0)`);
2. `IsochronicityConditions c` (vanishing algebraic equations `∑_{s=1}^{2d} ... Σ^d_s = 0`);
3. `WOp c = 0` (vanishing period-1 Lie operator);
4. `∀ b : ℤ × ℤ, WComponent c b = 0` (vanishing homogeneous components);
5. `∀ d ≥ 1, pCoeff c d = 0` (vanishing diagonal invariants `p_d`);
6. `∀ N : ℕ, NormedSpace.exp (adJet N (H2 + HStar c)) = 1` (identity period-1 jet flows). -/
theorem isIsochronousWithPeriod_one_equivalences
    {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    (IsIsochronousWithPeriod H 1 ↔ IsochronicityConditions c) ∧
    (IsochronicityConditions c ↔ WOp c = 0) ∧
    (WOp c = 0 ↔ ∀ b : ℤ × ℤ, WComponent c b = 0) ∧
    ((∀ b : ℤ × ℤ, WComponent c b = 0) ↔ ∀ d ≥ 1, pCoeff c d = 0) ∧
    ((∀ d ≥ 1, pCoeff c d = 0) ↔ ∀ N : ℕ, NormedSpace.exp (adJet N (H2 + HStar c)) = 1) := by
  have h12 := isIsochronousWithPeriod_one_iff_isochronicityConditions hr hconv hH
  have h23 := (WOp_eq_zero_iff_isochronicityConditions c).symm
  have h34 := WOp_eq_zero_iff_forall_WComponent_eq_zero c
  have h45 := forall_WComponent_eq_zero_iff_forall_pCoeff_eq_zero c
  have h56 : (∀ d ≥ 1, pCoeff c d = 0) ↔
      ∀ N : ℕ, NormedSpace.exp (adJet N (H2 + HStar c)) = 1 :=
    (forall_pCoeff_eq_zero_iff c).trans
      ((WOp_eq_zero_iff_isochronicityConditions c).symm.trans
        (WOp_eq_zero_iff_forall_exp_adJet_eq_one c))
  exact ⟨h12, h23, h34, h45, h56⟩

/-- Equivalence between local period-1 isochronicity and vanishing of the period-1 Lie operator
`WOp c = 0`. -/
theorem isIsochronousWithPeriod_one_iff_WOp_eq_zero
    {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    IsIsochronousWithPeriod H 1 ↔ WOp c = 0 :=
  have h := isIsochronousWithPeriod_one_equivalences hr hconv hH
  h.1.trans h.2.1

/-- Equivalence between local period-1 isochronicity and vanishing of every homogeneous component
`WComponent c b`. -/
theorem isIsochronousWithPeriod_one_iff_forall_WComponent_eq_zero
    {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    IsIsochronousWithPeriod H 1 ↔ ∀ b : ℤ × ℤ, WComponent c b = 0 :=
  have h := isIsochronousWithPeriod_one_equivalences hr hconv hH
  h.1.trans (h.2.1.trans h.2.2.1)

/-- Equivalence between local period-1 isochronicity and `∀ d ≥ 1, pCoeff c d = 0`. -/
theorem isIsochronousWithPeriod_one_iff_forall_pCoeff_eq_zero
    {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    IsIsochronousWithPeriod H 1 ↔ ∀ d ≥ 1, pCoeff c d = 0 :=
  (isIsochronousWithPeriod_one_iff_isochronicityConditions hr hconv hH).trans
    (forall_pCoeff_eq_zero_iff c).symm

/-- Equivalence between local period-1 isochronicity and identity period-1 jet flows
`∀ N, NormedSpace.exp (adJet N (H2 + HStar c)) = 1`. -/
theorem isIsochronousWithPeriod_one_iff_forall_exp_adJet_eq_one
    {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    IsIsochronousWithPeriod H 1 ↔
      ∀ N : ℕ, NormedSpace.exp (adJet N (H2 + HStar c)) = 1 :=
  (isIsochronousWithPeriod_one_iff_WOp_eq_zero hr hconv hH).trans
    (WOp_eq_zero_iff_forall_exp_adJet_eq_one c)

/-! ### 2. §1.3 Example 1 (Reality + Uniqueness) and Example 2 (Elfimov) -/

private lemma star_quarticRadialCoeff_swap (a b : ℂ) (φ : ℕ → ℂ) (β : ℕ × ℕ) :
    star (quarticRadialCoeff a b φ (β.2, β.1)) =
      quarticRadialCoeff a b (fun j ↦ star (φ j)) β := by
  rcases β with ⟨b1, b2⟩
  rw [quarticRadialCoeff_def, quarticRadialCoeff_def]
  have hp : ∀ x y : ℕ, ((b2, b1) = (x, y)) ↔ ((b1, b2) = (y, x)) := fun x y ↦ by
    simp [Prod.ext_iff, and_comm]
  simp only [hp]
  by_cases c1 : (b1, b2) = (4, 0)
  · rcases Prod.mk.inj c1 with ⟨rfl, rfl⟩; simp
  · by_cases c2 : (b1, b2) = (3, 1)
    · rcases Prod.mk.inj c2 with ⟨rfl, rfl⟩; simp
    · by_cases c3 : (b1, b2) = (1, 3)
      · rcases Prod.mk.inj c3 with ⟨rfl, rfl⟩; simp
      · by_cases c4 : (b1, b2) = (0, 4)
        · rcases Prod.mk.inj c4 with ⟨rfl, rfl⟩; simp
        · simp only [c1, c2, c3, c4, ↓reduceIte]
          by_cases hdiag : b1 = b2 ∧ 3 ≤ b1
          · obtain ⟨rfl, h3⟩ := hdiag
            simp [h3]
          · have hdiag' : ¬(b2 = b1 ∧ 3 ≤ b2) := fun ⟨h1, h2⟩ ↦ hdiag ⟨h1.symm, by lia⟩
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdiag',
              ite_eq_right_iff.mpr fun h ↦ absurd h hdiag, star_zero]

private lemma sigmaSum_quarticRadial_star (a b : ℂ) (φ : ℕ → ℂ) (d s : ℕ) :
    sigmaSum (quarticRadialCoeff a b fun j ↦ star (φ j)) d s =
      star (sigmaSum (quarticRadialCoeff a b φ) d s) := by
  rw [sigmaSum_def, sigmaSum_def, star_mul, star_pow, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, mul_comm _ (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s)]
  refine congrArg (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s * ·) ?_
  rw [map_sum]
  let swap : (Fin s → ℕ × ℕ) ≃ (Fin s → ℕ × ℕ) :=
    { toFun := fun β j ↦ ((β j).2, (β j).1)
      invFun := fun β j ↦ ((β j).2, (β j).1)
      left_inv := fun β ↦ by ext j <;> simp
      right_inv := fun β ↦ by ext j <;> simp }
  refine Finset.sum_equiv swap (fun β ↦ ?_) (fun β _ ↦ ?_)
  · simp only [mem_sigmaIndexSet_iff, swap, Equiv.coe_fn_mk]
    exact ⟨fun ⟨h3, h1, h2⟩ ↦ ⟨fun j ↦ by have := h3 j; lia, h2, h1⟩,
      fun ⟨h3, h1, h2⟩ ↦ ⟨fun j ↦ by have := h3 j; lia, h2, h1⟩⟩
  · rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact (star_quarticRadialCoeff_swap a b φ (β j)).symm

private lemma star_isochronicityCoeff (d s : ℕ) :
    star (isochronicityCoeff d s) = isochronicityCoeff d s := by
  rw [isochronicityCoeff_def]
  have h1 : star ((-1 : ℂ) ^ (s - 1)) = (-1 : ℂ) ^ (s - 1) := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.star_def,
      Complex.conj_ofReal]
  have h2 : star (((Nat.factorial (d + s) : ℕ) : ℂ)) = ((Nat.factorial (d + s) : ℕ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.star_def, Complex.conj_ofReal]
  have h3 : star (((Nat.factorial s * Nat.factorial (d + 1) : ℕ) : ℂ)) =
      ((Nat.factorial s * Nat.factorial (d + 1) : ℕ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.star_def, Complex.conj_ofReal]
  rw [star_div₀, star_mul, h1, h2, h3]
  ring

/-- **§1.3 Example 1 (Reality).** The unique formal radial series `φ : ℕ → ℂ` solving the
isochronicity conditions for `2π z z̄ + a z^4 + b z^3 z̄ + b̄ z z̄^3 + ā z̄^4 + φ(z z̄)` has purely
real coefficients (`(φ j).im = 0` for all `j`). -/
theorem existsUnique_radialSeries_isIsochronous_im_eq_zero (a b : ℂ) :
    ∃! φ : ℕ → ℂ, (∀ j < 3, φ j = 0) ∧ (∀ j : ℕ, (φ j).im = 0) ∧
      IsochronicityConditions (quarticRadialCoeff a b φ) := by
  obtain ⟨φ, ⟨hφ0, hφ_iso⟩, hφ_uniq⟩ := existsUnique_radialSeries_isIsochronous a b
  let ψ : ℕ → ℂ := fun j ↦ star (φ j)
  have hψ0 : ∀ j < 3, ψ j = 0 := fun j hj ↦ by simp [ψ, hφ0 j hj]
  have hψ_iso : IsochronicityConditions (quarticRadialCoeff a b ψ) := by
    rw [isochronicityConditions_iff]
    intro d hd
    have hstar_sum :
        (∑ s ∈ Finset.Icc 1 (2 * d), isochronicityCoeff d s *
          sigmaSum (quarticRadialCoeff a b ψ) d s) =
          star (∑ s ∈ Finset.Icc 1 (2 * d), isochronicityCoeff d s *
            sigmaSum (quarticRadialCoeff a b φ) d s) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [star_mul, star_isochronicityCoeff, sigmaSum_quarticRadial_star, mul_comm]
    rw [hstar_sum, isochronicityConditions_iff.mp hφ_iso d hd, star_zero]
  have hψ_eq : ψ = φ := hφ_uniq ψ ⟨hψ0, hψ_iso⟩
  have him : ∀ j : ℕ, (φ j).im = 0 := fun j ↦ by
    have hconj : star (φ j) = φ j := congrFun hψ_eq j
    have him' := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him'
    linarith
  refine ⟨φ, ⟨hφ0, him, hφ_iso⟩, fun χ ⟨hχ0, _, hχ_iso⟩ ↦ hφ_uniq χ ⟨hχ0, hχ_iso⟩⟩

/-- **§1.3 Example 1 (Real Existency and Uniqueness).** For any complex parameters `a, b : ℂ`,
there exists a unique real formal radial sequence `φ : ℕ → ℝ` with `φ j = 0` for `j < 3` such
that `quarticRadialCoeff a b (fun j ↦ (φ j : ℂ))` satisfies `IsochronicityConditions`. -/
theorem existsUnique_radialSeries_isIsochronous_real (a b : ℂ) :
    ∃! φ : ℕ → ℝ, (∀ j < 3, φ j = 0) ∧
      IsochronicityConditions (quarticRadialCoeff a b fun j ↦ (φ j : ℂ)) := by
  obtain ⟨φc, ⟨hφ0, him, hφ_iso⟩, hφ_uniq⟩ := existsUnique_radialSeries_isIsochronous_im_eq_zero a b
  let φ : ℕ → ℝ := fun j ↦ (φc j).re
  have hcoe : (fun j ↦ (φ j : ℂ)) = φc := funext fun j ↦ Complex.ext rfl (him j).symm
  refine ⟨φ, ⟨fun j hj ↦ by simp [φ, hφ0 j hj], hcoe ▸ hφ_iso⟩, fun ψ ⟨hψ0, hψ_iso⟩ ↦ ?_⟩
  have heq := hφ_uniq (fun j ↦ (ψ j : ℂ))
    ⟨fun j hj ↦ by simp [hψ0 j hj], fun j ↦ Complex.ofReal_im _, hψ_iso⟩
  ext j
  exact Complex.ofReal_injective ((congrFun heq j).trans (congrFun hcoe.symm j))

/-- **§1.3 Example 2 (Elfimov Synthesis & Period Rescaling).** For every real-analytic
`f : ℝ → ℝ` at `0` with `f 0 = 1` and `deriv f 0 = 1`:
1. there exists a real-analytic `phi : ℝ → ℝ` at `0` with `phi 0 = 1` and `deriv phi 0 = 1` such
   that `phi(y^2) f(x^2)` is locally isochronous with period `π` and its `π`-rescaling
   `π phi(y^2) f(x^2)` is locally isochronous with period `1`;
2. conversely, no `C^2` unscaled Elfimov Hamiltonian `φ(y^2) f(x^2)` with `φ 0 = 1`,
   `deriv φ 0 = 1` is locally isochronous with period `1`. -/
theorem elfimov_period_pi_and_rescaled_one {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 1) (hdf0 : deriv f 0 = 1) :
    (∃ phi : ℝ → ℝ, AnalyticAt ℝ phi 0 ∧ phi 0 = 1 ∧ deriv phi 0 = 1 ∧
      IsIsochronousWithPeriod (fun p : ℝ × ℝ ↦ phi (p.2 ^ 2) * f (p.1 ^ 2)) Real.pi ∧
      IsIsochronousWithPeriod (fun p : ℝ × ℝ ↦ Real.pi * (phi (p.2 ^ 2) * f (p.1 ^ 2))) 1) ∧
    (∀ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ 0 → φ 0 = 1 → deriv φ 0 = 1 →
      ¬ IsIsochronousWithPeriod (fun p : ℝ × ℝ ↦ φ (p.2 ^ 2) * f (p.1 ^ 2)) 1) := by
  obtain ⟨phi, hphi, hphi0, hdphi0, hiso_pi⟩ :=
    exists_analyticAt_elfimov_isIsochronousWithPeriod_pi hf hf0 hdf0
  refine ⟨⟨phi, hphi, hphi0, hdphi0, hiso_pi, ?_⟩, fun φ hφ hφ0 hdφ0 ↦
    not_isIsochronousWithPeriod_one_of_elfimov_hyp hf.contDiffAt hφ hf0 hdf0 hφ0 hdφ0⟩
  simpa [div_self Real.pi_ne_zero] using hiso_pi.const_mul Real.pi_ne_zero

/-! ### 3. Non-Vacuity Polynomial Witness and `(1.7)` Erratum Counterexample -/

private lemma summable_higher_of_support (S : Finset (ℕ × ℕ))
    (f : ℕ × ℕ → ℝ) (hf : ∀ x : ℕ × ℕ, 3 ≤ x.1 + x.2 → x ∉ S → f x = 0) :
    Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ f β.1 :=
  summable_of_ne_finset_zero (s := S.subtype fun x ↦ 3 ≤ x.1 + x.2)
    fun β hβ ↦ hf β.1 β.2 (fun hx ↦ hβ (Finset.mem_subtype.mpr hx))

private lemma tsum_higher_eq_sum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (S : Finset (ℕ × ℕ)) (hS3 : ∀ x ∈ S, 3 ≤ x.1 + x.2)
    (f : ℕ × ℕ → α) (hf : ∀ x : ℕ × ℕ, 3 ≤ x.1 + x.2 → x ∉ S → f x = 0) :
    (∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}, f β.1) = ∑ x ∈ S, f x := by
  let S' : Finset {β : ℕ × ℕ // 3 ≤ β.1 + β.2} := S.subtype fun x ↦ 3 ≤ x.1 + x.2
  rw [tsum_eq_sum (s := S') fun β hβ ↦ hf β.1 β.2 (fun hx ↦ hβ (Finset.mem_subtype.mpr hx))]
  refine Finset.sum_bij (fun β _ ↦ β.1)
    (fun β hβ ↦ Finset.mem_subtype.mp hβ)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hS3 x hx⟩, Finset.mem_subtype.mpr hx, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma complexCoords_sum_sq (p : ℝ × ℝ) :
    ((toComplexCoords p).1 + (toComplexCoords p).2) ^ 2 = 2 * (p.1 : ℂ) ^ 2 := by
  have hsum : (toComplexCoords p).1 + (toComplexCoords p).2 =
      ((2 : ℂ) * (p.1 : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [toComplexCoords_def]; dsimp only; ring
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt zero_le_two
  rw [hsum, div_pow, hsq2]
  ring

private lemma complexCoords_diff_sq (p : ℝ × ℝ) :
    ((toComplexCoords p).1 - (toComplexCoords p).2) ^ 2 = -2 * (p.2 : ℂ) ^ 2 := by
  have hdiff : (toComplexCoords p).1 - (toComplexCoords p).2 =
      ((2 : ℂ) * Complex.I * (p.2 : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [toComplexCoords_def]; dsimp only; ring
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt zero_le_two
  rw [hdiff, div_pow, mul_pow, mul_pow, Complex.I_sq, hsq2]
  ring

/-- Symplectic shear pullback `H(x, y) = π ((x + y^2)^2 + y^2)` of the harmonic oscillator,
providing a genuine non-quadratic polynomial period-1 isochronous Hamiltonian. -/
noncomputable def shearPullbackHam (p : ℝ × ℝ) : ℝ :=
  Real.pi * ((p.1 + p.2 ^ 2) ^ 2 + p.2 ^ 2)

/-- Complex `(z, z̄)` Taylor coefficients of `shearPullbackHam - H₂ = 2π x y^2 + π y^4`. -/
noncomputable def shearPullbackCoeff (β : ℕ × ℕ) : ℂ :=
  if β = (3, 0) then -((Real.pi / Real.sqrt 2 : ℝ) : ℂ)
  else if β = (2, 1) then ((Real.pi / Real.sqrt 2 : ℝ) : ℂ)
  else if β = (1, 2) then ((Real.pi / Real.sqrt 2 : ℝ) : ℂ)
  else if β = (0, 3) then -((Real.pi / Real.sqrt 2 : ℝ) : ℂ)
  else if β = (4, 0) then ((Real.pi / 4 : ℝ) : ℂ)
  else if β = (3, 1) then -((Real.pi : ℝ) : ℂ)
  else if β = (2, 2) then ((3 * Real.pi / 2 : ℝ) : ℂ)
  else if β = (1, 3) then -((Real.pi : ℝ) : ℂ)
  else if β = (0, 4) then ((Real.pi / 4 : ℝ) : ℂ)
  else 0

private lemma hasFDerivAt_shearPullbackHam (p : ℝ × ℝ) :
    HasFDerivAt shearPullbackHam
      ((innerSL ℝ (2 * Real.pi * (p.1 + p.2 ^ 2))).coprod
        (innerSL ℝ (2 * Real.pi * (2 * p.2 * (p.1 + p.2 ^ 2) + p.2)))) p := by
  have hp1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hp2sq : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2) ((2 * p.2) • .snd ℝ ℝ ℝ) p := by
    simpa [Nat.cast_ofNat, pow_one] using hp2.pow 2
  have hsum : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + q.2 ^ 2)
      (.fst ℝ ℝ ℝ + (2 * p.2) • .snd ℝ ℝ ℝ) p := hp1.add hp2sq
  have hsq : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 + q.2 ^ 2) ^ 2)
      ((2 * (p.1 + p.2 ^ 2)) • (.fst ℝ ℝ ℝ + (2 * p.2) • .snd ℝ ℝ ℝ)) p :=
    (hsum.pow 2).congr_fderiv (by simp [Nat.cast_ofNat]; ring_nf)
  refine (((hsq.add hp2sq).const_mul Real.pi)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, RCLike.inner_apply,
    conj_trivial, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private lemma isIsochronous_shearPullbackHam : IsIsochronousWithPeriod shearPullbackHam 1 := by
  refine ⟨1, zero_lt_one, fun p _ ↦ ?_⟩
  let u₀ : ℝ := p.1 + p.2 ^ 2
  let v₀ : ℝ := p.2
  let u : ℝ → ℝ := fun t ↦ u₀ * Real.cos (2 * Real.pi * t) + v₀ * Real.sin (2 * Real.pi * t)
  let v : ℝ → ℝ := fun t ↦ -u₀ * Real.sin (2 * Real.pi * t) + v₀ * Real.cos (2 * Real.pi * t)
  let γ : ℝ → ℝ × ℝ := fun t ↦ (u t - v t ^ 2, v t)
  refine ⟨γ, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · simp [γ, u, v, u₀, v₀]
  · have h2pi : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hcos := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t h2pi
    have hsin := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h2pi
    have hu : HasDerivAt u (2 * Real.pi * v t) t :=
      ((hcos.const_mul u₀).add (hsin.const_mul v₀)).congr_deriv (by dsimp only [v]; ring)
    have hv : HasDerivAt v (-2 * Real.pi * u t) t :=
      ((hsin.const_mul (-u₀)).add (hcos.const_mul v₀)).congr_deriv (by dsimp only [u]; ring)
    have hvsq : HasDerivAt (fun s ↦ v s ^ 2) (2 * v t * (-2 * Real.pi * u t)) t :=
      ((hv.mul hv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ sq (v s))).congr_deriv
        (by ring)
    have hvf : (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        shearPullbackHam (γ t) =
        (2 * Real.pi * (2 * (γ t).2 * ((γ t).1 + (γ t).2 ^ 2) + (γ t).2),
          -(2 * Real.pi * ((γ t).1 + (γ t).2 ^ 2))) :=
      TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_shearPullbackHam (γ t))
    rw [hvf]
    exact ((hu.fun_sub hvsq).hasFDerivAt.prodMk hv.hasFDerivAt).hasDerivAt.congr_deriv (by
      dsimp only [γ]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul]
      refine Prod.ext ?_ ?_ <;> ring)
  · have harg : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    simp only [γ, u, v, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma shearPullback_poly_eval (z w : ℂ) :
    shearPullbackCoeff (3, 0) * z ^ 3 * w ^ 0 +
      shearPullbackCoeff (2, 1) * z ^ 2 * w ^ 1 +
      shearPullbackCoeff (1, 2) * z ^ 1 * w ^ 2 +
      shearPullbackCoeff (0, 3) * z ^ 0 * w ^ 3 +
      shearPullbackCoeff (4, 0) * z ^ 4 * w ^ 0 +
      shearPullbackCoeff (3, 1) * z ^ 3 * w ^ 1 +
      shearPullbackCoeff (2, 2) * z ^ 2 * w ^ 2 +
      shearPullbackCoeff (1, 3) * z ^ 1 * w ^ 3 +
      shearPullbackCoeff (0, 4) * z ^ 0 * w ^ 4 =
      -((Real.pi / Real.sqrt 2 : ℝ) : ℂ) * ((z + w) * (z - w) ^ 2) +
        ((Real.pi / 4 : ℝ) : ℂ) * (z - w) ^ 4 := by
  simp only [shearPullbackCoeff, Prod.mk.injEq, Nat.reduceEqDiff, and_false, and_self, ↓reduceIte,
    and_true]
  push_cast
  ring

/-- **Non-vacuity genuine witness of `Theorem \ref{theo:main}`.** The non-quadratic polynomial
Hamiltonian `shearPullbackHam (x, y) = π ((x + y^2)^2 + y^2)` jointly satisfies every hypothesis
of `isIsochronousWithPeriod_one_equivalences` on `Metric.ball 0 1`, has nonzero degree-3 term
`shearPullbackCoeff (3, 0) ≠ 0`, and simultaneously satisfies `IsIsochronousWithPeriod`,
`IsochronicityConditions`, and `WOp = 0`. -/
theorem shearPullbackHam_nonvacuous_witness :
    (0 : ℝ) < 1 ∧
    (Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      ‖shearPullbackCoeff β.1‖ * (1 : ℝ) ^ (β.1.1 + β.1.2)) ∧
    (∀ p ∈ Metric.ball (0 : ℝ × ℝ) 1,
      ((shearPullbackHam p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          shearPullbackCoeff β.1 * (toComplexCoords p).1 ^ β.1.1 *
            (toComplexCoords p).2 ^ β.1.2) ∧
    shearPullbackCoeff (3, 0) ≠ 0 ∧
    IsIsochronousWithPeriod shearPullbackHam 1 ∧
    IsochronicityConditions shearPullbackCoeff ∧
    WOp shearPullbackCoeff = 0 := by
  let S : Finset (ℕ × ℕ) :=
    {(3, 0), (2, 1), (1, 2), (0, 3), (4, 0), (3, 1), (2, 2), (1, 3), (0, 4)}
  have hS3 : ∀ x ∈ S, 3 ≤ x.1 + x.2 := by decide
  have hzero : ∀ x : ℕ × ℕ, 3 ≤ x.1 + x.2 → x ∉ S → shearPullbackCoeff x = 0 := by
    intro x _ hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    simp [shearPullbackCoeff, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      ‖shearPullbackCoeff β.1‖ * (1 : ℝ) ^ (β.1.1 + β.1.2) :=
    summable_higher_of_support S
      (fun x ↦ ‖shearPullbackCoeff x‖ * (1 : ℝ) ^ (x.1 + x.2))
      fun x hx hns ↦ by rw [hzero x hx hns, norm_zero, zero_mul]
  have hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) 1,
      ((shearPullbackHam p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          shearPullbackCoeff β.1 * (toComplexCoords p).1 ^ β.1.1 *
            (toComplexCoords p).2 ^ β.1.2 := fun p _ ↦ by
    rw [tsum_higher_eq_sum S hS3
      (fun β ↦ shearPullbackCoeff β * (toComplexCoords p).1 ^ β.1 * (toComplexCoords p).2 ^ β.2)
      (fun x hx hns ↦ by rw [hzero x hx hns, zero_mul, zero_mul])]
    have hsum9 :
        (∑ x ∈ S, shearPullbackCoeff x * (toComplexCoords p).1 ^ x.1 *
          (toComplexCoords p).2 ^ x.2) =
          -((Real.pi / Real.sqrt 2 : ℝ) : ℂ) *
              (((toComplexCoords p).1 + (toComplexCoords p).2) *
                ((toComplexCoords p).1 - (toComplexCoords p).2) ^ 2) +
            ((Real.pi / 4 : ℝ) : ℂ) * ((toComplexCoords p).1 - (toComplexCoords p).2) ^ 4 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, ← shearPullback_poly_eval]
      ring
    rw [hsum9]
    have hsum_c : (toComplexCoords p).1 + (toComplexCoords p).2 =
        ((2 : ℂ) * (p.1 : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [toComplexCoords_def]; dsimp only; ring
    have hdiff_sq := complexCoords_diff_sq p
    have hdiff_four : ((toComplexCoords p).1 - (toComplexCoords p).2) ^ 4 =
        4 * (p.2 : ℂ) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hdiff_sq]
      ring
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt zero_le_two
    rw [hsum_c, hdiff_sq, hdiff_four]
    simp only [shearPullbackHam]
    push_cast
    field_simp [hs2]
    ring_nf
    rw [hsq2]
    ring
  have hc30 : shearPullbackCoeff (3, 0) ≠ 0 := by
    simp only [shearPullbackCoeff, ↓reduceIte, neg_ne_zero]
    exact Complex.ofReal_ne_zero.mpr
      (div_ne_zero Real.pi_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne')
  have hiso := isIsochronous_shearPullbackHam
  have heq := isIsochronousWithPeriod_one_equivalences zero_lt_one hconv hH
  have hcond : IsochronicityConditions shearPullbackCoeff := heq.1.mp hiso
  exact ⟨zero_lt_one, hconv, hH, hc30, hiso, hcond, heq.2.1.mp hcond⟩

/-- Anti-diagonal cubic perturbation `H(x, y) = π (x^2 + y^2) + (x^3 - 3 x y^2) / √2`, which
equals `2π z z̄ + z^3 + z̄^3` (`cubicAntiDiagCoeff`). -/
noncomputable def cubicErratumHam (p : ℝ × ℝ) : ℝ :=
  Real.pi * (p.1 ^ 2 + p.2 ^ 2) + (p.1 ^ 3 - 3 * p.1 * p.2 ^ 2) / Real.sqrt 2

/-- **Printed `(1.7)` erratum counterexample.** The analytic cubic Hamiltonian
`cubicErratumHam (x, y) = π (x^2 + y^2) + (x^3 - 3 x y^2) / √2` satisfies every convergent series
hypothesis of `Theorem \ref{theo:main}` and satisfies EVERY printed `(1.7)` equation
`∑_{s=1}^d c_{d,s} Σ^d_s = 0` for all `d ≥ 1` (since `Σ^d_s = 0` unless `s = 2d`), yet
`Σ^1_2 ≠ 0`, `¬ IsochronicityConditions cubicAntiDiagCoeff`, and
`¬ IsIsochronousWithPeriod cubicErratumHam 1`. -/
theorem cubicErratumHam_counterexample :
    (Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      ‖cubicAntiDiagCoeff β.1‖ * (1 : ℝ) ^ (β.1.1 + β.1.2)) ∧
    (∀ p ∈ Metric.ball (0 : ℝ × ℝ) 1,
      ((cubicErratumHam p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          cubicAntiDiagCoeff β.1 * (toComplexCoords p).1 ^ β.1.1 *
            (toComplexCoords p).2 ^ β.1.2) ∧
    (∀ d ≥ 1,
      ∑ s ∈ Finset.Icc 1 d, isochronicityCoeff d s * sigmaSum cubicAntiDiagCoeff d s = 0) ∧
    sigmaSum cubicAntiDiagCoeff 1 2 ≠ 0 ∧
    ¬ IsochronicityConditions cubicAntiDiagCoeff ∧
    ¬ IsIsochronousWithPeriod cubicErratumHam 1 := by
  let S : Finset (ℕ × ℕ) := {(3, 0), (0, 3)}
  have hS3 : ∀ x ∈ S, 3 ≤ x.1 + x.2 := by decide
  have hzero : ∀ x : ℕ × ℕ, 3 ≤ x.1 + x.2 → x ∉ S → cubicAntiDiagCoeff x = 0 := by
    intro x _ hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [cubicAntiDiagCoeff_apply, hx.1, hx.2]
  have hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      ‖cubicAntiDiagCoeff β.1‖ * (1 : ℝ) ^ (β.1.1 + β.1.2) :=
    summable_higher_of_support S
      (fun x ↦ ‖cubicAntiDiagCoeff x‖ * (1 : ℝ) ^ (x.1 + x.2))
      fun x hx hns ↦ by rw [hzero x hx hns, norm_zero, zero_mul]
  have hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) 1,
      ((cubicErratumHam p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          cubicAntiDiagCoeff β.1 * (toComplexCoords p).1 ^ β.1.1 *
            (toComplexCoords p).2 ^ β.1.2 := fun p _ ↦ by
    rw [tsum_higher_eq_sum S hS3
      (fun β ↦ cubicAntiDiagCoeff β * (toComplexCoords p).1 ^ β.1 * (toComplexCoords p).2 ^ β.2)
      (fun x hx hns ↦ by rw [hzero x hx hns, zero_mul, zero_mul])]
    rw [Finset.sum_pair (by decide : ((3, 0) : ℕ × ℕ) ≠ (0, 3))]
    have hc30 : cubicAntiDiagCoeff (3, 0) = 1 := by simp [cubicAntiDiagCoeff_apply]
    have hc03 : cubicAntiDiagCoeff (0, 3) = 1 := by simp [cubicAntiDiagCoeff_apply]
    rw [hc30, hc03]
    simp only [one_mul, pow_zero, mul_one]
    have hident : (toComplexCoords p).1 ^ 3 + (toComplexCoords p).2 ^ 3 =
        (4 : ℂ)⁻¹ * (((toComplexCoords p).1 + (toComplexCoords p).2) *
          (((toComplexCoords p).1 + (toComplexCoords p).2) ^ 2 +
            3 * ((toComplexCoords p).1 - (toComplexCoords p).2) ^ 2)) := by
      ring
    have hsum_c : (toComplexCoords p).1 + (toComplexCoords p).2 =
        ((2 : ℂ) * (p.1 : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [toComplexCoords_def]; dsimp only; ring
    rw [hident, complexCoords_sum_sq, complexCoords_diff_sq, hsum_c]
    simp only [cubicErratumHam]
    push_cast
    ring
  have hhalf_zero : ∀ d ≥ 1,
      ∑ s ∈ Finset.Icc 1 d, isochronicityCoeff d s * sigmaSum cubicAntiDiagCoeff d s = 0 := by
    intro d hd
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_le : s ≤ d := (Finset.mem_Icc.mp hs).2
    suffices hsig0 : sigmaSum cubicAntiDiagCoeff d s = 0 by rw [hsig0, mul_zero]
    rw [sigmaSum_def, Finset.sum_eq_zero, mul_zero]
    intro β hβ
    obtain ⟨_, h1, h2⟩ := mem_sigmaIndexSet_iff.mp hβ
    by_contra hp
    have hall : ∀ j : Fin s, (β j).1 + (β j).2 = 3 := fun j ↦ by
      have hj : cubicAntiDiagCoeff (β j) ≠ 0 := fun h0 ↦
        hp (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      rw [cubicAntiDiagCoeff_apply] at hj
      split_ifs at hj with h30
      · rcases h30 with h | h <;> simp [h]
      · exact absurd rfl hj
    have hsum_deg : ∑ j : Fin s, ((β j).1 + (β j).2) = 3 * s := by
      simp [hall, mul_comm]
    rw [Finset.sum_add_distrib, h1, h2] at hsum_deg
    lia
  have hsig12 : sigmaSum cubicAntiDiagCoeff 1 2 ≠ 0 := by
    have hs1 : sigmaSum cubicAntiDiagCoeff 1 1 = 0 := by
      rw [sigmaSum_def, Finset.sum_eq_zero, mul_zero]
      intro β hβ
      obtain ⟨_, h1, h2⟩ := mem_sigmaIndexSet_iff.mp hβ
      rw [Fin.sum_univ_one] at h1 h2
      have h22 : β 0 = (2, 2) := Prod.ext (by lia) (by lia)
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [cubicAntiDiagCoeff_apply, h22])
    intro h0
    have hp0 : pCoeff cubicAntiDiagCoeff 1 = 0 := by
      rw [pCoeff_eq_sum_sigmaSum, show Finset.Icc 1 (2 * 1) = {1, 2} from by decide,
        Finset.sum_pair (by decide), h0, mul_zero, add_zero, hs1, mul_zero]
    exact pCoeff_ne_printed_half_upper (by
      rw [hp0, Finset.Icc_self, Finset.sum_singleton, hs1, mul_zero])
  have hnot_cond : ¬ IsochronicityConditions cubicAntiDiagCoeff := by
    intro hcond
    have hp0 := (forall_pCoeff_eq_zero_iff cubicAntiDiagCoeff).mpr hcond 1 le_rfl
    have hs1 : sigmaSum cubicAntiDiagCoeff 1 1 = 0 := by
      rw [sigmaSum_def, Finset.sum_eq_zero, mul_zero]
      intro β hβ
      obtain ⟨_, h1, h2⟩ := mem_sigmaIndexSet_iff.mp hβ
      rw [Fin.sum_univ_one] at h1 h2
      have h22 : β 0 = (2, 2) := Prod.ext (by lia) (by lia)
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [cubicAntiDiagCoeff_apply, h22])
    exact pCoeff_ne_printed_half_upper (by
      rw [hp0, Finset.Icc_self, Finset.sum_singleton, hs1, mul_zero])
  have hnot_iso : ¬ IsIsochronousWithPeriod cubicErratumHam 1 := fun hiso ↦
    hnot_cond
      ((isIsochronousWithPeriod_one_iff_isochronicityConditions zero_lt_one hconv hH).mp hiso)
  exact ⟨hconv, hH, hhalf_zero, hsig12, hnot_cond, hnot_iso⟩

end Papers.arxiv_2112_15063

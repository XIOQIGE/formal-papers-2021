/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13024.HermiteLadder
public import Papers.arxiv_2110_13024.HermiteSobolev
public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Analytical Fredholm Index of `D^{2 m_S}`

This module formalizes Section 3.3.2 (`eq:d2m`–`eq:index_value`, `L1403–1490`) of Pierre Delplace,
*Berry-Chern monopoles and spectral flows* (`arXiv:2110.13024v1`, CC BY 4.0):

* `kerEquiv_bosonicAnnihilPow`, `finrank_ker_bosonicAnnihilPow`, `isFredholm_bosonicAnnihilPow`,
  `index_bosonicAnnihilPow`, `bosonicCreatePow_injective`, `finrank_ker_bosonicCreatePow`,
  `inner_bosonicAnnihilPow_basis`: kernel dimension `d`, cokernel dimension `0`, and Fredholm index
  `d` for `bosonicAnnihilPow d : HermiteSobolev d →L[ℂ] L²(ℝ, ℂ)`.
* `ezawaSpinFactor`, `ezawaComplexPow`, `ezawaComplexAdjPow`, `singleSpinor`,
  `ezawaDiffOp_pow_singleSpinor`, `ezawaComplexPow_eq_toLp_ezawaDiffOp_pow`: spin-resolved channel
  operators `D^k` and `(D†)^k` and compatibility with `(ezawaDiffOp N d)^k` on Schwartz Fock states
  (repairing the product indices in `eq:d2m`–`eq:ddag2m`).
* `kerEquiv_ezawaComplexPow`, `finrank_ker_ezawaComplexPow`, `finrank_ker_ezawaComplexAdjPow`,
  `index_ezawaComplexPow`, `index_ezawaComplexPow_add_compact`,
  `index_ezawaComplexPow_add_finiteRange`, `index_smul_ezawaComplexPow`: exact Fredholm index
  `ind D^{2 m_S} = 2 m_S d` and stability under compact/finite-rank perturbations and scalar
  homotopies.
-/

public section

noncomputable section

open Complex MeasureTheory SchwartzMap
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2110_13024

/-! ### Fredholm index of `bosonicAnnihilPow d` -/

/-- Explicit `Fin d → ℂ` basis isomorphism onto `ker (bosonicAnnihilPow d)`. -/
def kerEquiv_bosonicAnnihilPow (d : ℕ) :
    (Fin d → ℂ) ≃ₗ[ℂ]
      LinearMap.ker (bosonicAnnihilPow d : HermiteSobolev d →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) where
  toFun v := ⟨∑ i : Fin d, v i • HermiteSobolev.basis d i, by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, bosonicAnnihilPow_basis]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr i.isLt)
      (show ((i : ℕ) : ℝ) - ((i : ℕ) : ℝ) = 0 from sub_self _)]
    simp⟩
  map_add' _ _ := by ext1; simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext1; simp [smul_smul, Finset.smul_sum]
  invFun f i := ⟪hermiteLpC i, f.1.toLp⟫_ℂ
  left_inv v := by
    dsimp only; ext i; rw [← HermiteSobolev.toLpCLM_apply, map_sum, inner_sum]
    simp only [map_smul, HermiteSobolev.toLpCLM_apply, HermiteSobolev.toLp_basis, inner_smul_right,
      hermiteLpC_def, TauCeti.inner_hermiteFunctionLp, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [(Fin.val_ne_of_ne hj).symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  right_inv f := by
    dsimp only; ext1; apply HermiteSobolev.toLpCLM_injective d
    apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective; ext n
    have hker (m : ℕ) : ⟪hermiteLpC (m + d), f.1.toLp⟫_ℂ = 0 := by
      have hm := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x m)
        (congrArg (TauCeti.hermiteHilbertBasis ℂ).repr (LinearMap.mem_ker.mp f.2))
      rw [ContinuousLinearMap.coe_coe, repr_bosonicAnnihilPow, map_zero, lp.coeFn_zero,
        Pi.zero_apply] at hm
      rw [HermiteSobolev.inner_hermiteLpC_toLp, (mul_eq_zero.mp hm).resolve_left
        (Complex.ofReal_ne_zero.mpr (annihilRatio_pos d m).ne'), mul_zero]
    rw [← HermiteSobolev.toLpCLM_apply, map_sum, TauCeti.hermiteHilbertBasis_repr_apply,
      TauCeti.hermiteHilbertBasis_repr_apply, inner_sum]
    simp_rw [← hermiteLpC_def, map_smul, HermiteSobolev.toLpCLM_apply, HermiteSobolev.toLp_basis,
      inner_smul_right, hermiteLpC_def, TauCeti.inner_hermiteFunctionLp, ← hermiteLpC_def]
    by_cases hn : n < d
    · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun j _ hj ↦ by
        simp [show n ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · rw [Finset.sum_eq_zero (fun i _ ↦ by simp [show n ≠ (i : ℕ) by omega]),
        ← Nat.sub_add_cancel (Nat.le_of_not_lt hn), hker]

theorem finrank_ker_bosonicAnnihilPow (d : ℕ) :
    Module.finrank ℂ
      (LinearMap.ker (bosonicAnnihilPow d : HermiteSobolev d →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ))) =
      d := by rw [← (kerEquiv_bosonicAnnihilPow d).finrank_eq, Module.finrank_fin_fun]

theorem isFredholm_bosonicAnnihilPow (d : ℕ) :
    ContinuousLinearMap.IsFredholm (bosonicAnnihilPow d) :=
  have _ : Subsingleton (Lp ℂ 2 (volume : Measure ℝ) ⧸ LinearMap.range
      (bosonicAnnihilPow d : HermiteSobolev d →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ))) :=
    Submodule.Quotient.subsingleton_iff.mpr (range_bosonicAnnihilPow d)
  ContinuousLinearMap.IsFredholm.of_finite_ker_coker _
    (kerEquiv_bosonicAnnihilPow d).finiteDimensional
    (Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] _) fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)

theorem index_bosonicAnnihilPow (d : ℕ) :
    ContinuousLinearMap.index (bosonicAnnihilPow d) = (d : ℤ) := by
  rw [ContinuousLinearMap.index_of_surjective _ (bosonicAnnihilPow_surjective d),
    finrank_ker_bosonicAnnihilPow]

theorem bosonicCreatePow_injective (d : ℕ) : Function.Injective (bosonicCreatePow d) := by
  intro f g h; apply sub_eq_zero.mp; ext n
  have hm := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x (n + d))
    (congrArg (TauCeti.hermiteHilbertBasis ℂ).repr (show bosonicCreatePow d (f - g) = 0 by
      rw [map_sub, h, sub_self]))
  rw [repr_bosonicCreatePow] at hm
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, map_zero, lp.coeFn_zero,
    Pi.zero_apply, HermiteSobolev.toEll2_def] at hm
  exact (mul_eq_zero.mp hm).resolve_left (Complex.ofReal_ne_zero.mpr (createRatio_pos d n).ne')

theorem finrank_ker_bosonicCreatePow (d : ℕ) :
    Module.finrank ℂ
      (LinearMap.ker (bosonicCreatePow d : HermiteSobolev d →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ))) =
      0 := by rw [LinearMap.ker_eq_bot_of_injective (bosonicCreatePow_injective d), finrank_bot]

/-- Formal adjoint pairing on basis states: `⟨a^d |p⟩, |q⟩⟩ = ⟨|p⟩, (a†)^d |q⟩⟩`. -/
theorem inner_bosonicAnnihilPow_basis (d p q : ℕ) :
    ⟪bosonicAnnihilPow d (HermiteSobolev.basis d p), hermiteLpC q⟫_ℂ =
      ⟪(HermiteSobolev.basis d p).toLp, bosonicCreatePow d (HermiteSobolev.basis d q)⟫_ℂ := by
  rw [bosonicAnnihilPow_basis, bosonicCreatePow_basis, inner_smul_left, inner_smul_right,
    HermiteSobolev.toLp_basis, Complex.conj_ofReal]
  simp only [hermiteLpC_def, TauCeti.inner_hermiteFunctionLp]
  by_cases hp : p = q + d
  · subst hp
    have hprod : (∏ r ∈ Finset.range d, ((q : ℝ) + d - r)) =
        ∏ r ∈ Finset.range d, ((q : ℝ) + r + 1) := by
      rw [← Finset.prod_range_reflect (fun r ↦ (q : ℝ) + d - r) d]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrd : r < d := Finset.mem_range.mp hr
      rw [Nat.cast_sub (by omega : r ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast; ring
    simp [hprod]
  · by_cases hdp : d ≤ p
    · simp [show p - d ≠ q by omega, hp]
    · rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_not_ge hdp))
        (show (p : ℝ) - ((p : ℕ) : ℝ) = 0 from sub_self _)]
      simp [hp]

/-! ### Spin-resolved complex `D^{2 m_S}` and Fredholm index `2 m_S d` -/

/-- Accumulated spin ladder product `∏_{j < k} √((i + j + 1)(N - i - j))`. -/
def ezawaSpinFactor (N k : ℕ) (i : Fin (N + 1)) : ℝ :=
  ∏ j ∈ Finset.range k, spinLadderWeight N ((i : ℕ) + j)

theorem ezawaSpinFactor_pos {N k : ℕ} {i : Fin (N + 1)} (hk : (i : ℕ) + k ≤ N) :
    0 < ezawaSpinFactor N k i := by
  refine Finset.prod_pos fun j hj ↦ ?_
  rw [spinLadderWeight_def]
  exact Real.sqrt_pos.mpr (mul_pos (by positivity) (sub_pos.mpr (Nat.cast_lt.mpr (by
    have := Finset.mem_range.mp hj; omega))))

private lemma ezawaSpinFactor_ne_zero {N : ℕ} {i : Fin (N + 1)} (hi : 2 * (i : ℕ) ≤ N) :
    (ezawaSpinFactor N (N - 2 * (i : ℕ)) i : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ezawaSpinFactor_pos (by omega)).ne'

/-- Spin-resolved channel operator representing `D^k : E_{m_S} → E_{m_S - k}` on
`HermiteSobolev (k * d) →L[ℂ] L²(ℝ, ℂ)`. -/
def ezawaComplexPow (N d k : ℕ) (i : Fin (N + 1)) :
    HermiteSobolev (k * d) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ezawaSpinFactor N k i : ℂ) • bosonicAnnihilPow (k * d)

/-- Spin-resolved formal adjoint channel `(D†)^k : E_{m_S - k} → E_{m_S}` on
`HermiteSobolev (k * d) →L[ℂ] L²(ℝ, ℂ)`. -/
def ezawaComplexAdjPow (N d k : ℕ) (i : Fin (N + 1)) :
    HermiteSobolev (k * d) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ezawaSpinFactor N k i : ℂ) • bosonicCreatePow (k * d)

/-- Exact repaired iterated action (`eq:d2m`, L1440):
`D^k |p, m_S⟩ = ezawaSpinFactor N k i * √(∏_{r < k*d} (p - r)) |p - k d, m_S - k⟩`. -/
theorem ezawaComplexPow_basis (N d k : ℕ) (i : Fin (N + 1)) (p : ℕ) :
    ezawaComplexPow N d k i (HermiteSobolev.basis (k * d) p) =
      ((ezawaSpinFactor N k i * Real.sqrt (∏ r ∈ Finset.range (k * d), ((p : ℝ) - r)) : ℝ) : ℂ) •
        hermiteLpC (p - k * d) := by
  rw [ezawaComplexPow, smul_apply, bosonicAnnihilPow_basis, smul_smul, Complex.ofReal_mul]

/-- Exact repaired iterated adjoint action (`eq:ddag2m`, L1442):
`(D†)^k |p, m_S - k⟩ = ezawaSpinFactor N k i * √(∏_{r < k*d} (p + r + 1)) |p + k d, m_S⟩`. -/
theorem ezawaComplexAdjPow_basis (N d k : ℕ) (i : Fin (N + 1)) (p : ℕ) :
    ezawaComplexAdjPow N d k i (HermiteSobolev.basis (k * d) p) =
      ((ezawaSpinFactor N k i *
        Real.sqrt (∏ r ∈ Finset.range (k * d), ((p : ℝ) + r + 1)) : ℝ) : ℂ) •
        hermiteLpC (p + k * d) := by
  rw [ezawaComplexAdjPow, smul_apply, bosonicCreatePow_basis, smul_smul, Complex.ofReal_mul]

/-- Single-channel Schwartz spinor `|m_S⟩ ⊗ u` at index `i : Fin (N + 1)`. -/
def singleSpinor {N : ℕ} (i : Fin (N + 1)) (u : 𝓢(ℝ, ℂ)) : Fin (N + 1) → 𝓢(ℝ, ℂ) :=
  Pi.single i u

theorem ezawaDiffOp_singleSpinor {N d : ℕ} (i : Fin (N + 1)) (hi : (i : ℕ) + 1 ≤ N)
    (u : 𝓢(ℝ, ℂ)) :
    ezawaDiffOp N d (singleSpinor i u) =
      (spinLadderWeight N i : ℂ) • singleSpinor ⟨(i : ℕ) + 1, by omega⟩ ((annihilOp ^ d) u) := by
  ext j; rw [ezawaDiffOp_apply, Pi.smul_apply, singleSpinor, singleSpinor,
    Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]) (by simp),
    Pi.single_eq_same, spinMinus_apply]
  by_cases hj : j = ⟨(i : ℕ) + 1, Nat.lt_succ_of_le hi⟩
  · subst hj; simp
  · simp [hj, show (i : ℕ) + 1 ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]

theorem ezawaDiffOp_pow_singleSpinor (N d k : ℕ) (i : Fin (N + 1)) (hk : (i : ℕ) + k ≤ N)
    (u : 𝓢(ℝ, ℂ)) :
    (ezawaDiffOp N d ^ k) (singleSpinor i u) =
      (ezawaSpinFactor N k i : ℂ) •
        singleSpinor ⟨(i : ℕ) + k, by omega⟩ ((annihilOp ^ (k * d)) u) := by
  induction k with
  | zero => simp [ezawaSpinFactor, singleSpinor]
  | succ k ih =>
    have hj : (⟨(i : ℕ) + k, by omega⟩ : Fin (N + 1)).1 + 1 ≤ N := by dsimp; omega
    rw [pow_succ', mul_apply_eq_comp, ih (by omega), map_smul,
      ezawaDiffOp_singleSpinor _ hj, smul_smul, ← mul_apply_eq_comp, ← pow_add,
      show d + k * d = (k + 1) * d by ring,
      show (⟨(⟨(i : ℕ) + k, by omega⟩ : Fin (N + 1)).1 + 1, by dsimp; omega⟩ : Fin (N + 1)) =
        ⟨(i : ℕ) + (k + 1), by omega⟩ from Fin.ext rfl]
    congr 1; simp only [ezawaSpinFactor, Finset.prod_range_succ, Complex.ofReal_mul]

theorem ezawaDiffAdjOp_singleSpinor {N d : ℕ} (i : Fin (N + 1)) (hi : (i : ℕ) + 1 ≤ N)
    (u : 𝓢(ℝ, ℂ)) :
    ezawaDiffAdjOp N d (singleSpinor ⟨(i : ℕ) + 1, by omega⟩ u) =
      (spinLadderWeight N i : ℂ) • singleSpinor i ((createOp ^ d) u) := by
  ext j; rw [ezawaDiffAdjOp_apply, Pi.smul_apply, singleSpinor, singleSpinor,
    Finset.sum_eq_single ⟨(i : ℕ) + 1, Nat.lt_succ_of_le hi⟩
      (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]) (by simp),
    Pi.single_eq_same, spinPlus_apply]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, Fin.val_ne_of_ne hj]

theorem ezawaDiffAdjOp_pow_singleSpinor (N d k : ℕ) (i : Fin (N + 1)) (hk : (i : ℕ) + k ≤ N)
    (u : 𝓢(ℝ, ℂ)) :
    (ezawaDiffAdjOp N d ^ k) (singleSpinor ⟨(i : ℕ) + k, by omega⟩ u) =
      (ezawaSpinFactor N k i : ℂ) • singleSpinor i ((createOp ^ (k * d)) u) := by
  induction k generalizing u with
  | zero => simp [ezawaSpinFactor, singleSpinor]
  | succ k ih =>
    have hj : (⟨(i : ℕ) + k, by omega⟩ : Fin (N + 1)).1 + 1 ≤ N := by dsimp; omega
    rw [pow_succ, mul_apply_eq_comp,
      show (⟨(i : ℕ) + (k + 1), by omega⟩ : Fin (N + 1)) =
        ⟨(⟨(i : ℕ) + k, by omega⟩ : Fin (N + 1)).1 + 1, by dsimp; omega⟩ from Fin.ext rfl,
      ezawaDiffAdjOp_singleSpinor ⟨(i : ℕ) + k, by omega⟩ hj, map_smul, ih (by omega), smul_smul,
      ← mul_apply_eq_comp, ← pow_add, show k * d + d = (k + 1) * d by ring]
    congr 1; simp only [ezawaSpinFactor, Finset.prod_range_succ, Complex.ofReal_mul]; ring

/-- Compatibility between `ezawaComplexPow` and `(ezawaDiffOp N d)^k` on Schwartz Fock states. -/
theorem ezawaComplexPow_eq_toLp_ezawaDiffOp_pow (N d k : ℕ) (i : Fin (N + 1))
    (hk : (i : ℕ) + k ≤ N) (p : ℕ) :
    ezawaComplexPow N d k i (HermiteSobolev.basis (k * d) p) =
      ((ezawaDiffOp N d ^ k) (singleSpinor i (hermiteSchwartzC p))
        ⟨(i : ℕ) + k, by omega⟩).toLp 2 (volume : Measure ℝ) := by
  rw [ezawaComplexPow_basis, ezawaDiffOp_pow_singleSpinor N d k i hk, Pi.smul_apply,
    singleSpinor, Pi.single_eq_same, annihilOp_pow_hermiteSchwartzC, smul_smul,
    ← Complex.ofReal_mul, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul,
    SchwartzMap.toLpCLM_apply, toLp_hermiteSchwartzC]

/-- Compatibility between `ezawaComplexAdjPow` and `(ezawaDiffAdjOp N d)^k`. -/
theorem ezawaComplexAdjPow_eq_toLp_ezawaDiffAdjOp_pow (N d k : ℕ) (i : Fin (N + 1))
    (hk : (i : ℕ) + k ≤ N) (p : ℕ) :
    ezawaComplexAdjPow N d k i (HermiteSobolev.basis (k * d) p) =
      ((ezawaDiffAdjOp N d ^ k)
        (singleSpinor ⟨(i : ℕ) + k, by omega⟩ (hermiteSchwartzC p)) i).toLp 2
          (volume : Measure ℝ) := by
  rw [ezawaComplexAdjPow_basis, ezawaDiffAdjOp_pow_singleSpinor N d k i hk, Pi.smul_apply,
    singleSpinor, Pi.single_eq_same, createOp_pow_hermiteSchwartzC, smul_smul,
    ← Complex.ofReal_mul, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul,
    SchwartzMap.toLpCLM_apply, toLp_hermiteSchwartzC]

theorem two_mul_spinProj_eq {N : ℕ} {i : Fin (N + 1)} (hi : 2 * (i : ℕ) ≤ N) :
    ((N - 2 * (i : ℕ) : ℕ) : ℝ) = 2 * spinProj N i := by
  rw [spinProj_def, Nat.cast_sub hi, Nat.cast_mul, Nat.cast_ofNat]; ring

theorem isFredholm_ezawaComplexPow (N d : ℕ) (i : Fin (N + 1)) (hi : 2 * (i : ℕ) ≤ N) :
    ContinuousLinearMap.IsFredholm (ezawaComplexPow N d (N - 2 * (i : ℕ)) i) :=
  (isFredholm_bosonicAnnihilPow _).smul (ezawaSpinFactor_ne_zero hi)

theorem range_ezawaComplexPow (N d : ℕ) (i : Fin (N + 1)) (hi : 2 * (i : ℕ) ≤ N) :
    LinearMap.range (ezawaComplexPow N d (N - 2 * (i : ℕ)) i :
      HermiteSobolev ((N - 2 * (i : ℕ)) * d) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) = ⊤ := by
  refine LinearMap.range_eq_top_of_surjective _ fun u ↦ ?_
  obtain ⟨v, hv⟩ := bosonicAnnihilPow_surjective ((N - 2 * (i : ℕ)) * d) u
  let c : ℂ := ezawaSpinFactor N (N - 2 * (i : ℕ)) i
  refine ⟨c⁻¹ • v, ?_⟩; change (c • bosonicAnnihilPow _) (c⁻¹ • v) = u
  rw [smul_apply, map_smul, smul_smul, mul_inv_cancel₀ (ezawaSpinFactor_ne_zero hi), one_smul, hv]

/-- Explicit kernel isomorphism `(Fin (2 m_S d) → ℂ) ≃ₗ[ℂ] ker (D^{2 m_S})` (`eq:unbalance`). -/
def kerEquiv_ezawaComplexPow (N d : ℕ) (i : Fin (N + 1)) (hi : 2 * (i : ℕ) ≤ N) :
    (Fin ((N - 2 * (i : ℕ)) * d) → ℂ) ≃ₗ[ℂ]
      LinearMap.ker (ezawaComplexPow N d (N - 2 * (i : ℕ)) i :
        HermiteSobolev ((N - 2 * (i : ℕ)) * d) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :=
  (kerEquiv_bosonicAnnihilPow ((N - 2 * (i : ℕ)) * d)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [ezawaComplexPow, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.ker_smul _ _ (ezawaSpinFactor_ne_zero hi)]))

/-- Exact kernel dimension `dim Ker D^{2 m_S} = 2 m_S d` (`eq:d2m`, L1457). -/
theorem finrank_ker_ezawaComplexPow (N d : ℕ) (i : Fin (N + 1)) (hi : 2 * (i : ℕ) ≤ N) :
    Module.finrank ℂ (LinearMap.ker (ezawaComplexPow N d (N - 2 * (i : ℕ)) i :
        HermiteSobolev ((N - 2 * (i : ℕ)) * d) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ))) =
      (N - 2 * (i : ℕ)) * d := by
  rw [ezawaComplexPow, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.ker_smul _ _ (ezawaSpinFactor_ne_zero hi)]; exact finrank_ker_bosonicAnnihilPow _

/-- Exact adjoint kernel dimension `dim Ker (D†)^{2 m_S} = 0` (`eq:ddag2m`, L1448). -/
theorem finrank_ker_ezawaComplexAdjPow (N d : ℕ) (i : Fin (N + 1)) (hi : 2 * (i : ℕ) ≤ N) :
    Module.finrank ℂ (LinearMap.ker (ezawaComplexAdjPow N d (N - 2 * (i : ℕ)) i :
        HermiteSobolev ((N - 2 * (i : ℕ)) * d) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ))) = 0 := by
  rw [ezawaComplexAdjPow, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.ker_smul _ _ (ezawaSpinFactor_ne_zero hi)]; exact finrank_ker_bosonicCreatePow _

/-- Exact Fredholm index `ind D^{2 m_S} = 2 m_S d` (`eq:index_value`, L1485). -/
theorem index_ezawaComplexPow (N d : ℕ) (i : Fin (N + 1)) (hi : 2 * (i : ℕ) ≤ N) :
    ContinuousLinearMap.index (ezawaComplexPow N d (N - 2 * (i : ℕ)) i) =
      (((N - 2 * (i : ℕ)) * d : ℕ) : ℤ) := by
  rw [ezawaComplexPow, ContinuousLinearMap.index_smul _ (ezawaSpinFactor_ne_zero hi),
    index_bosonicAnnihilPow]

/-- Compact-perturbation stability of `ind D^{2 m_S} = 2 m_S d` (L1407, L1478). -/
theorem index_ezawaComplexPow_add_compact (N d : ℕ) (i : Fin (N + 1)) (hi : 2 * (i : ℕ) ≤ N)
    {C : HermiteSobolev ((N - 2 * (i : ℕ)) * d) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hC : IsCompactOperator C) :
    ContinuousLinearMap.IsFredholm (ezawaComplexPow N d (N - 2 * (i : ℕ)) i + C) ∧
      ContinuousLinearMap.index (ezawaComplexPow N d (N - 2 * (i : ℕ)) i + C) =
        (((N - 2 * (i : ℕ)) * d : ℕ) : ℤ) :=
  ⟨(isFredholm_ezawaComplexPow N d i hi).add_of_isCompactOperator hC,
    (ContinuousLinearMap.index_add_of_isCompactOperator
      (isFredholm_ezawaComplexPow N d i hi) hC).trans (index_ezawaComplexPow N d i hi)⟩

/-- Finite-rank perturbation stability of `ind D^{2 m_S} = 2 m_S d`. -/
theorem index_ezawaComplexPow_add_finiteRange (N d : ℕ) (i : Fin (N + 1)) (hi : 2 * (i : ℕ) ≤ N)
    {F : HermiteSobolev ((N - 2 * (i : ℕ)) * d) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hF : (F : HermiteSobolev ((N - 2 * (i : ℕ)) * d) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure ℝ)).HasFiniteRange) :
    ContinuousLinearMap.IsFredholm (ezawaComplexPow N d (N - 2 * (i : ℕ)) i + F) ∧
      ContinuousLinearMap.index (ezawaComplexPow N d (N - 2 * (i : ℕ)) i + F) =
        (((N - 2 * (i : ℕ)) * d : ℕ) : ℤ) :=
  index_ezawaComplexPow_add_compact N d i hi hF.isCompactOperator

/-- Homotopy stability under nonzero scalar multiplication `c • D^{2 m_S}` (L1407). -/
theorem index_smul_ezawaComplexPow (N d : ℕ) (i : Fin (N + 1)) (hi : 2 * (i : ℕ) ≤ N)
    {c : ℂ} (hc : c ≠ 0) :
    ContinuousLinearMap.IsFredholm (c • ezawaComplexPow N d (N - 2 * (i : ℕ)) i) ∧
      ContinuousLinearMap.index (c • ezawaComplexPow N d (N - 2 * (i : ℕ)) i) =
        (((N - 2 * (i : ℕ)) * d : ℕ) : ℤ) :=
  ⟨(isFredholm_ezawaComplexPow N d i hi).smul hc,
    (ContinuousLinearMap.index_smul _ hc).trans (index_ezawaComplexPow N d i hi)⟩

end Papers.arxiv_2110_13024

end

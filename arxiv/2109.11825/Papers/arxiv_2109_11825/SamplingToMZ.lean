module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlheinz Gröchenig, Joaquim Ortega-Cerdà,
   "Marcinkiewicz-Zygmund inequalities for polynomials in Fock space", arXiv:2109.11825,
   https://arxiv.org/abs/2109.11825, DOI: https://doi.org/10.1007/s00209-022-03087-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Papers.arxiv_2109_11825.FockPolynomials

import PaperLib.Analysis.SeipSamplingInterpolation.CarlesonMeasure
import PaperLib.Analysis.SeipSamplingInterpolation.CriticalDensity
import PaperLib.Analysis.SeipSamplingInterpolation.SeipWallstenSufficiency
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# From Fock Sampling Sets to Marcinkiewicz–Zygmund Families for Polynomials

This module formalizes Section 4 (and the introductory definitions and Theorem `tmintro1` (i) of
Section 1) of Karlheinz Gröchenig and Joaquim Ortega-Cerdà (*Marcinkiewicz-Zygmund Inequalities for
Polynomials in Fock Space*, `arXiv:2109.11825`) in `namespace Papers.arxiv_2109_11825`:

1. **Marcinkiewicz–Zygmund families (`IsMZFamily`)**: defined directly via
   `RKHS.IsSamplingSet (fockPolySubspace n) (Λ n) A B` for all sufficiently large `n`, together with
   automatic finiteness of sampling sets in `fockPolySubspace n`, the explicit finite-sum
   equivalence matching `eq:k1`, the linear-algebraic cardinality lower bound `n + 1 ≤ S.ncard`,
   and negative witnesses (`∅` and `{z}`).
2. **Gaussian sub-mean-value and uniformly discrete tail estimates (`eq:r4` & `eq:r6`)**: the
   `α = π` local sub-mean-value bound and outer-disk Gaussian tail bounds for single `δ`-uniformly
   discrete sets, arbitrary subsets of finite unions of `δ`-uniformly discrete sets, and full
   outer-disk sections (in both `gaussianPlanarMeasure Real.pi` and planar Lebesgue measure forms).
3. **Sampling implies Marcinkiewicz–Zygmund (`samptomz`, `tmintro1` (i))**: given any `(A, B)`-
   sampling set `Λ` for `BargmannFockSpace Real.pi`, for all sufficiently large `τ > 0` and radii
   `ρ n` satisfying `π * ρ n ^ 2 = n + √n * τ`, the finite sections `Λ ∩ closedBall 0 (ρ n)` satisfy
   both the Fock-kernel-weighted polynomial sampling inequality with bounds `(A / 2, B)` and the
   Marcinkiewicz–Zygmund inequality with bounds `(A / 2, 4 * (erfc (τ / √2))⁻¹ * B)`.
4. **Near-optimal cardinality (`mzsampcount`) and positive witness**: for every `ε > 0`, truncating
   a supercritical scaled Gaussian lattice yields an `IsMZFamily` with `#(Λ n) ≤ (1 + ε) * (n + 1)`
   for all sufficiently large `n`.

## Main declarations

Inside `namespace Papers.arxiv_2109_11825`:

- `IsMZFamily`, `isMZFamily_def`, `isMZFamily_iff`, `IsMZFamily.pos_left`, `IsMZFamily.le_right`,
  `IsMZFamily.mono_bounds`, `finite_of_isSamplingSet_fockPolySubspace`, `IsMZFamily.finite_of_ge`,
  `isMZFamily_iff_finset_sum`, `finrank_le_ncard_of_isSamplingSet_fockPolySubspace`,
  `not_isMZFamily_empty`, `not_isMZFamily_singleton`
- `setIntegral_gaussianPlanarMeasure_pi`, `norm_sq_mul_exp_le_setIntegral_ball_pi`,
  `norm_sq_mul_exp_le_setIntegral_ball_gaussianPlanarMeasure_pi`,
  `tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith`,
  `tsum_norm_sq_mul_exp_tail_le_of_isUniformlyDiscreteWith`,
  `tsum_norm_sq_mul_exp_le_of_subset_iUnion_uniformlyDiscrete_of_le_norm`,
  `tsum_norm_sq_mul_exp_le_of_subset_iUnion_uniformlyDiscrete`,
  `tsum_norm_sq_mul_exp_tail_le_of_iUnion_uniformlyDiscrete`,
  `tsum_norm_sq_mul_exp_tail_le_of_iUnion_uniformlyDiscrete_sub`,
  `tsum_norm_sq_mul_exp_tail_le_setIntegral_mul_exp`
- `exists_tau_weighted_fock_sampling_fockPolySubspace_of_isSamplingSet`,
  `exists_tau_isMZFamily_of_isSamplingSet`, `exists_tau_isMZFamily_sqrt_of_isSamplingSet`
- `exists_isMZFamily_ncard_le`, `exists_isMZFamily`

## Source correspondence

From `mz-fock-final.tex` (Section 1 lines 98–154 and Section 4
lines 707–869), inside `namespace Papers.arxiv_2109_11825`:

- ``: `IsMZFamily`, `isMZFamily_iff_finset_sum`.
- ``: `norm_sq_mul_exp_le_setIntegral_ball_pi`,
  `norm_sq_mul_exp_le_setIntegral_ball_gaussianPlanarMeasure_pi`.
- ``: `tsum_norm_sq_mul_exp_tail_le_of_isUniformlyDiscreteWith`,
  `tsum_norm_sq_mul_exp_le_of_subset_iUnion_uniformlyDiscrete_of_le_norm`,
  `tsum_norm_sq_mul_exp_le_of_subset_iUnion_uniformlyDiscrete`,
  `tsum_norm_sq_mul_exp_tail_le_of_iUnion_uniformlyDiscrete`,
  `tsum_norm_sq_mul_exp_tail_le_of_iUnion_uniformlyDiscrete_sub`,
  `tsum_norm_sq_mul_exp_tail_le_setIntegral_mul_exp`.
- `` (i) and ``:
  `exists_tau_weighted_fock_sampling_fockPolySubspace_of_isSamplingSet`,
  `exists_tau_isMZFamily_of_isSamplingSet`, `exists_tau_isMZFamily_sqrt_of_isSamplingSet`.
- ``: `exists_isMZFamily_ncard_le`.
- Section 4 closing remark (line 857, `#Λ_n ≥ dim 𝒫_n = n + 1`):
  `finrank_le_ncard_of_isSamplingSet_fockPolySubspace`.

## Formalization Notes

- In `mz-fock-final.tex` (lines 732–739, ``), a finite union of `K` sets with pairwise
  separation `δ > 0` admits disjoint open disks of radius `δ / 2` around the points of each
  component, yielding constant `c_{δ / 2} = exp (π * (δ / 2) ^ 2) / (π * (δ / 2) ^ 2)` and the
  sharper outer tail `{z | R - δ / 2 < ‖z‖}` (which immediately implies the stated `{z | R - δ <
  ‖z‖}` bound by monotonicity of the set integral).
- In `mz-fock-final.tex` (lines 803–806), the upper bound of Theorem `` cites
  Proposition `` (ii) with the corrected `erfc (τ / √2)` constant (already repaired
  in `Papers.arxiv_2109_11825.FockPolynomials`).
-/

public noncomputable section

namespace Papers.arxiv_2109_11825

open Complex
open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

/-! ### 1. Marcinkiewicz–Zygmund Families (`IsMZFamily`), Finiteness, and Lower Cardinality Bound -/

/-- A sequence of planar subsets `Λ : ℕ → Set ℂ` is an `(A, B)`-Marcinkiewicz–Zygmund family for
the polynomial subspaces `fockPolySubspace n` in `BargmannFockSpace Real.pi` if `Λ n` is an
`(A, B)`-sampling set for `fockPolySubspace n` for all sufficiently large `n`. -/
def IsMZFamily (Λ : ℕ → Set ℂ) (A B : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, RKHS.IsSamplingSet (fockPolySubspace n) (Λ n) A B

/-- Definitional equation for `Papers.arxiv_2109_11825.IsMZFamily`. -/
theorem isMZFamily_def (Λ : ℕ → Set ℂ) (A B : ℝ) :
    IsMZFamily Λ A B =
      (∃ n₀ : ℕ, ∀ n ≥ n₀, RKHS.IsSamplingSet (fockPolySubspace n) (Λ n) A B) := by rfl

/-- Characterization of `Papers.arxiv_2109_11825.IsMZFamily`. -/
@[simp, grind =] theorem isMZFamily_iff {Λ : ℕ → Set ℂ} {A B : ℝ} :
    IsMZFamily Λ A B ↔
      ∃ n₀ : ℕ, ∀ n ≥ n₀, RKHS.IsSamplingSet (fockPolySubspace n) (Λ n) A B := Iff.rfl

/-- The lower Marcinkiewicz–Zygmund frame bound is strictly positive. -/
theorem IsMZFamily.pos_left {Λ : ℕ → Set ℂ} {A B : ℝ} (h : IsMZFamily Λ A B) : 0 < A :=
  let ⟨n₀, hn₀⟩ := isMZFamily_iff.mp h; (RKHS.isSamplingSet_iff.mp (hn₀ n₀ le_rfl)).1

/-- The lower Marcinkiewicz–Zygmund bound does not exceed the upper bound. -/
theorem IsMZFamily.le_right {Λ : ℕ → Set ℂ} {A B : ℝ} (h : IsMZFamily Λ A B) : A ≤ B :=
  let ⟨n₀, hn₀⟩ := isMZFamily_iff.mp h; (RKHS.isSamplingSet_iff.mp (hn₀ n₀ le_rfl)).2.1

/-- Monotonicity of `IsMZFamily` under widening the positive frame constants `[A, B]`. -/
theorem IsMZFamily.mono_bounds {Λ : ℕ → Set ℂ} {A A' B B' : ℝ} (h : IsMZFamily Λ A B)
    (hA' : 0 < A') (hA : A' ≤ A) (hB : B ≤ B') : IsMZFamily Λ A' B' := by
  rcases isMZFamily_iff.mp h with ⟨n₀, hn₀⟩
  refine isMZFamily_iff.mpr ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨_, hAB, hker, hp⟩ := RKHS.isSamplingSet_iff.mp (hn₀ n hn)
  exact RKHS.isSamplingSet_iff.mpr ⟨hA', (hA.trans hAB).trans hB, hker, fun p ↦
    let ⟨hs, hlow, hupp⟩ := hp p
    ⟨hs, (mul_le_mul_of_nonneg_right hA (sq_nonneg _)).trans hlow,
      hupp.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))⟩⟩

private lemma pow_div_factorial_le_of_le {x : ℝ} {k n : ℕ} (hkn : k ≤ n) (hnx : (n : ℝ) ≤ x) :
    x ^ k / (k.factorial : ℝ) ≤ x ^ n / (n.factorial : ℝ) := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hnx
  induction hkn with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep : x ^ m / (m.factorial : ℝ) ≤ x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hmx : ((m + 1 : ℕ) : ℝ) ≤ x := by
        exact_mod_cast le_trans (by exact_mod_cast le_rfl : ((m + 1 : ℕ) : ℝ) ≤ (m + 1 : ℕ)) hnx
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((m + 1 : ℕ) : ℝ),
        mul_div_mul_comm]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ((one_le_div hm1).mpr hmx)
        (div_nonneg (pow_nonneg hx0 m) hmf.le)
    exact (ih (le_trans (by exact_mod_cast Nat.le_succ m) hnx)).trans hstep

private lemma norm_scalarKer_fockPolySubspace_sq_le_mul_pow_div_factorial {n : ℕ} {z : ℂ}
    (hz : (n : ℝ) ≤ Real.pi * ‖z‖ ^ 2) :
    ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) * ((Real.pi * ‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
  rw [norm_scalarKer_fockPolySubspace_sq]
  calc ∑ k ∈ Finset.range (n + 1), (Real.pi * ‖z‖ ^ 2) ^ k / (k.factorial : ℝ)
      ≤ ∑ _k ∈ Finset.range (n + 1), (Real.pi * ‖z‖ ^ 2) ^ n / (n.factorial : ℝ) :=
        Finset.sum_le_sum fun k hk ↦
          pow_div_factorial_le_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hz
    _ = ((n + 1 : ℕ) : ℝ) * ((Real.pi * ‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Automatic finiteness**: every sampling set `S` for `fockPolySubspace n` is automatically
finite. -/
theorem finite_of_isSamplingSet_fockPolySubspace {n : ℕ} {S : Set ℂ} {A B : ℝ}
    (hS : RKHS.IsSamplingSet (fockPolySubspace n) S A B) : S.Finite := by
  obtain ⟨_, _, _, hp⟩ := RKHS.isSamplingSet_iff.mp hS
  let p₀ : fockPolySubspace n := ⟨fockMonomial Real.pi 0,
    fockMonomial_mem_fockPolySubspace (Nat.zero_le n)⟩
  let pₙ : fockPolySubspace n := ⟨fockMonomial Real.pi n, fockMonomial_mem_fockPolySubspace le_rfl⟩
  let g : S → ℝ := fun x ↦
    ‖(p₀ : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2 +
    ‖(pₙ : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2
  have hsum : Summable g := (hp p₀).1.add (hp pₙ).1
  let c : ℝ := min (Real.exp (-(n : ℝ))) (((n + 1 : ℕ) : ℝ)⁻¹)
  have hc : 0 < c := lt_min (Real.exp_pos _) (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
  have hlow : ∀ x : S, c ≤ g x := fun x ↦ by
    have hk_pos : 0 < ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_scalarKer_fockPolySubspace_sq n x)
    rcases le_or_gt (Real.pi * ‖(x : ℂ)‖ ^ 2) (n : ℝ) with hle | hgt
    · have hp₀_val : ‖(p₀ : ℂ → ℂ) x‖ ^ 2 = 1 := by
        rw [← RKHS.coe_coe (fockPolySubspace n)]; simp [p₀, fockMonomial_apply]
      have h1 : Real.exp (-(n : ℝ)) ≤
          ‖(p₀ : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2 := by
        rw [hp₀_val, Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le hk_pos
          ((norm_scalarKer_fockPolySubspace_sq_le_exp n x).trans (Real.exp_le_exp.mpr hle))
      exact (min_le_left _ _).trans
        (le_add_of_le_of_nonneg h1 (div_nonneg (sq_nonneg _) hk_pos.le))
    · have hpₙ_val : ‖(pₙ : ℂ → ℂ) x‖ ^ 2 = (Real.pi * ‖(x : ℂ)‖ ^ 2) ^ n / (n.factorial : ℝ) := by
        rw [← RKHS.coe_coe (fockPolySubspace n)]
        change ‖fockMonomial Real.pi n x‖ ^ 2 = _
        rw [fockMonomial_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity),
          norm_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, div_mul_eq_mul_div]
      have h2 : (((n + 1 : ℕ) : ℝ)⁻¹) ≤
          ‖(pₙ : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2 := by
        rw [hpₙ_val, le_div_iff₀ hk_pos]
        have hmul := mul_le_mul_of_nonneg_left
          (norm_scalarKer_fockPolySubspace_sq_le_mul_pow_div_factorial hgt.le)
          (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (n + 1)))
        rwa [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul] at
          hmul
      exact (min_le_right _ _).trans
        (le_add_of_nonneg_of_le (div_nonneg (sq_nonneg _) hk_pos.le) h2)
  have hfin_sub : ({x : S | c ≤ g x}).Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using
      hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have _ : Finite S :=
    Set.finite_univ_iff.mp (Set.eq_univ_of_forall (s := {x : S | c ≤ g x}) hlow ▸ hfin_sub)
  exact Set.toFinite S

/-- Every Marcinkiewicz–Zygmund family consists of finite subsets for all sufficiently large `n`. -/
theorem IsMZFamily.finite_of_ge {Λ : ℕ → Set ℂ} {A B : ℝ} (h : IsMZFamily Λ A B) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (Λ n).Finite :=
  let ⟨n₀, hn₀⟩ := isMZFamily_iff.mp h
  ⟨n₀, fun n hn ↦ finite_of_isSamplingSet_fockPolySubspace (hn₀ n hn)⟩

private lemma tsum_subtype_eq_sum_toFinset {S : Set ℂ} (hfin : S.Finite) (g : ℂ → ℝ) :
    (∑' x : S, g x) = ∑ x ∈ hfin.toFinset, g x := by
  classical
  let _ : Fintype S := hfin.fintype
  rw [tsum_fintype]
  exact Finset.sum_bij (fun (x : S) _ ↦ (x : ℂ)) (fun x _ ↦ hfin.mem_toFinset.mpr x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun z hz ↦ ⟨⟨z, hfin.mem_toFinset.mp hz⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Finite-sum characterization of `IsMZFamily`: `IsMZFamily Λ A B` holds iff `0 < A ≤ B` and for
all sufficiently large `n`, `Λ n` is finite and satisfies the finite-sum Marcinkiewicz–Zygmund
sampling inequalities on `fockPolySubspace n`. -/
theorem isMZFamily_iff_finset_sum {Λ : ℕ → Set ℂ} {A B : ℝ} :
    IsMZFamily Λ A B ↔
      0 < A ∧ A ≤ B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ hfin : (Λ n).Finite,
        ∀ p : fockPolySubspace n,
          A * ‖p‖ ^ 2 ≤
            (∑ x ∈ hfin.toFinset,
              ‖(p : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2) ∧
          (∑ x ∈ hfin.toFinset,
              ‖(p : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2) ≤
            B * ‖p‖ ^ 2 := by
  constructor
  · intro h
    rcases isMZFamily_iff.mp h with ⟨n₀, hn₀⟩
    refine ⟨h.pos_left, h.le_right, n₀, fun n hn ↦ ?_⟩
    have hfin : (Λ n).Finite := finite_of_isSamplingSet_fockPolySubspace (hn₀ n hn)
    refine ⟨hfin, fun p ↦ ?_⟩
    have hsum := tsum_subtype_eq_sum_toFinset hfin
      (fun z ↦ ‖(p : ℂ → ℂ) z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2)
    obtain ⟨_, hlow, hupp⟩ := (RKHS.isSamplingSet_iff.mp (hn₀ n hn)).2.2.2 p
    exact ⟨hsum ▸ hlow, hsum ▸ hupp⟩
  · rintro ⟨hA, hAB, n₀, hn₀⟩
    refine isMZFamily_iff.mpr ⟨n₀, fun n hn ↦ ?_⟩
    obtain ⟨hfin, hp⟩ := hn₀ n hn
    have _ : Finite (Λ n) := hfin.to_subtype
    refine RKHS.isSamplingSet_iff.mpr
      ⟨hA, hAB, fun x _ ↦ scalarKer_fockPolySubspace_ne_zero n x, fun p ↦ ?_⟩
    have hsum := tsum_subtype_eq_sum_toFinset hfin
      (fun z ↦ ‖(p : ℂ → ℂ) z‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2)
    exact ⟨Summable.of_finite, hsum.symm ▸ (hp p).1, hsum.symm ▸ (hp p).2⟩

/-- **Lower cardinality bound**: any sampling set `S` for `fockPolySubspace n` is finite and
contains at least `dim_ℂ (fockPolySubspace n) = n + 1` points. -/
theorem finrank_le_ncard_of_isSamplingSet_fockPolySubspace {n : ℕ} {S : Set ℂ} {A B : ℝ}
    (hS : RKHS.IsSamplingSet (fockPolySubspace n) S A B) : S.Finite ∧ n + 1 ≤ S.ncard := by
  have hfin : S.Finite := finite_of_isSamplingSet_fockPolySubspace hS
  refine ⟨hfin, ?_⟩
  obtain ⟨hA, _, _, hp⟩ := RKHS.isSamplingSet_iff.mp hS
  let ev : fockPolySubspace n →ₗ[ℂ] (hfin.toFinset → ℂ) :=
    { toFun := fun p x ↦ (p : ℂ → ℂ) x.1
      map_add' := fun p q ↦ funext fun x ↦ by
        change (p + q : fockPolySubspace n) x.1 = p x.1 + q x.1
        rw [RKHS.coe_add, Pi.add_apply]
      map_smul' := fun c p ↦ funext fun x ↦ by
        change (c • p : fockPolySubspace n) x.1 = c * p x.1
        rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul] }
  have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr fun p hp0 ↦ by
    have hzero : ∀ x : S, (p : ℂ → ℂ) x = 0 := fun x ↦
      congrFun hp0 ⟨x.1, hfin.mem_toFinset.mpr x.2⟩
    have hlow := (hp p).2.1
    rw [show (∑' x : S, ‖(p : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2) = 0 by
      simp [hzero]] at hlow
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hlow hA) (sq_nonneg ‖p‖)))
  have hle := LinearMap.finrank_le_finrank_of_injective hev_inj
  rwa [finrank_fockPolySubspace, Module.finrank_pi, Fintype.card_coe,
    ← Set.ncard_eq_toFinset_card S hfin] at hle

/-- Negative witness: the constant empty family is never a Marcinkiewicz–Zygmund family. -/
theorem not_isMZFamily_empty (A B : ℝ) : ¬ IsMZFamily (fun _ ↦ ∅) A B := fun h ↦ by
  rcases isMZFamily_iff.mp h with ⟨n₀, hn₀⟩
  have hcard := (finrank_le_ncard_of_isSamplingSet_fockPolySubspace (hn₀ n₀ le_rfl)).2
  simp at hcard

/-- Negative witness: a constant singleton family is never a Marcinkiewicz–Zygmund family. -/
theorem not_isMZFamily_singleton (z : ℂ) (A B : ℝ) : ¬ IsMZFamily (fun _ ↦ {z}) A B := fun h ↦ by
  rcases isMZFamily_iff.mp h with ⟨n₀, hn₀⟩
  have hcard := (finrank_le_ncard_of_isSamplingSet_fockPolySubspace
    (hn₀ (max n₀ 1) (le_max_left n₀ 1))).2
  rw [Set.ncard_singleton] at hcard; omega

/-! ### 2. Local Sub-Mean-Value and Uniformly Discrete Tail Estimates (`eq:r4`, `eq:r6`) -/

/-- Set-integral identity for `gaussianPlanarMeasure Real.pi` against planar Lebesgue measure. -/
theorem setIntegral_gaussianPlanarMeasure_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℂ} (hs : MeasurableSet s) (f : ℂ → E) :
    (∫ z in s, f z ∂gaussianPlanarMeasure Real.pi) =
      ∫ z in s, Real.exp (-Real.pi * ‖z‖ ^ 2) • f z := by
  rw [gaussianPlanarMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_gaussianPlanarDensity Real.pi) (ae_of_all _ (gaussianPlanarDensity_lt_top Real.pi))
    f hs]
  refine setIntegral_congr_fun hs fun z _ ↦ ?_
  rw [toReal_gaussianPlanarDensity Real.pi_pos.le, div_self Real.pi_pos.ne', one_mul]

/-- Gaussian local sub-mean-value estimate in Gaussian measure form: for entire `f : ℂ → ℂ`,
`z : ℂ`, and `0 < ρ`,
`‖f z‖ ^ 2 * exp (-π * ‖z‖ ^ 2) ≤ (exp (π * ρ ^ 2) / (π * ρ ^ 2)) * ∫_{B(z, ρ)} ‖f‖ ^ 2 dμ_π`. -/
theorem norm_sq_mul_exp_le_setIntegral_ball_gaussianPlanarMeasure_pi {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖f z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2) ≤
      (Real.exp (Real.pi * ρ ^ 2) / (Real.pi * ρ ^ 2)) *
        ∫ ζ in Metric.ball z ρ, ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure Real.pi :=
  norm_sq_mul_exp_le_setIntegral_ball Real.pi_pos hf z hρ

/-- Gaussian local sub-mean-value estimate in planar Lebesgue measure form: for entire `f : ℂ → ℂ`,
`z : ℂ`, and `0 < ρ`,
`‖f z‖ ^ 2 * exp (-π * ‖z‖ ^ 2) ≤ (exp (π * ρ ^ 2) / (π * ρ ^ 2)) *
∫_{B(z, ρ)} ‖f‖ ^ 2 * exp (-π * ‖ζ‖ ^ 2)`. -/
theorem norm_sq_mul_exp_le_setIntegral_ball_pi {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ‖f z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2) ≤
      (Real.exp (Real.pi * ρ ^ 2) / (Real.pi * ρ ^ 2)) *
        ∫ ζ in Metric.ball z ρ, ‖f ζ‖ ^ 2 * Real.exp (-Real.pi * ‖ζ‖ ^ 2) := by
  have h := norm_sq_mul_exp_le_setIntegral_ball_gaussianPlanarMeasure_pi hf z hρ
  rw [setIntegral_gaussianPlanarMeasure_pi measurableSet_ball] at h
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using h

private lemma tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith_of_le_norm {δ : ℝ} {T : Set ℂ}
    (hT : Metric.IsUniformlyDiscreteWith δ T) (f : BargmannFockSpace Real.pi) {R : ℝ}
    (hTR : ∀ x ∈ T, R ≤ ‖x‖) :
    Summable (fun x : T ↦ ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ∧
      (∑' x : T, ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ≤
        (Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)) *
          ∫ z in (Metric.closedBall (0 : ℂ) (R - δ / 2))ᶜ,
            ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi := by
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hT.pos
  let c : ℝ := Real.exp (Real.pi * r ^ 2) / (Real.pi * r ^ 2)
  let I : ℝ := ∫ z in (Metric.closedBall (0 : ℂ) (R - r))ᶜ,
    ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi
  have hfin : ∀ F : Finset T,
      ∑ x ∈ F, ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2) ≤ c * I := fun F ↦ by
    have hdisj : (F : Set T).PairwiseDisjoint (fun x : T ↦ Metric.ball (x : ℂ) r) :=
      fun x _ y _ hxy ↦ Metric.ball_disjoint_ball <| by
        dsimp only [r]; linarith [hT.le_dist x.2 y.2 fun h ↦ hxy (Subtype.ext h)]
    have hsub : (⋃ x ∈ F, Metric.ball (x : ℂ) r) ⊆ (Metric.closedBall (0 : ℂ) (R - r))ᶜ := by
      intro z hz
      obtain ⟨x, _, hzx⟩ := Set.mem_iUnion₂.mp hz
      have hdist : ‖z - (x : ℂ)‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hzx
      have htri : ‖(x : ℂ)‖ ≤ ‖z‖ + ‖z - (x : ℂ)‖ := by
        simpa [sub_sub_cancel] using norm_sub_le z (z - (x : ℂ))
      simp only [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le]
      linarith [hTR x x.2]
    calc ∑ x ∈ F, ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)
        ≤ ∑ x ∈ F, c * ∫ z in Metric.ball (x : ℂ) r,
            ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi :=
          Finset.sum_le_sum fun x _ ↦
            norm_sq_mul_exp_le_setIntegral_ball_gaussianPlanarMeasure_pi f.differentiable x hr
      _ = c * ∑ x ∈ F, ∫ z in Metric.ball (x : ℂ) r,
            ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi := (Finset.mul_sum _ _ _).symm
      _ = c * ∫ z in ⋃ x ∈ F, Metric.ball (x : ℂ) r,
            ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi := by
          rw [integral_biUnion_finset F (fun _ _ ↦ measurableSet_ball) hdisj
            (fun _ _ ↦ f.integrable_norm_sq.integrableOn)]
      _ ≤ c * I := mul_le_mul_of_nonneg_left
            (setIntegral_mono_set f.integrable_norm_sq.integrableOn
              (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset) (by positivity)
  have hs := summable_of_sum_le (fun _ ↦ by positivity) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- **Single uniformly discrete subset tail bound**: for any `δ`-uniformly discrete `T ⊆ (closedBall
0 R)ᶜ` and `f : BargmannFockSpace Real.pi`, the weighted point evaluations on `T` are summable with
sum bounded by `(exp (π * (δ / 2) ^ 2) / (π * (δ / 2) ^ 2)) * ∫_{(closedBall 0 (R - δ / 2))ᶜ}
‖f‖ ^ 2 dμ_π`. -/
theorem tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith {δ : ℝ} {T : Set ℂ}
    (hT : Metric.IsUniformlyDiscreteWith δ T) (f : BargmannFockSpace Real.pi) {R : ℝ}
    (hTR : T ⊆ (Metric.closedBall (0 : ℂ) R)ᶜ) :
    Summable (fun x : T ↦ ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ∧
      (∑' x : T, ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ≤
        (Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)) *
          ∫ z in (Metric.closedBall (0 : ℂ) (R - δ / 2))ᶜ,
            ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi :=
  tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith_of_le_norm hT f fun x hx ↦
    (not_le.mp (by simpa [mem_closedBall_zero_iff] using hTR hx)).le

/-- Tail bound for a single `δ`-uniformly discrete set `S` outside `closedBall 0 R`. -/
theorem tsum_norm_sq_mul_exp_tail_le_of_isUniformlyDiscreteWith {δ : ℝ} {S : Set ℂ}
    (hS : Metric.IsUniformlyDiscreteWith δ S) (f : BargmannFockSpace Real.pi) (R : ℝ) :
    Summable (fun x : ↥(S ∩ (Metric.closedBall (0 : ℂ) R)ᶜ) ↦
        ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ∧
      (∑' x : ↥(S ∩ (Metric.closedBall (0 : ℂ) R)ᶜ),
          ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ≤
        (Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)) *
          ∫ z in (Metric.closedBall (0 : ℂ) (R - δ / 2))ᶜ,
            ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi :=
  tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith (hS.subset Set.inter_subset_left) f
    Set.inter_subset_right

/-- General subset tail bound (non-strict norm threshold): for any subset `T` of a finite union
`⋃ j : Fin K, S j` of `δ`-uniformly discrete sets satisfying `∀ x ∈ T, R ≤ ‖x‖` and any
`f : BargmannFockSpace Real.pi`, the weighted point evaluations over `T` are summable and bounded by
`K * c_{δ/2} * ∫_{(closedBall 0 (R - δ/2))ᶜ} ‖f‖ ^ 2 dμ_π`. -/
theorem tsum_norm_sq_mul_exp_le_of_subset_iUnion_uniformlyDiscrete_of_le_norm {K : ℕ} {δ : ℝ}
    {S : Fin K → Set ℂ} (hS : ∀ j, Metric.IsUniformlyDiscreteWith δ (S j)) {T : Set ℂ}
    (hTS : T ⊆ ⋃ j, S j) (f : BargmannFockSpace Real.pi) {R : ℝ} (hTR : ∀ x ∈ T, R ≤ ‖x‖) :
    Summable (fun x : T ↦ ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ∧
      (∑' x : T, ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ≤
        (K : ℝ) * (Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)) *
          ∫ z in (Metric.closedBall (0 : ℂ) (R - δ / 2))ᶜ,
            ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi := by
  classical
  let g : ℂ → ℝ := fun z ↦ ‖f z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)
  let c : ℝ := Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)
  let I : ℝ := ∫ z in (Metric.closedBall (0 : ℂ) (R - δ / 2))ᶜ,
    ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi
  have hfin : ∀ F : Finset T, ∑ x ∈ F, g x ≤ (K : ℝ) * c * I := fun F ↦ by
    have hcov : ∑ x ∈ F, g x ≤ ∑ j : Fin K, ∑ x ∈ F.filter (fun x : T ↦ (x : ℂ) ∈ S j), g x := by
      have hswap : (∑ j : Fin K, ∑ x ∈ F.filter (fun x : T ↦ (x : ℂ) ∈ S j), g x) =
          ∑ x ∈ F, ∑ j : Fin K, if (x : ℂ) ∈ S j then g x else 0 := by
        simp_rw [Finset.sum_filter]; exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hTS x.2)
      calc g x = (if (x : ℂ) ∈ S j₀ then g x else 0) := by simp [hj₀]
        _ ≤ ∑ j : Fin K, if (x : ℂ) ∈ S j then g x else 0 :=
          Finset.single_le_sum (f := fun j : Fin K ↦ if (x : ℂ) ∈ S j then g x else 0)
            (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j₀)
    have hcomp : ∀ j : Fin K, ∑ x ∈ F.filter (fun x : T ↦ (x : ℂ) ∈ S j), g x ≤ c * I := fun j ↦ by
      have hj := tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith_of_le_norm
        ((hS j).subset (Set.inter_subset_right : T ∩ S j ⊆ S j)) f fun x hx ↦ hTR x hx.1
      let emb : {x : T // x ∈ F.filter (fun x : T ↦ (x : ℂ) ∈ S j)} ↪ ↥(T ∩ S j) :=
        ⟨fun u ↦ ⟨(u.1 : ℂ), u.1.2, (Finset.mem_filter.mp u.2).2⟩,
          fun u v huv ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥(T ∩ S j) → ℂ) huv))⟩
      have heq : (∑ x ∈ F.filter (fun x : T ↦ (x : ℂ) ∈ S j), g x) =
          ∑ y ∈ (F.filter (fun x : T ↦ (x : ℂ) ∈ S j)).attach.map emb, g y := by
        rw [Finset.sum_map, ← Finset.sum_attach]; rfl
      rw [heq]; exact (hj.1.sum_le_tsum _ fun _ _ ↦ by positivity).trans hj.2
    calc ∑ x ∈ F, g x
        ≤ ∑ j : Fin K, ∑ x ∈ F.filter (fun x : T ↦ (x : ℂ) ∈ S j), g x := hcov
      _ ≤ ∑ _j : Fin K, c * I := Finset.sum_le_sum fun j _ ↦ hcomp j
      _ = (K : ℝ) * c * I := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hs := summable_of_sum_le (fun _ ↦ by positivity) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- General subset tail bound on the complement of a closed disk: for any subset `T` of a finite
union `⋃ j : Fin K, S j` of `δ`-uniformly discrete sets satisfying `T ⊆ (closedBall 0 R)ᶜ` and any
`f : BargmannFockSpace Real.pi`, the weighted point evaluations over `T` are summable and bounded by
`K * c_{δ/2} * ∫_{(closedBall 0 (R - δ/2))ᶜ} ‖f‖ ^ 2 dμ_π`. -/
theorem tsum_norm_sq_mul_exp_le_of_subset_iUnion_uniformlyDiscrete {K : ℕ} {δ : ℝ}
    {S : Fin K → Set ℂ} (hS : ∀ j, Metric.IsUniformlyDiscreteWith δ (S j)) {T : Set ℂ}
    (hTS : T ⊆ ⋃ j, S j) (f : BargmannFockSpace Real.pi) {R : ℝ}
    (hTR : T ⊆ (Metric.closedBall (0 : ℂ) R)ᶜ) :
    Summable (fun x : T ↦ ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ∧
      (∑' x : T, ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ≤
        (K : ℝ) * (Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)) *
          ∫ z in (Metric.closedBall (0 : ℂ) (R - δ / 2))ᶜ,
            ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi :=
  tsum_norm_sq_mul_exp_le_of_subset_iUnion_uniformlyDiscrete_of_le_norm hS hTS f fun x hx ↦
    (not_le.mp (by simpa [mem_closedBall_zero_iff] using hTR hx)).le

/-- Relatively separated tail estimate in sharp `R - δ / 2` Gaussian form: for
`Λ = ⋃ j : Fin K, S j` with each `S j` `δ`-uniformly discrete and `f : BargmannFockSpace Real.pi`,
the tail sum over `Λ ∩ (closedBall 0 R)ᶜ` is bounded by
`K * c_{δ/2} * ∫_{(closedBall 0 (R - δ/2))ᶜ} ‖f‖ ^ 2 dμ_π`. -/
theorem tsum_norm_sq_mul_exp_tail_le_of_iUnion_uniformlyDiscrete {K : ℕ} {δ : ℝ}
    {S : Fin K → Set ℂ} {Λ : Set ℂ} (hΛ : Λ = ⋃ j, S j)
    (hS : ∀ j, Metric.IsUniformlyDiscreteWith δ (S j)) (f : BargmannFockSpace Real.pi) (R : ℝ) :
    Summable (fun x : ↥(Λ ∩ (Metric.closedBall (0 : ℂ) R)ᶜ) ↦
        ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ∧
      (∑' x : ↥(Λ ∩ (Metric.closedBall (0 : ℂ) R)ᶜ),
          ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ≤
        (K : ℝ) * (Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)) *
          ∫ z in (Metric.closedBall (0 : ℂ) (R - δ / 2))ᶜ,
            ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi :=
  tsum_norm_sq_mul_exp_le_of_subset_iUnion_uniformlyDiscrete hS
    (hΛ ▸ Set.inter_subset_left) f Set.inter_subset_right

/-- Relatively separated tail estimate in `R - δ` Gaussian form: monotonicity widening from radius
`R - δ / 2` to `R - δ`. -/
theorem tsum_norm_sq_mul_exp_tail_le_of_iUnion_uniformlyDiscrete_sub {K : ℕ} {δ : ℝ}
    {S : Fin K → Set ℂ} {Λ : Set ℂ} (hΛ : Λ = ⋃ j, S j)
    (hS : ∀ j, Metric.IsUniformlyDiscreteWith δ (S j)) (f : BargmannFockSpace Real.pi) (R : ℝ) :
    Summable (fun x : ↥(Λ ∩ (Metric.closedBall (0 : ℂ) R)ᶜ) ↦
        ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ∧
      (∑' x : ↥(Λ ∩ (Metric.closedBall (0 : ℂ) R)ᶜ),
          ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ≤
        (K : ℝ) * (Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)) *
          ∫ z in (Metric.closedBall (0 : ℂ) (R - δ))ᶜ,
            ‖f z‖ ^ 2 ∂gaussianPlanarMeasure Real.pi := by
  obtain ⟨hs, hle⟩ := tsum_norm_sq_mul_exp_tail_le_of_iUnion_uniformlyDiscrete hΛ hS f R
  refine ⟨hs, ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using hle
  · have hδ : 0 < δ := (hS ⟨0, hK⟩).pos
    have hsub := Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (x := (0 : ℂ))
      (by linarith : R - δ ≤ R - δ / 2))
    exact hle.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set
      f.integrable_norm_sq.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset)
      (by positivity))

/-- Relatively separated tail estimate in explicit planar Lebesgue form over
`{z : ℂ | R - δ < ‖z‖}`. -/
theorem tsum_norm_sq_mul_exp_tail_le_setIntegral_mul_exp {K : ℕ} {δ : ℝ}
    {S : Fin K → Set ℂ} {Λ : Set ℂ} (hΛ : Λ = ⋃ j, S j)
    (hS : ∀ j, Metric.IsUniformlyDiscreteWith δ (S j)) (f : BargmannFockSpace Real.pi) (R : ℝ) :
    Summable (fun x : ↥(Λ ∩ (Metric.closedBall (0 : ℂ) R)ᶜ) ↦
        ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ∧
      (∑' x : ↥(Λ ∩ (Metric.closedBall (0 : ℂ) R)ᶜ),
          ‖f x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ≤
        (K : ℝ) * (Real.exp (Real.pi * (δ / 2) ^ 2) / (Real.pi * (δ / 2) ^ 2)) *
          ∫ z in {z : ℂ | R - δ < ‖z‖}, ‖f z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2) := by
  have h := tsum_norm_sq_mul_exp_tail_le_of_iUnion_uniformlyDiscrete_sub hΛ hS f R
  have hset : (Metric.closedBall (0 : ℂ) (R - δ))ᶜ = {z : ℂ | R - δ < ‖z‖} := by ext z; simp
  rw [setIntegral_gaussianPlanarMeasure_pi isClosed_closedBall.measurableSet.compl, hset] at h
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using h

/-! ### 3. Sampling Sets in Fock Space Imply Marcinkiewicz–Zygmund Families (`samptomz`) -/

private lemma norm_sq_div_norm_scalarKer_bargmannFock_pi (f : BargmannFockSpace Real.pi) (z : ℂ) :
    ‖f z‖ ^ 2 / ‖RKHS.scalarKer (BargmannFockSpace Real.pi) z‖ ^ 2 =
      ‖f z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2) := by
  rw [scalarKer_bargmannFockSpace, norm_fockKernel, ← Real.exp_nat_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (Real.pi / 2 * ‖z‖ ^ 2) = Real.pi * ‖z‖ ^ 2 by ring, div_eq_mul_inv,
    ← Real.exp_neg, neg_mul]

private lemma tsum_split_inter_closedBall {Λ : Set ℂ} (r : ℝ) {g : ℂ → ℝ}
    (hg : Summable (fun x : Λ ↦ g x)) :
    (∑' x : Λ, g x) =
      (∑' x : ↥(Λ ∩ Metric.closedBall (0 : ℂ) r), g x) +
      (∑' x : ↥(Λ ∩ (Metric.closedBall (0 : ℂ) r)ᶜ), g x) := by
  classical
  let e : ↥(Λ ∩ Metric.closedBall (0 : ℂ) r) ⊕ ↥(Λ ∩ (Metric.closedBall (0 : ℂ) r)ᶜ) ≃ Λ :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
      invFun := fun x ↦ if hx : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) r then
        Sum.inl ⟨x.1, x.2, hx⟩ else Sum.inr ⟨x.1, x.2, hx⟩
      left_inv := fun u ↦ by
        cases u with
        | inl x => simp [x.2.2]
        | inr x => simp [show (x : ℂ) ∉ Metric.closedBall (0 : ℂ) r from x.2.2]
      right_inv := fun x ↦ by
        by_cases hx : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) r <;> simp [hx] }
  rw [← e.tsum_eq (fun x : Λ ↦ g x),
    (hg.comp_injective (e.injective.comp Sum.inl_injective)).tsum_sum
      (hg.comp_injective (e.injective.comp Sum.inr_injective))]
  rfl

private lemma pi_sub_half_sq_ge {n : ℕ} {τ τ₁ r : ℝ} (hτ₁ : 0 < τ₁)
    (hτ : τ₁ + 2 * Real.sqrt Real.pi ≤ τ) (hr0 : 0 ≤ r)
    (hr_eq : Real.pi * r ^ 2 = n + Real.sqrt n * τ) (hn_sqrt : τ / 2 ≤ Real.sqrt n) :
    (n : ℝ) + Real.sqrt n * τ₁ ≤ Real.pi * (r - 1 / 2) ^ 2 := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have hlin : Real.sqrt Real.pi * r ≤ Real.sqrt n + τ / 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, hr_eq]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), sq_nonneg τ]
  have hpi_r : Real.pi * r = Real.sqrt Real.pi * (Real.sqrt Real.pi * r) := by
    rw [← mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
  have hmul := mul_le_mul_of_nonneg_left hlin (Real.sqrt_nonneg Real.pi)
  have h1 : Real.pi * (r - 1 / 2) ^ 2 = Real.pi * r ^ 2 - Real.pi * r + Real.pi / 4 := by ring
  rw [h1, hr_eq, hpi_r]
  nlinarith [Real.pi_pos, Real.sqrt_nonneg (n : ℝ),
    mul_nonneg (Real.sqrt_nonneg Real.pi) (sub_nonneg.mpr hn_sqrt)]

/-- **Fock-kernel-weighted polynomial sampling from Fock sampling**: if `Λ` is an `(A, B)`-sampling
set for `BargmannFockSpace Real.pi`, then for all sufficiently large `τ > 0` and radii `ρ n`
eventually satisfying `0 ≤ ρ n` and `π * ρ n ^ 2 = n + √n * τ`, the finite sections
`Λ ∩ closedBall 0 (ρ n)` satisfy `(A / 2) * ‖p‖ ^ 2 ≤ ∑' x, ‖p x‖ ^ 2 * exp (-π * ‖x‖ ^ 2) ≤
B * ‖p‖ ^ 2` for every `p : fockPolySubspace n` and all sufficiently large `n`. -/
theorem exists_tau_weighted_fock_sampling_fockPolySubspace_of_isSamplingSet
    {Λ : Set ℂ} {A B : ℝ} (hΛ : RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B) :
    ∃ τ₀ > 0, ∀ τ ≥ τ₀, ∀ ρ : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 ≤ ρ n ∧ Real.pi * ρ n ^ 2 = n + Real.sqrt n * τ) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)).Finite ∧
        ∀ p : fockPolySubspace n,
          (A / 2) * ‖p‖ ^ 2 ≤
            (∑' x : ↥(Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)),
              ‖(p : ℂ → ℂ) x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ∧
          (∑' x : ↥(Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)),
              ‖(p : ℂ → ℂ) x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ≤
            B * ‖p‖ ^ 2 := by
  obtain ⟨hA, _, _, hΛ_samp⟩ := RKHS.isSamplingSet_iff.mp hΛ
  have hB_cnt : HasBoundedDiskCounts Λ := hasBoundedDiskCounts_of_isSamplingSet_bargmannFock hΛ
  obtain ⟨K, hK⟩ := hB_cnt.forall_radius zero_lt_one
  obtain ⟨S, _, hΛ_union, hS_sep⟩ := exists_disjoint_iUnion_of_ncard_closedBall_le zero_lt_one hK
  have hS_ud : ∀ j : Fin K, Metric.IsUniformlyDiscreteWith 1 (S j) := fun j ↦
    ⟨zero_lt_one, fun x hx y hy hxy ↦ (hS_sep j hx hy hxy).le⟩
  let C : ℝ := (K : ℝ) * (Real.exp (Real.pi * (1 / 2 : ℝ) ^ 2) / (Real.pi * (1 / 2 : ℝ) ^ 2))
  let C' : ℝ := max C 1
  have hC_nn : 0 ≤ C := by positivity
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨τ₁, hτ₁, n₁, hn₁⟩ :=
    exists_tau_upperIncompleteGamma_div_factorial_lt (show 0 < (A / 2) / C' by positivity)
  refine ⟨τ₁ + 2 * Real.sqrt Real.pi, by positivity, fun τ hτ ρ hρ ↦ ?_⟩
  obtain ⟨n_ρ, hn_ρ⟩ := Filter.eventually_atTop.mp hρ
  refine ⟨max (max n₁ n_ρ) (max 1 (Nat.ceil ((τ / 2) ^ 2))),
    fun n hn ↦ ⟨hB_cnt.finite_inter_closedBall 0 (ρ n), fun p ↦ ?_⟩⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  obtain ⟨hρ_nn, hρ_eq⟩ := hn_ρ n (by omega)
  have hhalf_le_ρ : 1 / 2 ≤ ρ n := (sq_le_sq₀ (by norm_num) hρ_nn).mp <|
    le_of_mul_le_mul_left (by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith [Real.pi_lt_four, show 0 ≤ Real.sqrt n * τ by positivity]) Real.pi_pos
  have hn_sqrt : τ / 2 ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
  have harg_le := pi_sub_half_sq_ge hτ₁ hτ hρ_nn hρ_eq hn_sqrt
  obtain ⟨hs_full, hlow_full, hupp_full⟩ := hΛ_samp (p : BargmannFockSpace Real.pi)
  have hfun_eq : (fun x : Λ ↦ ‖(p : BargmannFockSpace Real.pi) x‖ ^ 2 /
        ‖RKHS.scalarKer (BargmannFockSpace Real.pi) x‖ ^ 2) =
      fun x : Λ ↦ ‖(p : ℂ → ℂ) x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2) := funext fun x ↦ by
    rw [norm_sq_div_norm_scalarKer_bargmannFock_pi, RKHS.coe_coe]
  rw [hfun_eq] at hs_full hlow_full hupp_full
  rw [Submodule.norm_coe] at hlow_full hupp_full
  have hsplit := tsum_split_inter_closedBall (ρ n)
    (g := fun z ↦ ‖(p : ℂ → ℂ) z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)) hs_full
  have htail_nn : 0 ≤ ∑' x : ↥(Λ ∩ (Metric.closedBall (0 : ℂ) (ρ n))ᶜ),
      ‖(p : ℂ → ℂ) x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2) :=
    tsum_nonneg fun _ ↦ by positivity
  have htail_le : (∑' x : ↥(Λ ∩ (Metric.closedBall (0 : ℂ) (ρ n))ᶜ),
        ‖(p : ℂ → ℂ) x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) ≤ (A / 2) * ‖p‖ ^ 2 := by
    have h1 := (tsum_norm_sq_mul_exp_tail_le_of_iUnion_uniformlyDiscrete hΛ_union hS_ud
      (p : BargmannFockSpace Real.pi) (ρ n)).2
    simp only [RKHS.coe_coe] at h1
    have hq_le : Real.regularizedUpperGamma (n + 1 : ℕ) (Real.pi * (ρ n - 1 / 2) ^ 2) ≤
        (A / 2) / C' :=
      (Real.antitone_regularizedUpperGamma ((n + 1 : ℕ) : ℝ) harg_le).trans <| by
        rw [regularizedUpperGamma_nat_succ_eq_div]; exact (hn₁ n (by omega)).le
    have h5 : C * Real.regularizedUpperGamma (n + 1 : ℕ) (Real.pi * (ρ n - 1 / 2) ^ 2) ≤ A / 2 :=
      (mul_le_mul_of_nonneg_left hq_le hC_nn).trans
        ((mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)).trans_eq
          (mul_div_cancel₀ (A / 2) hC'_pos.ne'))
    have h2 := setIntegral_compl_closedBall_norm_sq_le_regularizedUpperGamma n p
      (sub_nonneg.mpr hhalf_le_ρ)
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hC_nn)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _))
  exact ⟨by linarith, by linarith⟩

/-- Truncation of a Fock sampling set to a Marcinkiewicz–Zygmund family: if `Λ` is an
`(A, B)`-sampling set for `BargmannFockSpace Real.pi`, then there exists `τ₀ > 0` such that for
every `τ ≥ τ₀` and every sequence `ρ : ℕ → ℝ` eventually satisfying `0 ≤ ρ n` and
`π * ρ n ^ 2 = n + √n * τ`, the sections `Λ ∩ closedBall 0 (ρ n)` form a Marcinkiewicz–Zygmund
family for `fockPolySubspace n` with bounds `A / 2` and `4 * (erfc (τ / √2))⁻¹ * B`. -/
theorem exists_tau_isMZFamily_of_isSamplingSet
    {Λ : Set ℂ} {A B : ℝ} (hΛ : RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B) :
    ∃ τ₀ > 0, ∀ τ ≥ τ₀, ∀ ρ : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 ≤ ρ n ∧ Real.pi * ρ n ^ 2 = n + Real.sqrt n * τ) →
      IsMZFamily (fun n ↦ Λ ∩ Metric.closedBall (0 : ℂ) (ρ n))
        (A / 2) (4 * (TauCeti.Real.erfc (τ / Real.sqrt 2))⁻¹ * B) := by
  obtain ⟨hA, hAB, _, _⟩ := RKHS.isSamplingSet_iff.mp hΛ
  obtain ⟨τ₀, hτ₀, hmain⟩ :=
    exists_tau_weighted_fock_sampling_fockPolySubspace_of_isSamplingSet hΛ
  refine ⟨τ₀, hτ₀, fun τ hτ ρ hρ ↦ ?_⟩
  obtain ⟨n_ρ, hn_ρ⟩ := Filter.eventually_atTop.mp hρ
  obtain ⟨n₁, hn₁⟩ := hmain τ hτ ρ hρ
  have herfc_pos : 0 < TauCeti.Real.erfc (τ / Real.sqrt 2) := TauCeti.Real.erfc_pos _
  have hinv_ge_one : 1 ≤ 4 * (TauCeti.Real.erfc (τ / Real.sqrt 2))⁻¹ := by
    have hq := quarter_erfc_le_upperIncompleteGamma_div_factorial 0 τ
    rw [← regularizedUpperGamma_nat_succ_eq_div] at hq
    rw [show 4 * (TauCeti.Real.erfc (τ / Real.sqrt 2))⁻¹ =
      ((1 / 4 : ℝ) * TauCeti.Real.erfc (τ / Real.sqrt 2))⁻¹ by field_simp [herfc_pos.ne']]
    exact (one_le_inv₀ (by positivity)).mpr
      (hq.trans (Real.regularizedUpperGamma_le_one ((0 + 1 : ℕ) : ℝ) _))
  refine isMZFamily_iff.mpr ⟨max n_ρ n₁, fun n hn ↦ ?_⟩
  obtain ⟨_, hρ_eq⟩ := hn_ρ n (le_trans (le_max_left _ _) hn)
  obtain ⟨hfin, hweight⟩ := hn₁ n (le_trans (le_max_right _ _) hn)
  have _ : Finite ↥(Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)) := hfin.to_subtype
  refine RKHS.isSamplingSet_iff.mpr ⟨by positivity, by nlinarith,
    fun x _ ↦ scalarKer_fockPolySubspace_ne_zero n x, fun p ↦ ?_⟩
  obtain ⟨hw_low, hw_upp⟩ := hweight p
  have hlow_pt : ∀ x : ↥(Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)),
      ‖(p : ℂ → ℂ) x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2) ≤
        ‖(p : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2 := fun x ↦ by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (lt_of_lt_of_le zero_lt_one (one_le_norm_scalarKer_fockPolySubspace_sq n x))
      (norm_scalarKer_fockPolySubspace_sq_le_exp n x)
  have hupp_pt : ∀ x : ↥(Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)),
      ‖(p : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2 ≤
        (4 * (TauCeti.Real.erfc (τ / Real.sqrt 2))⁻¹) *
          (‖(p : ℂ → ℂ) x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) := fun x ↦ by
    have hpi_le : Real.pi * ‖(x : ℂ)‖ ^ 2 ≤ n + Real.sqrt n * τ := by
      rw [← hρ_eq]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (by simpa [mem_closedBall_zero_iff] using x.2.2) 2)
        Real.pi_pos.le
    refine (div_le_div_of_nonneg_left (sq_nonneg ‖(p : ℂ → ℂ) x‖) (by positivity)
      (quarter_erfc_mul_exp_le_norm_scalarKer_fockPolySubspace_sq n x hpi_le)).trans_eq ?_
    rw [neg_mul, Real.exp_neg]
    field_simp [herfc_pos.ne', (Real.exp_pos (Real.pi * ‖(x : ℂ)‖ ^ 2)).ne']
  refine ⟨Summable.of_finite,
    hw_low.trans (Summable.tsum_le_tsum hlow_pt Summable.of_finite Summable.of_finite), ?_⟩
  calc (∑' x : ↥(Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)),
          ‖(p : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace n) x‖ ^ 2)
      ≤ ∑' x : ↥(Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)),
          (4 * (TauCeti.Real.erfc (τ / Real.sqrt 2))⁻¹) *
            (‖(p : ℂ → ℂ) x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2)) :=
        Summable.tsum_le_tsum hupp_pt Summable.of_finite Summable.of_finite
    _ = (4 * (TauCeti.Real.erfc (τ / Real.sqrt 2))⁻¹) *
          ∑' x : ↥(Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)),
            ‖(p : ℂ → ℂ) x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2) := tsum_mul_left
    _ ≤ (4 * (TauCeti.Real.erfc (τ / Real.sqrt 2))⁻¹ * B) * ‖p‖ ^ 2 := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hw_upp (by positivity)

/-- Canonical-radius specialization of `exists_tau_isMZFamily_of_isSamplingSet` with
`ρ n = √((n + √n * τ) / π)`. -/
theorem exists_tau_isMZFamily_sqrt_of_isSamplingSet
    {Λ : Set ℂ} {A B : ℝ} (hΛ : RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B) :
    ∃ τ₀ > 0, ∀ τ ≥ τ₀,
      IsMZFamily
        (fun n ↦ Λ ∩ Metric.closedBall (0 : ℂ) (Real.sqrt ((n + Real.sqrt n * τ) / Real.pi)))
        (A / 2) (4 * (TauCeti.Real.erfc (τ / Real.sqrt 2))⁻¹ * B) := by
  obtain ⟨τ₀, hτ₀, hmain⟩ := exists_tau_isMZFamily_of_isSamplingSet hΛ
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ hmain τ hτ _ (Eventually.of_forall fun n ↦ ?_)⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτ₀ hτ
  exact ⟨Real.sqrt_nonneg _,
    by rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ Real.pi_pos.ne']⟩

/-! ### 4. Near-Optimal Cardinality (`mzsampcount`) and Positive Witness -/

/-- For every `ε > 0`, there exists a Marcinkiewicz–Zygmund family `Λ : ℕ → Set ℂ` for
`fockPolySubspace n` whose layers are all finite and satisfy `(Λ n).ncard ≤ (1 + ε) * (n + 1)`
for every `n : ℕ`. -/
theorem exists_isMZFamily_ncard_le {ε : ℝ} (hε : 0 < ε) :
    ∃ (Λ : ℕ → Set ℂ) (A B : ℝ), IsMZFamily Λ A B ∧
      ∀ n : ℕ, (Λ n).Finite ∧ ((Λ n).ncard : ℝ) ≤ (1 + ε) * ((n : ℝ) + 1) := by
  let μ : ℝ := ε / 4
  let δ : ℝ := (ε / 2) / (1 + ε / 2)
  have hμ : 0 < μ := by positivity
  have hδ : 0 < δ := by positivity
  have hprod : (1 + 2 * μ) * (1 + δ) = 1 + ε := by
    dsimp only [μ, δ]; have hden : (0 : ℝ) < 1 + ε / 2 := by positivity
    field_simp [hden.ne']; ring
  let a : ℂ := ((Real.sqrt (1 + μ))⁻¹ : ℝ)
  have h1μ : 0 < 1 + μ := by positivity
  have ha_ne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr h1μ).ne')
  have ha_sq : ‖a‖ ^ 2 = (1 + μ)⁻¹ := by
    dsimp only [a]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt h1μ.le]
  let L : Set ℂ := (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ)
  obtain ⟨A, B, hL_samp⟩ := exists_isSamplingSet_bargmannFock_span_int_I_mul ha_ne <| by
    rw [div_self Real.pi_pos.ne', ha_sq]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hL_bdd : HasBoundedDiskCounts L := hasBoundedDiskCounts_span_int_I_mul ha_ne
  have hlimsup_lt : limsup (fun r : ℝ ↦ (maxDiskCount L r : ℝ) / (Real.pi * r ^ 2)) atTop <
      1 + 2 * μ := by
    rw [← upperBeurlingDensity_def, upperBeurlingDensity_span_int_I_mul ha_ne, inv_pow, ha_sq,
      inv_inv]
    linarith
  obtain ⟨τ, hτ_pos, hτ_mz⟩ := exists_tau_isMZFamily_sqrt_of_isSamplingSet hL_samp
  let ρ : ℕ → ℝ := fun n ↦ Real.sqrt ((n + Real.sqrt n * τ) / Real.pi)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt hlimsup_lt hL_bdd.isBoundedUnder_le_maxDiskCount_ratio)
  let R₁ : ℝ := max R₀ 1
  let n₀ : ℕ := max 1 (max (Nat.ceil (Real.pi * R₁ ^ 2)) (Nat.ceil ((τ / δ) ^ 2)))
  let Λ : ℕ → Set ℂ := fun n ↦ if n < n₀ then ∅ else L ∩ Metric.closedBall (0 : ℂ) (ρ n)
  refine ⟨Λ, A / 2, 4 * (TauCeti.Real.erfc (τ / Real.sqrt 2))⁻¹ * B, ?_, fun n ↦ ?_⟩
  · obtain ⟨n₁, hn₁⟩ := isMZFamily_iff.mp (hτ_mz τ le_rfl)
    refine isMZFamily_iff.mpr ⟨max n₀ n₁, fun n hn ↦ ?_⟩
    have hnot : ¬ n < n₀ := Nat.not_lt.mpr (le_trans (le_max_left _ _) hn)
    have hΛ_eq : Λ n = L ∩ Metric.closedBall (0 : ℂ) (ρ n) := by simp only [Λ, ite_eq_right hnot]
    rw [hΛ_eq]
    exact hn₁ n (le_trans (le_max_right _ _) hn)
  · by_cases hlt : n < n₀
    · simp only [Λ, ite_eq_left hlt, Set.finite_empty, Set.ncard_empty, Nat.cast_zero, true_and]
      positivity
    · have hn : n₀ ≤ n := Nat.not_lt.mp hlt
      simp only [Λ, ite_eq_right hlt]
      refine ⟨hL_bdd.finite_inter_closedBall 0 (ρ n), ?_⟩
      have hρ_pos : 0 < ρ n := Real.sqrt_pos.mpr <| by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      have hpi_ρ : Real.pi * ρ n ^ 2 = n + Real.sqrt n * τ := by
        dsimp only [ρ]; rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ Real.pi_pos.ne']
      have hR₀_le : R₀ ≤ ρ n := (le_max_left R₀ 1).trans <|
        (sq_le_sq₀ (le_trans zero_le_one (le_max_right R₀ 1)) hρ_pos.le).mp <|
          le_of_mul_le_mul_left (by
            have h1 : Real.pi * R₁ ^ 2 ≤ (n : ℝ) :=
              (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
            rw [hpi_ρ]; linarith [show 0 ≤ Real.sqrt n * τ by positivity]) Real.pi_pos
      have hmax_lt : (maxDiskCount L (ρ n) : ℝ) < (1 + 2 * μ) * (Real.pi * ρ n ^ 2) :=
        (div_lt_iff₀ (by positivity)).mp (hR₀ (ρ n) hR₀_le)
      have hτ_le : τ ≤ Real.sqrt n * δ := (div_le_iff₀ hδ).mp <|
        Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
      have hstep : (n : ℝ) + Real.sqrt n * τ ≤ (1 + δ) * ((n : ℝ) + 1) := by
        have hmul : Real.sqrt n * τ ≤ δ * (n : ℝ) := by
          calc Real.sqrt n * τ ≤ Real.sqrt n * (Real.sqrt n * δ) :=
                mul_le_mul_of_nonneg_left hτ_le (Real.sqrt_nonneg _)
            _ = δ * (n : ℝ) := by rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n), mul_comm]
        nlinarith [show 0 < 1 + δ by positivity]
      calc ((L ∩ Metric.closedBall (0 : ℂ) (ρ n)).ncard : ℝ)
          ≤ (maxDiskCount L (ρ n) : ℝ) := Nat.cast_le.mpr (ncard_le_maxDiskCount hL_bdd hρ_pos 0)
        _ ≤ (1 + 2 * μ) * ((n : ℝ) + Real.sqrt n * τ) := by rw [← hpi_ρ]; exact hmax_lt.le
        _ ≤ (1 + ε) * ((n : ℝ) + 1) := by
            rw [← hprod, mul_assoc]; exact mul_le_mul_of_nonneg_left hstep (by positivity)

/-- Positive witness: Marcinkiewicz–Zygmund families exist for `fockPolySubspace n`. -/
theorem exists_isMZFamily : ∃ (Λ : ℕ → Set ℂ) (A B : ℝ), IsMZFamily Λ A B :=
  let ⟨Λ, A, B, hMZ, _⟩ := exists_isMZFamily_ncard_le zero_lt_one
  ⟨Λ, A, B, hMZ⟩

end Papers.arxiv_2109_11825

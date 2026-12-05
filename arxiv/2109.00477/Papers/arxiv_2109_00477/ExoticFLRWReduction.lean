module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher L Duston, "Metrics on End-Periodic Manifolds as Models for Dark Matter",
arXiv:2109.00477 (v1), https://arxiv.org/abs/2109.00477.
Original paper copyright (c) 2021 Christopher L Duston, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2109_00477.ExoticFLRW

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exotic FLRW `t > 1` Dimensional Reduction and Barriola–Vilenkin Monopole Deficit

Formalization of the `t > 1` (`n = ⌊t⌋ ≥ 1`) dimensionally reduced metric and spatial monopole
solid-angle deficit from Section 4 (``, L134, L138–144) of `arXiv:2109.00477v1`
under standard Lean axioms:

* **Dimensional-reduction `t > 1` branch**: on each periodic strip `flrwReducedStrip n`
  (`n < t < n + 1`), the temporal contour integral `flrwGtt_contour_eq` vanishes (`n ≠ 0`), leaving
  the smooth degenerate `(0, 2)` tensor field `exoticFLRWReducedBilin` corresponding to
  `a(t)² (½ k^(n/2) dr² + r² dΩ²)`. We prove `exoticFLRWReducedBilin_dim_reduction`: its kernel
  equals the 1-dimensional timelike span `Span{∂_t}` (`finrank = 1`), and its restriction to the
  3-dimensional spatial tangent subbundle `Span{∂_r, ∂_θ, ∂_φ}` (`finrank = 3`) is strictly
  positive definite.
* **Barriola–Vilenkin monopole pullback & solid-angle deficit**: for static `a(t) = a₀ > 0` and
  any `α > 0`, the radial rescaling `flrwMonopoleMap (a₀ * √α)` pulls `monopoleSpatialMetric Δ`
  with `1 - Δ = α⁻¹` back to `a₀² • flrwSpatialMetric α`. At `α = ½ k^(n/2)`, this gives
  `1 - Δ = 2 k^(-n/2)` and total solid-angle deficit `4π Δ = 4π (1 - 2 k^(-n/2))` (see
  `Errata.lean` and `README.md` `## Formalization Notes` for comparison against L144).

## Main declarations

* `Papers.arxiv_2109_00477.flrwReducedStrip`, `Papers.arxiv_2109_00477.exoticFLRWReducedMatrix`,
  `Papers.arxiv_2109_00477.exoticFLRWReducedBilin`
* `Papers.arxiv_2109_00477.flrwTimeKernelSubspace`,
  `Papers.arxiv_2109_00477.flrwSpatialTangentSubspace`
* `Papers.arxiv_2109_00477.ker_exoticFLRWReducedBilin_eq_span`,
  `Papers.arxiv_2109_00477.finrank_ker_exoticFLRWReducedBilin`,
  `Papers.arxiv_2109_00477.exoticFLRWReducedBilin_dim_reduction`
* `Papers.arxiv_2109_00477.flrwMonopoleLinearMap`, `Papers.arxiv_2109_00477.flrwMonopoleMap`,
  `Papers.arxiv_2109_00477.flrwSpatialMetric_monopole_pullback`,
  `Papers.arxiv_2109_00477.flrwMonopole_solidAngle_deficit`

## Source correspondence

Corresponds to Section 4 (``, L134, L138–144) of
`MetricsonEndPeriodicManifolds.tex` (`arXiv:2109.00477v1`).
-/

public section

namespace Papers.arxiv_2109_00477

open Bundle Filter Function LinearMap Manifold Metric Module Set TopologicalSpace
open scoped ContDiff Manifold Real Topology

noncomputable section

/-! ### 1. Dimensional Reduction on the `t > 1` Periodic Strips -/

section DimensionalReduction

/-- Open spherical-coordinate strip `(n, n + 1) × (0, ∞) × (0, π) × ℝ` corresponding to
periodic index `⌊t⌋ = n` (`t > 1` when `n ≥ 1`). -/
@[expose] def flrwReducedStrip (n : ℤ) : Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | x 0 ∈ Ioo (n : ℝ) ((n : ℝ) + 1) ∧ 0 < x 1 ∧ x 2 ∈ Ioo 0 Real.pi}
  is_open' :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioi.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))

@[simp]
theorem mem_flrwReducedStrip_iff (n : ℤ) (x : Fin 4 → ℝ) :
    x ∈ flrwReducedStrip n ↔
      x 0 ∈ Ioo (n : ℝ) ((n : ℝ) + 1) ∧ 0 < x 1 ∧ x 2 ∈ Ioo 0 Real.pi :=
  Iff.rfl

/-- Every strip `flrwReducedStrip n` is nonempty. -/
theorem flrwReducedStrip_nonempty (n : ℤ) :
    (flrwReducedStrip n : Set (Fin 4 → ℝ)).Nonempty :=
  ⟨![(n : ℝ) + 1 / 2, 1, Real.pi / 2, 0], ⟨by norm_num, by norm_num⟩, by norm_num,
    by simp only [Matrix.cons_val]; linarith [Real.pi_pos],
    by simp only [Matrix.cons_val]; linarith [Real.pi_pos]⟩

/-- Every point `x ∈ flrwReducedStrip n` has periodic index `⌊x 0⌋ = n`. -/
theorem floor_eq_of_mem_flrwReducedStrip {n : ℤ} {x : Fin 4 → ℝ} (hx : x ∈ flrwReducedStrip n) :
    ⌊x 0⌋ = n :=
  Int.floor_eq_iff.mpr ⟨le_of_lt hx.1.1, hx.1.2⟩

/-- For `1 ≤ n`, every point `x ∈ flrwReducedStrip n` satisfies `1 < x 0` (`t > 1`). -/
theorem one_lt_coord0_of_mem_flrwReducedStrip {n : ℤ} (hn : 1 ≤ n) {x : Fin 4 → ℝ}
    (hx : x ∈ flrwReducedStrip n) :
    1 < x 0 :=
  lt_of_le_of_lt (by exact_mod_cast hn) hx.1.1

private abbrev redProj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

/-- Degenerate `t > 1` metric matrix field `diag(0, ½ k^(n/2) a(t)², a(t)² r², a(t)² r² sin² θ)`.
-/
@[expose] def exoticFLRWReducedMatrix (n : ℤ) (a : ℝ → ℝ) (k : ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![0, (1 / 2 : ℝ) * k ^ ((n : ℝ) / 2) * (a (x 0)) ^ 2, (a (x 0)) ^ 2 * (x 1) ^ 2,
      (a (x 0)) ^ 2 * (x 1) ^ 2 * (Real.sin (x 2)) ^ 2]

private lemma contDiffOn_exoticFLRWReducedMatrix (n : ℤ) {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo (n : ℝ) ((n : ℝ) + 1))) (k : ℝ) :
    ∀ i j : Fin 4,
      ContDiffOn ℝ ∞ (fun x ↦ exoticFLRWReducedMatrix n a k x i j) (flrwReducedStrip n) := by
  have ha0 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ a (x 0)) (flrwReducedStrip n) :=
    ha.comp (redProj4 0).contDiff.contDiffOn fun _ hx ↦ hx.1
  have hx1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) (flrwReducedStrip n) :=
    (redProj4 1).contDiff.contDiffOn
  have hsin2 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sin (x 2)) (flrwReducedStrip n) :=
    Real.contDiff_sin.contDiffOn.comp (redProj4 2).contDiff.contDiffOn (mapsTo_univ _ _)
  refine contDiffOn_diag_matrix (flrwReducedStrip n) _ fun i ↦ ?_
  fin_cases i
  · exact contDiffOn_const
  · exact contDiffOn_const.mul (ha0.pow 2)
  · exact (ha0.pow 2).mul (hx1.pow 2)
  · exact ((ha0.pow 2).mul (hx1.pow 2)).mul (hsin2.pow 2)

/-- Smooth dimensionally reduced `(0, 2)` tensor field section
`a(t)² (½ k^(n/2) dr² + r² (dθ² + sin² θ dφ²))` on `flrwReducedStrip n`. -/
def exoticFLRWReducedBilin (n : ℤ) (a : ℝ → ℝ)
    (ha : ContDiffOn ℝ ∞ a (Ioo (n : ℝ) ((n : ℝ) + 1))) (k : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ);
      ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ),
      fun x : flrwReducedStrip n ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ⟯ :=
  coordBilin4 (flrwReducedStrip n) (exoticFLRWReducedMatrix n a k)
    (contDiffOn_exoticFLRWReducedMatrix n ha k)

/-- Pointwise evaluation of `exoticFLRWReducedBilin` in `(t, r, θ, φ)` tangent coordinates. -/
theorem exoticFLRWReducedBilin_apply (n : ℤ) (a : ℝ → ℝ)
    (ha : ContDiffOn ℝ ∞ a (Ioo (n : ℝ) ((n : ℝ) + 1))) (k : ℝ)
    (x : flrwReducedStrip n) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    exoticFLRWReducedBilin n a ha k x u v =
      let u' : Fin 4 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x u
      let v' : Fin 4 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v
      (1 / 2 : ℝ) * k ^ ((n : ℝ) / 2) * (a (x.1 0)) ^ 2 * u' 1 * v' 1 +
        (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * u' 2 * v' 2 +
        (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2 * u' 3 * v' 3 := by
  rw [exoticFLRWReducedBilin, coordBilin4_apply]
  simp [exoticFLRWReducedMatrix, Fin.sum_univ_four, Matrix.diagonal_apply]
  ring

/-- 1-dimensional timelike tangent line `Span{∂_t}` annihilated on `flrwReducedStrip n`. -/
def flrwTimeKernelSubspace (n : ℤ) (x : flrwReducedStrip n) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  Submodule.span ℝ {coordFrameVec (flrwReducedStrip n) x 0}

/-- 3-dimensional spatial tangent subspace `Span{∂_r, ∂_θ, ∂_φ}` on `flrwReducedStrip n`. -/
def flrwSpatialTangentSubspace (n : ℤ) (x : flrwReducedStrip n) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  Submodule.span ℝ
    {coordFrameVec (flrwReducedStrip n) x 1,
     coordFrameVec (flrwReducedStrip n) x 2,
     coordFrameVec (flrwReducedStrip n) x 3}

/-- Exact identification of the kernel of `exoticFLRWReducedBilin` with `Span{∂_t}`. -/
theorem ker_exoticFLRWReducedBilin_eq_span (n : ℤ) (a : ℝ → ℝ)
    (ha : ContDiffOn ℝ ∞ a (Ioo (n : ℝ) ((n : ℝ) + 1)))
    (ha_pos : ∀ t ∈ Ioo (n : ℝ) ((n : ℝ) + 1), 0 < a t)
    {k : ℝ} (hk : 0 < k) (x : flrwReducedStrip n) :
    LinearMap.ker (exoticFLRWReducedBilin n a ha k x).toBilinForm =
      flrwTimeKernelSubspace n x := by
  let b := coordBasis (flrwReducedStrip n) x
  have ha0_pos : 0 < a (x.1 0) := ha_pos (x.1 0) x.2.1
  have hr_pos : 0 < x.1 1 := x.2.2.1
  have hsin_pos : 0 < Real.sin (x.1 2) := Real.sin_pos_of_pos_of_lt_pi x.2.2.2.1 x.2.2.2.2
  have hkn_pos : 0 < k ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hk _
  have heval (i j : Fin 4) :
      exoticFLRWReducedBilin n a ha k x (b i) (b j) =
        exoticFLRWReducedMatrix n a k x.1 i j := by
    dsimp only [b]
    rw [coordBasis_apply, coordBasis_apply, exoticFLRWReducedBilin, coordBilin4_coordFrameVec]
  ext u
  rw [LinearMap.mem_ker]
  constructor
  · intro hu
    have hu_sum : u = ∑ i : Fin 4, (b.repr u i) • b i := (b.sum_repr u).symm
    have hcoeff (q : Fin 4) :
        exoticFLRWReducedBilin n a ha k x u (b q) =
          (b.repr u q) * exoticFLRWReducedMatrix n a k x.1 q q := by
      conv_lhs => rw [hu_sum]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, heval, exoticFLRWReducedMatrix]
      fin_cases q <;> simp [Matrix.diagonal_apply]
    have hu1 : b.repr u 1 = 0 := by
      have h0 := LinearMap.congr_fun hu (b 1)
      change (exoticFLRWReducedBilin n a ha k x u) (b 1) = 0 at h0
      rw [hcoeff 1] at h0
      have hnz : (1 / 2 : ℝ) * k ^ ((n : ℝ) / 2) * (a (x.1 0)) ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp (by simpa [exoticFLRWReducedMatrix] using h0)).resolve_right hnz
    have hu2 : b.repr u 2 = 0 := by
      have h0 := LinearMap.congr_fun hu (b 2)
      change (exoticFLRWReducedBilin n a ha k x u) (b 2) = 0 at h0
      rw [hcoeff 2] at h0
      have hnz : (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp (by simpa [exoticFLRWReducedMatrix] using h0)).resolve_right hnz
    have hu3 : b.repr u 3 = 0 := by
      have h0 := LinearMap.congr_fun hu (b 3)
      change (exoticFLRWReducedBilin n a ha k x u) (b 3) = 0 at h0
      rw [hcoeff 3] at h0
      have hnz : (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp (by simpa [exoticFLRWReducedMatrix] using h0)).resolve_right hnz
    rw [hu_sum, Fin.sum_univ_four, hu1, hu2, hu3]
    simp only [zero_smul, add_zero]
    dsimp only [b]; rw [coordBasis_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro hu
    ext v
    change exoticFLRWReducedBilin n a ha k x u v = 0
    have hmem : ∀ w ∈ ({coordFrameVec (flrwReducedStrip n) x 0} :
        Set (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)),
        exoticFLRWReducedBilin n a ha k x w v = 0 := by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw, exoticFLRWReducedBilin, coordBilin4_apply,
        tangentSpaceOpenEquiv_coordFrameVec]
      simp [exoticFLRWReducedMatrix, Fin.sum_univ_four, Pi.single_apply]
    exact Submodule.span_induction hmem (by simp)
      (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
      (fun _ _ _ h1 ↦ by simp [h1]) hu

/-- The kernel of `exoticFLRWReducedBilin` has dimension `1` (`∂_t` decouples cleanly). -/
theorem finrank_ker_exoticFLRWReducedBilin (n : ℤ) (a : ℝ → ℝ)
    (ha : ContDiffOn ℝ ∞ a (Ioo (n : ℝ) ((n : ℝ) + 1)))
    (ha_pos : ∀ t ∈ Ioo (n : ℝ) ((n : ℝ) + 1), 0 < a t)
    {k : ℝ} (hk : 0 < k) (x : flrwReducedStrip n) :
    Module.finrank ℝ (LinearMap.ker (exoticFLRWReducedBilin n a ha k x).toBilinForm) = 1 := by
  rw [ker_exoticFLRWReducedBilin_eq_span n a ha ha_pos hk x, flrwTimeKernelSubspace,
    finrank_span_singleton]
  have h0 : coordFrameVec (flrwReducedStrip n) x 0 = coordBasis (flrwReducedStrip n) x 0 :=
    (coordBasis_apply (flrwReducedStrip n) x 0).symm
  rw [h0]
  exact (coordBasis (flrwReducedStrip n) x).ne_zero 0

/-- **`4 → 3` dimensional reduction** on `flrwReducedStrip n` (`t > 1` when `n ≥ 1`):
`flrwGtt_contour_eq` vanishes (`n ≠ 0`), `ker(exoticFLRWReducedBilin) = Span{∂_t}` has dimension
`1`, and `exoticFLRWReducedBilin` restricts to a strictly positive-definite (3D Riemannian)
inner product on `Span{∂_r, ∂_θ, ∂_φ}` (`finrank = 3`). -/
theorem exoticFLRWReducedBilin_dim_reduction {n : ℤ} (hn : 1 ≤ n) (a : ℝ → ℝ)
    (ha : ContDiffOn ℝ ∞ a (Ioo (n : ℝ) ((n : ℝ) + 1)))
    (ha_pos : ∀ t ∈ Ioo (n : ℝ) ((n : ℝ) + 1), 0 < a t)
    {k : ℝ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) (x : flrwReducedStrip n) :
    1 < x.1 0 ∧
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C(0, s), (-1 : ℂ) * z ^ (-n - 1)) = 0 ∧
      Module.finrank ℝ (LinearMap.ker (exoticFLRWReducedBilin n a ha k x).toBilinForm) = 1 ∧
      Module.finrank ℝ (flrwSpatialTangentSubspace n x) = 3 ∧
      ∀ v ∈ flrwSpatialTangentSubspace n x, v ≠ 0 →
        0 < exoticFLRWReducedBilin n a ha k x v v := by
  have hgt1 : 1 < x.1 0 := one_lt_coord0_of_mem_flrwReducedStrip hn x.2
  have hn0 : n ≠ 0 := by omega
  have hgtt : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ z in C(0, s), (-1 : ℂ) * z ^ (-n - 1)) = 0 := by
    rw [flrwGtt_contour_eq hs n, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
  have hker := finrank_ker_exoticFLRWReducedBilin n a ha ha_pos hk x
  let b := coordBasis (flrwReducedStrip n) x
  let idx : Fin 3 → Fin 4 := ![1, 2, 3]
  have hli : LinearIndependent ℝ (b ∘ idx) := b.linearIndependent.comp idx (by decide)
  have hrange : Set.range (b ∘ idx) =
      {coordFrameVec (flrwReducedStrip n) x 1,
       coordFrameVec (flrwReducedStrip n) x 2,
       coordFrameVec (flrwReducedStrip n) x 3} := by
    ext v
    simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, rfl⟩
      fin_cases q <;> simp [idx, b, coordBasis_apply]
    · intro hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨0, by simp [idx, b]⟩
      · exact ⟨1, by simp [idx, b]⟩
      · exact ⟨2, by simp [idx, b]⟩
  have hdim3 : Module.finrank ℝ (flrwSpatialTangentSubspace n x) = 3 := by
    unfold flrwSpatialTangentSubspace
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hgt1, hgtt, hker, hdim3, fun v hv hvnz ↦ ?_⟩
  have ha0_pos : 0 < a (x.1 0) := ha_pos (x.1 0) x.2.1
  have hr_pos : 0 < x.1 1 := x.2.2.1
  have hsin_pos : 0 < Real.sin (x.1 2) := Real.sin_pos_of_pos_of_lt_pi x.2.2.2.1 x.2.2.2.2
  have hkn_pos : 0 < k ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hk _
  have hv0 : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v :
      Fin 4 → ℝ) 0 = 0 := by
    have hmem : ∀ w ∈ ({coordFrameVec (flrwReducedStrip n) x 1,
        coordFrameVec (flrwReducedStrip n) x 2,
        coordFrameVec (flrwReducedStrip n) x 3} : Set (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)),
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w :
          Fin 4 → ℝ) 0 = 0 := by
      intro w hw
      rcases hw with rfl | rfl | rfl <;>
        rw [tangentSpaceOpenEquiv_coordFrameVec] <;> simp
    refine Submodule.span_induction hmem (by rw [map_zero]; rfl) ?_ ?_ hv
    · intro w₁ w₂ _ _ h1 h2
      rw [map_add]
      change (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w₁ :
          Fin 4 → ℝ) 0 +
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w₂ : Fin 4 → ℝ) 0 = 0
      rw [h1, h2, add_zero]
    · intro r w _ h1
      rw [map_smul]
      change r * (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w :
        Fin 4 → ℝ) 0 = 0
      rw [h1, mul_zero]
  set v' : Fin 4 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v
  have hv'_nz : v' ≠ 0 :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).map_ne_zero_iff.mpr hvnz
  have hnot : ¬ (v' 1 = 0 ∧ v' 2 = 0 ∧ v' 3 = 0) := fun h ↦ hv'_nz (by
    ext i; fin_cases i; exacts [hv0, h.1, h.2.1, h.2.2])
  rw [exoticFLRWReducedBilin_apply]
  dsimp only
  have hc1 : 0 < (1 / 2 : ℝ) * k ^ ((n : ℝ) / 2) * (a (x.1 0)) ^ 2 := by positivity
  have hc2 : 0 < (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 := by positivity
  have hc3 : 0 < (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2 := by positivity
  have ht1 : 0 ≤ (1 / 2 : ℝ) * k ^ ((n : ℝ) / 2) * (a (x.1 0)) ^ 2 * v' 1 * v' 1 := by
    rw [mul_assoc]; exact mul_nonneg hc1.le (mul_self_nonneg _)
  have ht2 : 0 ≤ (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * v' 2 * v' 2 := by
    rw [mul_assoc]; exact mul_nonneg hc2.le (mul_self_nonneg _)
  have ht3 : 0 ≤ (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2 * v' 3 * v' 3 := by
    rw [mul_assoc]; exact mul_nonneg hc3.le (mul_self_nonneg _)
  rcases ne_or_eq (v' 1) 0 with h1 | h1
  · have : 0 < (1 / 2 : ℝ) * k ^ ((n : ℝ) / 2) * (a (x.1 0)) ^ 2 * v' 1 * v' 1 := by
      rw [mul_assoc]; exact mul_pos hc1 (mul_self_pos.mpr h1)
    linarith
  · rcases ne_or_eq (v' 2) 0 with h2 | h2
    · have : 0 < (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * v' 2 * v' 2 := by
        rw [mul_assoc]; exact mul_pos hc2 (mul_self_pos.mpr h2)
      linarith
    · have h3 : v' 3 ≠ 0 := fun h3 ↦ hnot ⟨h1, h2, h3⟩
      have : 0 < (a (x.1 0)) ^ 2 * (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2 * v' 3 * v' 3 := by
        rw [mul_assoc]; exact mul_pos hc3 (mul_self_pos.mpr h3)
      linarith

end DimensionalReduction

/-! ### 2. Barriola–Vilenkin Monopole Spatial Pullback and Solid-Angle Deficit -/

section MonopolePullback

private abbrev redProj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

/-- Radial linear rescaling `(r, θ, φ) ↦ (c · r, θ, φ)` on `Fin 3 → ℝ`. -/
def flrwMonopoleLinearMap (c : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![c • redProj3 0, redProj3 1, redProj3 2]

/-- Smooth spatial coordinate diffeomorphism `(r, θ, φ) ↦ (c · r, θ, φ)` preserving
`flrwSpatialSlice` for `0 < c`. -/
def flrwMonopoleMap (c : ℝ) (hc : 0 < c) (y : flrwSpatialSlice) : flrwSpatialSlice :=
  ⟨flrwMonopoleLinearMap c y.1,
    (mem_flrwSpatialSlice _).mpr <| by
      have hy := (mem_flrwSpatialSlice y.1).mp y.2
      refine ⟨?_, ?_⟩
      · simp only [flrwMonopoleLinearMap, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero,
          smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        exact mul_pos hc hy.1
      · simpa [flrwMonopoleLinearMap] using hy.2⟩

/-- Smoothness and bijective inverse of `flrwMonopoleMap c hc` on `flrwSpatialSlice`. -/
theorem contMDiff_flrwMonopoleMap {c : ℝ} (hc : 0 < c) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (flrwMonopoleMap c hc) ∧
      Function.LeftInverse (flrwMonopoleMap c⁻¹ (inv_pos.mpr hc)) (flrwMonopoleMap c hc) ∧
      Function.RightInverse (flrwMonopoleMap c⁻¹ (inv_pos.mpr hc)) (flrwMonopoleMap c hc) := by
  have hsmooth (a : ℝ) (ha : 0 < a) :
      ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (flrwMonopoleMap a ha) := by
    rw [← ContMDiff.subtypeVal_comp_iff flrwSpatialSlice]
    exact (flrwMonopoleLinearMap a).contDiff.contMDiff.comp
      (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 3 → ℝ)) (U := flrwSpatialSlice))
  have hinv (a : ℝ) (ha : 0 < a) (y : flrwSpatialSlice) :
      flrwMonopoleMap a⁻¹ (inv_pos.mpr ha) (flrwMonopoleMap a ha y) = y := by
    ext i
    fin_cases i <;>
      simp [flrwMonopoleMap, flrwMonopoleLinearMap, ← mul_assoc, inv_mul_cancel₀ ha.ne']
  exact ⟨hsmooth c hc, hinv c hc, fun y ↦ by simpa [inv_inv] using hinv c⁻¹ (inv_pos.mpr hc) y⟩

/-- **Spatial monopole pullback**: under the radial rescaling `r̄ = a₀ √α r` (`flrwMonopoleMap`),
the Barriola–Vilenkin monopole metric `dr̄² + (1 - Δ) r̄² dΩ²` with `1 - Δ = α⁻¹` pulls back
identically to `a₀² (α dr² + r² dΩ²)`. -/
theorem flrwSpatialMetric_monopole_pullback {a₀ α Δ : ℝ} (ha₀ : 0 < a₀) (hα : 0 < α)
    (hΔ_eq : 1 - Δ = α⁻¹) (y : flrwSpatialSlice)
    (u v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
    let hΔ : 0 < 1 - Δ := hΔ_eq ▸ inv_pos.mpr hα
    let c : ℝ := a₀ * Real.sqrt α
    let hc : 0 < c := mul_pos ha₀ (Real.sqrt_pos.mpr hα)
    let Φ := flrwMonopoleMap c hc
    (monopoleSpatialMetric Δ hΔ).inner (Φ y)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) Φ y u)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) Φ y v) =
      a₀ ^ 2 * (flrwSpatialMetric α hα).inner y u v := by
  intro hΔ c hc Φ
  let L := flrwMonopoleLinearMap c
  have heval (w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) (Φ y)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) Φ y w) : Fin 3 → ℝ) =
        L (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y w) := by
    have h1 := TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply
      (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ)) (A := (L : (Fin 3 → ℝ) → Fin 3 → ℝ))
      (f := Φ) rfl w
    rw [h1, L.hasFDerivAt.hasMFDerivAt.mfderiv]; rfl
  rw [monopoleSpatialMetric_apply, flrwSpatialMetric_apply]
  dsimp only
  rw [heval u, heval v]
  set u' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y u
  set v' : Fin 3 → ℝ := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) y v
  have hL0 (w : Fin 3 → ℝ) : L w 0 = c * w 0 := by simp [L, flrwMonopoleLinearMap]
  have hL1 (w : Fin 3 → ℝ) : L w 1 = w 1 := by simp [L, flrwMonopoleLinearMap]
  have hL2 (w : Fin 3 → ℝ) : L w 2 = w 2 := by simp [L, flrwMonopoleLinearMap]
  have hΦ0 : (Φ y).1 0 = c * y.1 0 := hL0 y.1
  have hΦ1 : (Φ y).1 1 = y.1 1 := hL1 y.1
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  rw [hL0 u', hL1 u', hL2 u', hL0 v', hL1 v', hL2 v', hΦ0, hΦ1, hΔ_eq]
  dsimp only [c]
  field_simp [hα.ne']
  ring_nf
  simp only [hsq]
  ring

/-- **Monopole deficit parameters for `α = ½ k^(n/2)`**: `1 - Δ = α⁻¹ = 2 k^(-n/2)`,
fractional angular deficit `Δ = 1 - 2 k^(-n/2)`, and total solid-angle deficit
`4π Δ = 4π (1 - 2 k^(-n/2))`. -/
theorem flrwMonopole_solidAngle_deficit {k Δ : ℝ} (hk : 0 < k) (n : ℤ)
    (hΔ_eq : 1 - Δ = ((1 / 2 : ℝ) * k ^ ((n : ℝ) / 2))⁻¹) :
    1 - Δ = 2 * k ^ (-(n : ℝ) / 2) ∧
      Δ = 1 - 2 * k ^ (-(n : ℝ) / 2) ∧
      4 * Real.pi * Δ = 4 * Real.pi * (1 - 2 * k ^ (-(n : ℝ) / 2)) := by
  have hrpow : (k ^ ((n : ℝ) / 2))⁻¹ = k ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_neg hk.le, neg_div]
  have h1 : 1 - Δ = 2 * k ^ (-(n : ℝ) / 2) := by
    rw [hΔ_eq, mul_inv, ← hrpow]; norm_num
  have h2 : Δ = 1 - 2 * k ^ (-(n : ℝ) / 2) := by linarith
  exact ⟨h1, h2, by rw [h2]⟩

end MonopolePullback

end

end Papers.arxiv_2109_00477

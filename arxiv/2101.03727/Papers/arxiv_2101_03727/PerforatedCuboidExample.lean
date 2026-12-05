module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuefeng Liu, Mitsuhiro T. Nakao, Shin'ichi
   Oishi, "Computer-assisted proof for the stationary solution existence of the Navier-Stokes
   equation over 3D domains", arXiv:2101.03727, https://arxiv.org/abs/2101.03727, DOI:
   https://doi.org/10.1016/j.cnsns.2021.106223. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03727.NakaoInverseBound
public import Papers.arxiv_2101_03727.PlumAndGiraultRaviart

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# 3D Perforated Cuboid Example, VFEM Simplex Integral, and Remark 8 Comparison

Formalization in Lean under standard Lean axioms of Section 5 (Zhang barycentric mesh counts,
VFEM simplex monomial integral identity, the non-convex perforated 3D cuboid domain
`((0,1)² \ [0.25,0.5]²) × (0,0.5)`, and Remark 8 Girault–Raviart vs. Newton–Kantorovich
comparison, lines 878–1057) of Xuefeng Liu, Mitsuhiro T. Nakao, and Shin'ichi Oishi,
*Computer-assisted proof for the stationary solution existence of the Navier--Stokes equation over
3D domains* (`arXiv:2101.03727`).

## Main declarations

* `Papers.arxiv_2101_03727.perforatedCuboidSet`,
  `Papers.arxiv_2101_03727.perforatedCuboidDomain`,
  `Papers.arxiv_2101_03727.isBounded_perforatedCuboidSet`,
  `Papers.arxiv_2101_03727.nonempty_perforatedCuboidSet`: the 3D non-convex perforated cuboid
  domain `Ω_ex = ((0, 1)² \ [0.25, 0.5]²) × (0, 0.5)`.
* `Papers.arxiv_2101_03727.zhangBarycentricSubdivCount`,
  `Papers.arxiv_2101_03727.zhangBarycentricSubdivCount_thirty`: Zhang's barycentric
  4-subtetrahedron refinement count `20 * nCubes` (`600` tetrahedra for `30` cubes).
* `Papers.arxiv_2101_03727.simplex3MonomialIntegral`,
  `Papers.arxiv_2101_03727.simplex3MonomialIntegral_eq_factorial`: exact barycentric 3-simplex
  monomial integral `i! j! k! l! / (i + j + k + l + 3)!`.
* `Papers.arxiv_2101_03727.forcingDualNorm_le_poincare_mul_norm`,
  `Papers.arxiv_2101_03727.norm_stokesInvOp_le_proj_add_apriori`,
  `Papers.arxiv_2101_03727.benchmark_girault_raviart_vs_kantorovich`: Remark 8 forcing dual-norm
  and Galerkin bounds and quantitative comparison between Girault--Raviart and
  Newton--Kantorovich verification criteria.

## Source correspondence

* `manuscript.tex` (`arXiv:2101.03727`):
  * Section 5.1 (lines 889–890) & Section 5.3 (line 940): `zhangBarycentricSubdivCount`,
    `zhangBarycentricSubdivCount_thirty`.
  * Section 5.2 (line 915): `simplex3MonomialIntegral`, `simplex3MonomialIntegral_eq_factorial`.
  * Section 5.3 (lines 925–928): `perforatedCuboidSet`, `isOpen_perforatedCuboidSet`,
    `perforatedCuboidDomain`, `isBounded_perforatedCuboidSet`, `nonempty_perforatedCuboidSet`.
  * Section 5.3 & Remark 8 (lines 1013, 1023, 1035–1057):
    `forcingDualNorm_le_poincare_mul_norm`, `norm_stokesInvOp_le_proj_add_apriori`,
    `benchmark_girault_raviart_vs_kantorovich`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2101_03727

/-! ### Section 1: 3D Perforated Cuboid Domain and Zhang Barycentric Mesh Counts -/

/-- The 3D non-convex perforated cuboid domain
`Ω_ex = ((0, 1)² \ [0.25, 0.5]²) × (0, 0.5) ⊆ ℝ³` from Section 5.3 (line 927). -/
def perforatedCuboidSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
    ¬ (x 0 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) ∧
    x 2 ∈ Set.Ioo (0 : ℝ) (1 / 2)}

/-- `perforatedCuboidSet` is an open subset of `ℝ³`. -/
theorem isOpen_perforatedCuboidSet : IsOpen perforatedCuboidSet := by
  have hx0 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)
  have hx1 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)
  have hhole : IsClosed {x : EuclideanSpace ℝ (Fin 3) |
      x.ofLp 0 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧ x.ofLp 1 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)} :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1))
  have hx2 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 2 ∈ Set.Ioo (0 : ℝ) (1 / 2)} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
  have hset : perforatedCuboidSet =
      {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1} ∩
      {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1} ∩
      {x : EuclideanSpace ℝ (Fin 3) |
        x.ofLp 0 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ∧ x.ofLp 1 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)}ᶜ ∩
      {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 2 ∈ Set.Ioo (0 : ℝ) (1 / 2)} := by
    ext x
    simp only [perforatedCuboidSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [hset]
  exact ((hx0.inter hx1).inter hhole.isOpen_compl).inter hx2

/-- Bundled `Opens` domain `Ω_ex = ((0, 1)² \ [0.25, 0.5]²) × (0, 0.5)`. -/
def perforatedCuboidDomain : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨perforatedCuboidSet, isOpen_perforatedCuboidSet⟩

/-- `perforatedCuboidSet` is bounded in `ℝ³`. -/
theorem isBounded_perforatedCuboidSet : IsBounded perforatedCuboidSet := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt 3, fun x hx ↦ ?_⟩
  rcases hx with ⟨hx0, hx1, _, hx2⟩
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg 3)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [hx0.1, hx0.2]
  have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [hx1.1, hx1.2]
  have h2 : x 2 ^ 2 ≤ 1 := by nlinarith [hx2.1, hx2.2]
  linarith

/-- `perforatedCuboidSet` is nonempty (witnessed by `(1 / 8, 1 / 8, 1 / 4)`). -/
theorem nonempty_perforatedCuboidSet : perforatedCuboidSet.Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 / 8, 1 / 8, 1 / 4], ?_⟩
  simp only [perforatedCuboidSet, Set.mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Set.mem_Ioo, Set.mem_Icc]
  norm_num

/-- Total number of sub-tetrahedra `20 * nCubes` produced by subdividing `nCubes` cubes into `5`
tetrahedra each (`𝒯^h`) and applying Zhang's barycentric 4-subtetrahedron refinement (`𝒯^h_{SV}`,
Section 5.1 & Section 5.3, lines 889–890 & 940). -/
def zhangBarycentricSubdivCount (nCubes : ℕ) : ℕ :=
  4 * (5 * nCubes)

/-- For the benchmark subdivision of `30` cubes (`15` in the `(x, y)` cross-section times `2`
layers in `z`), Zhang's refinement produces `600` tetrahedra (line 940). -/
theorem zhangBarycentricSubdivCount_thirty :
    zhangBarycentricSubdivCount 30 = 600 := by decide

/-! ### Section 2: Exact VFEM Barycentric Monomial Integral on the Standard 3-Simplex -/

section SimplexIntegral

private lemma beta_intervalIntegral_succ (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n + 1) =
      ((n + 1 : ℝ) / (m + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (1 - t) ^ n := by
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n + 1))
        (-((n + 1 : ℝ) * (1 - x) ^ n)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id x)
    have hpow := (hasDerivAt_pow (n + 1) (1 - x)).comp x h1
    refine hpow.congr_deriv ?_
    push_cast; ring
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / (m + 1 : ℝ)) (x ^ m) x := fun x _ ↦ by
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    convert ((hasDerivAt_pow (m + 1) x).div_const (m + 1 : ℝ)) using 1
    push_cast; field_simp [hm]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hbnd : (1 - (1 : ℝ)) ^ (n + 1) * ((1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) -
      (1 - (0 : ℝ)) ^ (n + 1) * ((0 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero n), zero_pow (Nat.succ_ne_zero m)]
  rw [hbnd] at hibp
  have hlhs : ∫ x in (0 : ℝ)..1, (1 - x) ^ (n + 1) * x ^ m =
      ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n + 1) :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hrhs : ∫ x in (0 : ℝ)..1, -((n + 1 : ℝ) * (1 - x) ^ n) * (x ^ (m + 1) / (m + 1 : ℝ)) =
      -((n + 1 : ℝ) / (m + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (1 - t) ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hlhs, hrhs] at hibp
  linarith

private lemma beta_intervalIntegral_eq_factorial (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n =
      (Nat.factorial m * Nat.factorial n : ℝ) / (Nat.factorial (m + n + 1) : ℝ) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one]
    rw [integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero m), one_pow, sub_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    have hf : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    field_simp [hm, hf]
  | succ n ih =>
    rw [beta_intervalIntegral_succ, ih (m + 1)]
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    have hfac_m : (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_n : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsum_idx : m + 1 + n + 1 = m + (n + 1) + 1 := by omega
    rw [hsum_idx, hfac_m, hfac_n]
    field_simp [hm]

private lemma beta_intervalIntegral_scaled {a : ℝ} (ha : 0 ≤ a) (m n : ℕ) :
    ∫ t in (0 : ℝ)..a, t ^ m * (a - t) ^ n =
      a ^ (m + n + 1) *
        ((Nat.factorial m * Nat.factorial n : ℝ) / (Nat.factorial (m + n + 1) : ℝ)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [zero_pow (by omega : m + n + 1 ≠ 0)]
  · have hsub : ∫ t in (0 : ℝ)..a, t ^ m * (a - t) ^ n =
        a * ∫ s in (0 : ℝ)..1, (a * s) ^ m * (a - a * s) ^ n := by
      have h := intervalIntegral.integral_comp_mul_left
        (fun t : ℝ ↦ t ^ m * (a - t) ^ n) ha_pos.ne' (a := 0) (b := 1)
      simp only [mul_zero, mul_one] at h
      rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
    rw [hsub]
    have hcongr : ∫ s in (0 : ℝ)..1, (a * s) ^ m * (a - a * s) ^ n =
        a ^ (m + n) * ∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have ha_sub : a - a * s = a * (1 - s) := by ring
      rw [ha_sub, mul_pow, mul_pow, pow_add]
      ring
    rw [hcongr, beta_intervalIntegral_eq_factorial, ← mul_assoc, ← pow_succ']

/-- Iterated barycentric monomial integral
`∫_0^1 ∫_0^{1-u} ∫_0^{1-u-v} u^i v^j w^k (1 - u - v - w)^l dw dv du` on the standard 3-simplex
(Section 5.2, line 915). -/
def simplex3MonomialIntegral (i j k l : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), ∫ w in (0 : ℝ)..(1 - u - v),
    u ^ i * v ^ j * w ^ k * (1 - u - v - w) ^ l

/-- **Exact VFEM barycentric monomial integral identity on the standard 3-simplex (Section 5.2,
line 915)**:
`∫_{Δ³} u^i v^j w^k (1 - u - v - w)^l dw dv du = i! j! k! l! / (i + j + k + l + 3)!`
(so over a tetrahedron `K` of volume `|K| = (1 / 6) |det J|`, the integral equals
`6 |K| i! j! k! l! / (i + j + k + l + 3)!`). -/
theorem simplex3MonomialIntegral_eq_factorial (i j k l : ℕ) :
    simplex3MonomialIntegral i j k l =
      (Nat.factorial i * Nat.factorial j * Nat.factorial k * Nat.factorial l : ℝ) /
        (Nat.factorial (i + j + k + l + 3) : ℝ) := by
  dsimp [simplex3MonomialIntegral]
  have hinner1 : ∀ u ∈ Set.uIcc (0 : ℝ) 1, ∀ v ∈ Set.uIcc (0 : ℝ) (1 - u),
      (∫ w in (0 : ℝ)..(1 - u - v), u ^ i * v ^ j * w ^ k * (1 - u - v - w) ^ l) =
        u ^ i * v ^ j *
          ((1 - u - v) ^ (k + l + 1) *
            ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ))) := by
    intro u hu v hv
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    rw [Set.uIcc_of_le hu1] at hv
    have huv : 0 ≤ 1 - u - v := by linarith [hv.2]
    have hfactor : ∀ w : ℝ, u ^ i * v ^ j * w ^ k * (1 - u - v - w) ^ l =
        (u ^ i * v ^ j) * (w ^ k * ((1 - u - v) - w) ^ l) := fun w ↦ by ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul, beta_intervalIntegral_scaled huv k l]
  have hinner2 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      (∫ v in (0 : ℝ)..(1 - u), ∫ w in (0 : ℝ)..(1 - u - v),
        u ^ i * v ^ j * w ^ k * (1 - u - v - w) ^ l) =
        u ^ i * ((1 - u) ^ (j + (k + l + 1) + 1) *
          (((Nat.factorial j * Nat.factorial (k + l + 1) : ℝ) /
              (Nat.factorial (j + (k + l + 1) + 1) : ℝ)) *
            ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ)))) := by
    intro u hu
    rw [intervalIntegral.integral_congr (hinner1 u hu)]
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    have hfactor : ∀ v : ℝ, u ^ i * v ^ j *
        ((1 - u - v) ^ (k + l + 1) *
          ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ))) =
        (u ^ i * ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ))) *
          (v ^ j * ((1 - u) - v) ^ (k + l + 1)) := fun v ↦ by ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul, beta_intervalIntegral_scaled hu1 j (k + l + 1)]
    ring
  rw [intervalIntegral.integral_congr hinner2]
  have hfactor3 : ∀ u : ℝ, u ^ i * ((1 - u) ^ (j + (k + l + 1) + 1) *
      (((Nat.factorial j * Nat.factorial (k + l + 1) : ℝ) /
          (Nat.factorial (j + (k + l + 1) + 1) : ℝ)) *
        ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ)))) =
      (((Nat.factorial j * Nat.factorial (k + l + 1) : ℝ) /
          (Nat.factorial (j + (k + l + 1) + 1) : ℝ)) *
        ((Nat.factorial k * Nat.factorial l : ℝ) / (Nat.factorial (k + l + 1) : ℝ))) *
        (u ^ i * (1 - u) ^ (j + (k + l + 1) + 1)) := fun u ↦ by ring
  simp_rw [hfactor3]
  rw [intervalIntegral.integral_const_mul,
    beta_intervalIntegral_eq_factorial i (j + (k + l + 1) + 1)]
  have hkl_ne : (Nat.factorial (k + l + 1) : ℝ) ≠ 0 := by positivity
  have hjkl_ne : (Nat.factorial (j + (k + l + 1) + 1) : ℝ) ≠ 0 := by positivity
  have hidx : i + (j + (k + l + 1) + 1) + 1 = i + j + k + l + 3 := by omega
  rw [hidx]
  field_simp [hkl_ne, hjkl_ne]

end SimplexIntegral

/-! ### Section 3: Remark 8 Comparison Between Girault--Raviart and Newton--Kantorovich -/

section Remark8Comparison

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
  [hΩ : Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]

/-- Local `NormedAddCommGroup` shortcut on `SolenoidalSpace Ω`. -/
local instance instPCE8SolenoidalNormedAddCommGroup :
    NormedAddCommGroup (SolenoidalSpace Ω) := Submodule.normedAddCommGroup _

/-- Local `InnerProductSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instPCE8SolenoidalInnerProductSpace :
    InnerProductSpace ℝ (SolenoidalSpace Ω) := Submodule.innerProductSpace _

/-- Local `NormedSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instPCE8SolenoidalNormedSpace :
    NormedSpace ℝ (SolenoidalSpace Ω) := InnerProductSpace.toNormedSpace

/-- **Dual forcing norm bound `‖f‖_{V*} ≤ C_P ‖f‖_{L²(Ω)}` (Section 5.3, Remark 8, line 1041)**. -/
theorem forcingDualNorm_le_poincare_mul_norm {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hpoin : ∀ v : SolenoidalSpace Ω, ‖solenoidalToL2CLM v‖ ≤ Cp * ‖v‖) (f : L2Vec3 Ω) :
    forcingDualNorm f ≤ Cp * ‖f‖ := by
  rw [forcingDualNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCp (norm_nonneg f)) fun v ↦ ?_
  rw [Real.norm_eq_abs, l2ToSolenoidalDualCLM_apply]
  calc |⟪f, solenoidalToL2CLM v⟫_ℝ|
      ≤ ‖f‖ * ‖solenoidalToL2CLM v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * (Cp * ‖v‖) := mul_le_mul_of_nonneg_left (hpoin v) (norm_nonneg f)
    _ = Cp * ‖f‖ * ‖v‖ := by ring

/-- **Galerkin + a priori decomposition of `‖Δ_s⁻¹ f‖_{V}` (Section 5.3, Remark 8, line 1047)**:
`‖Δ_s⁻¹ f‖_{V} ≤ ‖P_h (Δ_s⁻¹ f)‖_{V} + ‖(I - P_h)(Δ_s⁻¹ f)‖_{V}`. -/
theorem norm_stokesInvOp_le_proj_add_apriori (Vh : Submodule ℝ (SolenoidalSpace Ω))
    [Vh.HasOrthogonalProjection] (f : L2Vec3 Ω) :
    ‖stokesInvOp Ω f‖ ≤
      ‖Vh.orthogonalProjectionOnto (stokesInvOp Ω f)‖ +
        ‖stokesInvOp Ω f -
          (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω)‖ := by
  set u := stokesInvOp Ω f
  set uh : SolenoidalSpace Ω := (Vh.orthogonalProjectionOnto u : SolenoidalSpace Ω)
  have hsplit : u = uh + (u - uh) := by abel
  calc ‖u‖ = ‖uh + (u - uh)‖ := congrArg norm hsplit
    _ ≤ ‖uh‖ + ‖u - uh‖ := norm_add_le _ _
    _ = ‖Vh.orthogonalProjectionOnto u‖ + ‖u - uh‖ := by rw [Submodule.norm_coe]

end Remark8Comparison

/-- **Benchmark parameter verification for Section 5.3 & Remark 8 (lines 1013, 1023, 1054)**:
for the 3D perforated cuboid benchmark (`ε = 0.25`, `N ≤ 0.4751`, `‖f‖_{V*} ≤ 0.182`), the
Girault–Raviart condition fails (`N ‖f‖_{V*} / ε² > 1`), whereas the Newton–Kantorovich
verification parameters (`τ = 1.0016`, `ν₁ = 1.1663`, `ν₂ = 0.2768`, `ν₃ = 0.2916`,
`C_{h,𝒜} = 0.3568`, `K = 2.2090`, `δ = 0.05743`, `G = 0.9502`) satisfy `κ < 1` and
`K² G δ < 1 / 2`. -/
theorem benchmark_girault_raviart_vs_kantorovich :
    (1 : ℝ) < (4751 / 10000 : ℝ) * (182 / 1000) / (1 / 4) ^ 2 ∧
      nakaoKappa (10016 / 10000) (11663 / 10000) (2768 / 10000) (2916 / 10000)
        (3568 / 10000) < 1 ∧
      (2209 / 1000 : ℝ) ^ 2 * (9502 / 10000) * (5743 / 100000) < 1 / 2 := by
  rw [nakaoKappa_def]
  norm_num

end Papers.arxiv_2101_03727

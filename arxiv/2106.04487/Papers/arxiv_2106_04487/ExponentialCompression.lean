module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04487.RadialCompression

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential Kernel Radial Rank Compression and Table 1 Verified Bounds

Formalizes the Table 1 radial rank bounds for inverse-power kernels (`1/r`, `1/r^2`, `1/r^3`) and
the radial Helmholtz differential-operator proof establishing odd-dimensional constant-rank bounds
(`s + 1`, `s + 2`, `s + 3` in dimension `d = 2s + 3`) for `e^{-r}/r`, `e^{-r}`, and `r e^{-r}`
from Section A.4 (`\label{sec:rankradial}`, Table 1) of Ryan, Ament, Gomes, and Damle, *The Fast
Kernel Transform* (`arXiv:2106.04487v1`).

## Main declarations

* `Papers.arxiv_2106_04487.hasRadialRankAtMost_inv_odd_dim`,
  `Papers.arxiv_2106_04487.hasRadialRankAtMost_inv_sq_even_dim`,
  `Papers.arxiv_2106_04487.hasRadialRankAtMost_inv_cube_odd_dim`: Table 1 rank bounds `s + 1`
  for `1/r`, `1/r^2`, and `1/r^3`.
* `Papers.arxiv_2106_04487.radialHelmholtzOp`,
  `Papers.arxiv_2106_04487.opIter`,
  `Papers.arxiv_2106_04487.radialHelmholtzOp_deriv`,
  `Papers.arxiv_2106_04487.opIter_deriv_shift`: radial Helmholtz operator
  `D_d φ(u) = 4 u φ''(u) + 2 d φ'(u) - φ(u)` and its dimension-shifting commutator with `deriv`.
* `Papers.arxiv_2106_04487.radialGegenbauerRFactor_helmholtz_recurrence`: recurrence relating the
  radial Gegenbauer coefficients of `K(y) = φ(y^2)` and `K'(y) = (D_d φ)(y^2)`.
* `Papers.arxiv_2106_04487.hasRadialRankAtMost_of_radialHelmholtz_iterate_zero`: general rank
  bound `M` for any kernel `K(r) = φ(r^2)` annihilated by `D_d^M`.
* `Papers.arxiv_2106_04487.hasRadialRankAtMost_exp_div_r_odd_dim`,
  `Papers.arxiv_2106_04487.hasRadialRankAtMost_exp_odd_dim`,
  `Papers.arxiv_2106_04487.hasRadialRankAtMost_r_mul_exp_odd_dim`: odd-dimensional Table 1
  rank bounds `s + 1`, `s + 2`, `s + 3` in `d = 2s + 3` for `e^{-r}/r`, `e^{-r}`, and `r e^{-r}`.

## Source correspondence

* Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform*, `arXiv:2106.04487v1`
  (`neurips_2021.tex`):
  - Table 1 rows 1–3 (`1/r`, `1/r^2`, `1/r^3`, lines 1179–1181):
    `hasRadialRankAtMost_inv_odd_dim`, `hasRadialRankAtMost_inv_sq_even_dim`,
    `hasRadialRankAtMost_inv_cube_odd_dim`.
  - Table 1 rows 4–6 (`e^{-r}/r`, `e^{-r}`, `r e^{-r}` in odd dimensions `d = 2s + 3`,
    lines 1182–1184): `hasRadialRankAtMost_exp_div_r_odd_dim`,
    `hasRadialRankAtMost_exp_odd_dim`, `hasRadialRankAtMost_r_mul_exp_odd_dim`.
-/

public section

open Finset
open scoped Topology

namespace Papers.arxiv_2106_04487

section TableOneInversePowers

/-- Table 1 Row 1: `K(r) = 1 / r` has radial rank at most `s + 1` in every odd dimension
`d = 2s + 3` (giving ranks `1, 2, 3, 4` for `d = 3, 5, 7, 9`), independent of truncation order `p`
and angular degree `k`. -/
theorem hasRadialRankAtMost_inv_odd_dim (s p k : ℕ) :
    HasRadialRankAtMost (fun y : ℝ ↦ y⁻¹) (2 * s + 3) p k (s + 1) := by
  have hK : (fun y : ℝ ↦ y⁻¹) = fun y ↦ (y ^ 1)⁻¹ := by ext y; simp
  rw [hK, show 2 * s + 3 = 2 * s + 1 + 2 by omega]
  exact hasRadialRankAtMost_inv_pow_shift (m := 1) (by omega) s p k

/-- Table 1 Row 2: `K(r) = 1 / r^2` has radial rank at most `s + 1` in every even dimension
`d = 2s + 4` (giving ranks `1, 2, 3` for `d = 4, 6, 8`), independent of truncation order `p` and
angular degree `k`. -/
theorem hasRadialRankAtMost_inv_sq_even_dim (s p k : ℕ) :
    HasRadialRankAtMost (fun y : ℝ ↦ (y ^ 2)⁻¹) (2 * s + 4) p k (s + 1) := by
  rw [show 2 * s + 4 = 2 * s + 2 + 2 by omega]
  exact hasRadialRankAtMost_inv_pow_shift (m := 2) (by omega) s p k

/-- Table 1 Row 3: `K(r) = 1 / r^3` has radial rank at most `s + 1` in every odd dimension
`d = 2s + 5` (giving ranks `1, 2, 3` for `d = 5, 7, 9`), independent of truncation order `p` and
angular degree `k`. -/
theorem hasRadialRankAtMost_inv_cube_odd_dim (s p k : ℕ) :
    HasRadialRankAtMost (fun y : ℝ ↦ (y ^ 3)⁻¹) (2 * s + 5) p k (s + 1) := by
  rw [show 2 * s + 5 = 2 * s + 3 + 2 by omega]
  exact hasRadialRankAtMost_inv_pow_shift (m := 3) (by omega) s p k

end TableOneInversePowers

section RadialHelmholtzOperator

/-- Radial Helmholtz differential operator in `d` dimensions in the squared-radius coordinate
`u = r ^ 2`: `D_d φ(u) = 4 u φ''(u) + 2 d φ'(u) - φ(u)`. -/
noncomputable def radialHelmholtzOp (d : ℕ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  4 * u * iteratedDeriv 2 φ u + 2 * (d : ℝ) * deriv φ u - φ u

/-- Unfolding equation for `radialHelmholtzOp`. -/
theorem radialHelmholtzOp_def (d : ℕ) (φ : ℝ → ℝ) (u : ℝ) :
    radialHelmholtzOp d φ u =
      4 * u * iteratedDeriv 2 φ u + 2 * (d : ℝ) * deriv φ u - φ u := by
  rfl

/-- Iterated application `D_d^i g` of the radial Helmholtz operator `radialHelmholtzOp`. -/
noncomputable def opIter (d : ℕ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g => g
  | i + 1, g => radialHelmholtzOp d (opIter d i g)

/-- Base case `opIter d 0 g = g`. -/
@[simp]
theorem opIter_zero (d : ℕ) (g : ℝ → ℝ) : opIter d 0 g = g := by
  rfl

/-- Recursive step `opIter d (i + 1) g = radialHelmholtzOp d (opIter d i g)`. -/
@[simp]
theorem opIter_succ (d i : ℕ) (g : ℝ → ℝ) :
    opIter d (i + 1) g = radialHelmholtzOp d (opIter d i g) := by
  rfl

/-- Inner-step identity `opIter d (i + 1) g = opIter d i (radialHelmholtzOp d g)`. -/
theorem opIter_succ_inside (d i : ℕ) (g : ℝ → ℝ) :
    opIter d (i + 1) g = opIter d i (radialHelmholtzOp d g) := by
  induction i with
  | zero => simp
  | succ i ih => rw [opIter_succ, ih, opIter_succ]

private lemma contDiffAt_deriv_of_infty {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) f x) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (deriv f) x := by
  have h1 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have h2 := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp x h1
  exact (funext fun _ ↦ fderiv_apply_one_eq_deriv :
    (fun y : ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ f y)) = deriv f) ▸ h2

/-- Smoothness (`C^∞`) of `deriv f` on `Set.Ioi 0` when `f` is `C^∞` on `Set.Ioi 0`. -/
theorem contDiffOn_deriv_Ioi {f : ℝ → ℝ} (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (Set.Ioi 0)) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (deriv f) (Set.Ioi 0) := by
  rw [isOpen_Ioi.contDiffOn_iff] at hf ⊢
  exact fun _ hx ↦ contDiffAt_deriv_of_infty (hf hx)

/-- Smoothness (`C^∞`) of `iteratedDeriv n f` on `Set.Ioi 0` when `f` is `C^∞` on `Set.Ioi 0`. -/
theorem contDiffOn_iteratedDeriv_Ioi {f : ℝ → ℝ} (n : ℕ)
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (Set.Ioi 0)) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv n f) (Set.Ioi 0) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact contDiffOn_deriv_Ioi ih

private lemma contDiffAt_Ioi_nat {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ContDiffAt ℝ (↑n) f u :=
  ((isOpen_Ioi.contDiffOn_iff.mp hf) hu).of_le (by exact_mod_cast le_top)

private lemma differentiableAt_Ioi_of_infty {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ f u :=
  (contDiffAt_Ioi_nat hf hu 1).differentiableAt one_ne_zero

/-- Smoothness (`C^∞`) of `radialHelmholtzOp d φ` on `Set.Ioi 0`. -/
theorem contDiffOn_radialHelmholtzOp {d : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Set.Ioi 0)) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (radialHelmholtzOp d φ) (Set.Ioi 0) := by
  rw [show radialHelmholtzOp d φ =
      fun u ↦ 4 * u * iteratedDeriv 2 φ u + 2 * (d : ℝ) * deriv φ u - φ u from rfl]
  exact (((contDiffOn_const.mul contDiffOn_id).mul (contDiffOn_iteratedDeriv_Ioi 2 hφ)).add
    (contDiffOn_const.mul (contDiffOn_deriv_Ioi hφ))).sub hφ

/-- Smoothness (`C^∞`) of `opIter d i g` on `Set.Ioi 0`. -/
theorem contDiffOn_opIter {d i : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (↑(⊤ : ℕ∞)) g (Set.Ioi 0)) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (opIter d i g) (Set.Ioi 0) := by
  induction i with
  | zero => simpa using hg
  | succ i ih => rw [opIter_succ]; exact contDiffOn_radialHelmholtzOp ih

/-- Congruence of `radialHelmholtzOp d` for functions agreeing on `Set.Ioi 0`. -/
theorem radialHelmholtzOp_congr_Ioi {d : ℕ} {φ ψ : ℝ → ℝ} (h : ∀ u > 0, φ u = ψ u)
    {u : ℝ} (hu : 0 < u) :
    radialHelmholtzOp d φ u = radialHelmholtzOp d ψ u := by
  have hev : φ =ᶠ[𝓝 u] ψ := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hv ↦ h _ hv
  rw [radialHelmholtzOp_def, radialHelmholtzOp_def, hev.eq_of_nhds,
    hev.deriv_eq, hev.iteratedDeriv_eq 2]

/-- Congruence of `opIter d i` for functions agreeing on `Set.Ioi 0`. -/
theorem opIter_congr_Ioi {d i : ℕ} {φ ψ : ℝ → ℝ} (h : ∀ u > 0, φ u = ψ u)
    {u : ℝ} (hu : 0 < u) :
    opIter d i φ u = opIter d i ψ u := by
  induction i generalizing u with
  | zero => exact h u hu
  | succ i ih =>
    rw [opIter_succ, opIter_succ]
    exact radialHelmholtzOp_congr_Ioi (fun _ hv ↦ ih hv) hu

/-- Additivity of `radialHelmholtzOp d` on `Set.Ioi 0` for `C^∞` functions. -/
theorem radialHelmholtzOp_add {d : ℕ} {φ ψ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Set.Ioi 0))
    (hψ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) ψ (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) :
    radialHelmholtzOp d (fun v ↦ φ v + ψ v) u =
      radialHelmholtzOp d φ u + radialHelmholtzOp d ψ u := by
  rw [radialHelmholtzOp_def, radialHelmholtzOp_def, radialHelmholtzOp_def,
    iteratedDeriv_fun_add (contDiffAt_Ioi_nat hφ hu 2) (contDiffAt_Ioi_nat hψ hu 2),
    deriv_fun_add (differentiableAt_Ioi_of_infty hφ hu) (differentiableAt_Ioi_of_infty hψ hu)]
  ring

/-- Scalar homogeneity of `radialHelmholtzOp d` on `Set.Ioi 0`. -/
theorem radialHelmholtzOp_const_mul {d : ℕ} (c : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) :
    radialHelmholtzOp d (fun v ↦ c * φ v) u = c * radialHelmholtzOp d φ u := by
  rw [radialHelmholtzOp_def, radialHelmholtzOp_def, iteratedDeriv_const_mul_field,
    deriv_const_mul c (differentiableAt_Ioi_of_infty hφ hu)]
  ring

/-- Subtraction linearity of `radialHelmholtzOp d` on `Set.Ioi 0` for `C^∞` functions. -/
theorem radialHelmholtzOp_sub {d : ℕ} {φ ψ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Set.Ioi 0))
    (hψ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) ψ (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) :
    radialHelmholtzOp d (fun v ↦ φ v - ψ v) u =
      radialHelmholtzOp d φ u - radialHelmholtzOp d ψ u := by
  rw [radialHelmholtzOp_def, radialHelmholtzOp_def, radialHelmholtzOp_def,
    iteratedDeriv_fun_sub (contDiffAt_Ioi_nat hφ hu 2) (contDiffAt_Ioi_nat hψ hu 2),
    deriv_fun_sub (differentiableAt_Ioi_of_infty hφ hu) (differentiableAt_Ioi_of_infty hψ hu)]
  ring

/-- Additivity of `opIter d i` on `Set.Ioi 0` for `C^∞` functions. -/
theorem opIter_add {d i : ℕ} {φ ψ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Set.Ioi 0))
    (hψ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) ψ (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) :
    opIter d i (fun v ↦ φ v + ψ v) u = opIter d i φ u + opIter d i ψ u := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [opIter_succ, opIter_succ, opIter_succ,
      radialHelmholtzOp_congr_Ioi (fun _ hv ↦ ih hv) hu,
      radialHelmholtzOp_add (contDiffOn_opIter hφ) (contDiffOn_opIter hψ) hu]

/-- Scalar homogeneity of `opIter d i` on `Set.Ioi 0` for `C^∞` functions. -/
theorem opIter_const_mul {d i : ℕ} (c : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) :
    opIter d i (fun v ↦ c * φ v) u = c * opIter d i φ u := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [opIter_succ, opIter_succ, radialHelmholtzOp_congr_Ioi (fun _ hv ↦ ih hv) hu,
      radialHelmholtzOp_const_mul c (contDiffOn_opIter hφ) hu]

/-- Subtraction linearity of `opIter d i` on `Set.Ioi 0` for `C^∞` functions. -/
theorem opIter_sub {d i : ℕ} {φ ψ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Set.Ioi 0))
    (hψ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) ψ (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) :
    opIter d i (fun v ↦ φ v - ψ v) u = opIter d i φ u - opIter d i ψ u := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [opIter_succ, opIter_succ, opIter_succ,
      radialHelmholtzOp_congr_Ioi (fun _ hv ↦ ih hv) hu,
      radialHelmholtzOp_sub (contDiffOn_opIter hφ) (contDiffOn_opIter hψ) hu]

/-- Fundamental dimension-shifting commutator on `Set.Ioi 0`:
`radialHelmholtzOp (d + 2) (deriv g) u = deriv (radialHelmholtzOp d g) u`. -/
theorem radialHelmholtzOp_deriv {d : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (↑(⊤ : ℕ∞)) g (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) :
    radialHelmholtzOp (d + 2) (deriv g) u = deriv (radialHelmholtzOp d g) u := by
  have hlin : HasDerivAt (fun v : ℝ ↦ 4 * v) 4 u := by
    simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
  have h1 :=
    hlin.mul (differentiableAt_Ioi_of_infty (contDiffOn_iteratedDeriv_Ioi 2 hg) hu).hasDerivAt
  have h2 := (differentiableAt_Ioi_of_infty (contDiffOn_deriv_Ioi hg) hu).hasDerivAt.const_mul
    (2 * (d : ℝ))
  have htot : HasDerivAt (radialHelmholtzOp d g) _ u :=
    (h1.add h2).sub (differentiableAt_Ioi_of_infty hg hu).hasDerivAt
  have h2g : iteratedDeriv 2 g u = deriv (deriv g) u := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h3g : deriv (iteratedDeriv 2 g) u = iteratedDeriv 2 (deriv g) u := by
    rw [← iteratedDeriv_succ, iteratedDeriv_succ']
  rw [htot.deriv, radialHelmholtzOp_def, h3g, h2g]
  push_cast
  ring

/-- Iterated dimension-shifting commutator on `Set.Ioi 0`:
`opIter (d + 2) i (deriv g) u = deriv (opIter d i g) u`. -/
theorem opIter_deriv_shift {d i : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (↑(⊤ : ℕ∞)) g (Set.Ioi 0)) {u : ℝ} (hu : 0 < u) :
    opIter (d + 2) i (deriv g) u = deriv (opIter d i g) u := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [opIter_succ, opIter_succ, radialHelmholtzOp_congr_Ioi (fun _ hv ↦ ih hv) hu]
    exact radialHelmholtzOp_deriv (contDiffOn_opIter hg) hu

end RadialHelmholtzOperator

section HelmholtzRecurrence

private lemma poly_coeff_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

private lemma lin_op_sum {ι : Type*} (L : Polynomial ℝ → Polynomial ℝ)
    (hL0 : L 0 = 0) (hL_add : ∀ P Q, L (P + Q) = L P + L Q)
    (s : Finset ι) (f : ι → Polynomial ℝ) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hL0
  | @insert a s ha ih => rw [Finset.sum_insert ha, hL_add, ih, Finset.sum_insert ha]

private lemma gegenbauerPoly_linearIndependent (lam : ℝ) (hlam : 0 < lam) (N : ℕ) :
    ∀ c : ℕ → ℝ,
      (∑ k ∈ Finset.range (N + 1),
        Polynomial.C (c k) * Polynomial.gegenbauerPoly ℝ lam k = 0) →
      ∀ k ≤ N, c k = 0 := by
  induction N with
  | zero =>
    intro c hsum k hk
    obtain rfl : k = 0 := by omega
    simpa [Polynomial.gegenbauerPoly_zero] using hsum
  | succ N ih =>
    intro c hsum k hk
    have hcoef := congrArg (fun P : Polynomial ℝ ↦ P.coeff (N + 1)) hsum
    rw [Polynomial.coeff_zero, poly_coeff_sum, Finset.sum_range_succ] at hcoef
    have hlow : ∑ i ∈ Finset.range (N + 1),
        (Polynomial.C (c i) * Polynomial.gegenbauerPoly ℝ lam i).coeff (N + 1) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_gegenbauerPoly hlam i).symm ▸ Finset.mem_range.mp hi), mul_zero]
    have htop : (Polynomial.gegenbauerPoly ℝ lam (N + 1)).coeff (N + 1) ≠ 0 := by
      have hlc : (Polynomial.gegenbauerPoly ℝ lam (N + 1)).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr fun hz ↦
          (Polynomial.eval_one_gegenbauerPoly_pos hlam (N + 1)).ne'
            (by rw [hz, Polynomial.eval_zero])
      rwa [Polynomial.leadingCoeff, Polynomial.natDegree_gegenbauerPoly hlam (N + 1)] at hlc
    rw [hlow, zero_add, Polynomial.coeff_C_mul] at hcoef
    have htop_c : c (N + 1) = 0 := (mul_eq_zero.mp hcoef).resolve_right htop
    rcases eq_or_lt_of_le hk with rfl | hk_lt
    · exact htop_c
    · rw [Finset.sum_range_succ, htop_c, map_zero, zero_mul, add_zero] at hsum
      exact ih c hsum k (by omega)

private lemma contDiffAt_deriv {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (↑(n + 1)) f x) : ContDiffAt ℝ (↑n) (deriv f) x := by
  have h1 : ContDiffAt ℝ (↑n) (fderiv ℝ f) x := hf.fderiv_right (by exact_mod_cast le_rfl)
  have h2 := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp x h1
  exact (funext fun _ ↦ fderiv_apply_one_eq_deriv :
    (fun y : ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ f y)) = deriv f) ▸ h2

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} :
    ∀ (k n : ℕ), ContDiffAt ℝ (↑(n + k)) f x → ContDiffAt ℝ (↑n) (iteratedDeriv k f) x
  | 0, _, hf => by simpa [iteratedDeriv_zero] using hf
  | k + 1, n, hf => by
    rw [iteratedDeriv_succ']
    exact contDiffAt_iteratedDeriv k n
      (contDiffAt_deriv (by rwa [show n + (k + 1) = n + k + 1 by omega] at hf))

private lemma iteratedDeriv_iteratedDeriv (f : ℝ → ℝ) (m k : ℕ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.succ_add]

private lemma contDiffAt_poly_eval (P : Polynomial ℝ) (n : ℕ) (x : ℝ) :
    ContDiffAt ℝ (↑n) (fun y : ℝ ↦ P.eval y) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial m a =>
    rw [show (fun y : ℝ ↦ (Polynomial.monomial m a).eval y) = fun y ↦ a * y ^ m from
      funext fun _ ↦ Polynomial.eval_monomial]
    fun_prop

private lemma hasDerivAt_poly_eval (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ P.eval y) (P.derivative.eval x) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, Polynomial.derivative_add] using hp.fun_add hq
  | monomial m a =>
    simpa only [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc] using
      (hasDerivAt_pow m x).const_mul a

private lemma iteratedDeriv_pow_mul_zero (j n : ℕ) (c : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ t ^ j * c) 0 =
      if j = n then (n.factorial : ℝ) * c else 0 := by
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp_all [eq_comm]

private lemma iteratedDeriv_poly_eval_zero (P : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun y : ℝ ↦ P.eval y) 0 = (n.factorial : ℝ) * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun y : ℝ ↦ (p + q).eval y) = fun y ↦ p.eval y + q.eval y from
      funext fun _ ↦ Polynomial.eval_add,
      iteratedDeriv_fun_add (contDiffAt_poly_eval p n 0) (contDiffAt_poly_eval q n 0),
      hp, hq, Polynomial.coeff_add, mul_add]
  | monomial m a =>
    rw [show (fun y : ℝ ↦ (Polynomial.monomial m a).eval y) = fun y ↦ y ^ m * a from
      funext fun _ ↦ by rw [Polynomial.eval_monomial, mul_comm],
      iteratedDeriv_pow_mul_zero]
    by_cases h : m = n
    · subst h; simp
    · simp [Polynomial.coeff_monomial, h, Ne.symm h]

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (n : ℕ)
    (x : ℝ) (hf : ∀ i ∈ s, ContDiffAt ℝ (↑n) (f i) x) :
    iteratedDeriv n (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, iteratedDeriv n (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t from
      funext fun _ ↦ Finset.sum_insert ha,
      iteratedDeriv_fun_add (hf a (Finset.mem_insert_self a s))
        (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma iteratedDeriv_id_mul_succ {f : ℝ → ℝ} {x : ℝ} :
    ∀ (m : ℕ), (∀ n : ℕ, ContDiffAt ℝ (↑n) f x) →
      iteratedDeriv (m + 1) (fun t : ℝ ↦ t * f t) x =
        x * iteratedDeriv (m + 1) f x + (m + 1 : ℝ) * iteratedDeriv m f x
  | 0, hf => by
    have hd : HasDerivAt (fun t : ℝ ↦ t * f t) (1 * f x + x * deriv f x) x :=
      (hasDerivAt_id x).mul ((hf 1).differentiableAt one_ne_zero).hasDerivAt
    rw [iteratedDeriv_one, hd.deriv, iteratedDeriv_one, iteratedDeriv_zero]
    ring
  | m + 1, hf => by
    have hf_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
      ((hf 1).eventually (by decide)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero
    have hder_ev : deriv (fun t : ℝ ↦ t * f t) =ᶠ[𝓝 x] fun t ↦ f t + t * deriv f t := by
      filter_upwards [hf_ev] with t ht
      have hd_t : HasDerivAt (fun v : ℝ ↦ v * f v) (1 * f t + t * deriv f t) t :=
        (hasDerivAt_id t).mul ht.hasDerivAt
      rw [hd_t.deriv]
      ring
    have hdf : ∀ n : ℕ, ContDiffAt ℝ (↑n) (deriv f) x := fun n ↦ contDiffAt_deriv (hf (n + 1))
    have hcd : ContDiffAt ℝ (↑(m + 1)) (fun t : ℝ ↦ t * deriv f t) x :=
      contDiffAt_id.mul (hdf (m + 1))
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq (m + 1) hder_ev,
      iteratedDeriv_fun_add (hf (m + 1)) hcd,
      iteratedDeriv_id_mul_succ m hdf, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
    push_cast
    ring

private lemma iteratedDeriv_sq_mul_zero {f : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiffAt ℝ (↑n) f 0)
    {j : ℕ} (hj : 2 ≤ j) :
    iteratedDeriv j (fun t : ℝ ↦ t ^ 2 * f t) 0 =
      (j : ℝ) * ((j : ℝ) - 1) * iteratedDeriv (j - 2) f 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  have htf : ∀ n : ℕ, ContDiffAt ℝ (↑n) (fun t : ℝ ↦ t * f t) 0 :=
    fun n ↦ contDiffAt_id.mul (hf n)
  rw [show (fun t : ℝ ↦ t ^ 2 * f t) = fun t ↦ t * (t * f t) from funext fun _ ↦ by ring,
    iteratedDeriv_id_mul_succ (m + 1) htf, iteratedDeriv_id_mul_succ m hf]
  push_cast
  ring

private lemma iteratedDeriv_id_mul_deriv_zero {f : ℝ → ℝ}
    (hf : ∀ n : ℕ, ContDiffAt ℝ (↑n) f 0) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ t * deriv f t) 0 = (j : ℝ) * iteratedDeriv j f 0 := by
  rcases j with _ | m
  · simp
  · rw [iteratedDeriv_id_mul_succ m (fun n ↦ contDiffAt_deriv (hf (n + 1))),
      zero_mul, zero_add, ← iteratedDeriv_succ']
    push_cast
    rfl

private lemma iteratedDeriv_comp_eq_zero_of_le :
    ∀ (N : ℕ) (ϕ ψ : ℝ → ℝ),
      (∀ n : ℕ, ContDiffAt ℝ (↑n) ϕ 0) → (∀ n : ℕ, ContDiffAt ℝ (↑n) ψ 0) → ψ 0 = 0 →
      (∀ k ≤ N, iteratedDeriv k ϕ 0 = 0) →
      ∀ j ≤ N, iteratedDeriv j (ϕ ∘ ψ) 0 = 0
  | 0, ϕ, ψ, _, _, hψ0, hϕ, j, hj => by
    obtain rfl : j = 0 := by omega
    have h0 := hϕ 0 le_rfl; rw [iteratedDeriv_zero] at h0; simp [Function.comp_apply, hψ0, h0]
  | N + 1, ϕ, ψ, _, _, hψ0, hϕ, 0, _ => by
    have h0 := hϕ 0 (by omega); rw [iteratedDeriv_zero] at h0; simp [Function.comp_apply, hψ0, h0]
  | N + 1, ϕ, ψ, hϕ_cd, hψ_cd, hψ0, hϕ, j + 1, hj => by
    have hϕ_ev : ∀ᶠ y in 𝓝 (0 : ℝ), DifferentiableAt ℝ ϕ y :=
      ((hϕ_cd 1).eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
    have hψ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ t :=
      ((hψ_cd 1).eventually (by decide)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero
    have hcomp_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ ϕ (ψ t) :=
      (hψ_cd 0).continuousAt.eventually (by rw [hψ0]; exact hϕ_ev)
    have hderiv_ev : deriv (ϕ ∘ ψ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ deriv ϕ (ψ t) * deriv ψ t := by
      filter_upwards [hcomp_diff, hψ_ev] with t ht1 ht2
      exact (ht1.hasDerivAt.comp t ht2.hasDerivAt).deriv
    have hdϕ : ∀ n : ℕ, ContDiffAt ℝ (↑n) (deriv ϕ) 0 := fun n ↦ contDiffAt_deriv (hϕ_cd (n + 1))
    have hdψ : ∀ n : ℕ, ContDiffAt ℝ (↑n) (deriv ψ) 0 := fun n ↦ contDiffAt_deriv (hψ_cd (n + 1))
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq j hderiv_ev,
      show (fun t ↦ deriv ϕ (ψ t) * deriv ψ t) = (fun t ↦ deriv ϕ (ψ t)) * deriv ψ from rfl,
      iteratedDeriv_mul ((hψ0.symm ▸ hdϕ j).comp 0 (hψ_cd j)) (hdψ j)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hih := iteratedDeriv_comp_eq_zero_of_le N (deriv ϕ) ψ hdϕ hψ_cd hψ0
      (fun k hk ↦ by rw [← iteratedDeriv_succ']; exact hϕ (k + 1) (by omega)) i (by omega)
    change ↑(j.choose i) * iteratedDeriv i (deriv ϕ ∘ ψ) 0 *
      iteratedDeriv (j - i) (deriv ψ) 0 = 0
    rw [hih, mul_zero, zero_mul]

private lemma iteratedDeriv_comp_taylor_eq {f P ψ : ℝ → ℝ} {n : ℕ}
    (hf : ∀ m : ℕ, ContDiffAt ℝ (↑m) f 0) (hP : ∀ m : ℕ, ContDiffAt ℝ (↑m) P 0)
    (hψ : ∀ m : ℕ, ContDiffAt ℝ (↑m) ψ 0) (hψ0 : ψ 0 = 0)
    (hmatch : ∀ m ≤ n, iteratedDeriv m f 0 = iteratedDeriv m P 0) :
    iteratedDeriv n (fun t ↦ f (ψ t)) 0 = iteratedDeriv n (fun t ↦ P (ψ t)) 0 := by
  let ϕ : ℝ → ℝ := fun s ↦ f s - P s
  have hcomp := iteratedDeriv_comp_eq_zero_of_le n ϕ ψ (fun m ↦ (hf m).sub (hP m)) hψ hψ0
    (fun m hm ↦ by dsimp only [ϕ]; rw [iteratedDeriv_fun_sub (hf m) (hP m), hmatch m hm, sub_self])
    n le_rfl
  change iteratedDeriv n (fun t ↦ f (ψ t) - P (ψ t)) 0 = 0 at hcomp
  rwa [iteratedDeriv_fun_sub ((hψ0.symm ▸ hf n).comp 0 (hψ n))
    ((hψ0.symm ▸ hP n).comp 0 (hψ n)), sub_eq_zero] at hcomp

private lemma taylor_poly_quad_match {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hφ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Set.Ioi 0)) (N : ℕ) (P : Polynomial ℝ)
    (hP : ∀ m ≤ N, P.coeff m = iteratedDeriv m φ (r ^ 2) / (m.factorial : ℝ))
    (x : ℝ) {n : ℕ} (hn : n ≤ N) :
    iteratedDeriv n (fun t : ℝ ↦ P.eval (t ^ 2 - 2 * r * t * x)) 0 =
      iteratedDeriv n (fun t : ℝ ↦ φ (r ^ 2 - 2 * r * t * x + t ^ 2)) 0 := by
  have hφ_shift : ∀ m : ℕ, ContDiffAt ℝ (↑m) (fun s : ℝ ↦ φ (r ^ 2 + s)) 0 := fun m ↦
    (by simpa using contDiffAt_Ioi_nat hφ (sq_pos_of_pos hr) m :
      ContDiffAt ℝ (↑m) φ (r ^ 2 + 0)).comp 0 (by fun_prop)
  have hmatch : ∀ m ≤ n, iteratedDeriv m (fun s : ℝ ↦ φ (r ^ 2 + s)) 0 =
      iteratedDeriv m (fun s : ℝ ↦ P.eval s) 0 := fun m hm ↦ by
    simp only [iteratedDeriv_comp_const_add, add_zero, iteratedDeriv_poly_eval_zero,
      hP m (hm.trans hn)]
    rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  have heq := (iteratedDeriv_comp_taylor_eq hφ_shift (fun m ↦ contDiffAt_poly_eval P m 0)
    (fun m ↦ by fun_prop) (ψ := fun t : ℝ ↦ t ^ 2 - 2 * r * t * x) (by ring) hmatch).symm
  rw [show (fun t : ℝ ↦ φ (r ^ 2 - 2 * r * t * x + t ^ 2)) =
    fun t ↦ φ (r ^ 2 + (t ^ 2 - 2 * r * t * x)) from funext fun _ ↦ by ring_nf]
  exact heq

private noncomputable def gegenbauerDiffOp (d : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  (1 - Polynomial.X ^ 2) * P.derivative.derivative -
    Polynomial.C ((d : ℝ) - 1) * Polynomial.X * P.derivative

private lemma gegenbauerDiffOp_zero (d : ℕ) : gegenbauerDiffOp d 0 = 0 := by
  dsimp only [gegenbauerDiffOp]; simp

private lemma gegenbauerDiffOp_add (d : ℕ) (P Q : Polynomial ℝ) :
    gegenbauerDiffOp d (P + Q) = gegenbauerDiffOp d P + gegenbauerDiffOp d Q := by
  dsimp only [gegenbauerDiffOp]; simp only [Polynomial.derivative_add]; ring

private lemma gegenbauerDiffOp_C_mul (d : ℕ) (c : ℝ) (P : Polynomial ℝ) :
    gegenbauerDiffOp d (Polynomial.C c * P) = Polynomial.C c * gegenbauerDiffOp d P := by
  dsimp only [gegenbauerDiffOp]; simp only [Polynomial.derivative_C_mul]; ring

private lemma gegenbauerDiffOp_gegenbauerPoly (d k : ℕ) :
    gegenbauerDiffOp d (Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k) =
      -Polynomial.C ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 2)) *
        Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k := by
  have hode := Polynomial.gegenbauerPoly_ode ℝ (alphaOfDim d) k
  rw [show 2 * alphaOfDim d + 1 = (d : ℝ) - 1 by rw [alphaOfDim_def]; ring,
    show (k : ℝ) + 2 * alphaOfDim d = (k : ℝ) + (d : ℝ) - 2 by rw [alphaOfDim_def]; ring] at hode
  dsimp only [gegenbauerDiffOp]
  linear_combination hode

private noncomputable def compQuadPoly (T : Polynomial ℝ) (r t : ℝ) : Polynomial ℝ :=
  T.comp (Polynomial.C (t ^ 2) - Polynomial.C (2 * r * t) * Polynomial.X)

private lemma compQuadPoly_eval (T : Polynomial ℝ) (r t x : ℝ) :
    (compQuadPoly T r t).eval x = T.eval (t ^ 2 - 2 * r * t * x) := by
  dsimp only [compQuadPoly]; simp [Polynomial.eval_comp]

private noncomputable def quadTerm (T : Polynomial ℝ) (r : ℝ) (m b : ℕ) : Polynomial ℝ :=
  Polynomial.C (T.coeff m * (m.choose b : ℝ) * (-2 * r) ^ (m - b)) *
    Polynomial.X ^ (m - b)

private lemma compQuadPoly_eq_sum (T : Polynomial ℝ) (r t : ℝ) :
    compQuadPoly T r t =
      ∑ m ∈ Finset.range (T.natDegree + 1), ∑ b ∈ Finset.range (m + 1),
        Polynomial.C (t ^ (m + b)) * quadTerm T r m b := by
  dsimp only [compQuadPoly]
  conv_lhs => rw [T.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    show Polynomial.C (t ^ 2) - Polynomial.C (2 * r * t) * Polynomial.X =
      Polynomial.C (t ^ 2) + Polynomial.C (-2 * r * t) * Polynomial.X by
      simp only [map_neg, map_mul]; ring,
    add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have h1 : (Polynomial.C (t ^ 2)) ^ b = Polynomial.C (t ^ (2 * b)) := by
    rw [← map_pow, ← pow_mul]
  have h2 : (Polynomial.C (-2 * r * t) * Polynomial.X) ^ (m - b) =
      Polynomial.C ((-2 * r) ^ (m - b) * t ^ (m - b)) * Polynomial.X ^ (m - b) := by
    rw [mul_pow, ← map_pow, mul_pow]
  have hpow : t ^ (2 * b) * t ^ (m - b) = t ^ (m + b) := by
    rw [← pow_add, show 2 * b + (m - b) = m + b by omega]
  rw [h1, h2, ← Polynomial.C_eq_natCast, ← hpow]
  dsimp only [quadTerm]
  simp only [map_mul]
  ring

private noncomputable def coeffQuadPoly (T : Polynomial ℝ) (r : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range (T.natDegree + 1), ∑ b ∈ Finset.range (m + 1),
    if m + b = n then quadTerm T r m b else 0

private lemma compQuadPoly_lin_op_eval (L : Polynomial ℝ → Polynomial ℝ)
    (hL0 : L 0 = 0) (hL_add : ∀ P Q, L (P + Q) = L P + L Q)
    (hL_C : ∀ c P, L (Polynomial.C c * P) = Polynomial.C c * L P)
    (T : Polynomial ℝ) (r x : ℝ) :
    (fun t ↦ (L (compQuadPoly T r t)).eval x) =
      fun t ↦ ∑ m ∈ Finset.range (T.natDegree + 1), ∑ b ∈ Finset.range (m + 1),
        t ^ (m + b) * (L (quadTerm T r m b)).eval x := by
  ext t
  rw [compQuadPoly_eq_sum, lin_op_sum L hL0 hL_add, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [lin_op_sum L hL0 hL_add, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [hL_C, Polynomial.eval_mul, Polynomial.eval_C]

private lemma contDiffAt_compQuadPoly_lin_op (L : Polynomial ℝ → Polynomial ℝ)
    (hL0 : L 0 = 0) (hL_add : ∀ P Q, L (P + Q) = L P + L Q)
    (hL_C : ∀ c P, L (Polynomial.C c * P) = Polynomial.C c * L P)
    (T : Polynomial ℝ) (r x : ℝ) (n : ℕ) :
    ContDiffAt ℝ (↑n) (fun t ↦ (L (compQuadPoly T r t)).eval x) 0 := by
  rw [compQuadPoly_lin_op_eval L hL0 hL_add hL_C]
  exact ContDiffAt.sum fun _ _ ↦ ContDiffAt.sum fun _ _ ↦ by fun_prop

private lemma iteratedDeriv_compQuadPoly_lin_op_zero (L : Polynomial ℝ → Polynomial ℝ)
    (hL0 : L 0 = 0) (hL_add : ∀ P Q, L (P + Q) = L P + L Q)
    (hL_C : ∀ c P, L (Polynomial.C c * P) = Polynomial.C c * L P)
    (T : Polynomial ℝ) (r x : ℝ) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * iteratedDeriv n (fun t ↦ (L (compQuadPoly T r t)).eval x) 0 =
      (L (coeffQuadPoly T r n)).eval x := by
  rw [compQuadPoly_lin_op_eval L hL0 hL_add hL_C,
    iteratedDeriv_finset_sum _ _ n 0 (fun _ _ ↦ by fun_prop), Finset.mul_sum]
  dsimp only [coeffQuadPoly]
  rw [lin_op_sum L hL0 hL_add, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_finset_sum _ _ n 0 (fun _ _ ↦ by fun_prop), Finset.mul_sum,
    lin_op_sum L hL0 hL_add, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [iteratedDeriv_pow_mul_zero]
  by_cases hmb : m + b = n
  · have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [hmb, ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  · simp [hmb, hL0]

private lemma hasDerivAt_poly_comp_quad (P : Polynomial ℝ) (r x t : ℝ) :
    HasDerivAt (fun v : ℝ ↦ P.eval (v ^ 2 - 2 * r * v * x))
      (P.derivative.eval (t ^ 2 - 2 * r * t * x) * (2 * t - 2 * r * x)) t := by
  have ha : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hb : HasDerivAt (fun v : ℝ ↦ 2 * r * v * x) (2 * r * x) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * r)).mul_const x
  exact HasDerivAt.comp (h₂ := fun y : ℝ ↦ P.eval y) t
    (hasDerivAt_poly_eval P (t ^ 2 - 2 * r * t * x)) (ha.fun_sub hb)

private lemma gegenbauerDiffOp_compQuadPoly_add_t_eq (d : ℕ) (T : Polynomial ℝ) (r t x : ℝ) :
    t ^ 2 * iteratedDeriv 2 (fun u : ℝ ↦ T.eval (u ^ 2 - 2 * r * u * x)) t +
      ((d : ℝ) - 1) * t * deriv (fun u : ℝ ↦ T.eval (u ^ 2 - 2 * r * u * x)) t +
      (gegenbauerDiffOp d (compQuadPoly T r t)).eval x -
      t ^ 2 * T.eval (t ^ 2 - 2 * r * t * x) =
    t ^ 2 * (4 * (r ^ 2 + (t ^ 2 - 2 * r * t * x)) *
        T.derivative.derivative.eval (t ^ 2 - 2 * r * t * x) +
      2 * (d : ℝ) * T.derivative.eval (t ^ 2 - 2 * r * t * x) -
      T.eval (t ^ 2 - 2 * r * t * x)) := by
  have hfirst : ∀ u : ℝ, deriv (fun v : ℝ ↦ T.eval (v ^ 2 - 2 * r * v * x)) u =
      (2 * u - 2 * r * x) * T.derivative.eval (u ^ 2 - 2 * r * u * x) := fun u ↦ by
    rw [(hasDerivAt_poly_comp_quad T r x u).deriv, mul_comm]
  have hsecond : iteratedDeriv 2 (fun v : ℝ ↦ T.eval (v ^ 2 - 2 * r * v * x)) t =
      2 * T.derivative.eval (t ^ 2 - 2 * r * t * x) +
        (2 * t - 2 * r * x) ^ 2 * T.derivative.derivative.eval (t ^ 2 - 2 * r * t * x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hfirst]
    have hl : HasDerivAt (fun u : ℝ ↦ 2 * u - 2 * r * x) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (2 * r * x)
    rw [(hl.fun_mul (hasDerivAt_poly_comp_quad T.derivative r x t)).deriv]
    ring
  have hp' : (Polynomial.C (t ^ 2) - Polynomial.C (2 * r * t) * Polynomial.X).derivative =
      Polynomial.C (-2 * r * t) := by simp [Polynomial.derivative_sub]
  have hxd1 : (compQuadPoly T r t).derivative = Polynomial.C (-2 * r * t) *
      (T.derivative.comp (Polynomial.C (t ^ 2) - Polynomial.C (2 * r * t) * Polynomial.X)) := by
    dsimp only [compQuadPoly]; rw [Polynomial.derivative_comp, hp', mul_comm]
  have hxd2 : (compQuadPoly T r t).derivative.derivative = Polynomial.C (4 * r ^ 2 * t ^ 2) *
      (T.derivative.derivative.comp
        (Polynomial.C (t ^ 2) - Polynomial.C (2 * r * t) * Polynomial.X)) := by
    rw [hxd1, Polynomial.derivative_C_mul, Polynomial.derivative_comp, hp', ← mul_assoc, ← map_mul]
    congr 2; ring
  have hxg : (gegenbauerDiffOp d (compQuadPoly T r t)).eval x =
      (1 - x ^ 2) * (4 * r ^ 2 * t ^ 2) *
          T.derivative.derivative.eval (t ^ 2 - 2 * r * t * x) -
        ((d : ℝ) - 1) * x * (-2 * r * t) * T.derivative.eval (t ^ 2 - 2 * r * t * x) := by
    dsimp only [gegenbauerDiffOp]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hxd2, hxd1]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X]
    ring
  rw [hsecond, hfirst t, hxg]
  ring

private lemma radial_comp_taylor_eq_gegenbauer {d : ℕ} (hd : 3 ≤ d) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) (n : ℕ) (x : ℝ) :
    (n.factorial : ℝ)⁻¹ * iteratedDeriv n (fun t : ℝ ↦ φ (r ^ 2 - 2 * r * t * x + t ^ 2)) 0 =
      ∑ k' ∈ Finset.range (n + 1),
        radialGegenbauerRFactor (fun y ↦ φ (y ^ 2)) d k' n r * gegenbauerEval d k' x := by
  let K : ℝ → ℝ := fun y ↦ φ (y ^ 2)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero, mul_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_mul,
      zero_add, Finset.range_one, Finset.sum_singleton, radialGegenbauerRFactor_def, ↓reduceIte,
      gegenbauerEval_zero, mul_one]
    congr 1; ring
  · have hK_infty : ContDiffOn ℝ (↑(⊤ : ℕ∞)) K {y | y ≠ 0} :=
      hφ.comp (contDiffOn_id.pow 2) fun _ hy ↦ sq_pos_of_ne_zero hy
    have hK_cd : ContDiffOn ℝ (↑n) K {y | y ≠ 0} := hK_infty.of_le (by exact_mod_cast le_top)
    have hpos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < r ^ 2 - 2 * r * t * x + t ^ 2 :=
      (show ContinuousAt (fun t : ℝ ↦ r ^ 2 - 2 * r * t * x + t ^ 2) 0 by fun_prop).eventually
        (Ioi_mem_nhds (by simpa using sq_pos_of_pos hr))
    have hcomp_ev : (fun t : ℝ ↦ φ (r ^ 2 - 2 * r * t * x + t ^ 2)) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ K (r * Real.sqrt (1 + epsOfAngle t r x)) := by
      filter_upwards [hpos_ev] with t ht
      have harg : 1 + epsOfAngle t r x = (r ^ 2 - 2 * r * t * x + t ^ 2) / r ^ 2 := by
        rw [epsOfAngle_def]; field_simp [hr.ne']; ring
      have hsq : (r * Real.sqrt (1 + epsOfAngle t r x)) ^ 2 = r ^ 2 - 2 * r * t * x + t ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by rw [harg]; positivity), harg]; field_simp [hr.ne']
      dsimp only [K]; rw [hsq]
    let g : ℝ → ℝ := fun ε ↦ K (r * Real.sqrt (1 + ε))
    have hg_cd : ∀ m : ℕ, ContDiffAt ℝ (↑m) g 0 := fun m ↦
      ((hK_infty.of_le (by exact_mod_cast le_top)).contDiffAt
        (isOpen_ne.mem_nhds (by simp [hr.ne']))).comp (g := K) 0
        (contDiffAt_const.mul ((Real.contDiffAt_sqrt (by norm_num)).comp 0 (by fun_prop)))
    have hψ_cd : ∀ m : ℕ, ContDiffAt ℝ (↑m) (fun t : ℝ ↦ epsOfAngle t r x) 0 := fun m ↦ by
      rw [show (fun t : ℝ ↦ epsOfAngle t r x) = fun t ↦ (t / r) * (t / r - 2 * x) from
        funext fun t ↦ epsOfAngle_def t r x]
      fun_prop
    have hP_cd : ∀ m : ℕ, ContDiffAt ℝ (↑m)
        (fun ε : ℝ ↦ ∑ i ∈ Finset.range (n + 1), ε ^ i / (i.factorial : ℝ) * iteratedDeriv i g 0)
        0 := fun m ↦ ContDiffAt.sum fun i _ ↦ (((contDiffAt_id.pow i).div_const _).mul
          contDiffAt_const)
    have hmatch : ∀ m ≤ n, iteratedDeriv m g 0 = iteratedDeriv m (fun ε : ℝ ↦
        ∑ i ∈ Finset.range (n + 1), ε ^ i / (i.factorial : ℝ) * iteratedDeriv i g 0) 0 := by
      intro m hm
      rw [iteratedDeriv_finset_sum _ _ m 0 (fun _ _ ↦ by fun_prop), Finset.sum_eq_single m]
      · rw [show (fun ε : ℝ ↦ ε ^ m / (m.factorial : ℝ) * iteratedDeriv m g 0) =
            fun ε ↦ ε ^ m * ((m.factorial : ℝ)⁻¹ * iteratedDeriv m g 0) from funext fun _ ↦ by ring,
          iteratedDeriv_pow_mul_zero, ite_eq_left rfl, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]
      · intro i _ him
        rw [show (fun ε : ℝ ↦ ε ^ i / (i.factorial : ℝ) * iteratedDeriv i g 0) =
            fun ε ↦ ε ^ i * ((i.factorial : ℝ)⁻¹ * iteratedDeriv i g 0) from funext fun _ ↦ by ring,
          iteratedDeriv_pow_mul_zero, ite_eq_right him]
      · intro hm_not; exact absurd (Finset.mem_range.mpr (by omega)) hm_not
    have hcomp_eq := iteratedDeriv_comp_taylor_eq hg_cd hP_cd hψ_cd
      (by rw [epsOfAngle_def]; ring) hmatch
    let cTerm : ℕ → ℕ → ℝ := fun k' j' ↦
      ∑ m' ∈ Finset.Icc 1 (min j' n),
        iteratedDeriv m' K r * r ^ ((m' : ℤ) - (j' : ℤ)) *
          ∑ n' ∈ Finset.Icc (max ((j' + k') / 2) m') (min j' n),
            cosChangeCoeff d k' (2 * n' - j') * (-2 : ℝ) ^ (2 * n' - j') *
              ((n'.choose (2 * n' - j') : ℝ) / (n'.factorial : ℝ)) * bellSqrtCoeff n' m'
    have hrear : (fun t : ℝ ↦ ∑ m ∈ Finset.range (n + 1),
          (epsOfAngle t r x) ^ m / (m.factorial : ℝ) * iteratedDeriv m g 0) =
        fun t : ℝ ↦ K r + ∑ k' ∈ Finset.range (2 * n + 1), gegenbauerEval d k' x *
          ∑ j' ∈ Finset.Icc (max 1 k') (2 * n),
            if (j' - k') % 2 = 0 then t ^ j' * cTerm k' j' else 0 := by
      ext t; dsimp only [g, cTerm]; exact taylor_partial_eq_gegenbauer_rearranged hd hr n hK_cd
    have hcd_sum : ContDiffAt ℝ (↑n)
        (fun t : ℝ ↦ ∑ k' ∈ Finset.range (2 * n + 1), gegenbauerEval d k' x *
          ∑ j' ∈ Finset.Icc (max 1 k') (2 * n),
            if (j' - k') % 2 = 0 then t ^ j' * cTerm k' j' else 0) 0 :=
      ContDiffAt.sum fun _ _ ↦
        contDiffAt_const.mul (ContDiffAt.sum fun _ _ ↦ by split_ifs <;> fun_prop)
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hcomp_ev, hcomp_eq, hrear,
      iteratedDeriv_fun_add contDiffAt_const hcd_sum, iteratedDeriv_const,
      ite_eq_right hn0, zero_add,
      iteratedDeriv_finset_sum _ _ n 0 (fun _ _ ↦
        contDiffAt_const.mul (ContDiffAt.sum fun _ _ ↦ by split_ifs <;> fun_prop))]
    have hterm : ∀ k' ∈ Finset.range (2 * n + 1),
        iteratedDeriv n (fun t : ℝ ↦ gegenbauerEval d k' x *
          ∑ j' ∈ Finset.Icc (max 1 k') (2 * n),
            if (j' - k') % 2 = 0 then t ^ j' * cTerm k' j' else 0) 0 =
        (n.factorial : ℝ) *
          (if k' ≤ n then radialGegenbauerRFactor K d k' n r * gegenbauerEval d k' x else 0) := by
      intro k' _
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_finset_sum _ _ n 0 (fun _ _ ↦ by split_ifs <;> fun_prop)]
      by_cases hkn : k' ≤ n
      · simp only [hkn, ↓reduceIte]
        rw [Finset.sum_eq_single n]
        · by_cases hev : (n - k') % 2 = 0
          · simp only [hev, ↓reduceIte, iteratedDeriv_pow_mul_zero]
            have hrad : radialGegenbauerRFactor K d k' n r = cTerm k' n := by
              rw [radialGegenbauerRFactor_def]
              simp only [hn0, ↓reduceIte]
              dsimp only [cTerm]
              simp only [min_self]
              refine Finset.sum_congr rfl fun m' hm' ↦ ?_
              rw [Finset.mem_Icc] at hm'
              rw [tBarCoeff_def]
              simp only [hkn, hev, hm'.1, hm'.2, and_self, ↓reduceIte]
            rw [hrad]; ring
          · simp only [hev, ↓reduceIte, iteratedDeriv_const, ite_self, mul_zero]
            rw [radialGegenbauerRFactor_of_odd_diff hkn hev r, zero_mul, mul_zero]
        · intro j' _ hj'
          by_cases hev : (j' - k') % 2 = 0
          · simp only [hev, ↓reduceIte, iteratedDeriv_pow_mul_zero, ite_eq_right hj']
          · simp [hev]
        · intro hn_not; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hn_not
      · simp only [hkn, ↓reduceIte, mul_zero]
        have hzero : ∑ j' ∈ Finset.Icc (max 1 k') (2 * n),
            iteratedDeriv n (fun t : ℝ ↦ if (j' - k') % 2 = 0 then t ^ j' * cTerm k' j' else 0)
              0 = 0 := Finset.sum_eq_zero fun j' hj' ↦ by
          have hj'_ge : k' ≤ j' := by have := (Finset.mem_Icc.mp hj').1; omega
          by_cases hev : (j' - k') % 2 = 0
          · simp only [hev, ↓reduceIte, iteratedDeriv_pow_mul_zero]
            rw [ite_eq_right (by omega)]
          · simp [hev]
        rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul,
      ← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ 2 * n + 1)) fun k' _ hk_not ↦ by
        rw [Finset.mem_range] at hk_not; simp [show ¬ (k' ≤ n) by omega]]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hkn : k' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
    dsimp only [K]; simp [hkn]

private lemma radialHelmholtz_taylor_coeff_eq {d : ℕ} {φ ψ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Set.Ioi 0))
    (hψ : ∀ u > 0, ψ u = radialHelmholtzOp d φ u)
    {r : ℝ} (hr : 0 < r) {j : ℕ} (hj : 2 ≤ j) {m : ℕ} (hm : m ≤ j - 2) :
    let T : Polynomial ℝ := ∑ i ∈ Finset.range (j + 1),
      Polynomial.C (iteratedDeriv i φ (r ^ 2) / (i.factorial : ℝ)) * Polynomial.X ^ i
    let U : Polynomial ℝ := 4 * (Polynomial.C (r ^ 2) + Polynomial.X) * T.derivative.derivative +
      Polynomial.C (2 * (d : ℝ)) * T.derivative - T
    U.coeff m = iteratedDeriv m ψ (r ^ 2) / (m.factorial : ℝ) := by
  intro T U
  have hT_coeff : ∀ n : ℕ, T.coeff n =
      if n ≤ j then iteratedDeriv n φ (r ^ 2) / (n.factorial : ℝ) else 0 := fun n ↦ by
    dsimp only [T]
    rw [poly_coeff_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hnj : n ≤ j
    · rw [Finset.sum_eq_single n]
      · simp [hnj]
      · intro i _ hin; simp [hin.symm]
      · intro hn_not; exact absurd (Finset.mem_range.mpr (by omega)) hn_not
    · simp only [hnj, ↓reduceIte]
      exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right
        (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega)
  have hU_eq : U = Polynomial.C (4 * r ^ 2) * T.derivative.derivative +
      Polynomial.C (4 : ℝ) * (Polynomial.X * T.derivative.derivative) +
      Polynomial.C (2 * (d : ℝ)) * T.derivative - T := by
    dsimp only [U]; simp only [map_mul, map_ofNat, map_pow]; ring
  have hx_coeff : (Polynomial.X * T.derivative.derivative).coeff m =
      (m : ℝ) * (m + 1 : ℝ) * T.coeff (m + 1) := by
    rcases m with _ | m
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      push_cast; ring
  have hU_coeff : U.coeff m =
      4 * r ^ 2 * ((m + 1 : ℝ) * (m + 2 : ℝ) * T.coeff (m + 2)) +
        4 * ((m : ℝ) * (m + 1 : ℝ) * T.coeff (m + 1)) +
        2 * (d : ℝ) * ((m + 1 : ℝ) * T.coeff (m + 1)) - T.coeff m := by
    rw [hU_eq, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hx_coeff,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    push_cast; ring
  rw [hU_coeff, hT_coeff m, hT_coeff (m + 1), hT_coeff (m + 2)]
  simp only [show m ≤ j by omega, show m + 1 ≤ j by omega, show m + 2 ≤ j by omega, ↓reduceIte]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hev : ψ =ᶠ[𝓝 (r ^ 2)] radialHelmholtzOp d φ :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr2) fun u hu ↦ hψ u hu
  rw [Filter.EventuallyEq.iteratedDeriv_eq m hev,
    show radialHelmholtzOp d φ =
      fun u ↦ 4 * u * iteratedDeriv 2 φ u + 2 * (d : ℝ) * deriv φ u - φ u from rfl]
  have h1_cd : ContDiffAt ℝ (↑m) (fun u ↦ 4 * u * iteratedDeriv 2 φ u) (r ^ 2) :=
    (contDiffAt_const.mul contDiffAt_id).mul
      (contDiffAt_Ioi_nat (contDiffOn_iteratedDeriv_Ioi 2 hφ) hr2 m)
  have h2_cd : ContDiffAt ℝ (↑m) (fun u ↦ 2 * (d : ℝ) * deriv φ u) (r ^ 2) :=
    contDiffAt_const.mul (contDiffAt_Ioi_nat (contDiffOn_deriv_Ioi hφ) hr2 m)
  rw [iteratedDeriv_fun_sub (h1_cd.add h2_cd) (contDiffAt_Ioi_nat hφ hr2 m),
    iteratedDeriv_fun_add h1_cd h2_cd, iteratedDeriv_const_mul_field,
    show iteratedDeriv m (deriv φ) (r ^ 2) = iteratedDeriv (m + 1) φ (r ^ 2) by
      rw [← iteratedDeriv_succ']]
  have hmul : iteratedDeriv m (fun u ↦ 4 * u * iteratedDeriv 2 φ u) (r ^ 2) =
      4 * r ^ 2 * iteratedDeriv (m + 2) φ (r ^ 2) +
        4 * (m : ℝ) * iteratedDeriv (m + 1) φ (r ^ 2) := by
    rw [show (fun u ↦ 4 * u * iteratedDeriv 2 φ u) =
      fun u ↦ 4 * (u * iteratedDeriv 2 φ u) from funext fun _ ↦ by ring,
      iteratedDeriv_const_mul_field]
    rcases m with _ | m
    · simp; ring
    · rw [iteratedDeriv_id_mul_succ m (fun k ↦ contDiffAt_Ioi_nat
        (contDiffOn_iteratedDeriv_Ioi 2 hφ) hr2 k),
        iteratedDeriv_iteratedDeriv, iteratedDeriv_iteratedDeriv]
      push_cast; ring
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hm2 : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hm1]; push_cast; ring
  rw [hmul, hm1, hm2]
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hm0, hm1_ne, hm2_ne]

/-- **Radial Helmholtz recurrence**: for `d ≥ 3`, smooth `φ` on `Set.Ioi 0`, and
`ψ u = radialHelmholtzOp d φ u` for `u > 0`, let `K(y) = φ (y ^ 2)` and `K'(y) = ψ (y ^ 2)`.
Then for every `k, j : ℕ` with `k + 2 ≤ j` and every `r > 0`,
`(j - k)(j + k + d - 2) \overline{\mathcal{K}}_j^{(k)}[K](r) -
  \overline{\mathcal{K}}_{j-2}^{(k)}[K](r) = \overline{\mathcal{K}}_{j-2}^{(k)}[K'](r)`. -/
theorem radialGegenbauerRFactor_helmholtz_recurrence {d : ℕ} (hd : 3 ≤ d) {φ ψ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) φ (Set.Ioi 0))
    (hψ : ∀ u > 0, ψ u = radialHelmholtzOp d φ u)
    (k j : ℕ) (hkj : k + 2 ≤ j) {r : ℝ} (hr : 0 < r) :
    ((j - k : ℕ) : ℝ) * ((j + k + d - 2 : ℕ) : ℝ) *
        radialGegenbauerRFactor (fun y ↦ φ (y ^ 2)) d k j r -
      radialGegenbauerRFactor (fun y ↦ φ (y ^ 2)) d k (j - 2) r =
    radialGegenbauerRFactor (fun y ↦ ψ (y ^ 2)) d k (j - 2) r := by
  have hj2 : 2 ≤ j := by omega
  have hψ_cd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) ψ (Set.Ioi 0) := by
    rw [isOpen_Ioi.contDiffOn_iff]
    intro u hu
    exact ((isOpen_Ioi.contDiffOn_iff.mp
      (contDiffOn_radialHelmholtzOp hφ)) hu).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hv ↦ hψ _ hv)
  let T : Polynomial ℝ := ∑ i ∈ Finset.range (j + 1),
    Polynomial.C (iteratedDeriv i φ (r ^ 2) / (i.factorial : ℝ)) * Polynomial.X ^ i
  let U : Polynomial ℝ := 4 * (Polynomial.C (r ^ 2) + Polynomial.X) * T.derivative.derivative +
    Polynomial.C (2 * (d : ℝ)) * T.derivative - T
  have hT_coeff : ∀ m ≤ j, T.coeff m = iteratedDeriv m φ (r ^ 2) / (m.factorial : ℝ) := by
    intro m hm
    dsimp only [T]
    rw [poly_coeff_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro i _ him; simp [him.symm]
    · intro hm_not; exact absurd (Finset.mem_range.mpr (by omega)) hm_not
  have hT_match : ∀ x : ℝ, ∀ n ≤ j,
      iteratedDeriv n (fun t : ℝ ↦ T.eval (t ^ 2 - 2 * r * t * x)) 0 =
        iteratedDeriv n (fun t : ℝ ↦ φ (r ^ 2 - 2 * r * t * x + t ^ 2)) 0 :=
    fun x n hn ↦ taylor_poly_quad_match hr hφ j T hT_coeff x hn
  have hT'_match : ∀ x : ℝ,
      iteratedDeriv (j - 2) (fun t : ℝ ↦ U.eval (t ^ 2 - 2 * r * t * x)) 0 =
        iteratedDeriv (j - 2) (fun t : ℝ ↦ ψ (r ^ 2 - 2 * r * t * x + t ^ 2)) 0 :=
    fun x ↦ taylor_poly_quad_match hr hψ_cd (j - 2) U
      (fun _ hm ↦ radialHelmholtz_taylor_coeff_eq hφ hψ hr hj2 hm) x le_rfl
  let P_j : Polynomial ℝ := ∑ k' ∈ Finset.range (j + 1),
    Polynomial.C (radialGegenbauerRFactor (fun y ↦ φ (y ^ 2)) d k' j r) *
      Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k'
  have hcoeff_j : coeffQuadPoly T r j = P_j := by
    refine Polynomial.funext fun x ↦ ?_
    have hlin := iteratedDeriv_compQuadPoly_lin_op_zero id rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      T r x j
    dsimp only [id_eq] at hlin
    rw [← hlin, show (fun t ↦ (compQuadPoly T r t).eval x) = fun t ↦ T.eval (t ^ 2 - 2 * r * t * x)
      from funext fun t ↦ compQuadPoly_eval T r t x, hT_match x j le_rfl,
      radial_comp_taylor_eq_gegenbauer hd hφ hr j x]
    dsimp only [P_j]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      gegenbauerEval_def]
  have hfac_inv : (j.factorial : ℝ)⁻¹ * ((j : ℝ) * ((j : ℝ) - 1)) =
      ((j - 2).factorial : ℝ)⁻¹ := by
    have hj_eq : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by rw [Nat.cast_sub hj2]; norm_num
    have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j : ℝ) - 1) * ((j - 2).factorial : ℝ) := by
      conv_lhs => rw [show j = (j - 2) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_mul]
      push_cast; rw [hj_eq]; ring
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj1 : (j : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj2]
    have hj2_fac : ((j - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]; field_simp [hj0, hj1, hj2_fac]
  have hpoly_eq : ∀ x : ℝ,
      (∑ k' ∈ Finset.range (j + 1),
        (((j - k' : ℕ) : ℝ) * ((j + k' + d - 2 : ℕ) : ℝ) *
            radialGegenbauerRFactor (fun y ↦ φ (y ^ 2)) d k' j r -
          radialGegenbauerRFactor (fun y ↦ φ (y ^ 2)) d k' (j - 2) r) *
          (Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k').eval x) =
      ∑ k' ∈ Finset.range (j + 1),
        radialGegenbauerRFactor (fun y ↦ ψ (y ^ 2)) d k' (j - 2) r *
          (Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k').eval x := by
    intro x
    let Q : ℝ → ℝ := fun t ↦ T.eval (t ^ 2 - 2 * r * t * x)
    have hQ_cd : ∀ m : ℕ, ContDiffAt ℝ (↑m) Q 0 :=
      fun m ↦ (contDiffAt_poly_eval T m _).comp 0 (by fun_prop)
    have hU_cd : ∀ m : ℕ, ContDiffAt ℝ (↑m) (fun t ↦ U.eval (t ^ 2 - 2 * r * t * x)) 0 :=
      fun m ↦ (contDiffAt_poly_eval U m _).comp 0 (by fun_prop)
    have h_eval_sum : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ (↑(⊤ : ℕ∞)) g (Set.Ioi 0) →
        ∀ m ≤ j, (m.factorial : ℝ)⁻¹ *
            iteratedDeriv m (fun t : ℝ ↦ g (r ^ 2 - 2 * r * t * x + t ^ 2)) 0 =
          ∑ k' ∈ Finset.range (j + 1),
            radialGegenbauerRFactor (fun y ↦ g (y ^ 2)) d k' m r *
              (Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k').eval x := by
      intro g hg m hm
      rw [radial_comp_taylor_eq_gegenbauer hd hg hr m x]
      simp_rw [gegenbauerEval_def]
      exact Finset.sum_subset (Finset.range_mono (by omega)) fun k' _ hk'_not ↦ by
        rw [Finset.mem_range] at hk'_not
        rw [radialGegenbauerRFactor_of_gt (by omega), zero_mul]
    have hU_ev : (fun t : ℝ ↦ 4 * (r ^ 2 + (t ^ 2 - 2 * r * t * x)) *
          T.derivative.derivative.eval (t ^ 2 - 2 * r * t * x) +
        2 * (d : ℝ) * T.derivative.eval (t ^ 2 - 2 * r * t * x) -
        T.eval (t ^ 2 - 2 * r * t * x)) = fun t : ℝ ↦ U.eval (t ^ 2 - 2 * r * t * x) := by
      ext t; dsimp only [U]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_X]
    have h_id : (fun t : ℝ ↦
        t ^ 2 * iteratedDeriv 2 Q t + ((d : ℝ) - 1) * t * deriv Q t +
          (gegenbauerDiffOp d (compQuadPoly T r t)).eval x - t ^ 2 * Q t) =
        fun t : ℝ ↦ t ^ 2 * U.eval (t ^ 2 - 2 * r * t * x) := by
      ext t; rw [gegenbauerDiffOp_compQuadPoly_add_t_eq d T r t x, ← congrFun hU_ev t]
    have h_deriv_eq := congrArg (fun f : ℝ → ℝ ↦ (j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) h_id
    have h_t1_cd : ContDiffAt ℝ (↑j) (fun t ↦ t ^ 2 * iteratedDeriv 2 Q t) 0 :=
      (by fun_prop : ContDiffAt ℝ (↑j) (fun t : ℝ ↦ t ^ 2) 0).mul
        (contDiffAt_iteratedDeriv 2 j (hQ_cd (j + 2)))
    have h_t2_cd : ContDiffAt ℝ (↑j) (fun t ↦ ((d : ℝ) - 1) * t * deriv Q t) 0 :=
      (contDiffAt_const.mul contDiffAt_id).mul (contDiffAt_deriv (hQ_cd (j + 1)))
    have h_t3_cd : ContDiffAt ℝ (↑j)
        (fun t ↦ (gegenbauerDiffOp d (compQuadPoly T r t)).eval x) 0 :=
      contDiffAt_compQuadPoly_lin_op (gegenbauerDiffOp d) (gegenbauerDiffOp_zero d)
        (gegenbauerDiffOp_add d) (gegenbauerDiffOp_C_mul d) T r x j
    have h_t4_cd : ContDiffAt ℝ (↑j) (fun t ↦ t ^ 2 * Q t) 0 :=
      (by fun_prop : ContDiffAt ℝ (↑j) (fun t : ℝ ↦ t ^ 2) 0).mul (hQ_cd j)
    have h_L1 : iteratedDeriv j (fun t ↦ t ^ 2 * iteratedDeriv 2 Q t) 0 =
        (j : ℝ) * ((j : ℝ) - 1) * iteratedDeriv j Q 0 := by
      rw [iteratedDeriv_sq_mul_zero (fun m ↦ contDiffAt_iteratedDeriv 2 m (hQ_cd (m + 2))) hj2,
        iteratedDeriv_iteratedDeriv, show j - 2 + 2 = j by omega]
    have h_L2 : iteratedDeriv j (fun t ↦ ((d : ℝ) - 1) * t * deriv Q t) 0 =
        ((d : ℝ) - 1) * (j : ℝ) * iteratedDeriv j Q 0 := by
      rw [show (fun t ↦ ((d : ℝ) - 1) * t * deriv Q t) =
        fun t ↦ ((d : ℝ) - 1) * (t * deriv Q t) from funext fun _ ↦ by ring,
        iteratedDeriv_const_mul_field, iteratedDeriv_id_mul_deriv_zero hQ_cd j, mul_assoc]
    have h_L3 : (j.factorial : ℝ)⁻¹ *
        iteratedDeriv j (fun t ↦ (gegenbauerDiffOp d (compQuadPoly T r t)).eval x) 0 =
        (gegenbauerDiffOp d P_j).eval x := by
      rw [iteratedDeriv_compQuadPoly_lin_op_zero (gegenbauerDiffOp d) (gegenbauerDiffOp_zero d)
        (gegenbauerDiffOp_add d) (gegenbauerDiffOp_C_mul d) T r x j, hcoeff_j]
    have h_LPj : (gegenbauerDiffOp d P_j).eval x =
        ∑ k' ∈ Finset.range (j + 1), -((k' : ℝ) * ((k' : ℝ) + (d : ℝ) - 2)) *
          radialGegenbauerRFactor (fun y ↦ φ (y ^ 2)) d k' j r *
          (Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k').eval x := by
      dsimp only [P_j]
      rw [lin_op_sum _ (gegenbauerDiffOp_zero d) (gegenbauerDiffOp_add d)]
      simp only [gegenbauerDiffOp_C_mul, gegenbauerDiffOp_gegenbauerPoly, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h_Qj : (j.factorial : ℝ)⁻¹ * iteratedDeriv j Q 0 =
        ∑ k' ∈ Finset.range (j + 1),
          radialGegenbauerRFactor (fun y ↦ φ (y ^ 2)) d k' j r *
            (Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k').eval x := by
      dsimp only [Q]; rw [hT_match x j le_rfl]; exact h_eval_sum hφ j le_rfl
    have h_Qm2 : ((j - 2).factorial : ℝ)⁻¹ * iteratedDeriv (j - 2) Q 0 =
        ∑ k' ∈ Finset.range (j + 1),
          radialGegenbauerRFactor (fun y ↦ φ (y ^ 2)) d k' (j - 2) r *
            (Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k').eval x := by
      dsimp only [Q]; rw [hT_match x (j - 2) (by omega)]; exact h_eval_sum hφ (j - 2) (by omega)
    have h_R : (j.factorial : ℝ)⁻¹ *
        iteratedDeriv j (fun t : ℝ ↦ t ^ 2 * U.eval (t ^ 2 - 2 * r * t * x)) 0 =
        ((j - 2).factorial : ℝ)⁻¹ *
          iteratedDeriv (j - 2) (fun t : ℝ ↦ ψ (r ^ 2 - 2 * r * t * x + t ^ 2)) 0 := by
      rw [iteratedDeriv_sq_mul_zero hU_cd hj2, hT'_match x, ← mul_assoc _ (_ * _), hfac_inv]
    rw [iteratedDeriv_fun_sub ((h_t1_cd.add h_t2_cd).add h_t3_cd) h_t4_cd,
      iteratedDeriv_fun_add (h_t1_cd.add h_t2_cd) h_t3_cd,
      iteratedDeriv_fun_add h_t1_cd h_t2_cd, h_L1, h_L2, iteratedDeriv_sq_mul_zero hQ_cd hj2]
      at h_deriv_eq
    have h_lhs_rewrite : (j.factorial : ℝ)⁻¹ *
        ((j : ℝ) * ((j : ℝ) - 1) * iteratedDeriv j Q 0 +
          ((d : ℝ) - 1) * (j : ℝ) * iteratedDeriv j Q 0 +
          iteratedDeriv j (fun t ↦ (gegenbauerDiffOp d (compQuadPoly T r t)).eval x) 0 -
          (j : ℝ) * ((j : ℝ) - 1) * iteratedDeriv (j - 2) Q 0) =
        ((j : ℝ) * ((j : ℝ) - 1) + ((d : ℝ) - 1) * (j : ℝ)) *
          ((j.factorial : ℝ)⁻¹ * iteratedDeriv j Q 0) +
          (j.factorial : ℝ)⁻¹ *
            iteratedDeriv j (fun t ↦ (gegenbauerDiffOp d (compQuadPoly T r t)).eval x) 0 -
          ((j.factorial : ℝ)⁻¹ * ((j : ℝ) * ((j : ℝ) - 1))) *
            iteratedDeriv (j - 2) Q 0 := by ring
    rw [h_lhs_rewrite, h_L3, hfac_inv, h_LPj, h_Qj, h_Qm2, h_R,
      h_eval_sum hψ_cd (j - 2) (by omega)] at h_deriv_eq
    rw [← h_deriv_eq, Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hk'j : k' ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
    have hcoeff_alg : ((j : ℝ) * ((j : ℝ) - 1) + ((d : ℝ) - 1) * (j : ℝ)) -
        (k' : ℝ) * ((k' : ℝ) + (d : ℝ) - 2) =
        ((j - k' : ℕ) : ℝ) * ((j + k' + d - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk'j, Nat.cast_sub (by omega)]; push_cast; ring
    rw [← hcoeff_alg]; ring
  have hpoly : ∑ k' ∈ Finset.range (j + 1),
      Polynomial.C ((((j - k' : ℕ) : ℝ) * ((j + k' + d - 2 : ℕ) : ℝ) *
          radialGegenbauerRFactor (fun y ↦ φ (y ^ 2)) d k' j r -
        radialGegenbauerRFactor (fun y ↦ φ (y ^ 2)) d k' (j - 2) r) -
        radialGegenbauerRFactor (fun y ↦ ψ (y ^ 2)) d k' (j - 2) r) *
        Polynomial.gegenbauerPoly ℝ (alphaOfDim d) k' = 0 := by
    refine Polynomial.funext fun x ↦ ?_
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    rw [← hpoly_eq x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k' _ ↦ by ring
  have hlin := gegenbauerPoly_linearIndependent (alphaOfDim d) (alphaOfDim_pos hd) j _ hpoly
  exact sub_eq_zero.mp (hlin k (by omega))

end HelmholtzRecurrence

section IterateRankBound

private lemma radialGegenbauerRFactor_congr_Ioi {K₁ K₂ : ℝ → ℝ}
    (h : ∀ y > 0, K₁ y = K₂ y) (d k j : ℕ) {r : ℝ} (hr : 0 < r) :
    radialGegenbauerRFactor K₁ d k j r = radialGegenbauerRFactor K₂ d k j r := by
  have hev : K₁ =ᶠ[𝓝 r] K₂ := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hy ↦ h _ hy
  rw [radialGegenbauerRFactor_def, radialGegenbauerRFactor_def, hev.eq_of_nhds]
  split_ifs with hj hk
  · rfl
  · rfl
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [hev.iteratedDeriv_eq m]

private lemma radialGegenbauerRFactor_zero_of_eq_zero_Ioi {K : ℝ → ℝ}
    (h : ∀ y > 0, K y = 0) (d k j : ℕ) {r : ℝ} (hr : 0 < r) :
    radialGegenbauerRFactor K d k j r = 0 := by
  rw [radialGegenbauerRFactor_congr_Ioi h d k j hr, radialGegenbauerRFactor_def]
  split_ifs <;> simp

/-- **General radial rank bound from iterated Helmholtz annihilation**: if `d ≥ 3`,
`φ 0, ..., φ M` are `C^∞` on `Set.Ioi 0`, `φ (i + 1) = radialHelmholtzOp d (φ i)` on `Set.Ioi 0`
for `i < M`, `φ M = 0` on `Set.Ioi 0`, and `K(y) = φ 0 (y ^ 2)` for `y > 0`, then
`HasRadialRankAtMost K d p k M` holds for all `p, k : ℕ`. -/
theorem hasRadialRankAtMost_of_radialHelmholtz_iterate_zero {d M : ℕ} (hd : 3 ≤ d)
    {φ : ℕ → ℝ → ℝ} (hφ_cd : ∀ i ≤ M, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (φ i) (Set.Ioi 0))
    (hφ_step : ∀ i < M, ∀ u > 0, φ (i + 1) u = radialHelmholtzOp d (φ i) u)
    (hφ_zero : ∀ u > 0, φ M u = 0)
    {K : ℝ → ℝ} (hK : ∀ y > 0, K y = φ 0 (y ^ 2)) (p k : ℕ) :
    HasRadialRankAtMost K d p k M := by
  have h_ind : ∀ u ≤ M, ∃ (F : Fin u → ℝ → ℝ) (C : ℕ → Fin u → ℝ),
      ∀ m : ℕ, ∀ r : ℝ, 0 < r →
        radialGegenbauerRFactor (fun y ↦ φ (M - u) (y ^ 2)) d k (k + 2 * m) r =
          ∑ t : Fin u, C m t * F t r := by
    intro u hu
    induction u with
    | zero =>
      refine ⟨Fin.elim0, fun _ ↦ Fin.elim0, fun m r hr ↦ ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero]
      exact radialGegenbauerRFactor_zero_of_eq_zero_Ioi
        (fun _ hy ↦ hφ_zero _ (sq_pos_of_pos hy)) d k (k + 2 * m) hr
    | succ u ih =>
      obtain ⟨F₀, C₀, hFC₀⟩ := ih (by omega)
      let i : ℕ := M - (u + 1)
      have hiM : i < M := by omega
      have hi1 : i + 1 = M - u := by omega
      let α : ℕ → ℝ := fun m ↦
        ((k + 2 * (m + 1) - k : ℕ) : ℝ) * ((k + 2 * (m + 1) + k + d - 2 : ℕ) : ℝ)
      have hα_ne : ∀ m : ℕ, α m ≠ 0 := fun m ↦
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
      let F : Fin (u + 1) → ℝ → ℝ :=
        Fin.cons (fun r ↦ radialGegenbauerRFactor (fun y ↦ φ i (y ^ 2)) d k k r) F₀
      let C : ℕ → Fin (u + 1) → ℝ := Nat.rec (Fin.cons 1 (fun _ ↦ 0))
        (fun m Cm ↦ Fin.cons ((α m)⁻¹ * Cm 0) (fun t ↦ (α m)⁻¹ * (Cm t.succ + C₀ m t)))
      refine ⟨F, C, fun m r hr ↦ ?_⟩
      change radialGegenbauerRFactor (fun y ↦ φ i (y ^ 2)) d k (k + 2 * m) r = _
      induction m with
      | zero => rw [Fin.sum_univ_succ]; simp [F, C]
      | succ m ihm =>
        have hrec := radialGegenbauerRFactor_helmholtz_recurrence hd (hφ_cd i hiM.le)
          (hφ_step i hiM) k (k + 2 * (m + 1)) (by omega) hr
        rw [show k + 2 * (m + 1) - 2 = k + 2 * m by omega] at hrec
        have hnext : radialGegenbauerRFactor (fun y ↦ φ (i + 1) (y ^ 2)) d k (k + 2 * m) r =
            ∑ t : Fin u, C₀ m t * F₀ t r := by rw [hi1]; exact hFC₀ m r hr
        have ha : radialGegenbauerRFactor (fun y ↦ φ i (y ^ 2)) d k (k + 2 * (m + 1)) r =
            (α m)⁻¹ * (radialGegenbauerRFactor (fun y ↦ φ i (y ^ 2)) d k (k + 2 * m) r +
              ∑ t : Fin u, C₀ m t * F₀ t r) :=
          (eq_inv_mul_iff_mul_eq₀ (hα_ne m)).mpr (by rw [← hnext]; linarith [hrec])
        rw [ha, ihm, Fin.sum_univ_succ, Fin.sum_univ_succ]
        dsimp only [C, F]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
          show ∑ t : Fin u, (α m)⁻¹ * (C m t.succ + C₀ m t) * F₀ t r =
            ∑ t : Fin u, (α m)⁻¹ * (C m t.succ * F₀ t r) +
              ∑ t : Fin u, (α m)⁻¹ * (C₀ m t * F₀ t r) by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        ring
  obtain ⟨F, C, hFC⟩ := h_ind M le_rfl
  rw [Nat.sub_self] at hFC
  rw [hasRadialRankAtMost_def]
  by_cases hkp : k ≤ p
  · refine ⟨F, fun t r' ↦ ∑ m : Fin ((p - k) / 2 + 1), C m.1 t * r' ^ (k + 2 * m.1),
      fun r' r hr ↦ ?_⟩
    rw [radialGegenbauerPartial_eq_sum_even K d hkp r' r]
    calc ∑ m : Fin ((p - k) / 2 + 1),
            r' ^ (k + 2 * m.1) * radialGegenbauerRFactor K d k (k + 2 * m.1) r
        = ∑ m : Fin ((p - k) / 2 + 1),
            r' ^ (k + 2 * m.1) * ∑ t : Fin M, C m.1 t * F t r :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [radialGegenbauerRFactor_congr_Ioi hK d k (k + 2 * m.1) hr, hFC m.1 r hr]
      _ = ∑ m : Fin ((p - k) / 2 + 1), ∑ t : Fin M, F t r * (C m.1 t * r' ^ (k + 2 * m.1)) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ t : Fin M, F t r * ∑ m : Fin ((p - k) / 2 + 1), C m.1 t * r' ^ (k + 2 * m.1) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun r' r _ ↦ ?_⟩
    rw [radialGegenbauerPartial_of_lt K d (by omega) r' r]; simp

end IterateRankBound

section ExponentialRankBounds

private noncomputable def expDivSqrt (u : ℝ) : ℝ :=
  Real.exp (-Real.sqrt u) / Real.sqrt u

private noncomputable def expNegSqrt (u : ℝ) : ℝ :=
  Real.exp (-Real.sqrt u)

private noncomputable def sqrtMulExpNegSqrt (u : ℝ) : ℝ :=
  Real.sqrt u * Real.exp (-Real.sqrt u)

private lemma contDiffOn_sqrt_Ioi : ContDiffOn ℝ (↑(⊤ : ℕ∞)) Real.sqrt (Set.Ioi 0) := by
  rw [isOpen_Ioi.contDiffOn_iff]
  exact fun _ hu ↦ Real.contDiffAt_sqrt (Set.mem_Ioi.mp hu).ne'

private lemma contDiffOn_expNegSqrt : ContDiffOn ℝ (↑(⊤ : ℕ∞)) expNegSqrt (Set.Ioi 0) :=
  Real.contDiff_exp.comp_contDiffOn contDiffOn_sqrt_Ioi.neg

private lemma contDiffOn_expDivSqrt : ContDiffOn ℝ (↑(⊤ : ℕ∞)) expDivSqrt (Set.Ioi 0) :=
  contDiffOn_expNegSqrt.div contDiffOn_sqrt_Ioi fun _ hu ↦
    (Real.sqrt_pos.mpr (Set.mem_Ioi.mp hu)).ne'

private lemma contDiffOn_sqrtMulExpNegSqrt :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) sqrtMulExpNegSqrt (Set.Ioi 0) :=
  contDiffOn_sqrt_Ioi.mul contDiffOn_expNegSqrt

private lemma hasDerivAt_expNegSqrt {u : ℝ} (hu : 0 < u) :
    HasDerivAt expNegSqrt (-(1 / 2) * expDivSqrt u) u := by
  have he := (Real.hasDerivAt_exp (-Real.sqrt u)).comp u (Real.hasDerivAt_sqrt hu.ne').neg
  rwa [show Real.exp (-Real.sqrt u) * -(1 / (2 * Real.sqrt u)) = -(1 / 2) * expDivSqrt u by
    dsimp only [expDivSqrt]; ring] at he

private lemma deriv_expNegSqrt {u : ℝ} (hu : 0 < u) :
    deriv expNegSqrt u = -(1 / 2) * expDivSqrt u :=
  (hasDerivAt_expNegSqrt hu).deriv

private lemma hasDerivAt_expDivSqrt {u : ℝ} (hu : 0 < u) :
    HasDerivAt expDivSqrt (-(expNegSqrt u + expDivSqrt u) / (2 * u)) u := by
  have hsq : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hdiv := (hasDerivAt_expNegSqrt hu).div (Real.hasDerivAt_sqrt hu.ne') hsq
  rwa [show (-(1 / 2) * expDivSqrt u * Real.sqrt u - expNegSqrt u * (1 / (2 * Real.sqrt u))) /
      Real.sqrt u ^ 2 = -(expNegSqrt u + expDivSqrt u) / (2 * u) by
    dsimp only [expDivSqrt, expNegSqrt]; field_simp [hsq, hu.ne']
    rw [Real.sq_sqrt hu.le]; ring] at hdiv

private lemma deriv_expDivSqrt {u : ℝ} (hu : 0 < u) :
    deriv expDivSqrt u = -(expNegSqrt u + expDivSqrt u) / (2 * u) :=
  (hasDerivAt_expDivSqrt hu).deriv

private lemma deriv_sqrtMulExpNegSqrt {u : ℝ} (hu : 0 < u) :
    deriv sqrtMulExpNegSqrt u = (1 / 2) * expDivSqrt u - (1 / 2) * expNegSqrt u := by
  have hsq : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hmul := (Real.hasDerivAt_sqrt hu.ne').mul (hasDerivAt_expNegSqrt hu)
  rw [show sqrtMulExpNegSqrt = (fun x ↦ Real.sqrt x) * expNegSqrt from rfl, hmul.deriv]
  dsimp only [expDivSqrt, expNegSqrt]
  field_simp [hsq]
  ring

private lemma iteratedDeriv_two_expNegSqrt {u : ℝ} (hu : 0 < u) :
    iteratedDeriv 2 expNegSqrt u = -(1 / 2) * deriv expDivSqrt u := by
  have hev : deriv expNegSqrt =ᶠ[𝓝 u] fun v ↦ -(1 / 2) * expDivSqrt v :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hv ↦ deriv_expNegSqrt hv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_const_mul _ (differentiableAt_Ioi_of_infty contDiffOn_expDivSqrt hu)]

private lemma iteratedDeriv_two_sqrtMulExpNegSqrt {u : ℝ} (hu : 0 < u) :
    iteratedDeriv 2 sqrtMulExpNegSqrt u =
      (1 / 2) * deriv expDivSqrt u - (1 / 2) * deriv expNegSqrt u := by
  have hev : deriv sqrtMulExpNegSqrt =ᶠ[𝓝 u]
      fun v ↦ (1 / 2) * expDivSqrt v - (1 / 2) * expNegSqrt v :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hv ↦ deriv_sqrtMulExpNegSqrt hv
  have hd1 := differentiableAt_Ioi_of_infty contDiffOn_expDivSqrt hu
  have hd2 := differentiableAt_Ioi_of_infty contDiffOn_expNegSqrt hu
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_fun_sub (hd1.const_mul _) (hd2.const_mul _), deriv_const_mul _ hd1, deriv_const_mul _ hd2]

private lemma iteratedDeriv_two_expDivSqrt {u : ℝ} (hu : 0 < u) :
    iteratedDeriv 2 expDivSqrt u =
      ((-(deriv expNegSqrt u + deriv expDivSqrt u)) * (2 * u) -
        (-(expNegSqrt u + expDivSqrt u)) * 2) / (2 * u) ^ 2 := by
  have hev : deriv expDivSqrt =ᶠ[𝓝 u] fun v ↦ -(expNegSqrt v + expDivSqrt v) / (2 * v) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hv ↦ deriv_expDivSqrt hv
  have hnum : HasDerivAt (fun v : ℝ ↦ -(expNegSqrt v + expDivSqrt v))
      (-(deriv expNegSqrt u + deriv expDivSqrt u)) u :=
    ((differentiableAt_Ioi_of_infty contDiffOn_expNegSqrt hu).hasDerivAt.fun_add
      (differentiableAt_Ioi_of_infty contDiffOn_expDivSqrt hu).hasDerivAt).neg
  have hden : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hdiv := hnum.div hden (by positivity : 2 * u ≠ 0)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    show (fun v ↦ -(expNegSqrt v + expDivSqrt v) / (2 * v)) =
      (fun v ↦ -(expNegSqrt v + expDivSqrt v)) / fun v ↦ 2 * v from rfl, hdiv.deriv]

private lemma radialHelmholtzOp_three_expDivSqrt {u : ℝ} (hu : 0 < u) :
    radialHelmholtzOp 3 expDivSqrt u = 0 := by
  rw [radialHelmholtzOp_def, iteratedDeriv_two_expDivSqrt hu, deriv_expDivSqrt hu,
    deriv_expNegSqrt hu]
  push_cast; field_simp [hu.ne']; ring

private lemma radialHelmholtzOp_odd_expDivSqrt (s : ℕ) {u : ℝ} (hu : 0 < u) :
    radialHelmholtzOp (2 * s + 3) expDivSqrt u = 4 * (s : ℝ) * deriv expDivSqrt u := by
  have h3 := radialHelmholtzOp_three_expDivSqrt hu
  rw [radialHelmholtzOp_def] at h3 ⊢
  push_cast at h3 ⊢
  linarith

private lemma opIter_odd_expDivSqrt (s : ℕ) :
    ∀ u > 0, opIter (2 * s + 3) (s + 1) expDivSqrt u = 0 := by
  induction s with
  | zero => intro u hu; simpa using radialHelmholtzOp_three_expDivSqrt hu
  | succ s ih =>
    intro u hu
    rw [show 2 * (s + 1) + 3 = 2 * s + 5 by omega, opIter_succ_inside]
    have hcongr : ∀ v > 0, radialHelmholtzOp (2 * s + 5) expDivSqrt v =
        4 * ((s + 1 : ℕ) : ℝ) * deriv expDivSqrt v := fun _ hv ↦ by
      rw [show 2 * s + 5 = 2 * (s + 1) + 3 by omega]
      exact radialHelmholtzOp_odd_expDivSqrt (s + 1) hv
    rw [opIter_congr_Ioi hcongr hu,
      opIter_const_mul (4 * ((s + 1 : ℕ) : ℝ)) (contDiffOn_deriv_Ioi contDiffOn_expDivSqrt) hu,
      opIter_deriv_shift contDiffOn_expDivSqrt hu]
    have hev : opIter (2 * s + 3) (s + 1) expDivSqrt =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hv ↦ ih _ hv
    rw [hev.deriv_eq, deriv_const, mul_zero]

private lemma radialHelmholtzOp_odd_expNegSqrt (s : ℕ) {u : ℝ} (hu : 0 < u) :
    radialHelmholtzOp (2 * s + 3) expNegSqrt u = -(2 * (s : ℝ) + 2) * expDivSqrt u := by
  rw [radialHelmholtzOp_def, iteratedDeriv_two_expNegSqrt hu, deriv_expNegSqrt hu,
    deriv_expDivSqrt hu]
  push_cast; field_simp [hu.ne']; ring

private lemma opIter_odd_expNegSqrt (s : ℕ) {u : ℝ} (hu : 0 < u) :
    opIter (2 * s + 3) (s + 2) expNegSqrt u = 0 := by
  rw [opIter_succ_inside,
    opIter_congr_Ioi (fun _ hv ↦ radialHelmholtzOp_odd_expNegSqrt s hv) hu,
    opIter_const_mul (-(2 * (s : ℝ) + 2)) contDiffOn_expDivSqrt hu,
    opIter_odd_expDivSqrt s u hu, mul_zero]

private lemma radialHelmholtzOp_odd_sqrtMulExpNegSqrt (s : ℕ) {u : ℝ} (hu : 0 < u) :
    radialHelmholtzOp (2 * s + 3) sqrtMulExpNegSqrt u =
      (2 * (s : ℝ) + 2) * expDivSqrt u - (2 * (s : ℝ) + 4) * expNegSqrt u := by
  have hχ : sqrtMulExpNegSqrt u = u * expDivSqrt u := by
    dsimp only [sqrtMulExpNegSqrt, expDivSqrt, expNegSqrt]
    field_simp [(Real.sqrt_pos.mpr hu).ne']
    rw [Real.sq_sqrt hu.le]
  rw [radialHelmholtzOp_def, iteratedDeriv_two_sqrtMulExpNegSqrt hu, deriv_sqrtMulExpNegSqrt hu,
    deriv_expDivSqrt hu, deriv_expNegSqrt hu, hχ]
  push_cast; field_simp [hu.ne']; ring

private lemma opIter_odd_sqrtMulExpNegSqrt (s : ℕ) {u : ℝ} (hu : 0 < u) :
    opIter (2 * s + 3) (s + 3) sqrtMulExpNegSqrt u = 0 := by
  rw [opIter_succ_inside,
    opIter_congr_Ioi (fun _ hv ↦ radialHelmholtzOp_odd_sqrtMulExpNegSqrt s hv) hu,
    opIter_sub (contDiffOn_const.mul contDiffOn_expDivSqrt)
      (contDiffOn_const.mul contDiffOn_expNegSqrt) hu,
    opIter_const_mul (2 * (s : ℝ) + 2) contDiffOn_expDivSqrt hu,
    opIter_const_mul (2 * (s : ℝ) + 4) contDiffOn_expNegSqrt hu,
    opIter_odd_expNegSqrt s hu, mul_zero, sub_zero]
  have hphi_zero : opIter (2 * s + 3) (s + 2) expDivSqrt u = 0 := by
    rw [opIter_succ,
      radialHelmholtzOp_congr_Ioi (fun _ hv ↦ opIter_odd_expDivSqrt s _ hv) hu]
    simp [radialHelmholtzOp_def]
  rw [hphi_zero, mul_zero]

/-- Table 1 Row 4: `K(r) = e^{-r} / r` has radial rank at most `s + 1` in every odd dimension
`d = 2s + 3` (giving ranks `1, 2, 3, 4` for `d = 3, 5, 7, 9`), independent of truncation order `p`
and angular degree `k`. -/
theorem hasRadialRankAtMost_exp_div_r_odd_dim (s p k : ℕ) :
    HasRadialRankAtMost (fun y : ℝ ↦ Real.exp (-y) / y) (2 * s + 3) p k (s + 1) :=
  hasRadialRankAtMost_of_radialHelmholtz_iterate_zero (d := 2 * s + 3) (M := s + 1)
    (by omega) (φ := fun i ↦ opIter (2 * s + 3) i expDivSqrt)
    (fun _ _ ↦ contDiffOn_opIter contDiffOn_expDivSqrt)
    (fun _ _ _ _ ↦ by rw [opIter_succ]) (fun _ hu ↦ opIter_odd_expDivSqrt s _ hu)
    (fun _ hy ↦ by rw [opIter_zero]; dsimp only [expDivSqrt]; rw [Real.sqrt_sq hy.le]) p k

/-- Table 1 Row 5: `K(r) = e^{-r}` has radial rank at most `s + 2` in every odd dimension
`d = 2s + 3` (giving ranks `2, 3, 4, 5` for `d = 3, 5, 7, 9`), independent of truncation order `p`
and angular degree `k`. -/
theorem hasRadialRankAtMost_exp_odd_dim (s p k : ℕ) :
    HasRadialRankAtMost (fun y : ℝ ↦ Real.exp (-y)) (2 * s + 3) p k (s + 2) :=
  hasRadialRankAtMost_of_radialHelmholtz_iterate_zero (d := 2 * s + 3) (M := s + 2)
    (by omega) (φ := fun i ↦ opIter (2 * s + 3) i expNegSqrt)
    (fun _ _ ↦ contDiffOn_opIter contDiffOn_expNegSqrt)
    (fun _ _ _ _ ↦ by rw [opIter_succ]) (fun _ hu ↦ opIter_odd_expNegSqrt s hu)
    (fun _ hy ↦ by rw [opIter_zero]; dsimp only [expNegSqrt]; rw [Real.sqrt_sq hy.le]) p k

/-- Table 1 Row 6: `K(r) = r e^{-r}` has radial rank at most `s + 3` in every odd dimension
`d = 2s + 3` (giving ranks `3, 4, 5, 6` for `d = 3, 5, 7, 9`), independent of truncation order `p`
and angular degree `k`. -/
theorem hasRadialRankAtMost_r_mul_exp_odd_dim (s p k : ℕ) :
    HasRadialRankAtMost (fun y : ℝ ↦ y * Real.exp (-y)) (2 * s + 3) p k (s + 3) :=
  hasRadialRankAtMost_of_radialHelmholtz_iterate_zero (d := 2 * s + 3) (M := s + 3)
    (by omega) (φ := fun i ↦ opIter (2 * s + 3) i sqrtMulExpNegSqrt)
    (fun _ _ ↦ contDiffOn_opIter contDiffOn_sqrtMulExpNegSqrt)
    (fun _ _ _ _ ↦ by rw [opIter_succ]) (fun _ hu ↦ opIter_odd_sqrtMulExpNegSqrt s hu)
    (fun _ hy ↦ by rw [opIter_zero]; dsimp only [sqrtMulExpNegSqrt]; rw [Real.sqrt_sq hy.le]) p k

end ExponentialRankBounds

end Papers.arxiv_2106_04487

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tuan Nguyen, Nguyen Anh Tuan, Chao
   Yang, "Global well-posedness for fractional Sobolev-Galpern type equations",
   arXiv:2108.07681, https://arxiv.org/abs/2108.07681, DOI:
   https://doi.org/10.3934/dcds.2021206. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.PDE.Spectrum.Sequence
public import TauCeti.Analysis.PDE.Spectrum.Basic
public import PaperLib.Analysis.Spectral.HilbertScale
public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.PDE.DirichletProblem

/-!
# Dirichlet Laplacian Spectrum, Hilbert Scales $D^\nu(\Omega)$, and Dual Scales $D^{-\nu}(\Omega)$

Formalizes the Dirichlet Laplacian spectral data on a bounded open domain
$\Omega \subset \mathbb{R}^d$ (`0 < d`), the associated fractional Hilbert scale spaces
$D^\nu(\Omega)$ and topological dual spaces $D^{-\nu}(\Omega) = (D^\nu(\Omega))^*$ from Section 2.1
of Nguyen–Tuan–Yang (`arXiv:2108.07681v1`), basis independence of $D^\nu(\Omega)$ across choices of
Dirichlet eigenbases, the continuous $L^2(\Omega) \hookrightarrow D^{-\nu}(\Omega)$ pairing
(Remark 2.3), and the isomorphism $D^1(\Omega) \simeq W_0^{1,2}(\Omega)$ (Remark 2.4). All results
use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_07681.DirichletSpectrum`: bundled Dirichlet Laplacian eigensystem
  $(\theta_k, \phi_k)$ on $L^2(\Omega)$ with $H_0^1(\Omega)$ eigenfunctions, Poincaré maximality,
  and existence (`nonempty_dirichletSpectrum`) for bounded nonempty $\Omega \subset \mathbb{R}^d$
  (`0 < d`).
* `Papers.arxiv_2108_07681.DScale`, `Papers.arxiv_2108_07681.DNegScale`: the fractional
  Hilbert scale $D^\nu(\Omega)$ and its strong dual $D^{-\nu}(\Omega)$, with completeness
  (`completeSpace_dScale`), canonical embeddings (`dScaleIncl`, `dScaleToLp`, `dNegScaleIncl`),
  rescaled Hilbert basis (`dScaleHilbertBasis`), and exact dual norm series
  (`norm_sq_dNegScale`).
* `Papers.arxiv_2108_07681.dScaleCongr`: isometric identification between $D^\nu(\Omega)$ built
  from any two Dirichlet eigenbases of $\Omega$.
* `Papers.arxiv_2108_07681.lpTwoToDNegScale`: continuous embedding
  $L^2(\Omega) \hookrightarrow D^{-\nu}(\Omega)$ for $\nu \ge 0$ (Remark 2.3).
* `Papers.arxiv_2108_07681.dOneEquivW1p0`: continuous linear equivalence
  $D^1(\Omega) \simeq_L W_0^{1,2}(\Omega)$ identifying values and Dirichlet energy (Remark 2.4).
-/

public noncomputable section

namespace Papers.arxiv_2108_07681

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace RealInnerProductSpace

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Section 1: Dirichlet Laplacian Spectrum Bundle -/

section SpectrumBundle

/-- A Dirichlet Laplacian eigensystem on an open subset $\Omega \subset \mathbb{R}^d$: an
orthonormal eigenbasis $(\phi_k)_{k \in \mathbb{N}}$ of $L^2(\Omega)$ lifted to weak eigenfunctions
in $W_0^{1,2}(\Omega)$, with monotone positive eigenvalues $\theta_0 \le \theta_1 \le \cdots \to
\infty$ such that $\theta_0$ is the optimal Poincaré constant on $W_0^{1,2}(\Omega)$. -/
structure DirichletSpectrum {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- Orthonormal Dirichlet eigenbasis of $L^2(\Omega)$. -/
  basis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  /-- Monotone sequence of Dirichlet eigenvalues $\theta_k > 0$. -/
  kappa : ℕ → ℝ
  /-- Eigenfunctions in $W_0^{1,2}(\Omega)$ representing the basis vectors. -/
  eigenfunc : ℕ → W1p0 volume Ω 2
  /-- Positivity of the first Dirichlet eigenvalue $\theta_0$. -/
  kappa_pos : 0 < kappa 0
  /-- Monotonicity $\theta_k \le \theta_{k+1}$ of the eigenvalue enumeration. -/
  kappa_mono : Monotone kappa
  /-- Divergence $\theta_k \to \infty$ as $k \to \infty$. -/
  kappa_tendsto : Tendsto kappa atTop atTop
  /-- Variational Poincaré characterization of the principal eigenvalue $\theta_0$. -/
  poincare_greatest :
    IsGreatest
      {C : ℝ | ∀ v : W1p0 volume Ω 2,
        C * ‖W1p.value (v : W1p volume Ω 2)‖ ^ 2 ≤
          energyFormH1 (fun _ ↦ 1) 0 0
            (v : W1p volume Ω 2) (v : W1p volume Ω 2)}
      (kappa 0)
  /-- Each `eigenfunc k` has $L^2(\Omega)$ value `basis k`. -/
  value_eigenfunc (k : ℕ) :
    W1p.value (eigenfunc k : W1p volume Ω 2) = basis k
  /-- Weak eigenvalue equation $\int_\Omega \nabla \phi_k \cdot \nabla v = \theta_k \langle
  \phi_k, v \rangle_{L^2}$ for all $v \in W_0^{1,2}(\Omega)$. -/
  eigen_eq (k : ℕ) (v : W1p0 volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 0
        (eigenfunc k : W1p volume Ω 2) (v : W1p volume Ω 2) =
      kappa k * ⟪W1p.value (eigenfunc k : W1p volume Ω 2),
        W1p.value (v : W1p volume Ω 2)⟫_ℝ
  /-- Completeness of the eigenvalue list: every Dirichlet eigenvalue appears in `kappa`. -/
  isDirichletEigenvalue_iff (kappa' : ℝ) :
    IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 0 kappa' ↔ ∃ k, kappa k = kappa'

namespace DirichletSpectrum

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Every Dirichlet eigenvalue $\theta_k$ is strictly positive. -/
theorem kappa_all_pos (S : DirichletSpectrum Ω) (k : ℕ) : 0 < S.kappa k :=
  lt_of_lt_of_le S.kappa_pos (S.kappa_mono (Nat.zero_le k))

/-- Every Dirichlet eigenvalue satisfies $\theta_0 \le \theta_k$. -/
theorem kappa_zero_le (S : DirichletSpectrum Ω) (k : ℕ) : S.kappa 0 ≤ S.kappa k :=
  S.kappa_mono (Nat.zero_le k)

/-- The Laplacian energy form on $W_0^{1,2}(\Omega)$ coincides with `W1p0.dirichletForm`. -/
theorem energyFormH1_eq_dirichletForm (u v : W1p0 volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
      W1p0.dirichletForm volume Ω u v := by
  rw [W1p0.dirichletForm_apply]
  exact (energyFormH1_one_zero_zero_apply (u : W1p volume Ω 2) (v : W1p volume Ω 2)).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [EuclideanSpace.inner_eq_star_dotProduct]))

/-- Weak eigenvalue identity expressed directly in terms of `W1p0.dirichletForm`. -/
theorem dirichletForm_eigenfunc (S : DirichletSpectrum Ω) (k : ℕ)
    (v : W1p0 volume Ω 2) :
    W1p0.dirichletForm volume Ω (S.eigenfunc k) v =
      S.kappa k * ⟪S.basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  rw [← energyFormH1_eq_dirichletForm, S.eigen_eq k v, S.value_eigenfunc k]

/-- Poincaré inequality on $W_0^{1,2}(\Omega)$ with optimal constant $\theta_0$. -/
theorem poincare_ineq (S : DirichletSpectrum Ω) (v : W1p0 volume Ω 2) :
    S.kappa 0 * ‖W1p.value (v : W1p volume Ω 2)‖ ^ 2 ≤
      ‖W1p.gradient (v : W1p volume Ω 2)‖ ^ 2 := by
  have hle := S.poincare_greatest.1 v
  rwa [energyFormH1_eq_dirichletForm, W1p0.dirichletForm_apply_self] at hle

end DirichletSpectrum

/-- Existence of a Dirichlet Laplacian eigensystem on any nonempty bounded open subset
$\Omega \subset \mathbb{R}^d$ (`0 < d`). -/
theorem nonempty_dirichletSpectrum {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    Nonempty (DirichletSpectrum Ω) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨basis, kappa, eigenfunc, hpos, hmono, htend, hpoinc, hval, heq, hiff⟩ :=
    exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone hΩ_bdd hΩ_ne
  exact ⟨⟨basis, kappa, eigenfunc, hpos, hmono, htend, hpoinc, hval, heq, hiff⟩⟩

end SpectrumBundle

/-! ### Section 2: Hilbert Scale $D^\nu(\Omega)$ and Dual Scale $D^{-\nu}(\Omega)$ -/

section Scales

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The fractional Hilbert scale space $D^\nu(\Omega)$ of order $\nu \in \mathbb{R}$, defined as
`S.basis.HilbertScale S.kappa S.kappa_all_pos (ν / 2)`. -/
abbrev DScale (S : DirichletSpectrum Ω) (ν : ℝ) :=
  S.basis.HilbertScale S.kappa S.kappa_all_pos (ν / 2)

/-- For $\nu \ge 0$, the fractional Hilbert scale $D^\nu(\Omega)$ is a complete Hilbert space. -/
theorem completeSpace_dScale (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν) :
    CompleteSpace (DScale S ν) :=
  HilbertBasis.HilbertScale.completeSpace S.basis S.kappa S.kappa_all_pos
    S.kappa_pos S.kappa_zero_le (div_nonneg hν zero_le_two)

/-- The order-zero scale space $D^0(\Omega)$ is unconditionally complete. -/
theorem completeSpace_dScale_zero (S : DirichletSpectrum Ω) :
    CompleteSpace (DScale S 0) :=
  completeSpace_dScale S le_rfl

/-- Canonical linear isometric equivalence $D^0(\Omega) \simeq L^2(\Omega)$. -/
def dScaleZeroEquiv (S : DirichletSpectrum Ω) :
    DScale S 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun u := u.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v, by
    rw [show (0 : ℝ) / 2 = 0 from zero_div 2]
    exact S.basis.memHilbertScale_zero_exp S.kappa v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := by
    change ‖u.val‖ = ‖u‖
    have hzero : S.basis.hilbertScaleNorm S.kappa ((0 : ℝ) / 2) u.val =
        S.basis.hilbertScaleNorm S.kappa 0 u.val := by
      simp only [HilbertBasis.hilbertScaleNorm_def, zero_div]
    rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, hzero,
      S.basis.hilbertScaleNorm_zero_exp]

@[simp, grind =]
theorem dScaleZeroEquiv_apply (S : DirichletSpectrum Ω) (u : DScale S 0) :
    dScaleZeroEquiv S u = u.val := by
  rfl

@[simp, grind =]
theorem dScaleZeroEquiv_symm_val (S : DirichletSpectrum Ω)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ((dScaleZeroEquiv S).symm v).val = v := by
  rfl

private theorem norm_dScaleIncl_bound (S : DirichletSpectrum Ω) {μ ν : ℝ} (hνμ : ν ≤ μ)
    (u : DScale S μ) :
    ‖(⟨u.val, HilbertBasis.MemHilbertScale.mono S.kappa_pos S.kappa_zero_le
      (div_le_div_of_nonneg_right hνμ zero_le_two) u.mem⟩ : DScale S ν)‖ ≤
      (S.kappa 0) ^ ((ν - μ) / 2) * ‖u‖ := by
  rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm,
    HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm]
  have h := S.basis.hilbertScaleNorm_le_mul_of_le S.kappa_pos S.kappa_zero_le
    (div_le_div_of_nonneg_right hνμ zero_le_two) u.mem
  rwa [show ν / 2 - μ / 2 = (ν - μ) / 2 by ring] at h

/-- Continuous embedding $D^\mu(\Omega) \hookrightarrow D^\nu(\Omega)$ whenever $\nu \le \mu$,
with operator norm bounded by $\theta_0^{(\nu - \mu)/2}$. -/
def dScaleIncl (S : DirichletSpectrum Ω) {μ ν : ℝ} (hνμ : ν ≤ μ) :
    DScale S μ →L[ℝ] DScale S ν :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.val,
        HilbertBasis.MemHilbertScale.mono S.kappa_pos S.kappa_zero_le
          (div_le_div_of_nonneg_right hνμ zero_le_two) u.mem⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ((S.kappa 0) ^ ((ν - μ) / 2))
    (norm_dScaleIncl_bound S hνμ)

@[simp, grind =]
theorem dScaleIncl_val (S : DirichletSpectrum Ω) {μ ν : ℝ} (hνμ : ν ≤ μ)
    (u : DScale S μ) : (dScaleIncl S hνμ u).val = u.val := by
  rfl

/-- Pointwise norm estimate for the scale embedding
$D^\mu(\Omega) \hookrightarrow D^\nu(\Omega)$. -/
theorem norm_dScaleIncl_apply_le (S : DirichletSpectrum Ω) {μ ν : ℝ} (hνμ : ν ≤ μ)
    (u : DScale S μ) :
    ‖dScaleIncl S hνμ u‖ ≤ (S.kappa 0) ^ ((ν - μ) / 2) * ‖u‖ := by
  rw [dScaleIncl, LinearMap.mkContinuous_apply]
  exact norm_dScaleIncl_bound S hνμ u

/-- Operator norm estimate for the scale embedding
$D^\mu(\Omega) \hookrightarrow D^\nu(\Omega)$. -/
theorem norm_dScaleIncl_le (S : DirichletSpectrum Ω) {μ ν : ℝ} (hνμ : ν ≤ μ) :
    ‖dScaleIncl S hνμ‖ ≤ (S.kappa 0) ^ ((ν - μ) / 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg S.kappa_pos.le _)
    (norm_dScaleIncl_apply_le S hνμ)

private theorem norm_dScaleToLp_bound (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (u : DScale S ν) :
    ‖u.val‖ ≤ (S.kappa 0) ^ (-ν / 2) * ‖u‖ := by
  rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm]
  have h := S.basis.norm_le_mul_hilbertScaleNorm S.kappa_pos S.kappa_zero_le
    (div_nonneg hν zero_le_two) u.mem
  rwa [show -(ν / 2) = -ν / 2 by ring] at h

/-- Continuous embedding $D^\nu(\Omega) \hookrightarrow L^2(\Omega)$ for $\nu \ge 0$, with
norm bound $\|u\|_{L^2} \le \theta_0^{-\nu/2} \|u\|_{D^\nu}$. -/
def dScaleToLp (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν) :
    DScale S ν →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ((S.kappa 0) ^ (-ν / 2))
    (norm_dScaleToLp_bound S hν)

@[simp, grind =]
theorem dScaleToLp_apply (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (u : DScale S ν) : dScaleToLp S hν u = u.val := by
  rfl

/-- The embedding $D^\nu(\Omega) \hookrightarrow L^2(\Omega)$ is injective. -/
theorem dScaleToLp_injective (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν) :
    Function.Injective (dScaleToLp S hν) := fun _ _ h ↦
  HilbertBasis.HilbertScale.ext h

/-- Pointwise norm estimate $\|u\|_{L^2(\Omega)} \le \theta_0^{-\nu/2} \|u\|_{D^\nu(\Omega)}$. -/
theorem norm_dScaleToLp_apply_le (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (u : DScale S ν) :
    ‖dScaleToLp S hν u‖ ≤ (S.kappa 0) ^ (-ν / 2) * ‖u‖ := by
  rw [dScaleToLp_apply]
  exact norm_dScaleToLp_bound S hν u

/-- Operator norm estimate for $D^\nu(\Omega) \hookrightarrow L^2(\Omega)$. -/
theorem norm_dScaleToLp_le (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν) :
    ‖dScaleToLp S hν‖ ≤ (S.kappa 0) ^ (-ν / 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg S.kappa_pos.le _)
    (norm_dScaleToLp_apply_le S hν)

/-- The $k$-th Dirichlet basis vector $\phi_k$ viewed inside $D^\nu(\Omega)$. -/
def dScaleBasisVec (S : DirichletSpectrum Ω) (ν : ℝ) (k : ℕ) : DScale S ν :=
  ⟨S.basis k, S.basis.memHilbertScale_basis S.kappa (ν / 2) k⟩

@[simp, grind =]
theorem dScaleBasisVec_val (S : DirichletSpectrum Ω) (ν : ℝ) (k : ℕ) :
    (dScaleBasisVec S ν k).val = S.basis k := by
  rfl

/-- Inner product in $D^\nu(\Omega)$ against the basis vector $\phi_k$. -/
theorem inner_dScaleBasisVec_left (S : DirichletSpectrum Ω) (ν : ℝ) (k : ℕ)
    (u : DScale S ν) :
    ⟪dScaleBasisVec S ν k, u⟫_ℝ = (S.kappa k) ^ ν * S.basis.repr u.val k := by
  classical
  rw [HilbertBasis.HilbertScale.inner_def, tsum_eq_single k]
  · simp only [dScaleBasisVec_val, S.basis.repr_self, lp.single_apply, Pi.single_eq_same,
      mul_one]
    rw [show 2 * (ν / 2) = ν by ring]
  · intro j hj
    simp [dScaleBasisVec_val, S.basis.repr_self, lp.single_apply, Pi.single_eq_of_ne hj]

/-- Norm of $\phi_k$ in $D^\nu(\Omega)$: $\|\phi_k\|_{D^\nu} = \theta_k^{\nu/2}$. -/
theorem norm_dScaleBasisVec (S : DirichletSpectrum Ω) (ν : ℝ) (k : ℕ) :
    ‖dScaleBasisVec S ν k‖ = (S.kappa k) ^ (ν / 2) := by
  rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, dScaleBasisVec_val]
  exact S.basis.hilbertScaleNorm_basis (S.kappa_all_pos k).le (ν / 2)

/-- Rescaled orthonormal basis vector $\theta_k^{-\nu/2} \phi_k$ in $D^\nu(\Omega)$. -/
def dScaleONB (S : DirichletSpectrum Ω) (ν : ℝ) (k : ℕ) : DScale S ν :=
  (S.kappa k) ^ (-ν / 2) • dScaleBasisVec S ν k

/-- Definitional formula for `dScaleONB`. -/
theorem dScaleONB_def (S : DirichletSpectrum Ω) (ν : ℝ) (k : ℕ) :
    dScaleONB S ν k = (S.kappa k) ^ (-ν / 2) • dScaleBasisVec S ν k := by
  rfl

@[simp, grind =]
theorem dScaleONB_val (S : DirichletSpectrum Ω) (ν : ℝ) (k : ℕ) :
    (dScaleONB S ν k).val = (S.kappa k) ^ (-ν / 2) • S.basis k := by
  rfl

/-- Inner product in $D^\nu(\Omega)$ against the normalized basis vector `dScaleONB S ν k`. -/
theorem inner_dScaleONB_left (S : DirichletSpectrum Ω) (ν : ℝ) (k : ℕ)
    (u : DScale S ν) :
    ⟪dScaleONB S ν k, u⟫_ℝ = (S.kappa k) ^ (ν / 2) * S.basis.repr u.val k := by
  rw [dScaleONB_def, real_inner_smul_left, inner_dScaleBasisVec_left, ← mul_assoc,
    ← Real.rpow_add (S.kappa_all_pos k), show -ν / 2 + ν = ν / 2 by ring]

/-- Orthonormality of `(dScaleONB S ν k)` in $D^\nu(\Omega)$ for every $\nu \in \mathbb{R}$. -/
theorem orthonormal_dScaleONB (S : DirichletSpectrum Ω) (ν : ℝ) :
    Orthonormal ℝ (dScaleONB S ν) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_dScaleONB_left, dScaleONB_val, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, S.basis.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with hij
  · subst hij
    rw [mul_one, ← Real.rpow_add (S.kappa_all_pos i), show ν / 2 + -ν / 2 = 0 by ring,
      Real.rpow_zero]
  · simp

/-- Every rescaled basis vector `dScaleONB S ν k` has unit norm in $D^\nu(\Omega)$. -/
@[simp]
theorem norm_dScaleONB (S : DirichletSpectrum Ω) (ν : ℝ) (k : ℕ) :
    ‖dScaleONB S ν k‖ = 1 :=
  (orthonormal_dScaleONB S ν).norm_eq_one k

private theorem orthogonal_dScaleONB_eq_bot (S : DirichletSpectrum Ω) (ν : ℝ) :
    (Submodule.span ℝ (Set.range (dScaleONB S ν)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  rw [Submodule.mem_orthogonal] at hu
  apply HilbertBasis.HilbertScale.ext
  apply S.basis.repr.injective
  ext k
  simp only [HilbertBasis.HilbertScale.val_zero, map_zero, lp.coeFn_zero, Pi.zero_apply]
  have h0 := hu (dScaleONB S ν k) (Submodule.subset_span ⟨k, rfl⟩)
  rw [inner_dScaleONB_left] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Real.rpow_pos_of_pos (S.kappa_all_pos k) _).ne'

/-- The canonical Hilbert basis of $D^\nu(\Omega)$ for $\nu \ge 0$, given by
$(\theta_k^{-\nu/2} \phi_k)_{k \in \mathbb{N}}$. -/
def dScaleHilbertBasis (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν) :
    HilbertBasis ℕ ℝ (DScale S ν) :=
  let _ : CompleteSpace (DScale S ν) := completeSpace_dScale S hν
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_dScaleONB S ν) (orthogonal_dScaleONB_eq_bot S ν)

@[simp, grind =]
theorem dScaleHilbertBasis_apply (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (k : ℕ) : dScaleHilbertBasis S hν k = dScaleONB S ν k := by
  let _ : CompleteSpace (DScale S ν) := completeSpace_dScale S hν
  dsimp only [dScaleHilbertBasis]
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_dScaleONB S ν)
    (orthogonal_dScaleONB_eq_bot S ν)) k

@[simp, grind =]
theorem dScaleHilbertBasis_repr_apply (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (u : DScale S ν) (k : ℕ) :
    (dScaleHilbertBasis S hν).repr u k = (S.kappa k) ^ (ν / 2) * S.basis.repr u.val k := by
  rw [HilbertBasis.repr_apply_apply, dScaleHilbertBasis_apply, inner_dScaleONB_left]

/-- The dual Hilbert scale space $D^{-\nu}(\Omega) = (D^\nu(\Omega))^*$. -/
abbrev DNegScale (S : DirichletSpectrum Ω) (ν : ℝ) :=
  StrongDual ℝ (DScale S ν)

/-- Summability of the dual norm series $\sum_k \theta_k^{-\nu} \langle w, \phi_k \rangle_*^2$
for $w \in D^{-\nu}(\Omega)$. -/
theorem dNegScale_summable (S : DirichletSpectrum Ω) (ν : ℝ) (w : DNegScale S ν) :
    Summable fun k : ℕ ↦ (S.kappa k) ^ (-ν) * (w (dScaleBasisVec S ν k)) ^ 2 := by
  have hs := (orthonormal_dScaleONB S ν).summable_norm_apply_sq w
  refine hs.congr fun k ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, dScaleONB_def, map_smul, smul_eq_mul, mul_pow,
    ← Real.rpow_natCast ((S.kappa k) ^ (-ν / 2)) 2, ← Real.rpow_mul (S.kappa_all_pos k).le,
    Nat.cast_ofNat, show -ν / 2 * 2 = -ν by ring]

/-- Exact dual norm series identity
$\|w\|_{D^{-\nu}(\Omega)}^2 = \sum_{k=0}^\infty \theta_k^{-\nu} \langle w, \phi_k \rangle_*^2$
for $\nu \ge 0$. -/
theorem norm_sq_dNegScale (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (w : DNegScale S ν) :
    ‖w‖ ^ 2 = ∑' k : ℕ, (S.kappa k) ^ (-ν) * (w (dScaleBasisVec S ν k)) ^ 2 := by
  have : CompleteSpace (DScale S ν) := completeSpace_dScale S hν
  set b := dScaleHilbertBasis S hν
  set z := (InnerProductSpace.toDual ℝ (DScale S ν)).symm w
  have hnorm : ‖w‖ = ‖z‖ :=
    ((InnerProductSpace.toDual ℝ (DScale S ν)).symm.norm_map w).symm
  rw [hnorm, ← b.tsum_norm_sq_inner z]
  refine tsum_congr fun k ↦ ?_
  have hinner : ⟪b k, z⟫_ℝ = w (b k) := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [hinner, Real.norm_eq_abs, sq_abs, dScaleHilbertBasis_apply, dScaleONB_def,
    map_smul, smul_eq_mul, mul_pow, ← Real.rpow_natCast ((S.kappa k) ^ (-ν / 2)) 2,
    ← Real.rpow_mul (S.kappa_all_pos k).le, Nat.cast_ofNat, show -ν / 2 * 2 = -ν by ring]

/-- Dual norm formula
$\|w\|_{D^{-\nu}(\Omega)} = \left(\sum_{k=0}^\infty \theta_k^{-\nu}
\langle w, \phi_k \rangle_*^2\right)^{1/2}$ for $\nu \ge 0$. -/
theorem norm_dNegScale (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (w : DNegScale S ν) :
    ‖w‖ = Real.sqrt (∑' k : ℕ, (S.kappa k) ^ (-ν) * (w (dScaleBasisVec S ν k)) ^ 2) := by
  rw [← norm_sq_dNegScale S hν w, Real.sqrt_sq (norm_nonneg w)]

private theorem norm_dNegScaleIncl_bound (S : DirichletSpectrum Ω) {ν μ : ℝ} (hνμ : ν ≤ μ)
    (w : DNegScale S ν) :
    ‖w.comp (dScaleIncl S hνμ)‖ ≤ (S.kappa 0) ^ ((ν - μ) / 2) * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.rpow_nonneg S.kappa_pos.le _) (norm_nonneg w)) fun u ↦ ?_
  calc
    ‖w (dScaleIncl S hνμ u)‖
        ≤ ‖w‖ * ‖dScaleIncl S hνμ u‖ := w.le_opNorm _
    _ ≤ ‖w‖ * ((S.kappa 0) ^ ((ν - μ) / 2) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (norm_dScaleIncl_apply_le S hνμ u) (norm_nonneg w)
    _ = (S.kappa 0) ^ ((ν - μ) / 2) * ‖w‖ * ‖u‖ := by ring

/-- Continuous dual embedding $D^{-\nu}(\Omega) \hookrightarrow D^{-\mu}(\Omega)$ for
$\nu \le \mu$, defined by precomposition with $D^\mu(\Omega) \hookrightarrow D^\nu(\Omega)$. -/
def dNegScaleIncl (S : DirichletSpectrum Ω) {ν μ : ℝ} (hνμ : ν ≤ μ) :
    DNegScale S ν →L[ℝ] DNegScale S μ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ w.comp (dScaleIncl S hνμ)
      map_add' := fun w₁ w₂ ↦ by ext u; simp
      map_smul' := fun r w ↦ by ext u; simp }
    ((S.kappa 0) ^ ((ν - μ) / 2))
    (norm_dNegScaleIncl_bound S hνμ)

@[simp, grind =]
theorem dNegScaleIncl_apply (S : DirichletSpectrum Ω) {ν μ : ℝ} (hνμ : ν ≤ μ)
    (w : DNegScale S ν) (u : DScale S μ) :
    dNegScaleIncl S hνμ w u = w (dScaleIncl S hνμ u) := by
  rfl

/-- Pointwise norm estimate for the dual inclusion
$D^{-\nu}(\Omega) \hookrightarrow D^{-\mu}(\Omega)$. -/
theorem norm_dNegScaleIncl_apply_le (S : DirichletSpectrum Ω) {ν μ : ℝ} (hνμ : ν ≤ μ)
    (w : DNegScale S ν) :
    ‖dNegScaleIncl S hνμ w‖ ≤ (S.kappa 0) ^ ((ν - μ) / 2) * ‖w‖ := by
  rw [dNegScaleIncl, LinearMap.mkContinuous_apply]
  exact norm_dNegScaleIncl_bound S hνμ w

/-- Operator norm estimate for the dual inclusion
$D^{-\nu}(\Omega) \hookrightarrow D^{-\mu}(\Omega)$. -/
theorem norm_dNegScaleIncl_le (S : DirichletSpectrum Ω) {ν μ : ℝ} (hνμ : ν ≤ μ) :
    ‖dNegScaleIncl S hνμ‖ ≤ (S.kappa 0) ^ ((ν - μ) / 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg S.kappa_pos.le _)
    (norm_dNegScaleIncl_apply_le S hνμ)

end Scales

/-! ### Section 3: Basis Independence of $D^\nu(\Omega)$ -/

section BasisIndependence

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Eigenfunctions of two Dirichlet spectra corresponding to distinct eigenvalues are
$L^2(\Omega)$-orthogonal. -/
theorem basis_inner_eq_zero_of_kappa_ne (S₁ S₂ : DirichletSpectrum Ω) {i k : ℕ}
    (hne : S₁.kappa i ≠ S₂.kappa k) :
    ⟪S₁.basis i, S₂.basis k⟫_ℝ = 0 := by
  have h1 := S₁.dirichletForm_eigenfunc i (S₂.eigenfunc k)
  have h2 := S₂.dirichletForm_eigenfunc k (S₁.eigenfunc i)
  simp only [S₂.value_eigenfunc k] at h1
  simp only [S₁.value_eigenfunc i] at h2
  have hsymm :
      W1p0.dirichletForm volume Ω (S₁.eigenfunc i) (S₂.eigenfunc k) =
        W1p0.dirichletForm volume Ω (S₂.eigenfunc k) (S₁.eigenfunc i) := by
    simp only [W1p0.dirichletForm_apply, real_inner_comm]
  rw [hsymm, h2] at h1
  have hcomm : ⟪S₂.basis k, S₁.basis i⟫_ℝ = ⟪S₁.basis i, S₂.basis k⟫_ℝ := real_inner_comm _ _
  rw [hcomm] at h1
  have hdiff : (S₁.kappa i - S₂.kappa k) * ⟪S₁.basis i, S₂.basis k⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

private noncomputable def eigenset (S : DirichletSpectrum Ω) (lam : ℝ) : Finset ℕ :=
  let := Classical.propDecidable
  let N := Nat.find ((tendsto_atTop_atTop.mp S.kappa_tendsto) (lam + 1))
  (Finset.range N).filter (fun k ↦ S.kappa k = lam)

private theorem mem_eigenset_iff (S : DirichletSpectrum Ω) (lam : ℝ) (k : ℕ) :
    k ∈ eigenset S lam ↔ S.kappa k = lam := by
  classical
  dsimp only [eigenset]
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro hk
    refine ⟨?_, hk⟩
    by_contra! hge
    have hN : ∀ m ≥ Nat.find ((tendsto_atTop_atTop.mp S.kappa_tendsto) (lam + 1)),
        lam + 1 ≤ S.kappa m :=
      Nat.find_spec ((tendsto_atTop_atTop.mp S.kappa_tendsto) (lam + 1))
    linarith [hN k hge]

private noncomputable def eigenProj (S : DirichletSpectrum Ω) (lam : ℝ)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i ∈ eigenset S lam, ⟪S.basis i, v⟫_ℝ • S.basis i

private theorem eigenProj_eq (S₁ S₂ : DirichletSpectrum Ω) (lam : ℝ)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    eigenProj S₁ lam v = eigenProj S₂ lam v := by
  apply S₂.basis.repr.injective
  ext k
  rw [S₂.basis.repr_apply_apply, S₂.basis.repr_apply_apply]
  have hrhs : ⟪S₂.basis k, eigenProj S₂ lam v⟫_ℝ =
      if k ∈ eigenset S₂ lam then ⟪S₂.basis k, v⟫_ℝ else 0 := by
    rw [eigenProj, inner_sum]
    simp only [inner_smul_right]
    have horth : ∀ i, ⟪S₂.basis k, S₂.basis i⟫_ℝ = if i = k then 1 else 0 := by
      classical
      intro i
      simpa [eq_comm] using (orthonormal_iff_ite.mp S₂.basis.orthonormal k i)
    simp_rw [horth]
    split_ifs with hk
    · simp [hk]
    · simp [hk]
  have hlhs : ⟪S₂.basis k, eigenProj S₁ lam v⟫_ℝ =
      if k ∈ eigenset S₂ lam then ⟪S₂.basis k, v⟫_ℝ else 0 := by
    rw [eigenProj, inner_sum]
    simp only [inner_smul_right]
    split_ifs with hk
    · have hk' : S₂.kappa k = lam := (mem_eigenset_iff S₂ lam k).mp hk
      have hhas :
          HasSum (fun i ↦ ⟪S₁.basis i, v⟫_ℝ * ⟪S₂.basis k, S₁.basis i⟫_ℝ)
            ⟪S₂.basis k, v⟫_ℝ := by
        simpa only [S₁.basis.repr_apply_apply, innerSL_apply_apply, map_smul, smul_eq_mul] using
          (S₁.basis.hasSum_repr v).mapL (innerSL ℝ (S₂.basis k))
      rw [← hhas.tsum_eq]
      refine (tsum_eq_sum fun i hi ↦ ?_).symm
      have hne : S₁.kappa i ≠ S₂.kappa k := by
        rw [hk']
        exact (mem_eigenset_iff S₁ lam i).not.mp hi
      have h0 : ⟪S₂.basis k, S₁.basis i⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact basis_inner_eq_zero_of_kappa_ne S₁ S₂ hne
      rw [h0, mul_zero]
    · refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : S₁.kappa i = lam := (mem_eigenset_iff S₁ lam i).mp hi
      have hne : S₁.kappa i ≠ S₂.kappa k := by
        rw [hi']
        exact Ne.symm ((mem_eigenset_iff S₂ lam k).not.mp hk)
      have h0 : ⟪S₂.basis k, S₁.basis i⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact basis_inner_eq_zero_of_kappa_ne S₁ S₂ hne
      rw [h0, mul_zero]
  rw [hlhs, hrhs]

private theorem sum_sq_inner_eigenset_eq (S₁ S₂ : DirichletSpectrum Ω) (lam : ℝ)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∑ i ∈ eigenset S₁ lam, ⟪S₁.basis i, v⟫_ℝ ^ 2 =
      ∑ k ∈ eigenset S₂ lam, ⟪S₂.basis k, v⟫_ℝ ^ 2 := by
  have hnorm1 : ‖eigenProj S₁ lam v‖ ^ 2 = ∑ i ∈ eigenset S₁ lam, ⟪S₁.basis i, v⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, eigenProj,
      S₁.basis.orthonormal.inner_sum (fun i ↦ ⟪S₁.basis i, v⟫_ℝ)
        (fun i ↦ ⟪S₁.basis i, v⟫_ℝ) (eigenset S₁ lam)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  have hnorm2 : ‖eigenProj S₂ lam v‖ ^ 2 = ∑ k ∈ eigenset S₂ lam, ⟪S₂.basis k, v⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, eigenProj,
      S₂.basis.orthonormal.inner_sum (fun k ↦ ⟪S₂.basis k, v⟫_ℝ)
        (fun k ↦ ⟪S₂.basis k, v⟫_ℝ) (eigenset S₂ lam)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [sq]
  rw [← hnorm1, ← hnorm2, eigenProj_eq S₁ S₂ lam v]

private theorem tsum_ennreal_fiber_eq (S : DirichletSpectrum Ω) (p : ℝ)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (lam : ℝ) :
    (∑' i : S.kappa ⁻¹' {lam},
        ENNReal.ofReal ((S.kappa i.1) ^ (2 * p) * (S.basis.repr v i.1) ^ 2)) =
      ENNReal.ofReal (lam ^ (2 * p) * ∑ i ∈ eigenset S lam, ⟪S.basis i, v⟫_ℝ ^ 2) := by
  classical
  have hfin : Finite (S.kappa ⁻¹' {lam}) := by
    refine Finite.of_injective (fun i : S.kappa ⁻¹' {lam} ↦
      (⟨i.1, (mem_eigenset_iff S lam i.1).mpr i.2⟩ : eigenset S lam))
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; exact Subtype.ext h
  let := Fintype.ofFinite (S.kappa ⁻¹' {lam})
  rw [tsum_fintype]
  have heq :
      (∑ i : S.kappa ⁻¹' {lam},
        ENNReal.ofReal ((S.kappa i.1) ^ (2 * p) * (S.basis.repr v i.1) ^ 2)) =
      ∑ i : S.kappa ⁻¹' {lam},
        ENNReal.ofReal (lam ^ (2 * p) * ⟪S.basis i.1, v⟫_ℝ ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : S.kappa i.1 = lam := i.2
    rw [hi, S.basis.repr_apply_apply]
  rw [heq, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ?_]
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun (i : S.kappa ⁻¹' {lam}) _ ↦ i.1)
      (fun i _ ↦ (mem_eigenset_iff S lam i.1).mpr i.2)
      (fun a _ b _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (mem_eigenset_iff S lam k).mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · by_cases hlam : 0 ≤ lam
    · exact mul_nonneg (Real.rpow_nonneg hlam _) (sq_nonneg _)
    · have hemp : IsEmpty (S.kappa ⁻¹' {lam}) :=
        ⟨fun i ↦ hlam (i.2 ▸ (S.kappa_all_pos i.1).le)⟩
      exact (hemp.false i).elim

private theorem tsum_ennreal_eq (S₁ S₂ : DirichletSpectrum Ω) (p : ℝ)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (∑' i : ℕ, ENNReal.ofReal ((S₁.kappa i) ^ (2 * p) * (S₁.basis.repr v i) ^ 2)) =
      (∑' k : ℕ, ENNReal.ofReal ((S₂.kappa k) ^ (2 * p) * (S₂.basis.repr v k) ^ 2)) := by
  rw [← tsum_fiberwise _ S₁.kappa, ← tsum_fiberwise _ S₂.kappa]
  refine tsum_congr fun lam ↦ ?_
  rw [tsum_ennreal_fiber_eq S₁ p v lam, tsum_ennreal_fiber_eq S₂ p v lam,
    sum_sq_inner_eigenset_eq S₁ S₂ lam v]

private theorem memHilbertScale_iff_aux (S₁ S₂ : DirichletSpectrum Ω) (p : ℝ)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    S₁.basis.MemHilbertScale S₁.kappa p v ↔ S₂.basis.MemHilbertScale S₂.kappa p v := by
  have hnn₁ : ∀ i, 0 ≤ (S₁.kappa i) ^ (2 * p) * (S₁.basis.repr v i) ^ 2 := fun i ↦
    mul_nonneg (Real.rpow_nonneg (S₁.kappa_all_pos i).le _) (sq_nonneg _)
  have hnn₂ : ∀ k, 0 ≤ (S₂.kappa k) ^ (2 * p) * (S₂.basis.repr v k) ^ 2 := fun k ↦
    mul_nonneg (Real.rpow_nonneg (S₂.kappa_all_pos k).le _) (sq_nonneg _)
  have hs₁ : S₁.basis.MemHilbertScale S₁.kappa p v ↔
      (∑' i, ENNReal.ofReal ((S₁.kappa i) ^ (2 * p) * (S₁.basis.repr v i) ^ 2)) ≠ ∞ := by
    rw [HilbertBasis.memHilbertScale_def]
    have hcoe := (ENNReal.tsum_coe_ne_top_iff_summable_coe
      (f := fun i ↦ ((S₁.kappa i) ^ (2 * p) * (S₁.basis.repr v i) ^ 2).toNNReal))
    simpa only [Real.coe_toNNReal _ (hnn₁ _), ENNReal.ofReal] using hcoe.symm
  have hs₂ : S₂.basis.MemHilbertScale S₂.kappa p v ↔
      (∑' k, ENNReal.ofReal ((S₂.kappa k) ^ (2 * p) * (S₂.basis.repr v k) ^ 2)) ≠ ∞ := by
    rw [HilbertBasis.memHilbertScale_def]
    have hcoe := (ENNReal.tsum_coe_ne_top_iff_summable_coe
      (f := fun k ↦ ((S₂.kappa k) ^ (2 * p) * (S₂.basis.repr v k) ^ 2).toNNReal))
    simpa only [Real.coe_toNNReal _ (hnn₂ _), ENNReal.ofReal] using hcoe.symm
  rw [hs₁, hs₂, tsum_ennreal_eq S₁ S₂ p v]

private theorem hilbertScaleNorm_eq_aux (S₁ S₂ : DirichletSpectrum Ω) (p : ℝ)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    S₁.basis.hilbertScaleNorm S₁.kappa p v = S₂.basis.hilbertScaleNorm S₂.kappa p v := by
  by_cases hm : S₁.basis.MemHilbertScale S₁.kappa p v
  · have hm₂ : S₂.basis.MemHilbertScale S₂.kappa p v :=
      (memHilbertScale_iff_aux S₁ S₂ p v).mp hm
    have hnn₁ : ∀ i, 0 ≤ (S₁.kappa i) ^ (2 * p) * (S₁.basis.repr v i) ^ 2 := fun i ↦
      mul_nonneg (Real.rpow_nonneg (S₁.kappa_all_pos i).le _) (sq_nonneg _)
    have hnn₂ : ∀ k, 0 ≤ (S₂.kappa k) ^ (2 * p) * (S₂.basis.repr v k) ^ 2 := fun k ↦
      mul_nonneg (Real.rpow_nonneg (S₂.kappa_all_pos k).le _) (sq_nonneg _)
    have heq :
        ENNReal.ofReal (∑' i, (S₁.kappa i) ^ (2 * p) * (S₁.basis.repr v i) ^ 2) =
          ENNReal.ofReal (∑' k, (S₂.kappa k) ^ (2 * p) * (S₂.basis.repr v k) ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hnn₁ hm, ENNReal.ofReal_tsum_of_nonneg hnn₂ hm₂,
        tsum_ennreal_eq S₁ S₂ p v]
    have htsum :
        (∑' i, (S₁.kappa i) ^ (2 * p) * (S₁.basis.repr v i) ^ 2) =
          (∑' k, (S₂.kappa k) ^ (2 * p) * (S₂.basis.repr v k) ^ 2) :=
      (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn₁) (tsum_nonneg hnn₂)).mp heq
    rw [HilbertBasis.hilbertScaleNorm_def, HilbertBasis.hilbertScaleNorm_def, htsum]
  · have hm₂ : ¬ S₂.basis.MemHilbertScale S₂.kappa p v :=
      mt (memHilbertScale_iff_aux S₁ S₂ p v).mpr hm
    rw [HilbertBasis.hilbertScaleNorm_def, HilbertBasis.hilbertScaleNorm_def,
      tsum_eq_zero_of_not_summable hm, tsum_eq_zero_of_not_summable hm₂]

/-- Membership in $D^\nu(\Omega)$ is independent of the choice of Dirichlet eigenbasis. -/
theorem memHilbertScale_iff_of_dirichletSpectrum (S₁ S₂ : DirichletSpectrum Ω) (ν : ℝ)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    S₁.basis.MemHilbertScale S₁.kappa (ν / 2) v ↔
      S₂.basis.MemHilbertScale S₂.kappa (ν / 2) v :=
  memHilbertScale_iff_aux S₁ S₂ (ν / 2) v

/-- The $D^\nu(\Omega)$ norm is independent of the choice of Dirichlet eigenbasis. -/
theorem hilbertScaleNorm_eq_of_dirichletSpectrum (S₁ S₂ : DirichletSpectrum Ω) (ν : ℝ)
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    S₁.basis.hilbertScaleNorm S₁.kappa (ν / 2) v =
      S₂.basis.hilbertScaleNorm S₂.kappa (ν / 2) v :=
  hilbertScaleNorm_eq_aux S₁ S₂ (ν / 2) v

/-- Canonical linear isometric equivalence between $D^\nu(\Omega)$ built from two Dirichlet
eigenbases `S₁` and `S₂` on $\Omega$. -/
def dScaleCongr (S₁ S₂ : DirichletSpectrum Ω) (ν : ℝ) :
    DScale S₁ ν ≃ₗᵢ[ℝ] DScale S₂ ν where
  toFun u := ⟨u.val, (memHilbertScale_iff_of_dirichletSpectrum S₁ S₂ ν u.val).mp u.mem⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨u.val, (memHilbertScale_iff_of_dirichletSpectrum S₁ S₂ ν u.val).mpr u.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := by
    change ‖(⟨u.val, (memHilbertScale_iff_of_dirichletSpectrum S₁ S₂ ν u.val).mp u.mem⟩ :
      DScale S₂ ν)‖ = ‖u‖
    rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm,
      HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm]
    exact (hilbertScaleNorm_eq_of_dirichletSpectrum S₁ S₂ ν u.val).symm

@[simp, grind =]
theorem dScaleCongr_val (S₁ S₂ : DirichletSpectrum Ω) (ν : ℝ) (u : DScale S₁ ν) :
    (dScaleCongr S₁ S₂ ν u).val = u.val := by
  rfl

@[simp, grind =]
theorem dScaleCongr_symm (S₁ S₂ : DirichletSpectrum Ω) (ν : ℝ) :
    (dScaleCongr S₁ S₂ ν).symm = dScaleCongr S₂ S₁ ν := by
  ext u; rfl

end BasisIndependence

/-! ### Section 4: $L^2(\Omega) \hookrightarrow D^{-\nu}(\Omega)$ and
$D^1(\Omega) \simeq W_0^{1,2}(\Omega)$ -/

section Remarks

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private theorem norm_lpTwoToDNegScale_bound (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖(InnerProductSpace.toDual ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) w).comp
          (dScaleToLp S hν)‖ ≤ (S.kappa 0) ^ (-ν / 2) * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.rpow_nonneg S.kappa_pos.le _) (norm_nonneg w)) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  calc
    ‖⟪w, dScaleToLp S hν v⟫_ℝ‖
        ≤ ‖w‖ * ‖dScaleToLp S hν v‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * ((S.kappa 0) ^ (-ν / 2) * ‖v‖) :=
      mul_le_mul_of_nonneg_left (norm_dScaleToLp_apply_le S hν v) (norm_nonneg w)
    _ = (S.kappa 0) ^ (-ν / 2) * ‖w‖ * ‖v‖ := by ring

/-- Continuous embedding $L^2(\Omega) \hookrightarrow D^{-\nu}(\Omega)$ for $\nu \ge 0$
(Remark 2.3), pairing $w \in L^2(\Omega)$ with $v \in D^\nu(\Omega)$ via $\langle w, v
\rangle_{L^2(\Omega)}$. -/
def lpTwoToDNegScale (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] DNegScale S ν :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (InnerProductSpace.toDual ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) w).comp
          (dScaleToLp S hν)
      map_add' := fun w₁ w₂ ↦ by ext v; simp
      map_smul' := fun r w ↦ by ext v; simp }
    ((S.kappa 0) ^ (-ν / 2))
    (norm_lpTwoToDNegScale_bound S hν)

@[simp, grind =]
theorem lpTwoToDNegScale_apply (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : DScale S ν) :
    lpTwoToDNegScale S hν w v = ⟪w, v.val⟫_ℝ := by
  rfl

/-- Integral representation of the $L^2(\Omega)$–$D^\nu(\Omega)$ pairing
$\langle w, v \rangle_* = \int_\Omega w(z) v(z)\,dz$ (Remark 2.3). -/
theorem lpTwoToDNegScale_apply_eq_setIntegral (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : DScale S ν) :
    lpTwoToDNegScale S hν w v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * v.val x := by
  rw [lpTwoToDNegScale_apply, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Norm estimate $\|w\|_{D^{-\nu}(\Omega)} \le \theta_0^{-\nu/2} \|w\|_{L^2(\Omega)}$ for
$w \in L^2(\Omega)$ and $\nu \ge 0$. -/
theorem norm_lpTwoToDNegScale_le (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖lpTwoToDNegScale S hν w‖ ≤ (S.kappa 0) ^ (-ν / 2) * ‖w‖ := by
  rw [lpTwoToDNegScale, LinearMap.mkContinuous_apply]
  exact norm_lpTwoToDNegScale_bound S hν w

/-- Operator norm bound for `lpTwoToDNegScale`. -/
theorem opNorm_lpTwoToDNegScale_le (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 ≤ ν) :
    ‖lpTwoToDNegScale S hν‖ ≤ (S.kappa 0) ^ (-ν / 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg S.kappa_pos.le _)
    (norm_lpTwoToDNegScale_le S hν)

private noncomputable def scaledEigenfunc (S : DirichletSpectrum Ω) (k : ℕ) :
    W1p0 volume Ω 2 :=
  (S.kappa k) ^ (-(1 / 2 : ℝ)) • S.eigenfunc k

private theorem value_scaledEigenfunc (S : DirichletSpectrum Ω) (k : ℕ) :
    W1p.value (scaledEigenfunc S k : W1p volume Ω 2) =
      (S.kappa k) ^ (-(1 / 2 : ℝ)) • S.basis k := by
  rw [← W1p0.valueL_apply, scaledEigenfunc, map_smul, W1p0.valueL_apply, S.value_eigenfunc k]

private theorem inner_gradient_eigenfunc (S : DirichletSpectrum Ω) (k : ℕ)
    (v : W1p0 volume Ω 2) :
    ⟪W1p.gradient (S.eigenfunc k : W1p volume Ω 2),
        W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
      S.kappa k * ⟪S.basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  have h1 := energyFormH1_one_zero_zero_eq_inner
    (S.eigenfunc k : W1p volume Ω 2) (v : W1p volume Ω 2)
  rw [DirichletSpectrum.energyFormH1_eq_dirichletForm, S.dirichletForm_eigenfunc] at h1
  exact h1.symm

private theorem dirichletForm_eq_inner_gradientL (u v : W1p0 volume Ω 2) :
    W1p0.dirichletForm volume Ω u v = ⟪W1p0.gradientL u, W1p0.gradientL v⟫_ℝ := by
  simp only [W1p0.dirichletForm_def, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

private theorem orthonormal_gradientL_scaledEigenfunc (S : DirichletSpectrum Ω) :
    Orthonormal ℝ (fun k ↦ W1p0.gradientL (scaledEigenfunc S k)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have hgrad : ∀ k,
      W1p0.gradientL (scaledEigenfunc S k) =
        (S.kappa k) ^ (-(1 / 2 : ℝ)) • W1p.gradient (S.eigenfunc k : W1p volume Ω 2) :=
    fun k ↦ by rw [scaledEigenfunc, map_smul, W1p0.gradientL_apply]
  rw [hgrad i, hgrad j, real_inner_smul_left, real_inner_smul_right,
    inner_gradient_eigenfunc, S.value_eigenfunc j,
    orthonormal_iff_ite.mp S.basis.orthonormal i j]
  split_ifs with hij
  · subst hij
    rw [mul_one, ← mul_assoc, ← Real.rpow_add (S.kappa_all_pos i),
      show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one,
      inv_mul_cancel₀ (S.kappa_all_pos i).ne']
  · simp

private theorem inner_gradientL_scaledEigenfunc_eq (S : DirichletSpectrum Ω) (k : ℕ)
    (w : W1p0 volume Ω 2) :
    ⟪W1p0.gradientL (scaledEigenfunc S k), W1p0.gradientL w⟫_ℝ =
      (S.kappa k) ^ (1 / 2 : ℝ) * S.basis.repr (W1p.value (w : W1p volume Ω 2)) k := by
  rw [scaledEigenfunc, map_smul]
  simp only [W1p0.gradientL_apply]
  rw [real_inner_smul_left, inner_gradient_eigenfunc, ← S.basis.repr_apply_apply, ← mul_assoc]
  congr 1
  calc
    (S.kappa k) ^ (-(1 / 2 : ℝ)) * S.kappa k
        = (S.kappa k) ^ (-(1 / 2 : ℝ)) * (S.kappa k) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (S.kappa k) ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add (S.kappa_all_pos k) _ _).symm
    _ = (S.kappa k) ^ (1 / 2 : ℝ) := by ring_nf

private theorem norm_sq_le_mul_norm_gradientL_sq (S : DirichletSpectrum Ω)
    (w : W1p0 volume Ω 2) :
    ‖w‖ ^ 2 ≤ (1 + (S.kappa 0)⁻¹) * ‖W1p0.gradientL w‖ ^ 2 := by
  have hnorm : ‖w‖ ^ 2 =
      ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 + ‖W1p0.gradientL w‖ ^ 2 := by
    rw [← Submodule.norm_coe, W1p0.gradientL_apply]
    exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w : W1p volume Ω 2)
  have hpoinc := S.poincare_ineq w
  rw [← W1p0.gradientL_apply] at hpoinc
  have hv : ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
      (S.kappa 0)⁻¹ * ‖W1p0.gradientL w‖ ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ S.kappa_pos, mul_comm]
    exact hpoinc
  rw [hnorm]
  linarith

private theorem summable_scaledEigenfunc_of_summable_sq (S : DirichletSpectrum Ω)
    {c : ℕ → ℝ} (hc : Summable fun k ↦ (c k) ^ 2) :
    Summable fun k ↦ c k • scaledEigenfunc S k := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  set C : ℝ := 1 + (S.kappa 0)⁻¹
  have hC : 0 < C := by positivity [S.kappa_pos]
  obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.mp hc) (ε ^ 2 / C)
    (div_pos (sq_pos_of_pos hε) hC)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hgrad_sq : ‖W1p0.gradientL (∑ k ∈ s, c k • scaledEigenfunc S k)‖ ^ 2 =
      ∑ k ∈ s, (c k) ^ 2 := by
    rw [map_sum]
    simp_rw [map_smul]
    rw [← real_inner_self_eq_norm_sq, (orthonormal_gradientL_scaledEigenfunc S).inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [sq]
  have hbound : ‖∑ k ∈ s, c k • scaledEigenfunc S k‖ ^ 2 < ε ^ 2 := by
    have h1 := norm_sq_le_mul_norm_gradientL_sq S (∑ k ∈ s, c k • scaledEigenfunc S k)
    rw [hgrad_sq] at h1
    have h3 : ∑ k ∈ s, (c k) ^ 2 < ε ^ 2 / C :=
      lt_of_le_of_lt (le_abs_self _) (hs₀ s hs)
    calc
      ‖∑ k ∈ s, c k • scaledEigenfunc S k‖ ^ 2
          ≤ C * ∑ k ∈ s, (c k) ^ 2 := h1
      _ < C * (ε ^ 2 / C) := mul_lt_mul_of_pos_left h3 hC
      _ = ε ^ 2 := mul_div_cancel₀ _ hC.ne'
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hbound

private theorem summable_dScaleOne_series (S : DirichletSpectrum Ω) (u : DScale S 1) :
    Summable fun k : ℕ ↦
      (dScaleHilbertBasis S zero_le_one).repr u k • scaledEigenfunc S k :=
  summable_scaledEigenfunc_of_summable_sq S (by
    simpa only [Real.norm_eq_abs, sq_abs, HilbertBasis.repr_apply_apply] using
      (dScaleHilbertBasis S zero_le_one).summable_norm_sq_inner u)

private theorem inner_eq_of_orthonormal_hasSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {e : ℕ → H} (he : Orthonormal ℝ e) {a b : ℕ → ℝ} {x y : H} {s : ℝ}
    (hx : HasSum (fun k ↦ a k • e k) x) (hy : HasSum (fun k ↦ b k • e k) y)
    (hs : HasSum (fun k ↦ a k * b k) s) :
    ⟪x, y⟫_ℝ = s := by
  have hcoord : ∀ k, ⟪e k, y⟫_ℝ = b k := fun k ↦ by
    have hk := hy.mapL (innerSL ℝ (e k))
    simp only [innerSL_apply_apply, real_inner_smul_right] at hk
    have hterm :
        (fun j ↦ b j * ⟪e k, e j⟫_ℝ) = fun j ↦ if j = k then b k else 0 := by
      ext j
      classical
      rw [orthonormal_iff_ite.mp he k j]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
    rw [hterm] at hk
    exact hk.unique (hasSum_ite_eq k _)
  have hinner := hx.mapL (innerSL ℝ y)
  simp only [innerSL_apply_apply, real_inner_smul_right] at hinner
  have hinner' : HasSum (fun k ↦ a k * b k) ⟪x, y⟫_ℝ := by
    rw [real_inner_comm]
    exact hinner.congr_fun fun k ↦
      congrArg _ ((hcoord k).symm.trans (real_inner_comm _ _))
  exact hinner'.unique hs

private theorem inner_gradientL_of_hasSum (S : DirichletSpectrum Ω) (u v : DScale S 1)
    {wu wv : W1p0 volume Ω 2}
    (hu : HasSum (fun k ↦ (dScaleHilbertBasis S zero_le_one).repr u k • scaledEigenfunc S k) wu)
    (hv : HasSum (fun k ↦ (dScaleHilbertBasis S zero_le_one).repr v k • scaledEigenfunc S k) wv) :
    ⟪W1p0.gradientL wu, W1p0.gradientL wv⟫_ℝ = ⟪u, v⟫_ℝ :=
  inner_eq_of_orthonormal_hasSum (orthonormal_gradientL_scaledEigenfunc S)
    (by simpa only [map_smul] using hu.mapL (W1p0.gradientL (mu := volume) (Omega := Ω) (p := 2)))
    (by simpa only [map_smul] using hv.mapL (W1p0.gradientL (mu := volume) (Omega := Ω) (p := 2)))
    (((dScaleHilbertBasis S zero_le_one).hasSum_inner_mul_inner u v).congr_fun fun k ↦
      congrArg₂ (· * ·)
        ((HilbertBasis.repr_apply_apply (dScaleHilbertBasis S zero_le_one) u k).trans
          (real_inner_comm _ _))
        (HilbertBasis.repr_apply_apply (dScaleHilbertBasis S zero_le_one) v k))

private theorem norm_dOneToW1p0_tsum_le (S : DirichletSpectrum Ω) (u : DScale S 1) :
    ‖∑' k : ℕ, (dScaleHilbertBasis S zero_le_one).repr u k • scaledEigenfunc S k‖ ≤
      Real.sqrt (1 + (S.kappa 0)⁻¹) * ‖u‖ := by
  set w := ∑' k : ℕ, (dScaleHilbertBasis S zero_le_one).repr u k • scaledEigenfunc S k
  have h1 := norm_sq_le_mul_norm_gradientL_sq S w
  have hgrad_sq : ‖W1p0.gradientL w‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      inner_gradientL_of_hasSum S u u (summable_dScaleOne_series S u).hasSum
        (summable_dScaleOne_series S u).hasSum,
      real_inner_self_eq_norm_sq]
  rw [hgrad_sq] at h1
  have hC0 : 0 ≤ 1 + (S.kappa 0)⁻¹ := by positivity [S.kappa_pos]
  rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hC0]
  exact Real.sqrt_le_sqrt h1

private noncomputable def dOneToW1p0Map (S : DirichletSpectrum Ω) :
    DScale S 1 →L[ℝ] W1p0 volume Ω 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ∑' k : ℕ, (dScaleHilbertBasis S zero_le_one).repr u k • scaledEigenfunc S k
      map_add' := fun u v ↦ by
        simp only [map_add, lp.coeFn_add, Pi.add_apply, add_smul]
        exact (summable_dScaleOne_series S u).tsum_add (summable_dScaleOne_series S v)
      map_smul' := fun r u ↦ by
        simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply]
        exact (summable_dScaleOne_series S u).tsum_const_smul r }
    (Real.sqrt (1 + (S.kappa 0)⁻¹))
    (norm_dOneToW1p0_tsum_le S)

private theorem dOneToW1p0Map_apply (S : DirichletSpectrum Ω) (u : DScale S 1) :
    dOneToW1p0Map S u =
      ∑' k : ℕ, (dScaleHilbertBasis S zero_le_one).repr u k • scaledEigenfunc S k := by
  rw [dOneToW1p0Map, LinearMap.mkContinuous_apply]
  rfl

private theorem hasSum_dOneToW1p0Map (S : DirichletSpectrum Ω) (u : DScale S 1) :
    HasSum (fun k ↦ (dScaleHilbertBasis S zero_le_one).repr u k • scaledEigenfunc S k)
      (dOneToW1p0Map S u) := by
  rw [dOneToW1p0Map_apply]
  exact (summable_dScaleOne_series S u).hasSum

private theorem value_dOneToW1p0Map (S : DirichletSpectrum Ω) (u : DScale S 1) :
    W1p.value ((dOneToW1p0Map S u : W1p0 volume Ω 2) : W1p volume Ω 2) = u.val := by
  have hval := (hasSum_dOneToW1p0Map S u).mapL
    (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
  simp only [map_smul, W1p0.valueL_apply, value_scaledEigenfunc,
    dScaleHilbertBasis_repr_apply] at hval
  have hval' :
      HasSum (fun k ↦ S.basis.repr u.val k • S.basis k)
        (W1p.value ((dOneToW1p0Map S u : W1p0 volume Ω 2) : W1p volume Ω 2)) := by
    refine hval.congr_fun fun k ↦ ?_
    rw [smul_smul, mul_assoc, mul_comm (S.basis.repr u.val k), ← mul_assoc,
      ← Real.rpow_add (S.kappa_all_pos k), add_neg_cancel, Real.rpow_zero, one_mul]
  exact hval'.unique (S.basis.hasSum_repr u.val)

private theorem mem_dScaleOne_value (S : DirichletSpectrum Ω) (w : W1p0 volume Ω 2) :
    S.basis.MemHilbertScale S.kappa (1 / 2) (W1p.value (w : W1p volume Ω 2)) := by
  rw [HilbertBasis.memHilbertScale_def]
  have hs :=
    (orthonormal_gradientL_scaledEigenfunc S).inner_products_summable (W1p0.gradientL w)
  refine hs.congr fun k ↦ ?_
  rw [inner_gradientL_scaledEigenfunc_eq, Real.norm_eq_abs, sq_abs, mul_pow,
    ← Real.rpow_natCast ((S.kappa k) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (S.kappa_all_pos k).le, Nat.cast_ofNat, show (1 / 2 : ℝ) * 2 = 1 by ring,
    show 2 * (1 / 2 : ℝ) = 1 by ring]

private theorem norm_w1p0ToDOne_val_le (S : DirichletSpectrum Ω) (w : W1p0 volume Ω 2) :
    ‖(⟨W1p.value (w : W1p volume Ω 2), mem_dScaleOne_value S w⟩ : DScale S 1)‖ ≤ ‖w‖ := by
  rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, HilbertBasis.hilbertScaleNorm_def,
    ← Real.sqrt_sq (norm_nonneg w)]
  refine Real.sqrt_le_sqrt ?_
  have hterm :
      (fun k ↦ (S.kappa k) ^ (2 * (1 / 2 : ℝ)) *
          (S.basis.repr (W1p.value (w : W1p volume Ω 2)) k) ^ 2) =
        fun k ↦ ‖⟪W1p0.gradientL (scaledEigenfunc S k), W1p0.gradientL w⟫_ℝ‖ ^ 2 := by
    ext k
    rw [inner_gradientL_scaledEigenfunc_eq, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Real.rpow_natCast ((S.kappa k) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (S.kappa_all_pos k).le, Nat.cast_ofNat,
      show (1 / 2 : ℝ) * 2 = 1 by ring, show 2 * (1 / 2 : ℝ) = 1 by ring]
  exact le_trans (le_of_eq (tsum_congr (congrFun hterm)))
    (((orthonormal_gradientL_scaledEigenfunc S).tsum_inner_products_le
      (W1p0.gradientL w)).trans (by
        rw [W1p0.gradientL_apply, ← Submodule.norm_coe]
        exact pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le (w : W1p volume Ω 2)) 2))

private noncomputable def w1p0ToDOneMap (S : DirichletSpectrum Ω) :
    W1p0 volume Ω 2 →L[ℝ] DScale S 1 :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨W1p.value (w : W1p volume Ω 2), mem_dScaleOne_value S w⟩
      map_add' := fun w₁ w₂ ↦ by
        apply HilbertBasis.HilbertScale.ext
        simp only [HilbertBasis.HilbertScale.val_add, Submodule.coe_add, ← W1p.valueL_apply,
          map_add]
      map_smul' := fun r w ↦ by
        apply HilbertBasis.HilbertScale.ext
        simp only [HilbertBasis.HilbertScale.val_smul, Submodule.coe_smul, ← W1p.valueL_apply,
          map_smul, RingHom.id_apply] }
    1
    (fun w ↦ by simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using
      norm_w1p0ToDOne_val_le S w)

private theorem w1p0ToDOneMap_val (S : DirichletSpectrum Ω) (w : W1p0 volume Ω 2) :
    (w1p0ToDOneMap S w).val = W1p.value (w : W1p volume Ω 2) := by
  rw [w1p0ToDOneMap, LinearMap.mkContinuous_apply]
  rfl

/-- Continuous linear equivalence $D^1(\Omega) \simeq_L W_0^{1,2}(\Omega)$ (Remark 2.4). -/
def dOneEquivW1p0 (S : DirichletSpectrum Ω) :
    DScale S 1 ≃L[ℝ] W1p0 volume Ω 2 where
  toLinearMap := (dOneToW1p0Map S).toLinearMap
  invFun := w1p0ToDOneMap S
  left_inv u := by
    apply HilbertBasis.HilbertScale.ext
    exact value_dOneToW1p0Map S u
  right_inv w := by
    apply Subtype.ext
    apply W1p.ext_value
    simpa only [LinearMap.toFun_eq_coe, ContinuousLinearMap.coe_coe, w1p0ToDOneMap_val] using
      value_dOneToW1p0Map S (w1p0ToDOneMap S w)
  continuous_toFun := (dOneToW1p0Map S).continuous
  continuous_invFun := (w1p0ToDOneMap S).continuous

private theorem dOneEquivW1p0_eq_map (S : DirichletSpectrum Ω) (u : DScale S 1) :
    dOneEquivW1p0 S u = dOneToW1p0Map S u := by
  rfl

@[simp, grind =]
theorem value_dOneEquivW1p0 (S : DirichletSpectrum Ω) (u : DScale S 1) :
    W1p.value ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2) = u.val := by
  rw [dOneEquivW1p0_eq_map]
  exact value_dOneToW1p0Map S u

@[simp, grind =]
theorem value_dOneEquivW1p0_symm (S : DirichletSpectrum Ω) (w : W1p0 volume Ω 2) :
    ((dOneEquivW1p0 S).symm w).val = W1p.value (w : W1p volume Ω 2) := by
  exact w1p0ToDOneMap_val S w

/-- The Dirichlet form on $W_0^{1,2}(\Omega)$ pulls back along `dOneEquivW1p0` to the inner
product on $D^1(\Omega)$: $\int_\Omega \nabla u \cdot \nabla v\,dx = \langle u, v \rangle_{D^1}$.
-/
theorem dirichletForm_dOneEquivW1p0 (S : DirichletSpectrum Ω) (u v : DScale S 1) :
    W1p0.dirichletForm volume Ω (dOneEquivW1p0 S u) (dOneEquivW1p0 S v) = ⟪u, v⟫_ℝ := by
  rw [dirichletForm_eq_inner_gradientL]
  simp only [dOneEquivW1p0_eq_map]
  exact inner_gradientL_of_hasSum S u v
    (hasSum_dOneToW1p0Map S u) (hasSum_dOneToW1p0Map S v)

/-- Isometry between the $D^1(\Omega)$ norm and the $L^2(\Omega)$ norm of the weak gradient under
`dOneEquivW1p0` (Remark 2.4). -/
theorem norm_gradient_dOneEquivW1p0 (S : DirichletSpectrum Ω) (u : DScale S 1) :
    ‖W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2)‖ = ‖u‖ := by
  have hsq :
      ‖W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2)‖ ^ 2 =
        ‖u‖ ^ 2 := by
    rw [← W1p0.dirichletForm_apply_self, dirichletForm_dOneEquivW1p0, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Norm formula for `(dOneEquivW1p0 S).symm w`: `‖(dOneEquivW1p0 S).symm w‖ = ‖∇w‖_{L²}`. -/
theorem norm_dOneEquivW1p0_symm (S : DirichletSpectrum Ω) (w : W1p0 volume Ω 2) :
    ‖(dOneEquivW1p0 S).symm w‖ = ‖W1p.gradient (w : W1p volume Ω 2)‖ := by
  have h := norm_gradient_dOneEquivW1p0 S ((dOneEquivW1p0 S).symm w)
  rw [(dOneEquivW1p0 S).apply_symm_apply w] at h
  exact h.symm

end Remarks

end Papers.arxiv_2108_07681

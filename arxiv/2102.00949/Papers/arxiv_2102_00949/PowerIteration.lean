module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Daróczy, Katalin Friedl, László
   Kabódi, Attila Pereszlényi, Dániel Szabó, "Quantum Inspired Adaptive Boosting",
   arXiv:2102.00949, https://arxiv.org/abs/2102.00949. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Symmetric Nonnegative Power Iteration and Spectral Gap Convergence

This module develops the exact spectral power-iteration convergence theory needed for Section 4.1
of Bálint Daróczy, Katalin Friedl, László Kabódi, Attila Pereszlényi, and Dániel Szabó,
*"Quantum Inspired Adaptive Boosting"* (`arXiv:2102.00949`, `main.tex:524-533`).

## Main definitions

* `Papers.arxiv_2102_00949.l1Norm`, `l1Normalize`: the `ℓ₁` norm and `ℓ₁` normalization on
  `Fin N → ℝ`.
* `Papers.arxiv_2102_00949.eigProj`: spectral projection of a vector onto the `λ`-eigenspace
  of a real symmetric matrix `A`.
* `Papers.arxiv_2102_00949.activeSpectralRadius`, `subdominantActiveRadius`: the largest (`Λ`)
  and second-largest (`Λ₂ < Λ`) absolute values of eigenvalues whose eigenspaces are not
  orthogonal to `v`.

## Main results

* `Papers.arxiv_2102_00949.tendsto_l1Normalize_pow_iff`: for a real symmetric nonnegative
  matrix `A ≥ 0` and nonnegative vector `v ≥ 0` with `A *ᵥ v ≠ 0`, the normalized power iterates
  `(A^t *ᵥ v) / ‖A^t *ᵥ v‖₁` converge if and only if `eigProj hA (-Λ) v = 0` (strict dominant
  active eigenvalue-magnitude gap).
* `Papers.arxiv_2102_00949.exists_exp_rate_l1Normalize_pow`: when `eigProj hA (-Λ) v = 0`,
  the normalized iterates converge to the `+Λ`-eigenvector `l1Normalize (eigProj hA Λ v)` at
  explicit exponential rate `O((Λ₂ / Λ)^t)`.
* `Papers.arxiv_2102_00949.abs_eigenvalue_lt_of_sq_pos`: elementary symmetric Perron–Frobenius
  theorem showing that if `A ≥ 0` is symmetric and `A^2` is entrywise strictly positive, then
  every eigenvalue `μ` with `μ ≠ Λ` satisfies `|μ| < Λ` (so `-Λ` is not an eigenvalue).
* `Papers.arxiv_2102_00949.tendsto_geomAvg`: convergence of geometric moving averages
  `u_{t+1} = (u_t + w_{t+1}) / 2` used for `w_aggr^{(t)}`.
-/

public section

namespace Papers.arxiv_2102_00949

open Finset Filter Matrix
open scoped Topology

section L1Norm

variable {N : ℕ}

/-- The `ℓ₁` norm `∑ i, |v i|` of a vector `v : Fin N → ℝ`. -/
def l1Norm (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, |v i|

/-- The `ℓ₁`-normalized vector `(l1Norm v)⁻¹ • v`. -/
noncomputable def l1Normalize (v : Fin N → ℝ) : Fin N → ℝ :=
  (l1Norm v)⁻¹ • v

theorem l1Norm_eq_sum_abs (v : Fin N → ℝ) : l1Norm v = ∑ i : Fin N, |v i| := by
  rfl

theorem l1Normalize_eq_smul (v : Fin N → ℝ) : l1Normalize v = (l1Norm v)⁻¹ • v := by
  rfl

theorem l1Normalize_apply (v : Fin N → ℝ) (i : Fin N) :
    l1Normalize v i = v i / l1Norm v := by
  rw [l1Normalize, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

theorem l1Norm_nonneg (v : Fin N → ℝ) : 0 ≤ l1Norm v :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1Norm_eq_sum_of_nonneg {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) :
    l1Norm v = ∑ i : Fin N, v i :=
  sum_congr rfl fun i _ ↦ abs_of_nonneg (hv i)

theorem l1Norm_eq_zero_iff (v : Fin N → ℝ) : l1Norm v = 0 ↔ v = 0 := by
  rw [l1Norm, sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  constructor
  · intro h
    ext i
    exact abs_eq_zero.mp (h i (mem_univ i))
  · intro hv i _
    simp [hv]

theorem l1Norm_pos_of_ne_zero {v : Fin N → ℝ} (hv : v ≠ 0) : 0 < l1Norm v :=
  lt_of_le_of_ne (l1Norm_nonneg v) (fun h ↦ hv ((l1Norm_eq_zero_iff v).mp h.symm))

theorem l1Norm_smul (c : ℝ) (v : Fin N → ℝ) : l1Norm (c • v) = |c| * l1Norm v := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum]

theorem l1Norm_sub_le (u v : Fin N → ℝ) : |l1Norm u - l1Norm v| ≤ l1Norm (u - v) := by
  calc
    |l1Norm u - l1Norm v| = |∑ i : Fin N, (|u i| - |v i|)| := by
      rw [l1Norm, l1Norm, sum_sub_distrib]
    _ ≤ ∑ i : Fin N, |(|u i| - |v i|)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, |u i - v i| := sum_le_sum fun i _ ↦ abs_abs_sub_abs_le_abs_sub (u i) (v i)
    _ = l1Norm (u - v) := rfl

theorem l1Norm_add_le (u v : Fin N → ℝ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  calc
    l1Norm (u + v) = ∑ i : Fin N, |u i + v i| := rfl
    _ ≤ ∑ i : Fin N, (|u i| + |v i|) := sum_le_sum fun i _ ↦ abs_add_le _ _
    _ = l1Norm u + l1Norm v := sum_add_distrib

theorem l1Normalize_smul_pos {c : ℝ} (hc : 0 < c) (v : Fin N → ℝ) :
    l1Normalize (c • v) = l1Normalize v := by
  ext i
  rw [l1Normalize_apply, l1Normalize_apply, Pi.smul_apply, smul_eq_mul, l1Norm_smul,
    abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

theorem l1Normalize_nonneg {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin N) :
    0 ≤ l1Normalize v i := by
  rw [l1Normalize_apply]
  exact div_nonneg (hv i) (l1Norm_nonneg v)

theorem sum_l1Normalize_eq_one {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hne : v ≠ 0) :
    ∑ i : Fin N, l1Normalize v i = 1 := by
  have hpos : 0 < l1Norm v := l1Norm_pos_of_ne_zero hne
  simp_rw [l1Normalize_apply]
  rw [← Finset.sum_div, ← l1Norm_eq_sum_of_nonneg hv, div_self hpos.ne']

theorem l1Norm_l1Normalize_eq_one {v : Fin N → ℝ} (hne : v ≠ 0) :
    l1Norm (l1Normalize v) = 1 := by
  have hpos : 0 < l1Norm v := l1Norm_pos_of_ne_zero hne
  rw [l1Normalize, l1Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

theorem l1Norm_l1Normalize_sub_le {a b : Fin N → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    l1Norm (l1Normalize a - l1Normalize b) ≤ 2 * l1Norm (a - b) / l1Norm b := by
  have hna : 0 < l1Norm a := l1Norm_pos_of_ne_zero ha
  have hnb : 0 < l1Norm b := l1Norm_pos_of_ne_zero hb
  have hdecomp :
      l1Normalize a - l1Normalize b =
        (l1Norm b)⁻¹ • (a - b) + ((l1Norm b - l1Norm a) / l1Norm b) • l1Normalize a := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, l1Normalize_apply]
    field_simp [hna.ne', hnb.ne']
    ring
  calc
    l1Norm (l1Normalize a - l1Normalize b)
        ≤ l1Norm ((l1Norm b)⁻¹ • (a - b)) +
            l1Norm (((l1Norm b - l1Norm a) / l1Norm b) • l1Normalize a) := by
          rw [hdecomp]
          exact l1Norm_add_le _ _
    _ = (l1Norm b)⁻¹ * l1Norm (a - b) +
          |l1Norm b - l1Norm a| / l1Norm b := by
          rw [l1Norm_smul, l1Norm_smul, l1Norm_l1Normalize_eq_one ha, mul_one,
            abs_of_pos (inv_pos.mpr hnb), abs_div, abs_of_pos hnb]
    _ ≤ (l1Norm b)⁻¹ * l1Norm (a - b) + l1Norm (a - b) / l1Norm b := by
          have habs : |l1Norm b - l1Norm a| ≤ l1Norm (a - b) := by
            rw [abs_sub_comm]
            exact l1Norm_sub_le a b
          gcongr
    _ = 2 * l1Norm (a - b) / l1Norm b := by ring

theorem abs_sub_le_l1Norm_sub (u v : Fin N → ℝ) (i : Fin N) :
    |u i - v i| ≤ l1Norm (u - v) :=
  Finset.single_le_sum (f := fun j ↦ |u j - v j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_two_mul_add (c : ℕ) :
    Tendsto (fun m : ℕ ↦ 2 * m + c) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩

theorem tendsto_l1Norm_zero_iff {u : ℕ → Fin N → ℝ} {L : Fin N → ℝ} :
    Tendsto (fun t ↦ l1Norm (u t - L)) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 L) := by
  rw [tendsto_pi_nhds]
  constructor
  · intro h i
    rw [Metric.tendsto_atTop] at h ⊢
    intro ε hε
    rcases h ε hε with ⟨T, hT⟩
    refine ⟨T, fun t ht ↦ ?_⟩
    have hlt := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (l1Norm_nonneg _)] at hlt
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_sub_le_l1Norm_sub (u t) L i) hlt
  · intro h
    have hsum : Tendsto (fun t ↦ ∑ i : Fin N, |u t i - L i|) atTop (𝓝 (∑ _i : Fin N, (0 : ℝ))) :=
      tendsto_sum_finset univ fun i _ ↦ by
        have hi := (h i).sub_const (L i)
        simpa [sub_self] using hi.abs
    simpa [l1Norm] using hsum

theorem tendsto_l1Normalize_of_tendsto {u : ℕ → Fin N → ℝ} {L : Fin N → ℝ}
    (hu : Tendsto u atTop (𝓝 L)) (hL : L ≠ 0) :
    Tendsto (fun t ↦ l1Normalize (u t)) atTop (𝓝 (l1Normalize L)) := by
  have hnorm : Tendsto (fun t ↦ l1Norm (u t)) atTop (𝓝 (l1Norm L)) :=
    tendsto_sum_finset univ fun i _ ↦ ((tendsto_pi_nhds.mp hu) i).abs
  have hpos : l1Norm L ≠ 0 := (l1Norm_pos_of_ne_zero hL).ne'
  rw [tendsto_pi_nhds]
  intro i
  simp_rw [l1Normalize_apply]
  exact ((tendsto_pi_nhds.mp hu) i).div hnorm hpos

end L1Norm

section SpectralPowerIteration

variable {N : ℕ}

private lemma orthonormal_dotProduct_eq_ite {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (j k : Fin N) :
    dotProduct (hA.eigenvectorBasis j).ofLp (hA.eigenvectorBasis k).ofLp =
      if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hnorm := hA.eigenvectorBasis.orthonormal.1 j
    have hsq : ‖hA.eigenvectorBasis j‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  · simp only [hjk, ↓reduceIte]
    have h0 := hA.eigenvectorBasis.orthonormal.2 hjk
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h0

private lemma mulVec_pow_eigenvectorBasis {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (j : Fin N) (t : ℕ) :
    (A ^ t) *ᵥ (hA.eigenvectorBasis j).ofLp =
      (hA.eigenvalues j) ^ t • (hA.eigenvectorBasis j).ofLp := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis,
        smul_smul, mul_comm, pow_succ']

private lemma vec_eq_sum_eigenvectorBasis {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (v : Fin N → ℝ) :
    v = ∑ j : Fin N,
      hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j • (hA.eigenvectorBasis j).ofLp := by
  have hE := (hA.eigenvectorBasis.sum_repr' (WithLp.toLp 2 v)).symm
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp i) hE
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hA.eigenvectorBasis.repr_apply_apply]
  exact hi

theorem mulVec_pow_eq_sum_eigenvectorBasis {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (v : Fin N → ℝ) (t : ℕ) :
    (A ^ t) *ᵥ v =
      ∑ j : Fin N,
        (hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j * (hA.eigenvalues j) ^ t) •
          (hA.eigenvectorBasis j).ofLp := by
  conv_lhs => rw [vec_eq_sum_eigenvectorBasis hA v]
  rw [Matrix.mulVec_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, mulVec_pow_eigenvectorBasis, smul_smul]

/-- Orthogonal spectral projection of `v` onto the `lam`-eigenspace of a symmetric matrix `A`. -/
noncomputable def eigProj {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (lam : ℝ)
    (v : Fin N → ℝ) : Fin N → ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin N ↦ hA.eigenvalues j = lam),
    hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j • (hA.eigenvectorBasis j).ofLp

theorem mulVec_eigProj {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (lam : ℝ)
    (v : Fin N → ℝ) :
    A *ᵥ eigProj hA lam v = lam • eigProj hA lam v := by
  rw [eigProj, Matrix.mulVec_sum, smul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hlam : hA.eigenvalues j = lam := (mem_filter.mp hj).2
  rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, hlam, smul_comm]

theorem dotProduct_eigProj_self {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (lam : ℝ)
    (v : Fin N → ℝ) :
    dotProduct (eigProj hA lam v) (eigProj hA lam v) =
      ∑ j ∈ univ.filter (fun j : Fin N ↦ hA.eigenvalues j = lam),
        (hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j) ^ 2 := by
  classical
  rw [eigProj, sum_dotProduct]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [dotProduct_sum, Finset.sum_eq_single j]
  · simp [smul_dotProduct, dotProduct_smul, orthonormal_dotProduct_eq_ite, sq]
  · intro k _ hkj
    simp [smul_dotProduct, dotProduct_smul, orthonormal_dotProduct_eq_ite, Ne.symm hkj]
  · intro hnot
    exact absurd hj hnot

theorem dotProduct_eigProj_eq_zero {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) (v : Fin N → ℝ) :
    dotProduct (eigProj hA lam₁ v) (eigProj hA lam₂ v) = 0 := by
  classical
  rw [eigProj, eigProj, sum_dotProduct]
  refine sum_eq_zero fun j hj ↦ ?_
  rw [dotProduct_sum]
  refine sum_eq_zero fun k hk ↦ ?_
  have hjk : j ≠ k := by
    intro hEq
    subst hEq
    exact hne ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2)
  simp [smul_dotProduct, dotProduct_smul, orthonormal_dotProduct_eq_ite, hjk]

theorem eigProj_eq_zero_iff {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (lam : ℝ)
    (v : Fin N → ℝ) :
    eigProj hA lam v = 0 ↔
      ∀ j : Fin N, hA.eigenvalues j = lam →
        hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j = 0 := by
  have hdp_zero :
      dotProduct (eigProj hA lam v) (eigProj hA lam v) = 0 ↔ eigProj hA lam v = 0 := by
    constructor
    · intro h
      rw [dotProduct, sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg _)] at h
      ext i
      exact mul_self_eq_zero.mp (h i (mem_univ i))
    · intro h
      simp [h]
  rw [← hdp_zero, dotProduct_eigProj_self,
    sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [mem_filter, mem_univ, true_and, sq_eq_zero_iff]

/-- Basis-independent geometric characterization of `eigProj hA lam v = 0`: the `lam`-eigenspace
of `A` is orthogonal to `v` (`main.tex:526`). -/
theorem eigProj_eq_zero_iff_orthogonal {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (lam : ℝ) (v : Fin N → ℝ) :
    eigProj hA lam v = 0 ↔ ∀ u : Fin N → ℝ, A *ᵥ u = lam • u → dotProduct u v = 0 := by
  rw [eigProj_eq_zero_iff]
  constructor
  · intro h u hu
    have hu_exp := vec_eq_sum_eigenvectorBasis hA u
    have hcoeff : ∀ j : Fin N, hA.eigenvalues j ≠ lam →
        hA.eigenvectorBasis.repr (WithLp.toLp 2 u) j = 0 := by
      intro j hj
      have hrepr : hA.eigenvectorBasis.repr (WithLp.toLp 2 u) j =
          dotProduct (hA.eigenvectorBasis j).ofLp u := by
        rw [hA.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm]
        simp
      have h1 : dotProduct (hA.eigenvectorBasis j).ofLp (A *ᵥ u) =
          lam * dotProduct (hA.eigenvectorBasis j).ofLp u := by
        rw [hu, dotProduct_smul, smul_eq_mul]
      have h2 : dotProduct (hA.eigenvectorBasis j).ofLp (A *ᵥ u) =
          hA.eigenvalues j * dotProduct (hA.eigenvectorBasis j).ofLp u := by
        have hsym : Aᵀ = A := by
          ext a b
          have hab := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M a b) hA
          simpa [Matrix.conjTranspose_apply] using hab
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hA.mulVec_eigenvectorBasis,
          smul_dotProduct, smul_eq_mul]
      have hmul : (hA.eigenvalues j - lam) * dotProduct (hA.eigenvectorBasis j).ofLp u = 0 := by
        linarith
      rw [hrepr]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hj)
    conv_lhs => rw [hu_exp]
    rw [sum_dotProduct]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
    by_cases hj : hA.eigenvalues j = lam
    · have hvj : dotProduct (hA.eigenvectorBasis j).ofLp v = 0 := by
        have hr := h j hj
        rw [hA.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm] at hr
        simpa using hr
      rw [hvj, mul_zero]
    · rw [hcoeff j hj, zero_mul]
  · intro h j hj
    have hvj : dotProduct (hA.eigenvectorBasis j).ofLp v = 0 := by
      refine h (hA.eigenvectorBasis j).ofLp ?_
      rw [hA.mulVec_eigenvectorBasis, hj]
    rw [hA.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simpa using hvj

/-- Eigenbasis indices with nonzero eigenvalue and nonzero projection of `v`. -/
noncomputable def activeIndices {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (v : Fin N → ℝ) : Finset (Fin N) := by
  classical
  exact univ.filter fun j : Fin N ↦
    hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j ≠ 0 ∧ hA.eigenvalues j ≠ 0

theorem activeIndices_nonempty_iff {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (v : Fin N → ℝ) :
    (activeIndices hA v).Nonempty ↔ A *ᵥ v ≠ 0 := by
  classical
  constructor
  · rintro ⟨j, hj⟩ hAv
    have hmul := mulVec_pow_eq_sum_eigenvectorBasis hA v 1
    simp only [pow_one] at hmul
    rw [hAv] at hmul
    have hdp := congrArg (dotProduct (hA.eigenvectorBasis j).ofLp) hmul
    rw [dotProduct_zero, dotProduct_sum, Finset.sum_eq_single j] at hdp
    · simp only [dotProduct_smul, orthonormal_dotProduct_eq_ite, ↓reduceIte, smul_eq_mul,
        mul_one] at hdp
      have hmem := (mem_filter.mp hj).2
      exact mul_ne_zero hmem.1 hmem.2 hdp.symm
    · intro k _ hkj
      simp [dotProduct_smul, orthonormal_dotProduct_eq_ite, Ne.symm hkj]
    · simp
  · intro hAv
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hAv
    have hmul := mulVec_pow_eq_sum_eigenvectorBasis hA v 1
    simp only [pow_one] at hmul
    rw [hmul]
    refine sum_eq_zero fun j _ ↦ ?_
    have hnot : j ∉ activeIndices hA v := by simp [hemp]
    simp only [activeIndices, mem_filter, mem_univ, true_and, not_and_or, not_ne_iff] at hnot
    rcases hnot with h1 | h2
    · simp [h1]
    · simp [h2]

/-- Largest absolute value `Λ` among eigenvalues whose eigenspaces are not orthogonal to `v`. -/
noncomputable def activeSpectralRadius {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (v : Fin N → ℝ) : ℝ := by
  classical
  exact if h : (activeIndices hA v).Nonempty then
    (activeIndices hA v).sup' h fun j ↦ |hA.eigenvalues j|
  else 0

/-- Active eigenbasis indices with eigenvalue magnitude strictly below `activeSpectralRadius`. -/
noncomputable def subdominantIndices {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (v : Fin N → ℝ) : Finset (Fin N) := by
  classical
  exact (activeIndices hA v).filter fun j : Fin N ↦
    |hA.eigenvalues j| < activeSpectralRadius hA v

/-- Second-largest absolute value `Λ₂ < Λ` among active eigenvalues for `v` (or `0` if all active
eigenvalues share the dominant magnitude `Λ`). -/
noncomputable def subdominantActiveRadius {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (v : Fin N → ℝ) : ℝ := by
  classical
  exact if h : (subdominantIndices hA v).Nonempty then
    (subdominantIndices hA v).sup' h fun j ↦ |hA.eigenvalues j|
  else 0

theorem activeSpectralRadius_pos {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {v : Fin N → ℝ} (hAv : A *ᵥ v ≠ 0) :
    0 < activeSpectralRadius hA v := by
  classical
  have hne : (activeIndices hA v).Nonempty := (activeIndices_nonempty_iff hA v).mpr hAv
  rw [activeSpectralRadius]
  simp only [hne, ↓reduceDIte]
  rcases hne with ⟨j, hj⟩
  have hjne : hA.eigenvalues j ≠ 0 := (mem_filter.mp hj).2.2
  exact lt_of_lt_of_le (abs_pos.mpr hjne) (le_sup' (fun k ↦ |hA.eigenvalues k|) hj)

theorem subdominantActiveRadius_nonneg {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (v : Fin N → ℝ) :
    0 ≤ subdominantActiveRadius hA v := by
  classical
  rw [subdominantActiveRadius]
  split_ifs with h
  · rcases h with ⟨j, hj⟩
    exact le_trans (abs_nonneg _) (le_sup' (fun k ↦ |hA.eigenvalues k|) hj)
  · exact le_rfl

theorem subdominantActiveRadius_lt {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {v : Fin N → ℝ} (hAv : A *ᵥ v ≠ 0) :
    subdominantActiveRadius hA v < activeSpectralRadius hA v := by
  classical
  rw [subdominantActiveRadius]
  split_ifs with h
  · rw [Finset.sup'_lt_iff]
    intro j hj
    exact (mem_filter.mp hj).2
  · exact activeSpectralRadius_pos hA hAv

private lemma abs_eigenvalue_le_activeSpectralRadius {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) {v : Fin N → ℝ} {j : Fin N}
    (hc : hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j ≠ 0) :
    |hA.eigenvalues j| ≤ activeSpectralRadius hA v := by
  classical
  by_cases hμ : hA.eigenvalues j = 0
  · rw [hμ, abs_zero, activeSpectralRadius]
    split_ifs with h
    · rcases h with ⟨k, hk⟩
      exact le_trans (abs_nonneg _) (le_sup' (fun i ↦ |hA.eigenvalues i|) hk)
    · exact le_rfl
  · have hj : j ∈ activeIndices hA v := by
      simp [activeIndices, hc, hμ]
    have hne : (activeIndices hA v).Nonempty := ⟨j, hj⟩
    rw [activeSpectralRadius]
    simp only [hne, ↓reduceDIte]
    exact le_sup' (fun k ↦ |hA.eigenvalues k|) hj

private lemma abs_eigenvalue_le_subdominant {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {v : Fin N → ℝ} {j : Fin N}
    (hc : hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j ≠ 0)
    (hpos : hA.eigenvalues j ≠ activeSpectralRadius hA v)
    (hneg : hA.eigenvalues j ≠ -(activeSpectralRadius hA v)) :
    |hA.eigenvalues j| ≤ subdominantActiveRadius hA v := by
  classical
  by_cases hμ : hA.eigenvalues j = 0
  · rw [hμ, abs_zero]
    exact subdominantActiveRadius_nonneg hA v
  · have hle := abs_eigenvalue_le_activeSpectralRadius hA hc
    have hlt : |hA.eigenvalues j| < activeSpectralRadius hA v := by
      refine lt_of_le_of_ne hle fun hEq ↦ ?_
      rcases eq_or_eq_neg_of_abs_eq hEq with h1 | h2
      · exact hpos h1
      · exact hneg h2
    have hj : j ∈ subdominantIndices hA v := by
      simp [subdominantIndices, activeIndices, hc, hμ, hlt]
    have hne : (subdominantIndices hA v).Nonempty := ⟨j, hj⟩
    rw [subdominantActiveRadius]
    simp only [hne, ↓reduceDIte]
    exact le_sup' (fun k ↦ |hA.eigenvalues k|) hj

private lemma spectral_remainder_bound {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {v : Fin N → ℝ} (hAv : A *ᵥ v ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
      l1Norm ((activeSpectralRadius hA v)⁻¹ ^ t • (A ^ t *ᵥ v) -
        (eigProj hA (activeSpectralRadius hA v) v +
          (-1 : ℝ) ^ t • eigProj hA (-(activeSpectralRadius hA v)) v)) ≤
        C * (subdominantActiveRadius hA v / activeSpectralRadius hA v) ^ t := by
  classical
  set Λ := activeSpectralRadius hA v
  set Λ₂ := subdominantActiveRadius hA v
  have hΛpos : 0 < Λ := activeSpectralRadius_pos hA hAv
  have hΛne : Λ ≠ 0 := hΛpos.ne'
  let S_pos := univ.filter fun j : Fin N ↦ hA.eigenvalues j = Λ
  let S_neg := univ.filter fun j : Fin N ↦ hA.eigenvalues j = -Λ
  let S_rem := univ.filter fun j : Fin N ↦ hA.eigenvalues j ≠ Λ ∧ hA.eigenvalues j ≠ -Λ
  have hdisj_pn : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    linarith
  have hdisj_r : Disjoint (S_pos ∪ S_neg) S_rem := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [S_pos, S_neg, S_rem, mem_union, mem_filter, mem_univ, true_and] at hj1 hj2
    rcases hj1 with h1 | h2
    · exact hj2.1 h1
    · exact hj2.2 h2
  have hunion : (S_pos ∪ S_neg) ∪ S_rem = univ := by
    ext j
    simp only [S_pos, S_neg, S_rem, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases h1 : hA.eigenvalues j = Λ
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : hA.eigenvalues j = -Λ
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  refine ⟨(N : ℝ) * ∑ j : Fin N, |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j|,
    by positivity, fun t ht ↦ ?_⟩
  have hdecomp :
      Λ⁻¹ ^ t • (A ^ t *ᵥ v) - (eigProj hA Λ v + (-1 : ℝ) ^ t • eigProj hA (-Λ) v) =
        ∑ j ∈ S_rem,
          (hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j * (hA.eigenvalues j / Λ) ^ t) •
            (hA.eigenvectorBasis j).ofLp := by
    rw [mulVec_pow_eq_sum_eigenvectorBasis hA v t, smul_sum]
    have hsplit :
        (∑ j : Fin N,
          Λ⁻¹ ^ t • ((hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j * (hA.eigenvalues j) ^ t) •
            (hA.eigenvectorBasis j).ofLp)) =
        (∑ j ∈ S_pos,
          (hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j) • (hA.eigenvectorBasis j).ofLp) +
        (∑ j ∈ S_neg,
          ((-1 : ℝ) ^ t * hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j) •
            (hA.eigenvectorBasis j).ofLp) +
        (∑ j ∈ S_rem,
          (hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j * (hA.eigenvalues j / Λ) ^ t) •
            (hA.eigenvectorBasis j).ofLp) := by
      rw [← hunion, Finset.sum_union hdisj_r, Finset.sum_union hdisj_pn]
      congr 1
      · congr 1
        · refine sum_congr rfl fun j hj ↦ ?_
          have hμ : hA.eigenvalues j = Λ := (mem_filter.mp hj).2
          rw [smul_smul, hμ]
          congr 1
          have hcancel : Λ⁻¹ ^ t * Λ ^ t = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hΛne, one_pow]
          calc
            Λ⁻¹ ^ t * (hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j * Λ ^ t)
                = hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j * (Λ⁻¹ ^ t * Λ ^ t) := by ring
            _ = hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j := by rw [hcancel, mul_one]
        · refine sum_congr rfl fun j hj ↦ ?_
          have hμ : hA.eigenvalues j = -Λ := (mem_filter.mp hj).2
          rw [smul_smul, hμ]
          congr 1
          have hneg : (-Λ) ^ t = (-1 : ℝ) ^ t * Λ ^ t := by rw [neg_eq_neg_one_mul, mul_pow]
          have hcancel : Λ⁻¹ ^ t * Λ ^ t = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hΛne, one_pow]
          rw [hneg]
          calc
            Λ⁻¹ ^ t * (hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j * ((-1 : ℝ) ^ t * Λ ^ t))
                = (-1 : ℝ) ^ t * hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j *
                    (Λ⁻¹ ^ t * Λ ^ t) := by ring
            _ = (-1 : ℝ) ^ t * hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j := by
              rw [hcancel, mul_one]
      · refine sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
        congr 1
        rw [div_eq_mul_inv, mul_pow]
        ring
    rw [hsplit]
    have hpos_eq :
        ∑ j ∈ S_pos,
          hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j • (hA.eigenvectorBasis j).ofLp =
        eigProj hA Λ v := rfl
    have hneg_eq :
        ∑ j ∈ S_neg,
          ((-1 : ℝ) ^ t * hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j) •
            (hA.eigenvectorBasis j).ofLp =
        (-1 : ℝ) ^ t • eigProj hA (-Λ) v := by
      rw [eigProj, smul_sum]
      refine sum_congr rfl fun j _ ↦ by rw [smul_smul]
    rw [hpos_eq, hneg_eq, add_sub_cancel_left]
  rw [hdecomp, l1Norm]
  have hcoord : ∀ i : Fin N,
      |(∑ j ∈ S_rem,
          (hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j * (hA.eigenvalues j / Λ) ^ t) •
            (hA.eigenvectorBasis j).ofLp) i| ≤
        (∑ j : Fin N, |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j|) * (Λ₂ / Λ) ^ t := by
    intro i
    rw [Finset.sum_apply]
    calc
      |∑ j ∈ S_rem,
          ((hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j * (hA.eigenvalues j / Λ) ^ t) •
            (hA.eigenvectorBasis j).ofLp) i|
          ≤ ∑ j ∈ S_rem,
              |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j| *
                |hA.eigenvalues j / Λ| ^ t * |(hA.eigenvectorBasis j).ofLp i| := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
            simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow, le_refl]
      _ ≤ ∑ j ∈ S_rem, |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j| * (Λ₂ / Λ) ^ t := by
            refine sum_le_sum fun j hj ↦ ?_
            have hbj : |(hA.eigenvectorBasis j).ofLp i| ≤ 1 := by
              have hle : ‖(hA.eigenvectorBasis j).ofLp i‖ ≤ ‖hA.eigenvectorBasis j‖ :=
                PiLp.norm_apply_le (hA.eigenvectorBasis j) i
              simpa [Real.norm_eq_abs, hA.eigenvectorBasis.orthonormal.1 j] using hle
            by_cases hc : hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j = 0
            · simp [hc]
            · have hmem := (mem_filter.mp hj).2
              have hle_sub : |hA.eigenvalues j| ≤ Λ₂ :=
                abs_eigenvalue_le_subdominant hA hc hmem.1 hmem.2
              have hratio : |hA.eigenvalues j / Λ| ≤ Λ₂ / Λ := by
                rw [abs_div, abs_of_pos hΛpos]
                exact div_le_div_of_nonneg_right hle_sub hΛpos.le
              have hpow : |hA.eigenvalues j / Λ| ^ t ≤ (Λ₂ / Λ) ^ t :=
                pow_le_pow_left₀ (abs_nonneg _) hratio t
              calc
                |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j| * |hA.eigenvalues j / Λ| ^ t *
                    |(hA.eigenvectorBasis j).ofLp i|
                    ≤ |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j| * |hA.eigenvalues j / Λ| ^ t *
                        1 := by gcongr
                _ = |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j| *
                      |hA.eigenvalues j / Λ| ^ t := mul_one _
                _ ≤ |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j| * (Λ₂ / Λ) ^ t := by gcongr
      _ ≤ ∑ j : Fin N, |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j| * (Λ₂ / Λ) ^ t :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
              mul_nonneg (abs_nonneg _) (pow_nonneg (div_nonneg (subdominantActiveRadius_nonneg _ _)
                hΛpos.le) t)
      _ = (∑ j : Fin N, |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j|) * (Λ₂ / Λ) ^ t := by
            rw [← Finset.sum_mul]
  calc
    ∑ i : Fin N,
        |(∑ j ∈ S_rem,
          (hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j * (hA.eigenvalues j / Λ) ^ t) •
            (hA.eigenvectorBasis j).ofLp) i|
        ≤ ∑ _i : Fin N,
            (∑ j : Fin N, |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j|) * (Λ₂ / Λ) ^ t :=
          sum_le_sum fun i _ ↦ hcoord i
    _ = (N : ℝ) * (∑ j : Fin N, |hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j|) *
          (Λ₂ / Λ) ^ t := by
          simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma mulVec_nonneg {A : Matrix (Fin N) (Fin N) ℝ} (hAnn : ∀ i j, 0 ≤ A i j)
    {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin N) :
    0 ≤ (A *ᵥ v) i := by
  rw [Matrix.mulVec, dotProduct]
  exact sum_nonneg fun j _ ↦ mul_nonneg (hAnn i j) (hv j)

private lemma mulVec_pow_nonneg {A : Matrix (Fin N) (Fin N) ℝ} (hAnn : ∀ i j, 0 ≤ A i j)
    {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (t : ℕ) (i : Fin N) :
    0 ≤ (A ^ t *ᵥ v) i := by
  induction t generalizing i with
  | zero => simpa using hv i
  | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact mulVec_nonneg hAnn ih i

theorem eigProj_pos_nonneg_and_ne_zero {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hAnn : ∀ i j, 0 ≤ A i j) {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hAv : A *ᵥ v ≠ 0) :
    (∀ i, 0 ≤ eigProj hA (activeSpectralRadius hA v) v i) ∧
      eigProj hA (activeSpectralRadius hA v) v ≠ 0 := by
  classical
  set Λ := activeSpectralRadius hA v
  set Λ₂ := subdominantActiveRadius hA v
  set uPos := eigProj hA Λ v
  set uNeg := eigProj hA (-Λ) v
  have hΛpos : 0 < Λ := activeSpectralRadius_pos hA hAv
  have hratio_nonneg : 0 ≤ Λ₂ / Λ := div_nonneg (subdominantActiveRadius_nonneg hA v) hΛpos.le
  have hratio_lt : Λ₂ / Λ < 1 := (div_lt_one hΛpos).mpr (subdominantActiveRadius_lt hA hAv)
  rcases spectral_remainder_bound hA hAv with ⟨C, hC0, hC⟩
  have hpow0 : Tendsto (fun t : ℕ ↦ C * (Λ₂ / Λ) ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).const_mul C
  have heven : Tendsto (fun m : ℕ ↦ Λ⁻¹ ^ (2 * m + 2) • (A ^ (2 * m + 2) *ᵥ v))
      atTop (𝓝 (uPos + uNeg)) := by
    rw [← tendsto_l1Norm_zero_iff]
    refine squeeze_zero (fun _ ↦ l1Norm_nonneg _) (fun m ↦ ?_)
      (hpow0.comp (tendsto_two_mul_add 2))
    have hsign : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
      have : 2 * m + 2 = 2 * (m + 1) := by ring
      rw [this, pow_mul]
      norm_num
    simpa only [Function.comp_apply, hsign, one_smul] using hC (2 * m + 2) (by omega)
  have hodd : Tendsto (fun m : ℕ ↦ Λ⁻¹ ^ (2 * m + 1) • (A ^ (2 * m + 1) *ᵥ v))
      atTop (𝓝 (uPos - uNeg)) := by
    rw [← tendsto_l1Norm_zero_iff]
    refine squeeze_zero (fun _ ↦ l1Norm_nonneg _) (fun m ↦ ?_)
      (hpow0.comp (tendsto_two_mul_add 1))
    have hsign : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    simpa only [Function.comp_apply, hsign, neg_one_smul, ← sub_eq_add_neg] using
      hC (2 * m + 1) (by omega)
  have hsum_nonneg : ∀ i, 0 ≤ uPos i + uNeg i := fun i ↦
    ge_of_tendsto' ((tendsto_pi_nhds.mp heven) i) fun m ↦
      mul_nonneg (pow_nonneg (inv_nonneg.mpr hΛpos.le) _) (mulVec_pow_nonneg hAnn hv _ i)
  have hsub_nonneg : ∀ i, 0 ≤ uPos i - uNeg i := fun i ↦
    ge_of_tendsto' ((tendsto_pi_nhds.mp hodd) i) fun m ↦
      mul_nonneg (pow_nonneg (inv_nonneg.mpr hΛpos.le) _) (mulVec_pow_nonneg hAnn hv _ i)
  have hu_nonneg : ∀ i, 0 ≤ uPos i := fun i ↦ by linarith [hsum_nonneg i, hsub_nonneg i]
  refine ⟨hu_nonneg, fun hzero ↦ ?_⟩
  have hu_neg_zero : uNeg = 0 := by
    ext i
    have h1 := hsum_nonneg i
    have h2 := hsub_nonneg i
    rw [hzero, Pi.zero_apply] at h1 h2
    rw [Pi.zero_apply]
    linarith
  have hne : (activeIndices hA v).Nonempty := (activeIndices_nonempty_iff hA v).mpr hAv
  rcases Finset.exists_mem_eq_sup' hne (fun j ↦ |hA.eigenvalues j|) with ⟨j₀, hj₀, hEq⟩
  have hEq' : |hA.eigenvalues j₀| = Λ := by
    have hdef : Λ = (activeIndices hA v).sup' hne fun j ↦ |hA.eigenvalues j| := by
      change activeSpectralRadius hA v = _
      rw [activeSpectralRadius]
      simp only [hne, ↓reduceDIte]
    rw [hdef, hEq]
  have hc0 : hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j₀ ≠ 0 := (mem_filter.mp hj₀).2.1
  rcases eq_or_eq_neg_of_abs_eq hEq' with h1 | h2
  · exact hc0 ((eigProj_eq_zero_iff hA Λ v).mp hzero j₀ h1)
  · exact hc0 ((eigProj_eq_zero_iff hA (-Λ) v).mp hu_neg_zero j₀ h2)

theorem mulVec_pow_ne_zero {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {v : Fin N → ℝ} (hAv : A *ᵥ v ≠ 0) (t : ℕ) :
    A ^ t *ᵥ v ≠ 0 := by
  intro hzero
  have hne : (activeIndices hA v).Nonempty := (activeIndices_nonempty_iff hA v).mpr hAv
  rcases hne with ⟨j, hj⟩
  have hmem := (mem_filter.mp hj).2
  have hmul := mulVec_pow_eq_sum_eigenvectorBasis hA v t
  rw [hzero] at hmul
  have hdp := congrArg (dotProduct (hA.eigenvectorBasis j).ofLp) hmul
  rw [dotProduct_zero, dotProduct_sum, Finset.sum_eq_single j] at hdp
  · simp only [dotProduct_smul, orthonormal_dotProduct_eq_ite, ↓reduceIte, smul_eq_mul,
      mul_one] at hdp
    exact mul_ne_zero hmem.1 (pow_ne_zero t hmem.2) hdp.symm
  · intro k _ hkj
    simp [dotProduct_smul, orthonormal_dotProduct_eq_ite, Ne.symm hkj]
  · simp

/-- **Exponential Convergence of Symmetric Nonnegative Power Iteration (`main.tex:525-526`,
repaired)**: If `A ≥ 0` is symmetric, `v ≥ 0`, `A *ᵥ v ≠ 0`, and the `-Λ`-eigenspace is orthogonal
to `v` (`eigProj hA (-Λ) v = 0`), then `l1Normalize (A^t *ᵥ v)` converges to the `+Λ`-eigenvector
`l1Normalize (eigProj hA Λ v)` at explicit exponential rate `O((Λ₂ / Λ)^t)`. -/
theorem exists_exp_rate_l1Normalize_pow {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hAnn : ∀ i j, 0 ≤ A i j) {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hAv : A *ᵥ v ≠ 0)
    (hgap : eigProj hA (-(activeSpectralRadius hA v)) v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
      l1Norm (l1Normalize (A ^ t *ᵥ v) -
        l1Normalize (eigProj hA (activeSpectralRadius hA v) v)) ≤
        C * (subdominantActiveRadius hA v / activeSpectralRadius hA v) ^ t := by
  set Λ := activeSpectralRadius hA v
  set Λ₂ := subdominantActiveRadius hA v
  set uPos := eigProj hA Λ v
  have hΛpos : 0 < Λ := activeSpectralRadius_pos hA hAv
  have hu_ne : uPos ≠ 0 := (eigProj_pos_nonneg_and_ne_zero hA hAnn hv hAv).2
  have hnu_pos : 0 < l1Norm uPos := l1Norm_pos_of_ne_zero hu_ne
  rcases spectral_remainder_bound hA hAv with ⟨C, hC0, hC⟩
  refine ⟨2 * C / l1Norm uPos, by positivity, fun t ht ↦ ?_⟩
  have hscale : l1Normalize (A ^ t *ᵥ v) = l1Normalize (Λ⁻¹ ^ t • (A ^ t *ᵥ v)) :=
    (l1Normalize_smul_pos (pow_pos (inv_pos.mpr hΛpos) t) _).symm
  have ha_ne : Λ⁻¹ ^ t • (A ^ t *ᵥ v) ≠ 0 :=
    smul_ne_zero (pow_ne_zero t (inv_ne_zero hΛpos.ne')) (mulVec_pow_ne_zero hA hAv t)
  rw [hscale]
  calc
    l1Norm (l1Normalize (Λ⁻¹ ^ t • (A ^ t *ᵥ v)) - l1Normalize uPos)
        ≤ 2 * l1Norm (Λ⁻¹ ^ t • (A ^ t *ᵥ v) - uPos) / l1Norm uPos :=
          l1Norm_l1Normalize_sub_le ha_ne hu_ne
    _ ≤ 2 * (C * (Λ₂ / Λ) ^ t) / l1Norm uPos := by
          have hCt := hC t ht
          have hgap' : eigProj hA (-activeSpectralRadius hA v) v = 0 := hgap
          rw [hgap', smul_zero, add_zero] at hCt
          gcongr
    _ = 2 * C / l1Norm uPos * (Λ₂ / Λ) ^ t := by ring

theorem tendsto_l1Normalize_pow_of_gap {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hAnn : ∀ i j, 0 ≤ A i j) {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hAv : A *ᵥ v ≠ 0)
    (hgap : eigProj hA (-(activeSpectralRadius hA v)) v = 0) :
    Tendsto (fun t : ℕ ↦ l1Normalize (A ^ t *ᵥ v)) atTop
      (𝓝 (l1Normalize (eigProj hA (activeSpectralRadius hA v) v))) := by
  set Λ := activeSpectralRadius hA v
  set Λ₂ := subdominantActiveRadius hA v
  have hΛpos : 0 < Λ := activeSpectralRadius_pos hA hAv
  have hratio0 : 0 ≤ Λ₂ / Λ := div_nonneg (subdominantActiveRadius_nonneg hA v) hΛpos.le
  have hratio1 : Λ₂ / Λ < 1 := (div_lt_one hΛpos).mpr (subdominantActiveRadius_lt hA hAv)
  rcases exists_exp_rate_l1Normalize_pow hA hAnn hv hAv hgap with ⟨C, _, hC⟩
  rw [← tendsto_l1Norm_zero_iff]
  have hpow0 : Tendsto (fun t : ℕ ↦ C * (Λ₂ / Λ) ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1).const_mul C
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ l1Norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, hC⟩) hpow0

/-- **Exact `iff` Convergence Criterion for Symmetric Nonnegative Power Iteration**:
For a symmetric nonnegative matrix `A ≥ 0` and nonnegative `v ≥ 0` with `A *ᵥ v ≠ 0`, the
normalized power iterates `l1Normalize (A^t *ᵥ v)` converge as `t → ∞` if and only if
`eigProj hA (-Λ) v = 0` (i.e., `-Λ` has no active component in `v`). -/
theorem tendsto_l1Normalize_pow_iff {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hAnn : ∀ i j, 0 ≤ A i j) {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hAv : A *ᵥ v ≠ 0) :
    (∃ L : Fin N → ℝ, Tendsto (fun t : ℕ ↦ l1Normalize (A ^ t *ᵥ v)) atTop (𝓝 L)) ↔
      eigProj hA (-(activeSpectralRadius hA v)) v = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    set Λ := activeSpectralRadius hA v
    set Λ₂ := subdominantActiveRadius hA v
    set uPos := eigProj hA Λ v
    set uNeg := eigProj hA (-Λ) v
    have hΛpos : 0 < Λ := activeSpectralRadius_pos hA hAv
    have hu_ne : uPos ≠ 0 := (eigProj_pos_nonneg_and_ne_zero hA hAnn hv hAv).2
    have horth : dotProduct uPos uNeg = 0 :=
      dotProduct_eigProj_eq_zero hA (by linarith) v
    have hdp_pos : 0 < dotProduct uPos uPos := by
      have hne0 : ∃ i, uPos i ≠ 0 := Function.ne_iff.mp hu_ne
      rcases hne0 with ⟨i, hi⟩
      calc
        0 < uPos i * uPos i := mul_self_pos.mpr hi
        _ ≤ ∑ j : Fin N, uPos j * uPos j :=
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (uPos j)) (mem_univ i)
    have hplus_ne : uPos + uNeg ≠ 0 := by
      intro h0
      have hdp : dotProduct uPos (uPos + uNeg) = 0 := by simp [h0]
      rw [dotProduct_add, horth, add_zero] at hdp
      linarith
    have hminus_ne : uPos - uNeg ≠ 0 := by
      intro h0
      have hdp : dotProduct uPos (uPos - uNeg) = 0 := by simp [h0]
      rw [dotProduct_sub, horth, sub_zero] at hdp
      linarith
    have hratio0 : 0 ≤ Λ₂ / Λ := div_nonneg (subdominantActiveRadius_nonneg hA v) hΛpos.le
    have hratio1 : Λ₂ / Λ < 1 := (div_lt_one hΛpos).mpr (subdominantActiveRadius_lt hA hAv)
    rcases spectral_remainder_bound hA hAv with ⟨C, _, hC⟩
    have hpow0 : Tendsto (fun t : ℕ ↦ C * (Λ₂ / Λ) ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1).const_mul C
    have heven_raw : Tendsto (fun m : ℕ ↦ Λ⁻¹ ^ (2 * m + 2) • (A ^ (2 * m + 2) *ᵥ v))
        atTop (𝓝 (uPos + uNeg)) := by
      rw [← tendsto_l1Norm_zero_iff]
      refine squeeze_zero (fun _ ↦ l1Norm_nonneg _) (fun m ↦ ?_)
        (hpow0.comp (tendsto_two_mul_add 2))
      have hsign : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
        have : 2 * m + 2 = 2 * (m + 1) := by ring
        rw [this, pow_mul]
        norm_num
      simpa only [Function.comp_apply, hsign, one_smul] using hC (2 * m + 2) (by omega)
    have hodd_raw : Tendsto (fun m : ℕ ↦ Λ⁻¹ ^ (2 * m + 1) • (A ^ (2 * m + 1) *ᵥ v))
        atTop (𝓝 (uPos - uNeg)) := by
      rw [← tendsto_l1Norm_zero_iff]
      refine squeeze_zero (fun _ ↦ l1Norm_nonneg _) (fun m ↦ ?_)
        (hpow0.comp (tendsto_two_mul_add 1))
      have hsign : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      simpa only [Function.comp_apply, hsign, neg_one_smul, ← sub_eq_add_neg] using
        hC (2 * m + 1) (by omega)
    have heven_norm : Tendsto (fun m : ℕ ↦ l1Normalize (A ^ (2 * m + 2) *ᵥ v))
        atTop (𝓝 (l1Normalize (uPos + uNeg))) := by
      have h := tendsto_l1Normalize_of_tendsto heven_raw hplus_ne
      simpa only [l1Normalize_smul_pos (pow_pos (inv_pos.mpr hΛpos) _)] using h
    have hodd_norm : Tendsto (fun m : ℕ ↦ l1Normalize (A ^ (2 * m + 1) *ᵥ v))
        atTop (𝓝 (l1Normalize (uPos - uNeg))) := by
      have h := tendsto_l1Normalize_of_tendsto hodd_raw hminus_ne
      simpa only [l1Normalize_smul_pos (pow_pos (inv_pos.mpr hΛpos) _)] using h
    have hL_even : Tendsto (fun m : ℕ ↦ l1Normalize (A ^ (2 * m + 2) *ᵥ v)) atTop (𝓝 L) :=
      hL.comp (tendsto_two_mul_add 2)
    have hL_odd : Tendsto (fun m : ℕ ↦ l1Normalize (A ^ (2 * m + 1) *ᵥ v)) atTop (𝓝 L) :=
      hL.comp (tendsto_two_mul_add 1)
    have hEq_norm : l1Normalize (uPos + uNeg) = l1Normalize (uPos - uNeg) :=
      (tendsto_nhds_unique heven_norm hL_even).trans (tendsto_nhds_unique hL_odd hodd_norm)
    have hnp : l1Norm (uPos + uNeg) ≠ 0 := (l1Norm_pos_of_ne_zero hplus_ne).ne'
    have hnm : l1Norm (uPos - uNeg) ≠ 0 := (l1Norm_pos_of_ne_zero hminus_ne).ne'
    have hprop : uPos + uNeg = (l1Norm (uPos + uNeg) / l1Norm (uPos - uNeg)) • (uPos - uNeg) := by
      ext i
      have hi := congrArg (fun f : Fin N → ℝ ↦ f i) hEq_norm
      rw [l1Normalize_apply, l1Normalize_apply] at hi
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hnp, hnm] at hi ⊢
      linarith
    have hdp_eq := congrArg (dotProduct uPos) hprop
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, horth, add_zero, sub_zero,
      smul_eq_mul] at hdp_eq
    have hc1 : l1Norm (uPos + uNeg) / l1Norm (uPos - uNeg) = 1 := by
      nlinarith
    rw [hc1, one_smul] at hprop
    ext i
    have hi := congrArg (fun f : Fin N → ℝ ↦ f i) hprop
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  · intro hgap
    exact ⟨l1Normalize (eigProj hA (activeSpectralRadius hA v) v),
      tendsto_l1Normalize_pow_of_gap hA hAnn hv hAv hgap⟩

end SpectralPowerIteration

section SymmetricPerronFrobenius

variable {N : ℕ}

/-- **Elementary Symmetric Perron–Frobenius for Strictly Positive Squares**:
If `A : Matrix (Fin N) (Fin N) ℝ` is symmetric, entrywise nonnegative, and `A^2` is entrywise
strictly positive, then `A` has a strictly positive spectral radius `Λ > 0` such that every
eigenvalue `μ ≠ Λ` satisfies `|μ| < Λ`, and every `±Λ`-eigenvector has constant strict sign. -/
theorem abs_eigenvalue_lt_of_sq_pos [NeZero N] {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hAnn : ∀ i j, 0 ≤ A i j) (hsq : ∀ i j, 0 < (A ^ 2) i j) :
    ∃ Λ : ℝ, 0 < Λ ∧ (∀ j : Fin N, |hA.eigenvalues j| ≤ Λ) ∧
      (∀ j : Fin N, hA.eigenvalues j ≠ Λ → |hA.eigenvalues j| < Λ) ∧
      (∃ j₀ : Fin N, hA.eigenvalues j₀ = Λ ∧
        ((∀ i, 0 < (hA.eigenvectorBasis j₀).ofLp i) ∨
          (∀ i, (hA.eigenvectorBasis j₀).ofLp i < 0))) := by
  have huniv : (univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  set Λ := univ.sup' huniv fun j : Fin N ↦ |hA.eigenvalues j|
  have hle_Λ : ∀ j : Fin N, |hA.eigenvalues j| ≤ Λ :=
    fun j ↦ le_sup' (fun k ↦ |hA.eigenvalues k|) (mem_univ j)
  have hA_ne : A ≠ 0 := by
    intro h0
    have hpos := hsq ⟨0, NeZero.pos N⟩ ⟨0, NeZero.pos N⟩
    simp [h0] at hpos
  have hΛpos : 0 < Λ := by
    by_contra hle
    have hzero_eig : hA.eigenvalues = 0 := by
      ext j
      have hj := hle_Λ j
      have h0 : |hA.eigenvalues j| ≤ 0 := by linarith
      exact abs_nonpos_iff.mp h0
    exact hA_ne (hA.eigenvalues_eq_zero_iff.mp hzero_eig)
  have hrayleigh : ∀ w : Fin N → ℝ,
      dotProduct w (A ^ 2 *ᵥ w) ≤ Λ ^ 2 * dotProduct w w := by
    intro w
    have hw_exp := vec_eq_sum_eigenvectorBasis hA w
    have hAw := mulVec_pow_eq_sum_eigenvectorBasis hA w 2
    have hdp_w : dotProduct w w =
        ∑ j : Fin N, (hA.eigenvectorBasis.repr (WithLp.toLp 2 w) j) ^ 2 := by
      conv_lhs => rw [hw_exp]
      rw [sum_dotProduct]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_sum, Finset.sum_eq_single j]
      · simp [smul_dotProduct, dotProduct_smul, orthonormal_dotProduct_eq_ite, sq]
      · intro k _ hkj; simp [smul_dotProduct, dotProduct_smul, orthonormal_dotProduct_eq_ite,
          Ne.symm hkj]
      · simp
    have hdp_Aw : dotProduct w (A ^ 2 *ᵥ w) =
        ∑ j : Fin N, (hA.eigenvectorBasis.repr (WithLp.toLp 2 w) j) ^ 2 *
          (hA.eigenvalues j) ^ 2 := by
      rw [hAw]
      conv_lhs => arg 1; rw [hw_exp]
      rw [sum_dotProduct]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_sum, Finset.sum_eq_single j]
      · simp only [smul_dotProduct, dotProduct_smul, orthonormal_dotProduct_eq_ite, ↓reduceIte,
          smul_eq_mul, mul_one]
        ring
      · intro k _ hkj; simp [smul_dotProduct, dotProduct_smul, orthonormal_dotProduct_eq_ite,
          Ne.symm hkj]
      · simp
    rw [hdp_Aw, hdp_w, Finset.mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    have hsq_le : (hA.eigenvalues j) ^ 2 ≤ Λ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle_Λ j) 2
    nlinarith [sq_nonneg (hA.eigenvectorBasis.repr (WithLp.toLp 2 w) j)]
  have hdom_sign : ∀ j : Fin N, |hA.eigenvalues j| = Λ →
      hA.eigenvalues j = Λ ∧
        ((∀ i, 0 < (hA.eigenvectorBasis j).ofLp i) ∨
          (∀ i, (hA.eigenvectorBasis j).ofLp i < 0)) := by
    intro j hEq
    set u : Fin N → ℝ := (hA.eigenvectorBasis j).ofLp
    set u_abs : Fin N → ℝ := fun i ↦ |u i|
    have hu_norm : dotProduct u u = 1 := by
      have h := hA.eigenvectorBasis.orthonormal.1 j
      have hsq1 : ‖hA.eigenvectorBasis j‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq1
      simpa [dotProduct, u, Real.norm_eq_abs, sq_abs, sq] using hsq1
    have hu_abs_norm : dotProduct u_abs u_abs = 1 := by
      calc
        dotProduct u_abs u_abs = ∑ i : Fin N, |u i| * |u i| := rfl
        _ = ∑ i : Fin N, u i * u i := sum_congr rfl fun i _ ↦ abs_mul_abs_self (u i)
        _ = 1 := hu_norm
    have hAu : A *ᵥ u = hA.eigenvalues j • u := hA.mulVec_eigenvectorBasis j
    have hsq_eig : (hA.eigenvalues j) ^ 2 = Λ ^ 2 := by
      rw [← sq_abs, hEq]
    have hA2u : A ^ 2 *ᵥ u = Λ ^ 2 • u := by
      rw [pow_two, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_smul, hAu, smul_smul, ← sq, hsq_eig]
    have hLHS : dotProduct u (A ^ 2 *ᵥ u) = Λ ^ 2 := by
      rw [hA2u, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
    have hle1 : dotProduct u (A ^ 2 *ᵥ u) ≤ dotProduct u_abs (A ^ 2 *ᵥ u_abs) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_
      have hpos := (hsq a b).le
      have hab : u a * u b ≤ |u a| * |u b| := by
        rw [← abs_mul]
        exact le_abs_self _
      have : u a * ((A ^ 2) a b * u b) = (A ^ 2) a b * (u a * u b) := by ring
      have : u_abs a * ((A ^ 2) a b * u_abs b) = (A ^ 2) a b * (|u a| * |u b|) := by
        simp [u_abs]; ring
      nlinarith
    have hle2 : dotProduct u_abs (A ^ 2 *ᵥ u_abs) ≤ Λ ^ 2 := by
      simpa [hu_abs_norm] using hrayleigh u_abs
    have hsum_zero :
        ∑ a : Fin N, ∑ b : Fin N, (A ^ 2) a b * (|u a| * |u b| - u a * u b) = 0 := by
      have hrw :
          dotProduct u_abs (A ^ 2 *ᵥ u_abs) - dotProduct u (A ^ 2 *ᵥ u) =
            ∑ a : Fin N, ∑ b : Fin N, (A ^ 2) a b * (|u a| * |u b| - u a * u b) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib, u_abs]
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
      linarith
    have hsame_sign : ∀ a b : Fin N, u a * u b = |u a| * |u b| := by
      intro a b
      have hnonneg_outer : ∀ x ∈ (univ : Finset (Fin N)),
          0 ≤ ∑ y : Fin N, (A ^ 2) x y * (|u x| * |u y| - u x * u y) := by
        intro x _
        refine sum_nonneg fun y _ ↦ mul_nonneg (hsq x y).le ?_
        rw [← abs_mul]
        linarith [le_abs_self (u x * u y)]
      have ha0 := (sum_eq_zero_iff_of_nonneg hnonneg_outer).mp hsum_zero a (mem_univ a)
      have hnonneg_inner : ∀ y ∈ (univ : Finset (Fin N)),
          0 ≤ (A ^ 2) a y * (|u a| * |u y| - u a * u y) := by
        intro y _
        refine mul_nonneg (hsq a y).le ?_
        rw [← abs_mul]
        linarith [le_abs_self (u a * u y)]
      have hab0 := (sum_eq_zero_iff_of_nonneg hnonneg_inner).mp ha0 b (mem_univ b)
      have hsub0 := (mul_eq_zero.mp hab0).resolve_left (hsq a b).ne'
      linarith
    have hu_ne : ∃ a : Fin N, u a ≠ 0 := by
      by_contra hall
      push Not at hall
      have : dotProduct u u = 0 := by simp [dotProduct, hall]
      linarith
    rcases hu_ne with ⟨a₀, ha₀⟩
    have hsign_const : (∀ b, 0 ≤ u b) ∨ (∀ b, u b ≤ 0) := by
      rcases lt_or_gt_of_ne ha₀ with hlt | hgt
      · right
        intro b
        have h := hsame_sign a₀ b
        rw [abs_of_neg hlt] at h
        by_contra hpos
        push Not at hpos
        rw [abs_of_pos hpos] at h
        nlinarith
      · left
        intro b
        have h := hsame_sign a₀ b
        rw [abs_of_pos hgt] at h
        by_contra hneg_b
        push Not at hneg_b
        rw [abs_of_neg hneg_b] at h
        nlinarith
    have hstrict : (∀ i, 0 < u i) ∨ (∀ i, u i < 0) := by
      rcases hsign_const with hp | hn
      · left
        intro i
        have ha₀_pos : 0 < u a₀ := lt_of_le_of_ne (hp a₀) (Ne.symm ha₀)
        have hmul_pos : 0 < (A ^ 2 *ᵥ u) i := by
          calc
            0 < (A ^ 2) i a₀ * u a₀ := mul_pos (hsq i a₀) ha₀_pos
            _ ≤ ∑ k : Fin N, (A ^ 2) i k * u k :=
              Finset.single_le_sum (fun k _ ↦ mul_nonneg (hsq i k).le (hp k)) (mem_univ a₀)
        have hi := congrArg (fun f : Fin N → ℝ ↦ f i) hA2u
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        nlinarith [sq_pos_of_pos hΛpos]
      · right
        intro i
        have ha₀_neg : u a₀ < 0 := lt_of_le_of_ne (hn a₀) ha₀
        have hmul_neg : (A ^ 2 *ᵥ u) i < 0 := by
          have hpos : 0 < ∑ k : Fin N, (A ^ 2) i k * (-u k) := by
            calc
              0 < (A ^ 2) i a₀ * (-u a₀) := mul_pos (hsq i a₀) (neg_pos.mpr ha₀_neg)
              _ ≤ ∑ k : Fin N, (A ^ 2) i k * (-u k) :=
                Finset.single_le_sum (fun k _ ↦ mul_nonneg (hsq i k).le (neg_nonneg.mpr (hn k)))
                  (mem_univ a₀)
          have hneg_sum : ∑ k : Fin N, (A ^ 2) i k * (-u k) = -(A ^ 2 *ᵥ u) i := by
            simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
          linarith
        have hi := congrArg (fun f : Fin N → ℝ ↦ f i) hA2u
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        nlinarith [sq_pos_of_pos hΛpos]
    have hdp_Au : dotProduct u (A *ᵥ u) = hA.eigenvalues j := by
      rw [hAu, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
    have hdp_nonneg : 0 ≤ dotProduct u (A *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ ?_
      have hprod_nonneg : 0 ≤ u a * u b := by
        rcases hsign_const with hp | hn
        · exact mul_nonneg (hp a) (hp b)
        · exact mul_nonneg_of_nonpos_of_nonpos (hn a) (hn b)
      have : u a * (A a b * u b) = A a b * (u a * u b) := by ring
      rw [this]
      exact mul_nonneg (hAnn a b) hprod_nonneg
    have hpos_eig : hA.eigenvalues j = Λ := by
      rcases eq_or_eq_neg_of_abs_eq hEq with h1 | h2
      · exact h1
      · linarith
    exact ⟨hpos_eig, hstrict⟩
  rcases Finset.exists_mem_eq_sup' huniv (fun j ↦ |hA.eigenvalues j|) with ⟨j₀, _, hEq₀⟩
  have hdom₀ := hdom_sign j₀ hEq₀.symm
  refine ⟨Λ, hΛpos, hle_Λ, fun j hj_ne ↦ ?_, ⟨j₀, hdom₀.1, hdom₀.2⟩⟩
  refine lt_of_le_of_ne (hle_Λ j) fun hEq ↦ hj_ne (hdom_sign j hEq).1

theorem eigProj_neg_eq_zero_of_sq_pos [NeZero N] {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hAnn : ∀ i j, 0 ≤ A i j) (hsq : ∀ i j, 0 < (A ^ 2) i j)
    {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hv_ne : v ≠ 0) :
    A *ᵥ v ≠ 0 ∧ eigProj hA (-(activeSpectralRadius hA v)) v = 0 := by
  have hAv : A *ᵥ v ≠ 0 := by
    intro h0
    have hA2v : A ^ 2 *ᵥ v = 0 := by
      rw [pow_two, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rcases Function.ne_iff.mp hv_ne with ⟨j₀, hj₀⟩
    have hj_pos : 0 < v j₀ := lt_of_le_of_ne (hv j₀) (Ne.symm hj₀)
    have hpos : 0 < (A ^ 2 *ᵥ v) ⟨0, NeZero.pos N⟩ := by
      calc
        0 < (A ^ 2) ⟨0, NeZero.pos N⟩ j₀ * v j₀ := mul_pos (hsq _ _) hj_pos
        _ ≤ ∑ j : Fin N, (A ^ 2) ⟨0, NeZero.pos N⟩ j * v j :=
          Finset.single_le_sum (fun j _ ↦ mul_nonneg (hsq _ j).le (hv j)) (mem_univ j₀)
    rw [hA2v, Pi.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hAv, ?_⟩
  rcases abs_eigenvalue_lt_of_sq_pos hA hAnn hsq with
    ⟨Λmax, hΛmax_pos, hle_max, hlt_max, ⟨j₀, hj₀_eig, hj₀_sign⟩⟩
  rcases Function.ne_iff.mp hv_ne with ⟨i₀, hi₀⟩
  have hi₀_pos : 0 < v i₀ := lt_of_le_of_ne (hv i₀) (Ne.symm hi₀)
  have hrepr_ne : hA.eigenvectorBasis.repr (WithLp.toLp 2 v) j₀ ≠ 0 := by
    rw [hA.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simp only [star_trivial]
    rcases hj₀_sign with hpos | hneg
    · have hdp_pos : 0 < dotProduct (hA.eigenvectorBasis j₀).ofLp v := by
        calc
          0 < (hA.eigenvectorBasis j₀).ofLp i₀ * v i₀ := mul_pos (hpos i₀) hi₀_pos
          _ ≤ ∑ i : Fin N, (hA.eigenvectorBasis j₀).ofLp i * v i :=
            Finset.single_le_sum (fun i _ ↦ mul_nonneg (hpos i).le (hv i)) (mem_univ i₀)
      exact hdp_pos.ne'
    · have hdp_neg : dotProduct (hA.eigenvectorBasis j₀).ofLp v < 0 := by
        have hpos_neg : 0 < ∑ i : Fin N, (-(hA.eigenvectorBasis j₀).ofLp i) * v i := by
          calc
            0 < (-(hA.eigenvectorBasis j₀).ofLp i₀) * v i₀ :=
              mul_pos (neg_pos.mpr (hneg i₀)) hi₀_pos
            _ ≤ ∑ i : Fin N, (-(hA.eigenvectorBasis j₀).ofLp i) * v i :=
              Finset.single_le_sum (fun i _ ↦ mul_nonneg (neg_nonneg.mpr (hneg i).le) (hv i))
                (mem_univ i₀)
        have hneg_eq : ∑ i : Fin N, (-(hA.eigenvectorBasis j₀).ofLp i) * v i =
            -dotProduct (hA.eigenvectorBasis j₀).ofLp v := by
          simp only [dotProduct, neg_mul, Finset.sum_neg_distrib]
        linarith
      exact hdp_neg.ne
  have hΛ_eq : activeSpectralRadius hA v = Λmax := by
    refine le_antisymm ?_ ?_
    · classical
      have hne := (activeIndices_nonempty_iff hA v).mpr hAv
      rw [activeSpectralRadius]
      simp only [hne, ↓reduceDIte]
      exact Finset.sup'_le hne _ fun j _ ↦ hle_max j
    · have hle := abs_eigenvalue_le_activeSpectralRadius hA hrepr_ne
      rwa [hj₀_eig, abs_of_pos hΛmax_pos] at hle
  rw [hΛ_eq]
  refine (eigProj_eq_zero_iff hA (-Λmax) v).mpr fun j hj ↦ ?_
  have hlt := hlt_max j (by linarith)
  rw [hj, abs_neg, abs_of_pos hΛmax_pos] at hlt
  exact absurd hlt (lt_irrefl _)

end SymmetricPerronFrobenius

section GeometricMovingAverage

/-- Convergence of the geometric moving average `u (t + 1) = (1 / 2) • u t + (1 / 2) • w (t + 1)`
when `w t → L`. Used to transfer convergence of `w^{(t)}` to `w_aggr^{(t)}` (`main.tex:483`). -/
theorem tendsto_geomAvg {W : ℕ} {w u : ℕ → Fin W → ℝ} {L : Fin W → ℝ}
    (hw : Tendsto w atTop (𝓝 L))
    (hstep : ∀ t : ℕ, 1 ≤ t → u (t + 1) = (1 / 2 : ℝ) • u t + (1 / 2 : ℝ) • w (t + 1)) :
    Tendsto u atTop (𝓝 L) := by
  rw [tendsto_pi_nhds] at hw ⊢
  intro θ
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp (hw θ) (ε / 2) (by positivity) with ⟨T₀, hT₀⟩
  set T₁ := max T₀ 1
  have hbound : ∀ k : ℕ,
      |u (T₁ + k) θ - L θ| ≤
        (1 / 2 : ℝ) ^ k * |u T₁ θ - L θ| + (1 - (1 / 2 : ℝ) ^ k) * (ε / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have h1 : 1 ≤ T₁ + k := by omega
        have hstep_k := congrArg (fun f : Fin W → ℝ ↦ f θ) (hstep (T₁ + k) h1)
        have hT0_k : T₀ ≤ T₁ + k + 1 := by omega
        have hwk : |w (T₁ + k + 1) θ - L θ| < ε / 2 := by
          simpa [Real.dist_eq] using hT₀ (T₁ + k + 1) hT0_k
        have heq : u (T₁ + (k + 1)) θ - L θ =
            (1 / 2 : ℝ) * (u (T₁ + k) θ - L θ) + (1 / 2 : ℝ) * (w (T₁ + k + 1) θ - L θ) := by
          have : T₁ + (k + 1) = (T₁ + k) + 1 := by omega
          rw [this, hstep_k]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [heq]
        calc
          |(1 / 2 : ℝ) * (u (T₁ + k) θ - L θ) + (1 / 2 : ℝ) * (w (T₁ + k + 1) θ - L θ)|
              ≤ |(1 / 2 : ℝ) * (u (T₁ + k) θ - L θ)| +
                  |(1 / 2 : ℝ) * (w (T₁ + k + 1) θ - L θ)| := abs_add_le _ _
          _ = (1 / 2 : ℝ) * |u (T₁ + k) θ - L θ| +
                (1 / 2 : ℝ) * |w (T₁ + k + 1) θ - L θ| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * |u T₁ θ - L θ| +
                (1 - (1 / 2 : ℝ) ^ k) * (ε / 2)) + (1 / 2 : ℝ) * (ε / 2) := by linarith
          _ = (1 / 2 : ℝ) ^ (k + 1) * |u T₁ θ - L θ| +
                (1 - (1 / 2 : ℝ) ^ (k + 1)) * (ε / 2) := by
                rw [pow_succ']
                ring
  have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * |u T₁ θ - L θ|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const |u T₁ θ - L θ|
  rcases Metric.tendsto_atTop.mp hpow0 (ε / 2) (by positivity) with ⟨K, hK⟩
  refine ⟨T₁ + K, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = T₁ + k := ⟨t - T₁, by omega⟩
  have hkK : K ≤ k := by omega
  have hsmall := hK k hkK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  rw [Real.dist_eq]
  have hb := hbound k
  have hpow_pos : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  nlinarith

end GeometricMovingAverage

end Papers.arxiv_2102_00949

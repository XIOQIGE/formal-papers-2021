module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Petr N. Vabishchevich, "Some methods for solving equations
with an operator function and applications for problems with a fractional power
of an operator", arXiv:2105.10432 (2021-05-21), https://arxiv.org/abs/2105.10432.
Original paper copyright (c) 2021 Petr N. Vabishchevich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_10432.Defs

/-!
# Spectral Minimum, Linear Solvability, A Priori Bounds, and General Error Estimates

General operator-function solvability, a priori weighted-norm estimates, and spectral
absolute/relative approximation error estimates on finite-dimensional real Hilbert spaces for
`arXiv:2105.10432`, Sections 2 and 3.0.

## Main declarations

- `Papers.arxiv_2105_10432.spectralMin`, `Papers.arxiv_2105_10432.spectralMin_def`,
  `Papers.arxiv_2105_10432.spectralMin_le_of_mem_spectrum`,
  `Papers.arxiv_2105_10432.le_spectralMin_iff`, `Papers.arxiv_2105_10432.spectralMin_pos_iff`,
  `Papers.arxiv_2105_10432.spectralMin_smul_one_le_cfc`,
  `Papers.arxiv_2105_10432.le_spectralMin_of_smul_one_le`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_cfc_of_spectralMin_pos`,
  `Papers.arxiv_2105_10432.spectralMin_eq_minEigenvalue_cfc`,
  `Papers.arxiv_2105_10432.spectralMin_rpow`: spectral minimum
  $\delta_f = \min_{\lambda \in \sigma(A)} f(\lambda)$, Loewner lower bound $f(A) \ge \delta_f I$,
  strict positivity criterion, and specialization to fractional powers
  $A^\alpha = \mathrm{CFC.rpow}\ A\ \alpha$.
- `Papers.arxiv_2105_10432.isStrictlyPositive_smul_one_add`,
  `Papers.arxiv_2105_10432.isUnit_smul_one_add_of_spectrum`,
  `Papers.arxiv_2105_10432.isUnit_smul_one_add`,
  `Papers.arxiv_2105_10432.ringInverse_smul_one_add_of_spectrum`,
  `Papers.arxiv_2105_10432.ringInverse_smul_one_add`,
  `Papers.arxiv_2105_10432.smul_one_add_apply_eq_iff_of_spectrum`,
  `Papers.arxiv_2105_10432.smul_one_add_apply_eq_iff`,
  `Papers.arxiv_2105_10432.smul_one_add_apply_eq_cfc_iff`: invertibility and explicit solution
  of the linear auxiliary equation $(c I + A) u = \varphi$ when $c + \delta > 0$ and $\delta I \le
  A$.
- `Papers.arxiv_2105_10432.cfc_apply_eq_iff_of_spectralMin_pos`,
  `Papers.arxiv_2105_10432.ringInverse_cfc_eq_of_spectralMin_pos`,
  `Papers.arxiv_2105_10432.rpow_eq_cfc_of_minEigenvalue_pos`,
  `Papers.arxiv_2105_10432.rpow_apply_eq_iff`, `Papers.arxiv_2105_10432.ringInverse_rpow_eq`:
  exact solution $u = f^{-1}(A)\varphi$ and fractional-power specialization
  $u = A^{-\alpha}\varphi$.
- `Papers.arxiv_2105_10432.weightedNorm_cfc_exact_eq`,
  `Papers.arxiv_2105_10432.weightedNorm_cfc_exact_sq_eq`,
  `Papers.arxiv_2105_10432.weightedNorm_cfc_exact_le`,
  `Papers.arxiv_2105_10432.norm_exact_eq`, `Papers.arxiv_2105_10432.norm_exact_le`,
  `Papers.arxiv_2105_10432.weightedNorm_rpow_exact_le`,
  `Papers.arxiv_2105_10432.norm_rpow_exact_le`: a priori energy and Hilbert-norm bounds for
  exact solutions of $f(A) u = \varphi$ and $A^\alpha u = \varphi$.
- `Papers.arxiv_2105_10432.error_eq_sum_eigenbasis`,
  `Papers.arxiv_2105_10432.error_eq_sum_eigenvaluesAsc`: eigenbasis expansions of the error
  $r(A)\varphi - f^{-1}(A)\varphi$.
- `Papers.arxiv_2105_10432.weightedNorm_cfc_sub_le_of_abs_bound`,
  `Papers.arxiv_2105_10432.weightedNorm_cfc_error_le_of_abs_bound`,
  `Papers.arxiv_2105_10432.norm_error_le_of_abs_bound`,
  `Papers.arxiv_2105_10432.opNorm_error_le_of_abs_bound`: error bounds under uniform absolute
  approximation error on $[\lambda_1, \lambda_K]$.
- `Papers.arxiv_2105_10432.weightedNorm_cfc_error_le_of_rel_bound`,
  `Papers.arxiv_2105_10432.norm_error_le_of_rel_bound`,
  `Papers.arxiv_2105_10432.weightedNorm_cfc_error_le_norm_of_rel_bound`,
  `Papers.arxiv_2105_10432.norm_error_le_norm_of_rel_bound`: error bounds under relative
  approximation error on $[\lambda_1, \lambda_K]$.

## Source correspondence

`apprOper.tex` (Sections 2 and 3.0, `arXiv:2105.10432`):
- ``: `Papers.arxiv_2105_10432.spectralMin`,
  `Papers.arxiv_2105_10432.spectralMin_smul_one_le_cfc`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_cfc_of_spectralMin_pos`.
- ``: `Papers.arxiv_2105_10432.spectralMin_rpow`,
  `Papers.arxiv_2105_10432.rpow_apply_eq_iff`,
  `Papers.arxiv_2105_10432.weightedNorm_rpow_exact_le`,
  `Papers.arxiv_2105_10432.norm_rpow_exact_le`.
- Lines 156–161 (`f(A) = c I + A, c + \delta > 0`):
  `Papers.arxiv_2105_10432.isStrictlyPositive_smul_one_add`,
  `Papers.arxiv_2105_10432.ringInverse_smul_one_add`,
  `Papers.arxiv_2105_10432.smul_one_add_apply_eq_iff`,
  `Papers.arxiv_2105_10432.smul_one_add_apply_eq_cfc_iff`.
- `` & ``: `Papers.arxiv_2105_10432.cfc_apply_eq_iff_of_spectralMin_pos`,
  `Papers.arxiv_2105_10432.ringInverse_cfc_eq_of_spectralMin_pos`.
- ``: `Papers.arxiv_2105_10432.weightedNorm_cfc_exact_sq_eq`,
  `Papers.arxiv_2105_10432.weightedNorm_cfc_exact_le`.
- ``: `Papers.arxiv_2105_10432.norm_exact_le`.
- ``: `Papers.arxiv_2105_10432.error_eq_sum_eigenbasis`,
  `Papers.arxiv_2105_10432.error_eq_sum_eigenvaluesAsc`.
- ``–``: `Papers.arxiv_2105_10432.weightedNorm_cfc_sub_le_of_abs_bound`,
  `Papers.arxiv_2105_10432.weightedNorm_cfc_error_le_of_abs_bound`,
  `Papers.arxiv_2105_10432.norm_error_le_of_abs_bound`.
- ``–``: `Papers.arxiv_2105_10432.weightedNorm_cfc_error_le_of_rel_bound`,
  `Papers.arxiv_2105_10432.norm_error_le_of_rel_bound`.

## Formalization Notes

None in Sections 2 and 3.0 (tacit nontriviality `Nontrivial H` is made explicit where extreme
eigenvalues or `spectralMin` are formed; the line 106 typo `(u, v)_D^{1/2}` is noted in
`Papers/arxiv_2105_10432/Defs.lean`).
-/

@[expose] public section

open ContinuousLinearMap InnerProductSpace Set
open scoped InnerProductSpace

namespace Papers.arxiv_2105_10432

section SpectralMinimum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Nontrivial H]

/-- Spectral minimum $\delta_f = \min_{\lambda \in \sigma(A)} f(\lambda)$ of a real function `f`
over the eigenvalues of a self-adjoint operator `A` on a nontrivial finite-dimensional real Hilbert
space. -/
noncomputable def spectralMin (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Module.finrank_pos⟩⟩)
    (fun i ↦ f (hA.isSymmetric.eigenvalues rfl i))

/-- Definitional expansion of `Papers.arxiv_2105_10432.spectralMin`. -/
theorem spectralMin_def (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    spectralMin A hA f =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Module.finrank_pos⟩⟩)
        (fun i ↦ f (hA.isSymmetric.eigenvalues rfl i)) :=
  rfl

/-- Every eigenvalue image `f (λ_i)` is bounded below by `spectralMin A hA f`. -/
theorem spectralMin_le_eigenvalue (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ)
    (i : Fin (Module.finrank ℝ H)) :
    spectralMin A hA f ≤ f (hA.isSymmetric.eigenvalues rfl i) := by
  rw [spectralMin_def]
  exact Finset.inf'_le (fun j ↦ f (hA.isSymmetric.eigenvalues rfl j)) (Finset.mem_univ i)

/-- `spectralMin A hA f` is attained at some point of `spectrum ℝ A`. -/
theorem spectralMin_mem_image_spectrum (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    spectralMin A hA f ∈ f '' spectrum ℝ A := by
  rw [spectralMin_def]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Module.finrank_pos⟩⟩)
    (fun j ↦ f (hA.isSymmetric.eigenvalues rfl j))
  refine ⟨hA.isSymmetric.eigenvalues rfl i, ?_, hi.symm⟩
  exact (mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩

/-- `spectralMin A hA f` belongs to `spectrum ℝ (cfc f A)`. -/
theorem spectralMin_mem_spectrum_cfc (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    spectralMin A hA f ∈ spectrum ℝ (cfc f A) := by
  rw [spectrum_cfc hA f]
  exact spectralMin_mem_image_spectrum A hA f

/-- For every `μ ∈ spectrum ℝ A`, `spectralMin A hA f ≤ f μ`. -/
theorem spectralMin_le_of_mem_spectrum {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) :
    spectralMin A hA f ≤ f μ := by
  obtain ⟨i, rfl⟩ := (mem_spectrum_iff_exists_eigenvalues hA μ).mp hμ
  exact spectralMin_le_eigenvalue A hA f i

/-- Characterization of lower bounds on `spectralMin A hA f`: `c ≤ spectralMin A hA f` if and
only if `c ≤ f μ` for all `μ ∈ spectrum ℝ A`. -/
theorem le_spectralMin_iff (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (c : ℝ) :
    c ≤ spectralMin A hA f ↔ ∀ μ ∈ spectrum ℝ A, c ≤ f μ := by
  constructor
  · intro hc μ hμ
    exact hc.trans (spectralMin_le_of_mem_spectrum hA f hμ)
  · intro hc
    rw [spectralMin_def, Finset.le_inf'_iff]
    intro i _
    exact hc _ ((mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩)

/-- Strict lower bound characterization: `c < spectralMin A hA f` if and only if `c < f μ` for
all `μ ∈ spectrum ℝ A`. -/
theorem lt_spectralMin_iff (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (c : ℝ) :
    c < spectralMin A hA f ↔ ∀ μ ∈ spectrum ℝ A, c < f μ := by
  constructor
  · intro hc μ hμ
    exact hc.trans_le (spectralMin_le_of_mem_spectrum hA f hμ)
  · intro hc
    rw [spectralMin_def, Finset.lt_inf'_iff]
    intro i _
    exact hc _ ((mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩)

/-- Strict positivity of `spectralMin A hA f` is equivalent to `0 < f μ` on `spectrum ℝ A`. -/
theorem spectralMin_pos_iff (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    0 < spectralMin A hA f ↔ ∀ μ ∈ spectrum ℝ A, 0 < f μ :=
  lt_spectralMin_iff A hA f 0

/-- Sharp spectral Loewner lower bound `(spectralMin A hA f) • 1 ≤ cfc f A`. -/
theorem spectralMin_smul_one_le_cfc (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    spectralMin A hA f • (1 : H →L[ℝ] H) ≤ cfc f A :=
  (smul_one_le_cfc_iff_spectrum hA f _).mpr fun _ hμ ↦
    spectralMin_le_of_mem_spectrum hA f hμ

/-- Sharpness of `spectralMin`: if `c • 1 ≤ cfc f A`, then `c ≤ spectralMin A hA f`. -/
theorem le_spectralMin_of_smul_one_le {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    {c : ℝ} (hcf : c • (1 : H →L[ℝ] H) ≤ cfc f A) : c ≤ spectralMin A hA f :=
  (le_spectralMin_iff A hA f c).mpr ((smul_one_le_cfc_iff_spectrum hA f c).mp hcf)

/-- When `0 < spectralMin A hA f`, the operator `cfc f A` is strictly positive. -/
theorem isStrictlyPositive_cfc_of_spectralMin_pos {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : 0 < spectralMin A hA f) :
    IsStrictlyPositive (cfc f A) :=
  (cfc_isStrictlyPositive_iff_spectrum hA f).mpr ((spectralMin_pos_iff A hA f).mp hf)

/-- `spectralMin A hA f` equals `minEigenvalue (cfc f A) (cfc_predicate f A)`. -/
theorem spectralMin_eq_minEigenvalue_cfc (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    spectralMin A hA f = minEigenvalue (cfc f A) (cfc_predicate f A) := by
  refine le_antisymm ?_ ?_
  · have hmem : minEigenvalue (cfc f A) (cfc_predicate f A) ∈ spectrum ℝ (cfc f A) :=
      minEigenvalue_mem_spectrum (cfc f A) (cfc_predicate f A)
    rw [spectrum_cfc hA f] at hmem
    obtain ⟨μ, hμ, hEq⟩ := hmem
    exact hEq ▸ spectralMin_le_of_mem_spectrum hA f hμ
  · exact (spectrum_subset_Icc_min_max (cfc f A) (cfc_predicate f A)
      (spectralMin_mem_spectrum_cfc A hA f)).1

/-- The spectral minimum of the identity function equals `minEigenvalue A hA`. -/
theorem spectralMin_id (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) :
    spectralMin A hA id = minEigenvalue A hA := by
  refine le_antisymm ?_ ?_
  · exact spectralMin_le_of_mem_spectrum hA id (minEigenvalue_mem_spectrum A hA)
  · exact (le_spectralMin_iff A hA id _).mpr fun μ hμ ↦
      (spectrum_subset_Icc_min_max A hA hμ).1

/-- For `0 ≤ minEigenvalue A hA` and `0 ≤ α`, the spectral minimum of `μ ↦ μ ^ α` equals
`(minEigenvalue A hA) ^ α`. -/
theorem spectralMin_rpow {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hmin : 0 ≤ minEigenvalue A hA)
    {α : ℝ} (hα : 0 ≤ α) :
    spectralMin A hA (fun μ ↦ μ ^ α) = minEigenvalue A hA ^ α := by
  refine le_antisymm ?_ ?_
  · exact spectralMin_le_of_mem_spectrum hA (fun μ ↦ μ ^ α) (minEigenvalue_mem_spectrum A hA)
  · refine (le_spectralMin_iff A hA (fun μ ↦ μ ^ α) _).mpr fun μ hμ ↦ ?_
    exact Real.rpow_le_rpow hmin (spectrum_subset_Icc_min_max A hA hμ).1 hα

/-- When `0 < minEigenvalue A hA` and `0 ≤ α`, `spectralMin A hA (fun μ ↦ μ ^ α)` is strictly
positive. -/
theorem spectralMin_rpow_pos {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hmin : 0 < minEigenvalue A hA)
    {α : ℝ} (hα : 0 ≤ α) :
    0 < spectralMin A hA (fun μ ↦ μ ^ α) := by
  rw [spectralMin_rpow hA hmin.le hα]
  exact Real.rpow_pos_of_pos hmin α

end SpectralMinimum

section LinearAuxiliary

section GeneralLinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `c + μ ≠ 0` for every `μ ∈ spectrum ℝ A`, then `c • 1 + A` is invertible. -/
theorem isUnit_smul_one_add_of_spectrum {A : H →L[ℝ] H} {c : ℝ}
    (hc : ∀ μ ∈ spectrum ℝ A, c + μ ≠ 0) :
    IsUnit (c • (1 : H →L[ℝ] H) + A) := by
  have hnot : -c ∉ spectrum ℝ A := fun hmem ↦ hc (-c) hmem (add_neg_cancel c)
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hnot
  have hunit : IsUnit ((-c) • (1 : H →L[ℝ] H) - A) := not_not.mp hnot
  simpa [neg_smul, add_comm] using hunit.neg

/-- When `c + μ ≠ 0` for all `μ ∈ spectrum ℝ A`, solving `(c • 1 + A) u = φ` is equivalent to
`u = Ring.inverse (c • 1 + A) φ`. -/
theorem smul_one_add_apply_eq_iff_of_spectrum {A : H →L[ℝ] H} {c : ℝ}
    (hc : ∀ μ ∈ spectrum ℝ A, c + μ ≠ 0) (u φ : H) :
    (c • (1 : H →L[ℝ] H) + A) u = φ ↔ u = Ring.inverse (c • (1 : H →L[ℝ] H) + A) φ := by
  set T : H →L[ℝ] H := c • (1 : H →L[ℝ] H) + A
  have hT : IsUnit T := isUnit_smul_one_add_of_spectrum hc
  constructor
  · intro h
    calc
      u = (1 : H →L[ℝ] H) u := rfl
      _ = (Ring.inverse T * T) u := by rw [Ring.inverse_mul_cancel T hT]
      _ = Ring.inverse T (T u) := by rw [mul_apply_eq_comp]
      _ = Ring.inverse T φ := by rw [h]
  · intro h
    calc
      T u = T (Ring.inverse T φ) := by rw [h]
      _ = (T * Ring.inverse T) φ := by rw [mul_apply_eq_comp]
      _ = (1 : H →L[ℝ] H) φ := by rw [Ring.mul_inverse_cancel T hT]
      _ = φ := rfl

end GeneralLinear

section SelfAdjointLinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Functional calculus identity `cfc (fun μ ↦ c + μ) A = c • 1 + A` for self-adjoint `A`. -/
theorem cfc_const_add_id {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    cfc (fun μ ↦ c + μ) A = c • (1 : H →L[ℝ] H) + A := by
  rw [cfc_add (R := ℝ) (f := fun _ ↦ c) (g := fun μ : ℝ ↦ μ) (a := A)
      continuousOn_const continuousOn_id,
    cfc_const c A, Algebra.algebraMap_eq_smul_one, cfc_id' ℝ A]

/-- If `δ • 1 ≤ A` and `0 < c + δ`, then `c • 1 + A` is strictly positive. -/
theorem isStrictlyPositive_smul_one_add {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {c δ : ℝ}
    (hcδ : 0 < c + δ) (hδA : δ • (1 : H →L[ℝ] H) ≤ A) :
    IsStrictlyPositive (c • (1 : H →L[ℝ] H) + A) := by
  have hsa : IsSelfAdjoint (c • (1 : H →L[ℝ] H) + A) := by
    rw [← cfc_const_add_id hA c]
    exact cfc_predicate _ A
  have hle : (c + δ) • (1 : H →L[ℝ] H) ≤ c • (1 : H →L[ℝ] H) + A := by
    rw [← cfc_const_add_id hA c, smul_one_le_cfc_iff_spectrum hA]
    intro μ hμ
    have hδμ : δ ≤ μ := (smul_one_le_iff_spectrum_subset_Ici hA).mp hδA hμ
    linarith
  exact isStrictlyPositive_of_smul_one_le hsa hcδ hle

/-- If `δ • 1 ≤ A` and `0 < c + δ`, then `c • 1 + A` is invertible. -/
theorem isUnit_smul_one_add {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {c δ : ℝ}
    (hcδ : 0 < c + δ) (hδA : δ • (1 : H →L[ℝ] H) ≤ A) :
    IsUnit (c • (1 : H →L[ℝ] H) + A) :=
  (isStrictlyPositive_smul_one_add hA hcδ hδA).isUnit

/-- When `c + μ ≠ 0` on `spectrum ℝ A` for self-adjoint `A`, `Ring.inverse (c • 1 + A)` equals
`cfc (fun μ ↦ (c + μ)⁻¹) A`. -/
theorem ringInverse_smul_one_add_of_spectrum {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : ∀ μ ∈ spectrum ℝ A, c + μ ≠ 0) :
    Ring.inverse (c • (1 : H →L[ℝ] H) + A) = cfc (fun μ ↦ (c + μ)⁻¹) A := by
  rw [← cfc_const_add_id hA c]
  exact ringInverse_cfc_eq hA hc

/-- When `δ • 1 ≤ A` and `0 < c + δ`, `Ring.inverse (c • 1 + A) = cfc (fun μ ↦ (c + μ)⁻¹) A`. -/
theorem ringInverse_smul_one_add {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {c δ : ℝ}
    (hcδ : 0 < c + δ) (hδA : δ • (1 : H →L[ℝ] H) ≤ A) :
    Ring.inverse (c • (1 : H →L[ℝ] H) + A) = cfc (fun μ ↦ (c + μ)⁻¹) A := by
  refine ringInverse_smul_one_add_of_spectrum hA fun μ hμ ↦ ?_
  have hδμ : δ ≤ μ := (smul_one_le_iff_spectrum_subset_Ici hA).mp hδA hμ
  linarith

/-- Solution equivalence for the linear auxiliary problem `(c • 1 + A) u = φ` under `δ • 1 ≤ A`
and `0 < c + δ`. -/
theorem smul_one_add_apply_eq_iff {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {c δ : ℝ}
    (hcδ : 0 < c + δ) (hδA : δ • (1 : H →L[ℝ] H) ≤ A) (u φ : H) :
    (c • (1 : H →L[ℝ] H) + A) u = φ ↔ u = Ring.inverse (c • (1 : H →L[ℝ] H) + A) φ := by
  refine smul_one_add_apply_eq_iff_of_spectrum (fun μ hμ ↦ ?_) u φ
  have hδμ : δ ≤ μ := (smul_one_le_iff_spectrum_subset_Ici hA).mp hδA hμ
  linarith

/-- Spectral functional-calculus solution equivalence `(c • 1 + A) u = φ ↔ u = cfc (fun μ ↦ (c +
μ)⁻¹) A φ` under `δ • 1 ≤ A` and `0 < c + δ`. -/
theorem smul_one_add_apply_eq_cfc_iff {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {c δ : ℝ}
    (hcδ : 0 < c + δ) (hδA : δ • (1 : H →L[ℝ] H) ≤ A) (u φ : H) :
    (c • (1 : H →L[ℝ] H) + A) u = φ ↔ u = cfc (fun μ ↦ (c + μ)⁻¹) A φ := by
  rw [smul_one_add_apply_eq_iff hA hcδ hδA u φ, ringInverse_smul_one_add hA hcδ hδA]

/-- Strict positivity of `c • 1 + A` when `0 < c + minEigenvalue A hA`. -/
theorem isStrictlyPositive_smul_one_add_of_minEigenvalue {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    [Nontrivial H] {c : ℝ} (hc : 0 < c + minEigenvalue A hA) :
    IsStrictlyPositive (c • (1 : H →L[ℝ] H) + A) :=
  isStrictlyPositive_smul_one_add hA hc (minEigenvalue_smul_one_le A hA)

/-- Spectral solution equivalence `(c • 1 + A) u = φ ↔ u = cfc (fun μ ↦ (c + μ)⁻¹) A φ` when
`0 < c + minEigenvalue A hA`. -/
theorem smul_one_add_apply_eq_cfc_iff_of_minEigenvalue {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    [Nontrivial H] {c : ℝ} (hc : 0 < c + minEigenvalue A hA) (u φ : H) :
    (c • (1 : H →L[ℝ] H) + A) u = φ ↔ u = cfc (fun μ ↦ (c + μ)⁻¹) A φ :=
  smul_one_add_apply_eq_cfc_iff hA hc (minEigenvalue_smul_one_le A hA) u φ

end SelfAdjointLinear

end LinearAuxiliary

section ExactSolutionAndAPrioriEstimates

section GeneralSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Exact energy norm identity `weightedNorm (cfc f A) u = weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ`
when `f` never vanishes on `spectrum ℝ A` and `cfc f A u = φ`. -/
theorem weightedNorm_cfc_exact_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0) {u φ : H} (hu : cfc f A u = φ) :
    weightedNorm (cfc f A) u = weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ := by
  have hu_eq : u = cfc (fun μ ↦ (f μ)⁻¹) A φ := (cfc_apply_eq_iff hA hf u φ).mp hu
  rw [weightedNorm_def, weightedNorm_def, hu, hu_eq, real_inner_comm]

/-- Exact Hilbert-norm identity `‖u‖ = weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ` when `f`
never vanishes on `spectrum ℝ A` and `cfc f A u = φ`. -/
theorem norm_exact_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0) {u φ : H} (hu : cfc f A u = φ) :
    ‖u‖ = weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ := by
  have hu_eq : u = cfc (fun μ ↦ (f μ)⁻¹) A φ := (cfc_apply_eq_iff hA hf u φ).mp hu
  have hcont : ContinuousOn (fun μ ↦ (f μ)⁻¹) (spectrum ℝ A) :=
    (A.finite_spectrum ℝ).continuousOn _
  have hsq_op : cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A =
      cfc (fun μ ↦ (f μ)⁻¹) A * cfc (fun μ ↦ (f μ)⁻¹) A := by
    rw [← cfc_mul _ _ A hcont hcont]
    exact cfc_congr fun μ _ ↦ sq _
  have hnonneg : 0 ≤ cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A :=
    (cfc_nonneg_iff_spectrum hA _).mpr fun μ _ ↦ sq_nonneg _
  have hinner : ‖u‖ ^ 2 = weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ ^ 2 := by
    rw [weightedNorm_sq hnonneg, ← real_inner_self_eq_norm_sq, hu_eq,
      ((cfc_predicate (fun μ ↦ (f μ)⁻¹) A).isSymmetric.apply_clm _ φ).symm,
      ← mul_apply_eq_comp, ← hsq_op]
  calc
    ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u)).symm
    _ = Real.sqrt (weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ ^ 2) := by rw [hinner]
    _ = weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ :=
      Real.sqrt_sq (weightedNorm_nonneg _ _)

end GeneralSpectrum

section SpectralMinAPriori

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Nontrivial H]

/-- Exact solution equivalence `cfc f A u = φ ↔ u = cfc (fun μ ↦ (f μ)⁻¹) A φ` under
`0 < spectralMin A hA f`. -/
theorem cfc_apply_eq_iff_of_spectralMin_pos {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : 0 < spectralMin A hA f) (u φ : H) :
    cfc f A u = φ ↔ u = cfc (fun μ ↦ (f μ)⁻¹) A φ :=
  cfc_apply_eq_iff hA (fun μ hμ ↦ ((spectralMin_pos_iff A hA f).mp hf μ hμ).ne') u φ

/-- Ring inverse `Ring.inverse (cfc f A) = cfc (fun μ ↦ (f μ)⁻¹) A` under
`0 < spectralMin A hA f`. -/
theorem ringInverse_cfc_eq_of_spectralMin_pos {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : 0 < spectralMin A hA f) :
    Ring.inverse (cfc f A) = cfc (fun μ ↦ (f μ)⁻¹) A :=
  ringInverse_cfc_eq hA (fun μ hμ ↦ ((spectralMin_pos_iff A hA f).mp hf μ hμ).ne')

/-- Squared weighted-norm identity `weightedNorm (cfc f A) u ^ 2 = weightedNorm (cfc (fun μ ↦
(f μ)⁻¹) A) φ ^ 2` under `0 < spectralMin A hA f` and `cfc f A u = φ`. -/
theorem weightedNorm_cfc_exact_sq_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf_pos : 0 < spectralMin A hA f) {u φ : H} (hu : cfc f A u = φ) :
    weightedNorm (cfc f A) u ^ 2 = weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ ^ 2 := by
  have hf_ne : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0 :=
    fun μ hμ ↦ ((spectralMin_pos_iff A hA f).mp hf_pos μ hμ).ne'
  rw [weightedNorm_cfc_exact_eq hA hf_ne hu]

/-- Upper bound `weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ ≤ (Real.sqrt (spectralMin A hA f))⁻¹ *
‖φ‖` under `0 < spectralMin A hA f`. -/
theorem weightedNorm_cfc_inv_le {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf_pos : 0 < spectralMin A hA f) (φ : H) :
    weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ ≤ (Real.sqrt (spectralMin A hA f))⁻¹ * ‖φ‖ := by
  have hle : cfc (fun μ ↦ (f μ)⁻¹) A ≤ (spectralMin A hA f)⁻¹ • (1 : H →L[ℝ] H) := by
    rw [cfc_le_smul_one_iff_spectrum hA]
    intro μ hμ
    exact inv_anti₀ hf_pos (spectralMin_le_of_mem_spectrum hA f hμ)
  have hbound := weightedNorm_le_sqrt_mul_norm (inv_nonneg.mpr hf_pos.le) hle φ
  rwa [Real.sqrt_inv] at hbound

/-- First a priori estimate: under `0 < spectralMin A hA f` and `cfc f A u = φ`,
`weightedNorm (cfc f A) u ≤ weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ` (with equality) and
`weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ ≤ (Real.sqrt (spectralMin A hA f))⁻¹ * ‖φ‖`. -/
theorem weightedNorm_cfc_exact_le {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf_pos : 0 < spectralMin A hA f) {u φ : H} (hu : cfc f A u = φ) :
    weightedNorm (cfc f A) u ≤ weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ ∧
      weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ ≤ (Real.sqrt (spectralMin A hA f))⁻¹ * ‖φ‖ := by
  have hf_ne : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0 :=
    fun μ hμ ↦ ((spectralMin_pos_iff A hA f).mp hf_pos μ hμ).ne'
  exact ⟨(weightedNorm_cfc_exact_eq hA hf_ne hu).le, weightedNorm_cfc_inv_le hA hf_pos φ⟩

/-- Direct a priori energy-norm bound `weightedNorm (cfc f A) u ≤ (Real.sqrt (spectralMin A hA
f))⁻¹ * ‖φ‖` under `0 < spectralMin A hA f` and `cfc f A u = φ`. -/
theorem weightedNorm_cfc_exact_le_norm {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf_pos : 0 < spectralMin A hA f) {u φ : H} (hu : cfc f A u = φ) :
    weightedNorm (cfc f A) u ≤ (Real.sqrt (spectralMin A hA f))⁻¹ * ‖φ‖ :=
  let h := weightedNorm_cfc_exact_le hA hf_pos hu
  h.1.trans h.2

/-- Upper bound `weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ ≤ (spectralMin A hA f)⁻¹ * ‖φ‖`
under `0 < spectralMin A hA f`. -/
theorem weightedNorm_cfc_inv_sq_le {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf_pos : 0 < spectralMin A hA f) (φ : H) :
    weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ ≤ (spectralMin A hA f)⁻¹ * ‖φ‖ := by
  have hle : cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A ≤ ((spectralMin A hA f)⁻¹ ^ 2) • (1 : H →L[ℝ] H) := by
    rw [cfc_le_smul_one_iff_spectrum hA]
    intro μ hμ
    have hfμ : 0 < f μ := (spectralMin_pos_iff A hA f).mp hf_pos μ hμ
    have hinv : (f μ)⁻¹ ≤ (spectralMin A hA f)⁻¹ :=
      inv_anti₀ hf_pos (spectralMin_le_of_mem_spectrum hA f hμ)
    exact pow_le_pow_left₀ (inv_nonneg.mpr hfμ.le) hinv 2
  have hbound := weightedNorm_le_sqrt_mul_norm (sq_nonneg _) hle φ
  rwa [Real.sqrt_sq (inv_nonneg.mpr hf_pos.le)] at hbound

/-- Second a priori estimate: under `0 < spectralMin A hA f` and `cfc f A u = φ`,
`‖u‖ ≤ weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ` (with equality) and
`weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ ≤ (spectralMin A hA f)⁻¹ * ‖φ‖`. -/
theorem norm_exact_le {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf_pos : 0 < spectralMin A hA f) {u φ : H} (hu : cfc f A u = φ) :
    ‖u‖ ≤ weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ ∧
      weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ ≤ (spectralMin A hA f)⁻¹ * ‖φ‖ := by
  have hf_ne : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0 :=
    fun μ hμ ↦ ((spectralMin_pos_iff A hA f).mp hf_pos μ hμ).ne'
  exact ⟨(norm_exact_eq hA hf_ne hu).le, weightedNorm_cfc_inv_sq_le hA hf_pos φ⟩

/-- Direct Hilbert-norm bound `‖u‖ ≤ (spectralMin A hA f)⁻¹ * ‖φ‖` under
`0 < spectralMin A hA f` and `cfc f A u = φ`. -/
theorem norm_exact_le_norm {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf_pos : 0 < spectralMin A hA f) {u φ : H} (hu : cfc f A u = φ) :
    ‖u‖ ≤ (spectralMin A hA f)⁻¹ * ‖φ‖ :=
  let h := norm_exact_le hA hf_pos hu
  h.1.trans h.2

end SpectralMinAPriori

section FractionalPowerSpecialization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Nontrivial H]

private lemma cfc_rpow_inv_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (hmin : 0 < minEigenvalue A hA) (α : ℝ) :
    cfc (fun μ : ℝ ↦ (μ ^ α)⁻¹) A = A ^ (-α) := by
  have h0 : 0 ≤ A := (isStrictlyPositive_of_minEigenvalue_pos hA hmin).nonneg
  rw [CFC.rpow_eq_cfc_real h0]
  refine cfc_congr fun μ hμ ↦ ?_
  have hμ0 : 0 < μ := hmin.trans_le (spectrum_subset_Icc_min_max A hA hμ).1
  exact (Real.rpow_neg hμ0.le α).symm

private lemma cfc_rpow_inv_sq_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (hmin : 0 < minEigenvalue A hA) (α : ℝ) :
    cfc (fun μ : ℝ ↦ (μ ^ α)⁻¹ ^ 2) A = A ^ (-2 * α) := by
  have h0 : 0 ≤ A := (isStrictlyPositive_of_minEigenvalue_pos hA hmin).nonneg
  rw [CFC.rpow_eq_cfc_real h0]
  refine cfc_congr fun μ hμ ↦ ?_
  have hμ0 : 0 < μ := hmin.trans_le (spectrum_subset_Icc_min_max A hA hμ).1
  rw [← Real.rpow_neg hμ0.le α, ← Real.rpow_natCast (μ ^ (-α)) 2, ← Real.rpow_mul hμ0.le]
  norm_num [neg_mul, mul_comm]

/-- Identification of `CFC.rpow A α` with `cfc (fun μ : ℝ ↦ μ ^ α) A` for positive definite `A`
(`0 < minEigenvalue A hA`), covering the fractional-power case `0 < α < 1`. -/
theorem rpow_eq_cfc_of_minEigenvalue_pos {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (hmin : 0 < minEigenvalue A hA) (α : ℝ) :
    CFC.rpow A α = cfc (fun μ : ℝ ↦ μ ^ α) A :=
  CFC.rpow_eq_cfc_real (isStrictlyPositive_of_minEigenvalue_pos hA hmin).nonneg

/-- For positive definite `A` (`0 < minEigenvalue A hA`), `(A ^ α) u = φ ↔ u = (A ^ (-α)) φ`. -/
theorem rpow_apply_eq_iff {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hmin : 0 < minEigenvalue A hA)
    (α : ℝ) (u φ : H) :
    (A ^ α) u = φ ↔ u = (A ^ (-α)) φ := by
  have h0 : 0 ≤ A := (isStrictlyPositive_of_minEigenvalue_pos hA hmin).nonneg
  rw [CFC.rpow_eq_cfc_real h0, ← cfc_rpow_inv_eq hA hmin α]
  refine cfc_apply_eq_iff hA (fun μ hμ ↦ ?_) u φ
  have hμ0 : 0 < μ := hmin.trans_le (spectrum_subset_Icc_min_max A hA hμ).1
  exact (Real.rpow_pos_of_pos hμ0 α).ne'

/-- For positive definite `A` (`0 < minEigenvalue A hA`), `Ring.inverse (A ^ α) = A ^ (-α)`. -/
theorem ringInverse_rpow_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hmin : 0 < minEigenvalue A hA)
    (α : ℝ) :
    Ring.inverse (A ^ α) = A ^ (-α) :=
  CFC.inverse_rpow A α (isStrictlyPositive_of_minEigenvalue_pos hA hmin)

/-- Fractional-power energy-norm identity: for `0 < minEigenvalue A hA` and `(A ^ α) u = φ`,
`weightedNorm (A ^ α) u = weightedNorm (A ^ (-α)) φ`. -/
theorem weightedNorm_rpow_exact_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (hmin : 0 < minEigenvalue A hA) (α : ℝ) {u φ : H} (hu : (A ^ α) u = φ) :
    weightedNorm (A ^ α) u = weightedNorm (A ^ (-α)) φ := by
  have h0 : 0 ≤ A := (isStrictlyPositive_of_minEigenvalue_pos hA hmin).nonneg
  rw [CFC.rpow_eq_cfc_real h0] at hu ⊢
  rw [← cfc_rpow_inv_eq hA hmin α]
  refine weightedNorm_cfc_exact_eq hA (fun μ hμ ↦ ?_) hu
  have hμ0 : 0 < μ := hmin.trans_le (spectrum_subset_Icc_min_max A hA hμ).1
  exact (Real.rpow_pos_of_pos hμ0 α).ne'

/-- Fractional-power energy-norm a priori estimate (covering `0 < α < 1`): for `0 ≤ α`,
`0 < minEigenvalue A hA`, and `(A ^ α) u = φ`,
`weightedNorm (A ^ α) u ≤ weightedNorm (A ^ (-α)) φ ≤ (Real.sqrt (minEigenvalue A hA ^ α))⁻¹ *
‖φ‖`. -/
theorem weightedNorm_rpow_exact_le {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (hmin : 0 < minEigenvalue A hA) {α : ℝ} (hα : 0 ≤ α) {u φ : H} (hu : (A ^ α) u = φ) :
    weightedNorm (A ^ α) u ≤ weightedNorm (A ^ (-α)) φ ∧
      weightedNorm (A ^ (-α)) φ ≤ (Real.sqrt (minEigenvalue A hA ^ α))⁻¹ * ‖φ‖ := by
  have h0 : 0 ≤ A := (isStrictlyPositive_of_minEigenvalue_pos hA hmin).nonneg
  rw [CFC.rpow_eq_cfc_real h0] at hu ⊢
  rw [← cfc_rpow_inv_eq hA hmin α, ← spectralMin_rpow hA hmin.le hα]
  exact weightedNorm_cfc_exact_le hA (spectralMin_rpow_pos hA hmin hα) hu

/-- Fractional-power Hilbert-norm identity: for `0 < minEigenvalue A hA` and `(A ^ α) u = φ`,
`‖u‖ = weightedNorm (A ^ (-2 * α)) φ`. -/
theorem norm_rpow_exact_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hmin : 0 < minEigenvalue A hA)
    (α : ℝ) {u φ : H} (hu : (A ^ α) u = φ) :
    ‖u‖ = weightedNorm (A ^ (-2 * α)) φ := by
  have h0 : 0 ≤ A := (isStrictlyPositive_of_minEigenvalue_pos hA hmin).nonneg
  rw [CFC.rpow_eq_cfc_real h0] at hu
  rw [← cfc_rpow_inv_sq_eq hA hmin α]
  refine norm_exact_eq hA (fun μ hμ ↦ ?_) hu
  have hμ0 : 0 < μ := hmin.trans_le (spectrum_subset_Icc_min_max A hA hμ).1
  exact (Real.rpow_pos_of_pos hμ0 α).ne'

/-- Fractional-power Hilbert-norm a priori estimate (covering `0 < α < 1`): for `0 ≤ α`,
`0 < minEigenvalue A hA`, and `(A ^ α) u = φ`,
`‖u‖ ≤ weightedNorm (A ^ (-2 * α)) φ ≤ (minEigenvalue A hA ^ α)⁻¹ * ‖φ‖`. -/
theorem norm_rpow_exact_le {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hmin : 0 < minEigenvalue A hA)
    {α : ℝ} (hα : 0 ≤ α) {u φ : H} (hu : (A ^ α) u = φ) :
    ‖u‖ ≤ weightedNorm (A ^ (-2 * α)) φ ∧
      weightedNorm (A ^ (-2 * α)) φ ≤ (minEigenvalue A hA ^ α)⁻¹ * ‖φ‖ := by
  have h0 : 0 ≤ A := (isStrictlyPositive_of_minEigenvalue_pos hA hmin).nonneg
  rw [CFC.rpow_eq_cfc_real h0] at hu
  rw [← cfc_rpow_inv_sq_eq hA hmin α, ← spectralMin_rpow hA hmin.le hα]
  exact norm_exact_le hA (spectralMin_rpow_pos hA hmin hα) hu

end FractionalPowerSpecialization

end ExactSolutionAndAPrioriEstimates

section ErrorRepresentationAndEstimates

section EigenbasisError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Descending eigenbasis representation of the approximation error
`cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ`. -/
theorem error_eq_sum_eigenbasis {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f r : ℝ → ℝ) (φ : H) :
    cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ =
      ∑ i : Fin (Module.finrank ℝ H),
        ((r (hA.isSymmetric.eigenvalues rfl i) -
          (f (hA.isSymmetric.eigenvalues rfl i))⁻¹) *
          ⟪hA.isSymmetric.eigenvectorBasis rfl i, φ⟫_ℝ) •
          hA.isSymmetric.eigenvectorBasis rfl i := by
  have hcont_r : ContinuousOn r (spectrum ℝ A) := (A.finite_spectrum ℝ).continuousOn _
  have hcont_inv : ContinuousOn (fun μ ↦ (f μ)⁻¹) (spectrum ℝ A) :=
    (A.finite_spectrum ℝ).continuousOn _
  rw [← sub_apply, ← cfc_sub r (fun μ ↦ (f μ)⁻¹) A hcont_r hcont_inv, cfc_apply_eigenbasis hA]

/-- Ascending eigenbasis representation of the approximation error
`cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ`. -/
theorem error_eq_sum_eigenvaluesAsc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f r : ℝ → ℝ)
    (φ : H) :
    let b := (hA.isSymmetric.eigenvectorBasis rfl).reindex Fin.revPerm
    cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ =
      ∑ i : Fin (Module.finrank ℝ H),
        ((r (hA.isSymmetric.eigenvaluesAsc rfl i) -
          (f (hA.isSymmetric.eigenvaluesAsc rfl i))⁻¹) *
          ⟪b i, φ⟫_ℝ) • b i := by
  have hcont_r : ContinuousOn r (spectrum ℝ A) := (A.finite_spectrum ℝ).continuousOn _
  have hcont_inv : ContinuousOn (fun μ ↦ (f μ)⁻¹) (spectrum ℝ A) :=
    (A.finite_spectrum ℝ).continuousOn _
  rw [← sub_apply, ← cfc_sub r (fun μ ↦ (f μ)⁻¹) A hcont_r hcont_inv, cfc_apply_eigenvaluesAsc hA]

/-- Descending eigenbasis representation of `cfc r A φ - u` when `cfc f A u = φ` and `f` never
vanishes on `spectrum ℝ A`. -/
theorem approx_sub_exact_eq_sum_eigenbasis {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0) (r : ℝ → ℝ) {u φ : H} (hu : cfc f A u = φ) :
    cfc r A φ - u =
      ∑ i : Fin (Module.finrank ℝ H),
        ((r (hA.isSymmetric.eigenvalues rfl i) -
          (f (hA.isSymmetric.eigenvalues rfl i))⁻¹) *
          ⟪hA.isSymmetric.eigenvectorBasis rfl i, φ⟫_ℝ) •
          hA.isSymmetric.eigenvectorBasis rfl i := by
  rw [(cfc_apply_eq_iff hA hf u φ).mp hu]
  exact error_eq_sum_eigenbasis hA f r φ

/-- Ascending eigenbasis representation of `cfc r A φ - u` when `cfc f A u = φ` and `f` never
vanishes on `spectrum ℝ A`. -/
theorem approx_sub_exact_eq_sum_eigenvaluesAsc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0) (r : ℝ → ℝ) {u φ : H} (hu : cfc f A u = φ) :
    let b := (hA.isSymmetric.eigenvectorBasis rfl).reindex Fin.revPerm
    cfc r A φ - u =
      ∑ i : Fin (Module.finrank ℝ H),
        ((r (hA.isSymmetric.eigenvaluesAsc rfl i) -
          (f (hA.isSymmetric.eigenvaluesAsc rfl i))⁻¹) *
          ⟪b i, φ⟫_ℝ) • b i := by
  rw [(cfc_apply_eq_iff hA hf u φ).mp hu]
  exact error_eq_sum_eigenvaluesAsc hA f r φ

private lemma cfc_sub_inv_eq (A : H →L[ℝ] H) (f r : ℝ → ℝ) (φ : H) :
    cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ = cfc (fun μ ↦ r μ - (f μ)⁻¹) A φ := by
  have hcont_r : ContinuousOn r (spectrum ℝ A) := (A.finite_spectrum ℝ).continuousOn _
  have hcont_inv : ContinuousOn (fun μ ↦ (f μ)⁻¹) (spectrum ℝ A) :=
    (A.finite_spectrum ℝ).continuousOn _
  rw [← sub_apply, ← cfc_sub r (fun μ ↦ (f μ)⁻¹) A hcont_r hcont_inv]

end EigenbasisError

section SpectralErrorEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Nontrivial H]

private lemma nonneg_of_abs_Icc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f r : ℝ → ℝ} {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA), |r μ - (f μ)⁻¹| ≤ ε) :
    0 ≤ ε :=
  (abs_nonneg _).trans (hε _ (Set.left_mem_Icc.mpr (minEigenvalue_le_maxEigenvalue A hA)))

/-- General `D = cfc d A` weighted-norm error bound under uniform absolute error `ε` on
`[minEigenvalue A hA, maxEigenvalue A hA]`, for any `d ≥ 0` on `spectrum ℝ A`. -/
theorem weightedNorm_cfc_sub_le_of_abs_bound {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {d f r : ℝ → ℝ} (hd : ∀ μ ∈ spectrum ℝ A, 0 ≤ d μ) {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA), |r μ - (f μ)⁻¹| ≤ ε)
    (φ : H) :
    weightedNorm (cfc d A) (cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ) ≤
      ε * weightedNorm (cfc d A) φ := by
  rw [cfc_sub_inv_eq A f r φ]
  refine weightedNorm_cfc_apply_le hA hd (nonneg_of_abs_Icc hA hε) ?_ φ
  intro μ hμ
  exact hε μ (spectrum_subset_Icc_min_max A hA hμ)

/-- Absolute error bound in the `cfc f A`-weighted norm (`D = f(A)`) under `0 ≤ f` on
`spectrum ℝ A`. -/
theorem weightedNorm_cfc_error_le_of_abs_bound {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {f r : ℝ → ℝ} (hf : ∀ μ ∈ spectrum ℝ A, 0 ≤ f μ) {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA), |r μ - (f μ)⁻¹| ≤ ε)
    (φ : H) :
    weightedNorm (cfc f A) (cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ) ≤
      ε * weightedNorm (cfc f A) φ :=
  weightedNorm_cfc_sub_le_of_abs_bound hA hf hε φ

/-- Absolute error bound in the `cfc f A`-weighted norm (`D = f(A)`) under
`0 < spectralMin A hA f`. -/
theorem weightedNorm_cfc_error_le_of_abs_bound_of_spectralMin_pos {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) {f r : ℝ → ℝ} (hf_pos : 0 < spectralMin A hA f) {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA), |r μ - (f μ)⁻¹| ≤ ε)
    (φ : H) :
    weightedNorm (cfc f A) (cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ) ≤
      ε * weightedNorm (cfc f A) φ :=
  weightedNorm_cfc_error_le_of_abs_bound hA
    (fun μ hμ ↦ ((spectralMin_pos_iff A hA f).mp hf_pos μ hμ).le) hε φ

/-- Absolute error bound in the Hilbert norm (`D = I`). -/
theorem norm_error_le_of_abs_bound {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f r : ℝ → ℝ} {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA), |r μ - (f μ)⁻¹| ≤ ε)
    (φ : H) :
    ‖cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤ ε * ‖φ‖ := by
  have hd : ∀ μ ∈ spectrum ℝ A, (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have h := weightedNorm_cfc_sub_le_of_abs_bound hA hd hε φ
  have h1 : cfc (fun _ : ℝ ↦ (1 : ℝ)) A = 1 := cfc_one ℝ A
  simpa only [h1, weightedNorm_id] using h

/-- Operator-norm error bound `‖cfc r A - cfc (fun μ ↦ (f μ)⁻¹) A‖ ≤ ε` under uniform absolute
error `ε` on `[minEigenvalue A hA, maxEigenvalue A hA]`. -/
theorem opNorm_error_le_of_abs_bound {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f r : ℝ → ℝ}
    {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA), |r μ - (f μ)⁻¹| ≤ ε) :
    ‖cfc r A - cfc (fun μ ↦ (f μ)⁻¹) A‖ ≤ ε :=
  opNorm_le_bound _ (nonneg_of_abs_Icc hA hε) fun φ ↦ by
    simpa only [sub_apply] using norm_error_le_of_abs_bound hA hε φ

private lemma nonneg_of_rel_Icc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f r : ℝ → ℝ}
    (hf_pos : ∀ μ ∈ spectrum ℝ A, 0 < f μ) {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA), |r μ - (f μ)⁻¹| ≤ ε * (f μ)⁻¹) :
    0 ≤ ε := by
  have hmin_mem : minEigenvalue A hA ∈ spectrum ℝ A := minEigenvalue_mem_spectrum A hA
  have hinv_pos : 0 < (f (minEigenvalue A hA))⁻¹ := inv_pos.mpr (hf_pos _ hmin_mem)
  have hmin_bound :=
    (abs_nonneg _).trans (hε _ (Set.left_mem_Icc.mpr (minEigenvalue_le_maxEigenvalue A hA)))
  exact nonneg_of_mul_nonneg_left hmin_bound hinv_pos

/-- Relative error bound in the `cfc f A`-weighted norm (``):
`weightedNorm (cfc f A) (cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ) ≤ ε * weightedNorm (cfc (fun μ ↦
(f μ)⁻¹) A) φ`. -/
theorem weightedNorm_cfc_error_le_of_rel_bound {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {f r : ℝ → ℝ} (hf_pos : ∀ μ ∈ spectrum ℝ A, 0 < f μ) {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |r μ - (f μ)⁻¹| ≤ ε * (f μ)⁻¹)
    (φ : H) :
    weightedNorm (cfc f A) (cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ) ≤
      ε * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ := by
  have hε0 : 0 ≤ ε := nonneg_of_rel_Icc hA hf_pos hε
  have hcmp := weightedNorm_cfc_apply_le_weightedNorm_cfc hA (d := f)
    (f := fun μ ↦ r μ - (f μ)⁻¹) (g := fun μ ↦ ε * (f μ)⁻¹)
    (fun μ hμ ↦ (hf_pos μ hμ).le)
    (fun μ hμ ↦ hε μ (spectrum_subset_Icc_min_max A hA hμ)) φ
  have hcont_inv : ContinuousOn (fun μ ↦ (f μ)⁻¹) (spectrum ℝ A) :=
    (A.finite_spectrum ℝ).continuousOn _
  have hsmul : cfc (fun μ ↦ ε * (f μ)⁻¹) A φ = ε • cfc (fun μ ↦ (f μ)⁻¹) A φ := by
    rw [cfc_const_mul ε (fun μ ↦ (f μ)⁻¹) A hcont_inv, smul_apply]
  have hf_ne : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0 := fun μ hμ ↦ (hf_pos μ hμ).ne'
  have hexact : cfc f A (cfc (fun μ ↦ (f μ)⁻¹) A φ) = φ :=
    (cfc_apply_eq_iff hA hf_ne _ φ).mpr rfl
  have hnorm_eq :
      weightedNorm (cfc f A) (cfc (fun μ ↦ (f μ)⁻¹) A φ) =
        weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ :=
    weightedNorm_cfc_exact_eq hA hf_ne hexact
  rw [cfc_sub_inv_eq A f r φ]
  calc
    weightedNorm (cfc f A) (cfc (fun μ ↦ r μ - (f μ)⁻¹) A φ)
        ≤ weightedNorm (cfc f A) (cfc (fun μ ↦ ε * (f μ)⁻¹) A φ) := hcmp
    _ = ε * weightedNorm (cfc f A) (cfc (fun μ ↦ (f μ)⁻¹) A φ) := by
      rw [hsmul, weightedNorm_smul, abs_of_nonneg hε0]
    _ = ε * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ := by rw [hnorm_eq]

/-- Relative error bound in the `cfc f A`-weighted norm under `0 < spectralMin A hA f`. -/
theorem weightedNorm_cfc_error_le_of_rel_bound_of_spectralMin_pos {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) {f r : ℝ → ℝ} (hf_pos : 0 < spectralMin A hA f) {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |r μ - (f μ)⁻¹| ≤ ε * (f μ)⁻¹)
    (φ : H) :
    weightedNorm (cfc f A) (cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ) ≤
      ε * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ :=
  weightedNorm_cfc_error_le_of_rel_bound hA ((spectralMin_pos_iff A hA f).mp hf_pos) hε φ

/-- Relative error bound in the Hilbert norm (``):
`‖cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤ ε * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ`. -/
theorem norm_error_le_of_rel_bound {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f r : ℝ → ℝ}
    (hf_pos : ∀ μ ∈ spectrum ℝ A, 0 < f μ) {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |r μ - (f μ)⁻¹| ≤ ε * (f μ)⁻¹)
    (φ : H) :
    ‖cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
      ε * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ := by
  have hε0 : 0 ≤ ε := nonneg_of_rel_Icc hA hf_pos hε
  have hcmp := weightedNorm_cfc_apply_le_weightedNorm_cfc hA (d := fun _ ↦ 1)
    (f := fun μ ↦ r μ - (f μ)⁻¹) (g := fun μ ↦ ε * (f μ)⁻¹)
    (fun _ _ ↦ zero_le_one)
    (fun μ hμ ↦ hε μ (spectrum_subset_Icc_min_max A hA hμ)) φ
  have h1 : cfc (fun _ : ℝ ↦ (1 : ℝ)) A = 1 := cfc_one ℝ A
  have hcont_inv : ContinuousOn (fun μ ↦ (f μ)⁻¹) (spectrum ℝ A) :=
    (A.finite_spectrum ℝ).continuousOn _
  have hsmul : cfc (fun μ ↦ ε * (f μ)⁻¹) A φ = ε • cfc (fun μ ↦ (f μ)⁻¹) A φ := by
    rw [cfc_const_mul ε (fun μ ↦ (f μ)⁻¹) A hcont_inv, smul_apply]
  have hf_ne : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0 := fun μ hμ ↦ (hf_pos μ hμ).ne'
  have hexact : cfc f A (cfc (fun μ ↦ (f μ)⁻¹) A φ) = φ :=
    (cfc_apply_eq_iff hA hf_ne _ φ).mpr rfl
  have hnorm_eq : ‖cfc (fun μ ↦ (f μ)⁻¹) A φ‖ = weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ :=
    norm_exact_eq hA hf_ne hexact
  rw [h1, weightedNorm_id, weightedNorm_id] at hcmp
  rw [cfc_sub_inv_eq A f r φ]
  calc
    ‖cfc (fun μ ↦ r μ - (f μ)⁻¹) A φ‖
        ≤ ‖cfc (fun μ ↦ ε * (f μ)⁻¹) A φ‖ := hcmp
    _ = ε * ‖cfc (fun μ ↦ (f μ)⁻¹) A φ‖ := by rw [hsmul, norm_smul, Real.norm_of_nonneg hε0]
    _ = ε * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ := by rw [hnorm_eq]

/-- Relative error bound in the Hilbert norm under `0 < spectralMin A hA f`. -/
theorem norm_error_le_of_rel_bound_of_spectralMin_pos {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {f r : ℝ → ℝ} (hf_pos : 0 < spectralMin A hA f) {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |r μ - (f μ)⁻¹| ≤ ε * (f μ)⁻¹)
    (φ : H) :
    ‖cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
      ε * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ :=
  norm_error_le_of_rel_bound hA ((spectralMin_pos_iff A hA f).mp hf_pos) hε φ

/-- Combined relative error and a priori bound in the `cfc f A`-weighted norm:
`weightedNorm (cfc f A) (cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ) ≤
ε * ((Real.sqrt (spectralMin A hA f))⁻¹ * ‖φ‖)`. -/
theorem weightedNorm_cfc_error_le_norm_of_rel_bound {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {f r : ℝ → ℝ} (hf_pos : 0 < spectralMin A hA f) {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |r μ - (f μ)⁻¹| ≤ ε * (f μ)⁻¹)
    (φ : H) :
    weightedNorm (cfc f A) (cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ) ≤
      ε * ((Real.sqrt (spectralMin A hA f))⁻¹ * ‖φ‖) := by
  have hε0 : 0 ≤ ε := nonneg_of_rel_Icc hA ((spectralMin_pos_iff A hA f).mp hf_pos) hε
  exact (weightedNorm_cfc_error_le_of_rel_bound_of_spectralMin_pos hA hf_pos hε φ).trans
    (mul_le_mul_of_nonneg_left (weightedNorm_cfc_inv_le hA hf_pos φ) hε0)

/-- Combined relative error and a priori bound in the Hilbert norm:
`‖cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤ ε * ((spectralMin A hA f)⁻¹ * ‖φ‖)`. -/
theorem norm_error_le_norm_of_rel_bound {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f r : ℝ → ℝ}
    (hf_pos : 0 < spectralMin A hA f) {ε : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |r μ - (f μ)⁻¹| ≤ ε * (f μ)⁻¹)
    (φ : H) :
    ‖cfc r A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤ ε * ((spectralMin A hA f)⁻¹ * ‖φ‖) := by
  have hε0 : 0 ≤ ε := nonneg_of_rel_Icc hA ((spectralMin_pos_iff A hA f).mp hf_pos) hε
  exact (norm_error_le_of_rel_bound_of_spectralMin_pos hA hf_pos hε φ).trans
    (mul_le_mul_of_nonneg_left (weightedNorm_cfc_inv_sq_le hA hf_pos φ) hε0)

end SpectralErrorEstimates

end ErrorRepresentationAndEstimates

end Papers.arxiv_2105_10432

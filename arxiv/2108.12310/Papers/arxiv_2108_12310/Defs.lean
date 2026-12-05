module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Intersections of various
   spectra of operator matrices", arXiv:2108.12310, https://arxiv.org/abs/2108.12310. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Fredholm.SemiFredholm
public import PaperLib.Topology.Connected.Pelczynski
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Analysis.Normed.Module.ContinuousInverse

import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Definitions for Upper Triangular Operator Matrices and Essential/Weyl Spectra

This module defines the core operator-theoretic structures and spectral sets used to study
perturbations of $n \times n$ upper triangular operator matrices on arbitrary complex Banach spaces
(`arXiv:2108.12310`, Section 2):

1. **One-sided Fredholm and Weyl operator classes**: left and right Fredholm operators
   (`IsLeftFredholm` $\Phi_l$, `IsRightFredholm` $\Phi_r$), left and right Weyl operators
   (`IsLeftWeyl` $\Phi_l^-$, `IsRightWeyl` $\Phi_r^+$), and bridges to
   `ContinuousLinearMap.IsUpperSemiFredholm`, `ContinuousLinearMap.HasClosedFiniteCoker`,
   `ContinuousLinearMap.IsFredholm`, and `ContinuousLinearMap.IsWeyl`.
2. **One-sided, essential, and Weyl spectra and resolvents**: $\sigma_l, \sigma_r, \sigma$,
   $\sigma_{le}, \sigma_{re}, \sigma_e$, and $\sigma_{lw}, \sigma_{rw}, \sigma_w$ defined via
   $\lambda I - T$, together with their resolvent complements $\rho_*$ and bridges to
   `ContinuousLinearMap.essentialSpectrum` and `ContinuousLinearMap.weylSpectrum`.
3. **Banach-space embedding relations and the complements condition**: embeddability $X \preceq Y$
   (`IsEmbedded`, defined as `ContinuousLinearMap.IsComplementedSubspaceIso ℂ X Y`), essential
   embeddability $X \prec Y$ (`IsEssentiallyEmbedded`), strong embeddability $X \preceq_s Y$
   (`IsStronglyEmbedded`), isomorphism up to a finite-dimensional subspace
   $X \cong Y\ (\mathrm{u.f.d.s.})$ (`IsIsoUpToFiniteDim`), the complements condition
   (`SatisfiesComplementsCond`), and relative regularity (`IsRelativelyRegular`).
4. **Upper triangular block operator matrices**: off-diagonal upper-triangular tuples
   `UpperTriangularTuple` ($\mathcal{B}_n$) and block upper-triangular operators
   `upperTriangularOp` ($T_n^d(A)$) acting on the direct sum $\bigoplus_{i=1}^n X_i$.

## Main declarations

- `Papers.arxiv_2108_12310.IsLeftFredholm`, `Papers.arxiv_2108_12310.IsRightFredholm`,
  `Papers.arxiv_2108_12310.IsLeftWeyl`, `Papers.arxiv_2108_12310.IsRightWeyl`
- `Papers.arxiv_2108_12310.leftSpectrum`, `Papers.arxiv_2108_12310.rightSpectrum`,
  `Papers.arxiv_2108_12310.leftEssentialSpectrum`,
  `Papers.arxiv_2108_12310.rightEssentialSpectrum`,
  `Papers.arxiv_2108_12310.leftWeylSpectrum`, `Papers.arxiv_2108_12310.rightWeylSpectrum`
- `Papers.arxiv_2108_12310.IsEmbedded`, `Papers.arxiv_2108_12310.IsEssentiallyEmbedded`,
  `Papers.arxiv_2108_12310.IsStronglyEmbedded`, `Papers.arxiv_2108_12310.IsIsoUpToFiniteDim`
- `Papers.arxiv_2108_12310.SatisfiesComplementsCond`,
  `Papers.arxiv_2108_12310.IsRelativelyRegular`
- `Papers.arxiv_2108_12310.UpperTriangularTuple`, `Papers.arxiv_2108_12310.upperTriangularOp`

## Source correspondence

- `main.tex` (Section 2, `arXiv:2108.12310v1`):
  - Operator classes $\Phi_l, \Phi_r, \Phi, \Phi_l^-, \Phi_r^+, \Phi_0$ and spectra
    $\sigma_l, \sigma_r, \sigma, \sigma_{le}, \sigma_{re}, \sigma_e, \sigma_{lw}, \sigma_{rw},
    \sigma_w$: `IsLeftFredholm`, `IsRightFredholm`, `IsLeftWeyl`, `IsRightWeyl`, `leftSpectrum`,
    `rightSpectrum`, `leftEssentialSpectrum`, `rightEssentialSpectrum`, `leftWeylSpectrum`,
    `rightWeylSpectrum`.
  - Definition 2.2: `IsEmbedded`.
  - Definition 2.4: `IsEssentiallyEmbedded`.
  - Definition 2.6 and Remark 2.7: `IsStronglyEmbedded`, `IsWeaklyStronglyEmbedded`,
    `IsIsoUpToFiniteDim`.
  - Definition 2.8: `SatisfiesComplementsCond`, `IsRelativelyRegular`.
  - Equation (2.2): `UpperTriangularTuple`, `upperTriangularOp`.

## Formalization notes

- In Definition 2.6 (`main.tex`, Section 2), strong
  embeddability $X \preceq_s Y$ is stated as two separate existential conditions: (a) $X \preceq Y$
  and (b) there exists $J \in \mathcal{B}(X, Y)$ with $\dim(Y / \mathcal{R}(J)) < \infty$. In the
  proof of Theorem 3.5 (Section 3), the argument requires a single left-invertible operator
  $J$ with $\dim(Y / \mathcal{R}(J)) < \infty$. For general Banach spaces (such as $\ell^1$ and
  $\ell^1 \oplus \ell^2$), the two-quantifier condition does not imply the existence of a single
  left-invertible finite-codimension embedding; `IsStronglyEmbedded` records the single-witness
  property used in the proofs, while `IsWeaklyStronglyEmbedded` records the split-quantifier
  statement (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open ContinuousLinearMap Module Submodule

/-! ### 1. Left/Right Fredholm and Weyl Operators -/

section FredholmClasses

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A bounded linear operator $T \in \mathcal{B}(X, Y)$ is *left Fredholm* ($T \in \Phi_l(X, Y)$)
if its nullity $\alpha(T) = \dim \ker T$ is finite and its range $\mathcal{R}(T)$ is closed. -/
def IsLeftFredholm (T : X →L[ℂ] Y) : Prop :=
  T.nullity < ⊤ ∧ IsClosed (T.range : Set Y)

/-- Definitional unfolding of `IsLeftFredholm`. -/
theorem isLeftFredholm_def (T : X →L[ℂ] Y) :
    IsLeftFredholm T = (T.nullity < ⊤ ∧ IsClosed (T.range : Set Y)) := rfl

/-- Characterization of `IsLeftFredholm` via finite-dimensional kernel and closed range. -/
@[simp, grind =] theorem isLeftFredholm_iff (T : X →L[ℂ] Y) :
    IsLeftFredholm T ↔ FiniteDimensional ℂ T.ker ∧ IsClosed (T.range : Set Y) := by
  rw [isLeftFredholm_def, T.nullity_lt_top_iff]

/-- Between complex Banach spaces, `IsLeftFredholm T` agrees with
`ContinuousLinearMap.IsUpperSemiFredholm`. -/
theorem isLeftFredholm_iff_isUpperSemiFredholm [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℂ] Y) : IsLeftFredholm T ↔ T.IsUpperSemiFredholm := by
  rw [isLeftFredholm_iff, T.isUpperSemiFredholm_iff_isClosed_range_and_finite_ker, and_comm]

/-- A bounded linear operator $T \in \mathcal{B}(X, Y)$ is *right Fredholm*
($T \in \Phi_r(X, Y)$) if its deficiency $\beta(T) = \dim(Y / \mathcal{R}(T))$ is finite. -/
def IsRightFredholm (T : X →L[ℂ] Y) : Prop :=
  T.deficiency < ⊤

/-- Definitional unfolding of `IsRightFredholm`. -/
theorem isRightFredholm_def (T : X →L[ℂ] Y) :
    IsRightFredholm T = (T.deficiency < ⊤) := rfl

/-- Characterization of `IsRightFredholm` via finite-codimensional range. -/
@[simp, grind =] theorem isRightFredholm_iff (T : X →L[ℂ] Y) :
    IsRightFredholm T ↔ T.range.CoFG :=
  T.deficiency_lt_top_iff

/-- Between complex Banach spaces, `IsRightFredholm T` agrees with
`ContinuousLinearMap.HasClosedFiniteCoker`. -/
theorem isRightFredholm_iff_hasClosedFiniteCoker [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℂ] Y) : IsRightFredholm T ↔ T.HasClosedFiniteCoker := by
  rw [isRightFredholm_iff, T.hasClosedFiniteCoker_iff_cofg_range]

/-- Between complex Banach spaces, `T.IsFredholm` is equivalent to `IsLeftFredholm T` and
`IsRightFredholm T`. -/
theorem isFredholm_iff_isLeftFredholm_and_isRightFredholm [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℂ] Y) : T.IsFredholm ↔ IsLeftFredholm T ∧ IsRightFredholm T := by
  rw [T.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker,
    isLeftFredholm_iff_isUpperSemiFredholm, isRightFredholm_iff_hasClosedFiniteCoker]

/-- A bounded linear operator $T \in \mathcal{B}(X, Y)$ is *left Weyl* ($T \in \Phi_l^-(X, Y)$)
if $T \in \Phi_l(X, Y)$ and $\mathrm{ind}(T) \le 0$, equivalently $\alpha(T) \le \beta(T)$. -/
def IsLeftWeyl (T : X →L[ℂ] Y) : Prop :=
  IsLeftFredholm T ∧ T.nullity ≤ T.deficiency

/-- Definitional unfolding of `IsLeftWeyl`. -/
theorem isLeftWeyl_def (T : X →L[ℂ] Y) :
    IsLeftWeyl T = (IsLeftFredholm T ∧ T.nullity ≤ T.deficiency) := rfl

/-- Characterization of `IsLeftWeyl`. -/
@[simp, grind =] theorem isLeftWeyl_iff (T : X →L[ℂ] Y) :
    IsLeftWeyl T ↔ IsLeftFredholm T ∧ T.nullity ≤ T.deficiency := Iff.rfl

/-- Characterization of `IsLeftWeyl` via the extended Fredholm index `T.extendedIndex ≤ 0`. -/
theorem isLeftWeyl_iff_extendedIndex_le_zero (T : X →L[ℂ] Y) :
    IsLeftWeyl T ↔ IsLeftFredholm T ∧ T.extendedIndex ≤ 0 := by
  refine and_congr_right fun hL ↦ ?_
  have hker : FiniteDimensional ℂ T.ker := (isLeftFredholm_iff T).mp hL |>.1
  by_cases hcoker : T.range.CoFG
  · have hdef : T.deficiency < ⊤ := (T.deficiency_lt_top_iff).mpr hcoker
    rw [T.extendedIndex_of_finite_ker_coker hker hcoker, EReal.coe_nonpos, Int.cast_nonpos,
      T.index_def, LinearMap.index_eq_finrank_sub, sub_nonpos, Nat.cast_le,
      T.nullity_def, T.deficiency_def,
      ← ENat.natCast_toNat ((T : X →ₗ[ℂ] Y).nullity_lt_top_iff.mpr hker).ne,
      ← ENat.natCast_toNat ((T : X →ₗ[ℂ] Y).deficiency_lt_top_iff.mpr hcoker).ne,
      LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank, Nat.cast_le]
  · have hdef : T.deficiency = ⊤ := (T.deficiency_eq_top_iff).mpr hcoker
    rw [(T.extendedIndex_eq_bot_iff).mpr ⟨hker, hcoker⟩, hdef]
    simp

/-- A bounded linear operator $T \in \mathcal{B}(X, Y)$ is *right Weyl* ($T \in \Phi_r^+(X, Y)$)
if $T \in \Phi_r(X, Y)$ and $\mathrm{ind}(T) \ge 0$, equivalently $\beta(T) \le \alpha(T)$. -/
def IsRightWeyl (T : X →L[ℂ] Y) : Prop :=
  IsRightFredholm T ∧ T.deficiency ≤ T.nullity

/-- Definitional unfolding of `IsRightWeyl`. -/
theorem isRightWeyl_def (T : X →L[ℂ] Y) :
    IsRightWeyl T = (IsRightFredholm T ∧ T.deficiency ≤ T.nullity) := rfl

/-- Characterization of `IsRightWeyl`. -/
@[simp, grind =] theorem isRightWeyl_iff (T : X →L[ℂ] Y) :
    IsRightWeyl T ↔ IsRightFredholm T ∧ T.deficiency ≤ T.nullity := Iff.rfl

/-- Characterization of `IsRightWeyl` via the extended Fredholm index `0 ≤ T.extendedIndex`. -/
theorem isRightWeyl_iff_zero_le_extendedIndex (T : X →L[ℂ] Y) :
    IsRightWeyl T ↔ IsRightFredholm T ∧ 0 ≤ T.extendedIndex := by
  refine and_congr_right fun hR ↦ ?_
  have hcoker : T.range.CoFG := (isRightFredholm_iff T).mp hR
  by_cases hker : FiniteDimensional ℂ T.ker
  · have hnul : T.nullity < ⊤ := (T.nullity_lt_top_iff).mpr hker
    rw [T.extendedIndex_of_finite_ker_coker hker hcoker, EReal.coe_nonneg, Int.cast_nonneg_iff,
      T.index_def, LinearMap.index_eq_finrank_sub, sub_nonneg, Nat.cast_le,
      T.nullity_def, T.deficiency_def,
      ← ENat.natCast_toNat ((T : X →ₗ[ℂ] Y).nullity_lt_top_iff.mpr hker).ne,
      ← ENat.natCast_toNat ((T : X →ₗ[ℂ] Y).deficiency_lt_top_iff.mpr hcoker).ne,
      LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank, Nat.cast_le]
  · have hnul : T.nullity = ⊤ := (T.nullity_eq_top_iff).mpr hker
    rw [(T.extendedIndex_eq_top_iff).mpr ⟨hker, hcoker⟩, hnul]
    simp

/-- Between complex Banach spaces, `T.IsWeyl` is equivalent to `IsLeftWeyl T` and
`IsRightWeyl T`. -/
theorem isWeyl_iff_isLeftWeyl_and_isRightWeyl [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℂ] Y) : T.IsWeyl ↔ IsLeftWeyl T ∧ IsRightWeyl T := by
  rw [T.isWeyl_iff, isFredholm_iff_isLeftFredholm_and_isRightFredholm, isLeftWeyl_iff,
    isRightWeyl_iff]
  refine ⟨fun ⟨⟨hL, hR⟩, hidx⟩ ↦ ?_, fun ⟨⟨hL, hle⟩, ⟨hR, hge⟩⟩ ↦ ⟨⟨hL, hR⟩, ?_⟩⟩
  · have hker : FiniteDimensional ℂ T.ker := (isLeftFredholm_iff T).mp hL |>.1
    have hcoker : T.range.CoFG := (isRightFredholm_iff T).mp hR
    have heq : T.nullity = T.deficiency := by
      rw [T.nullity_def, T.deficiency_def,
        ← ENat.natCast_toNat ((T : X →ₗ[ℂ] Y).nullity_lt_top_iff.mpr hker).ne,
        ← ENat.natCast_toNat ((T : X →ₗ[ℂ] Y).deficiency_lt_top_iff.mpr hcoker).ne,
        LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank]
      have hsub : (finrank ℂ T.ker : ℤ) - (finrank ℂ (Y ⧸ T.range) : ℤ) = 0 := by
        simpa [T.index_def, LinearMap.index_eq_finrank_sub] using hidx
      exact congrArg Nat.cast (by omega)
    exact ⟨⟨hL, heq.le⟩, ⟨hR, heq.ge⟩⟩
  · have heq : T.nullity = T.deficiency := le_antisymm hle hge
    have heqNat : finrank ℂ T.ker = finrank ℂ (Y ⧸ T.range) := by
      have h1 := congrArg ENat.toNat heq
      rwa [T.nullity_def, T.deficiency_def,
        LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank] at h1
    rw [T.index_def, LinearMap.index_eq_finrank_sub, heqNat, sub_self]

end FredholmClasses

/-! ### 2. One-Sided, Essential, and Weyl Spectra and Resolvents -/

section Spectra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The shifted operator $\lambda I - T \in \mathcal{B}(X)$ for $\lambda \in \mathbb{C}$. -/
noncomputable def shiftOp (T : X →L[ℂ] X) (μ : ℂ) : X →L[ℂ] X :=
  μ • (1 : X →L[ℂ] X) - T

/-- Definitional unfolding of `shiftOp`. -/
theorem shiftOp_def (T : X →L[ℂ] X) (μ : ℂ) :
    shiftOp T μ = μ • (1 : X →L[ℂ] X) - T := rfl

/-- Pointwise evaluation of `shiftOp`. -/
@[simp, grind =] theorem shiftOp_apply (T : X →L[ℂ] X) (μ : ℂ) (x : X) :
    shiftOp T μ x = μ • x - T x := rfl

/-- Left spectrum
$\sigma_l(T) = \{\lambda \in \mathbb{C} : \lambda I - T \notin \mathcal{G}_l(X)\}$. -/
def leftSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ (shiftOp T μ).HasLeftInverse}

/-- Membership in `leftSpectrum T`. -/
@[simp, grind =] theorem mem_leftSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ leftSpectrum T ↔ ¬ (shiftOp T μ).HasLeftInverse := Iff.rfl

/-- Right spectrum
$\sigma_r(T) = \{\lambda \in \mathbb{C} : \lambda I - T \notin \mathcal{G}_r(X)\}$. -/
def rightSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ (shiftOp T μ).HasRightInverse}

/-- Membership in `rightSpectrum T`. -/
@[simp, grind =] theorem mem_rightSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ rightSpectrum T ↔ ¬ (shiftOp T μ).HasRightInverse := Iff.rfl

/-- Left essential spectrum
$\sigma_{le}(T) = \{\lambda \in \mathbb{C} : \lambda I - T \notin \Phi_l(X)\}$. -/
def leftEssentialSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsLeftFredholm (shiftOp T μ)}

/-- Membership in `leftEssentialSpectrum T`. -/
@[simp, grind =] theorem mem_leftEssentialSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ leftEssentialSpectrum T ↔ ¬ IsLeftFredholm (shiftOp T μ) := Iff.rfl

/-- Right essential spectrum
$\sigma_{re}(T) = \{\lambda \in \mathbb{C} : \lambda I - T \notin \Phi_r(X)\}$. -/
def rightEssentialSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsRightFredholm (shiftOp T μ)}

/-- Membership in `rightEssentialSpectrum T`. -/
@[simp, grind =] theorem mem_rightEssentialSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ rightEssentialSpectrum T ↔ ¬ IsRightFredholm (shiftOp T μ) := Iff.rfl

/-- Left Weyl spectrum
$\sigma_{lw}(T) = \{\lambda \in \mathbb{C} : \lambda I - T \notin \Phi_l^-(X)\}$. -/
def leftWeylSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsLeftWeyl (shiftOp T μ)}

/-- Membership in `leftWeylSpectrum T`. -/
@[simp, grind =] theorem mem_leftWeylSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ leftWeylSpectrum T ↔ ¬ IsLeftWeyl (shiftOp T μ) := Iff.rfl

/-- Right Weyl spectrum
$\sigma_{rw}(T) = \{\lambda \in \mathbb{C} : \lambda I - T \notin \Phi_r^+(X)\}$. -/
def rightWeylSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsRightWeyl (shiftOp T μ)}

/-- Membership in `rightWeylSpectrum T`. -/
@[simp, grind =] theorem mem_rightWeylSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ rightWeylSpectrum T ↔ ¬ IsRightWeyl (shiftOp T μ) := Iff.rfl

/-- Left essential resolvent set $\rho_{le}(T) = \mathbb{C} \setminus \sigma_{le}(T)$. -/
def leftEssentialResolvent (T : X →L[ℂ] X) : Set ℂ :=
  (leftEssentialSpectrum T)ᶜ

/-- Membership in `leftEssentialResolvent T`. -/
@[simp, grind =] theorem mem_leftEssentialResolvent_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ leftEssentialResolvent T ↔ IsLeftFredholm (shiftOp T μ) := by
  simp [leftEssentialResolvent]

/-- Right essential resolvent set $\rho_{re}(T) = \mathbb{C} \setminus \sigma_{re}(T)$. -/
def rightEssentialResolvent (T : X →L[ℂ] X) : Set ℂ :=
  (rightEssentialSpectrum T)ᶜ

/-- Membership in `rightEssentialResolvent T`. -/
@[simp, grind =] theorem mem_rightEssentialResolvent_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ rightEssentialResolvent T ↔ IsRightFredholm (shiftOp T μ) := by
  simp [rightEssentialResolvent]

/-- Essential resolvent set $\rho_e(T) = \mathbb{C} \setminus \sigma_e(T)$. -/
noncomputable def essentialResolvent (T : X →L[ℂ] X) : Set ℂ :=
  (T.essentialSpectrum ℂ)ᶜ

/-- Membership in `essentialResolvent T`. -/
@[simp, grind =] theorem mem_essentialResolvent_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ essentialResolvent T ↔ (T - μ • (1 : X →L[ℂ] X)).IsFredholm := by
  simp [essentialResolvent]

/-- Membership in `T.essentialSpectrum ℂ` expressed via `shiftOp T μ`. -/
theorem mem_essentialSpectrum_iff_not_isFredholm_shiftOp (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ T.essentialSpectrum ℂ ↔ ¬ (shiftOp T μ).IsFredholm := by
  rw [T.mem_essentialSpectrum_iff, not_iff_not]
  have hneg : shiftOp T μ = -(T - μ • (1 : X →L[ℂ] X)) := by ext x; simp [shiftOp]
  rw [hneg]
  exact ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩

/-- Between complex Banach spaces, $\sigma_e(T) = \sigma_{le}(T) \cup \sigma_{re}(T)$. -/
theorem essentialSpectrum_eq_leftEssentialSpectrum_union_rightEssentialSpectrum
    [CompleteSpace X] (T : X →L[ℂ] X) :
    T.essentialSpectrum ℂ = leftEssentialSpectrum T ∪ rightEssentialSpectrum T := by
  ext μ
  rw [mem_essentialSpectrum_iff_not_isFredholm_shiftOp, Set.mem_union,
    mem_leftEssentialSpectrum_iff, mem_rightEssentialSpectrum_iff,
    isFredholm_iff_isLeftFredholm_and_isRightFredholm, not_and_or]

/-- Between complex Banach spaces, $\sigma_w(T) = \sigma_{lw}(T) \cup \sigma_{rw}(T)$. -/
theorem weylSpectrum_eq_leftWeylSpectrum_union_rightWeylSpectrum
    [CompleteSpace X] (T : X →L[ℂ] X) :
    T.weylSpectrum ℂ = leftWeylSpectrum T ∪ rightWeylSpectrum T := by
  ext μ
  have hneg : shiftOp T μ = -(T - μ • (1 : X →L[ℂ] X)) := by ext x; simp [shiftOp]
  rw [T.mem_weylSpectrum_iff, Set.mem_union, mem_leftWeylSpectrum_iff, mem_rightWeylSpectrum_iff,
    ← not_and_or, ← isWeyl_iff_isLeftWeyl_and_isRightWeyl, hneg,
    ContinuousLinearMap.isWeyl_neg_iff]

/-- Inclusion $\sigma_{le}(T) \subseteq \sigma_{lw}(T)$. -/
theorem leftEssentialSpectrum_subset_leftWeylSpectrum (T : X →L[ℂ] X) :
    leftEssentialSpectrum T ⊆ leftWeylSpectrum T := fun _ h hW ↦ h hW.1

/-- Inclusion $\sigma_{re}(T) \subseteq \sigma_{rw}(T)$. -/
theorem rightEssentialSpectrum_subset_rightWeylSpectrum (T : X →L[ℂ] X) :
    rightEssentialSpectrum T ⊆ rightWeylSpectrum T := fun _ h hW ↦ h hW.1

end Spectra

/-! ### 3. Banach Space Embeddings, Complements Condition, and Regularity -/

section EmbeddingsAndComplements

section Seminormed

/-- $X$ is *embedded* in $Y$ ($X \preceq Y$) if there exists a left-invertible bounded linear
operator $J : X \to_L[\mathbb{C}] Y$, i.e.,
`ContinuousLinearMap.IsComplementedSubspaceIso ℂ X Y`. -/
def IsEmbedded (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] : Prop :=
  ContinuousLinearMap.IsComplementedSubspaceIso ℂ X Y

/-- $X$ is *essentially embedded* in $Y$ ($X \prec Y$) if $X \preceq Y$ and for every
$T \in \mathcal{B}(X, Y)$, the quotient $Y / \mathcal{R}(T)$ is infinite-dimensional. -/
def IsEssentiallyEmbedded (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] : Prop :=
  IsEmbedded X Y ∧ ∀ T : X →L[ℂ] Y, ¬ T.range.CoFG

/-- $X$ is *strongly embedded* in $Y$ ($X \preceq_s Y$) if there exists a left-invertible
bounded linear operator $J \in \mathcal{B}(X, Y)$ whose range has finite codimension in $Y$. -/
def IsStronglyEmbedded (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] : Prop :=
  ∃ J : X →L[ℂ] Y, J.HasLeftInverse ∧ J.range.CoFG

/-- The split-quantifier strong embeddability predicate ($X \preceq Y$ and there exists some
$J \in \mathcal{B}(X, Y)$ with finite-codimensional range). -/
def IsWeaklyStronglyEmbedded (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] : Prop :=
  IsEmbedded X Y ∧ ∃ J : X →L[ℂ] Y, J.range.CoFG

/-- Banach spaces $X$ and $Y$ are *isomorphic up to a finite-dimensional subspace*
($X \cong Y\ (\mathrm{u.f.d.s.})$) if there exist topologically complemented decompositions
$X = X_0 \oplus F_1$ and $Y = Y_0 \oplus F_2$ with $F_1, F_2$ finite-dimensional and
$X_0 \simeq_L[\mathbb{C}] Y_0$. -/
def IsIsoUpToFiniteDim (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] : Prop :=
  ∃ (X₀ F₁ : Submodule ℂ X) (Y₀ F₂ : Submodule ℂ Y),
    X₀.IsTopCompl F₁ ∧ Y₀.IsTopCompl F₂ ∧
    FiniteDimensional ℂ F₁ ∧ FiniteDimensional ℂ F₂ ∧
    Nonempty (X₀ ≃L[ℂ] Y₀)

section API

variable {X Y : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℂ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Definitional unfolding of `IsEmbedded`. -/
theorem isEmbedded_def :
    IsEmbedded X Y = ContinuousLinearMap.IsComplementedSubspaceIso ℂ X Y := rfl

/-- Equivalence between `IsEmbedded` and `ContinuousLinearMap.IsComplementedSubspaceIso`. -/
theorem isEmbedded_iff_isComplementedSubspaceIso :
    IsEmbedded X Y ↔ ContinuousLinearMap.IsComplementedSubspaceIso ℂ X Y := Iff.rfl

/-- Characterization of `IsEmbedded` via left-invertible continuous linear operators. -/
@[simp, grind =] theorem isEmbedded_iff :
    IsEmbedded X Y ↔ ∃ J : X →L[ℂ] Y, J.HasLeftInverse := by
  refine ⟨fun ⟨J, R, hRJ⟩ ↦ ⟨J, R, fun x ↦ DFunLike.congr_fun hRJ x⟩,
    fun ⟨J, R, hRJ⟩ ↦ ⟨J, R, by ext x; exact hRJ x⟩⟩

/-- Definitional unfolding of `IsEssentiallyEmbedded`. -/
theorem isEssentiallyEmbedded_def :
    IsEssentiallyEmbedded X Y = (IsEmbedded X Y ∧ ∀ T : X →L[ℂ] Y, ¬ T.range.CoFG) := rfl

/-- Characterization of `IsEssentiallyEmbedded`. -/
@[simp, grind =] theorem isEssentiallyEmbedded_iff :
    IsEssentiallyEmbedded X Y ↔ IsEmbedded X Y ∧ ∀ T : X →L[ℂ] Y, ¬ T.range.CoFG := Iff.rfl

/-- Definitional unfolding of `IsStronglyEmbedded`. -/
theorem isStronglyEmbedded_def :
    IsStronglyEmbedded X Y = ∃ J : X →L[ℂ] Y, J.HasLeftInverse ∧ J.range.CoFG := rfl

/-- Characterization of `IsStronglyEmbedded`. -/
@[simp, grind =] theorem isStronglyEmbedded_iff :
    IsStronglyEmbedded X Y ↔ ∃ J : X →L[ℂ] Y, J.HasLeftInverse ∧ J.range.CoFG := Iff.rfl

/-- `IsStronglyEmbedded` implies `IsWeaklyStronglyEmbedded`. -/
theorem IsStronglyEmbedded.isWeaklyStronglyEmbedded (h : IsStronglyEmbedded X Y) :
    IsWeaklyStronglyEmbedded X Y :=
  let ⟨J, hL, hC⟩ := h
  ⟨(isEmbedded_iff).mpr ⟨J, hL⟩, ⟨J, hC⟩⟩

/-- Definitional unfolding of `IsIsoUpToFiniteDim`. -/
theorem isIsoUpToFiniteDim_def :
    IsIsoUpToFiniteDim X Y =
      ∃ (X₀ F₁ : Submodule ℂ X) (Y₀ F₂ : Submodule ℂ Y),
        X₀.IsTopCompl F₁ ∧ Y₀.IsTopCompl F₂ ∧
        FiniteDimensional ℂ F₁ ∧ FiniteDimensional ℂ F₂ ∧
        Nonempty (X₀ ≃L[ℂ] Y₀) := rfl

end API

end Seminormed

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- An operator $D \in \mathcal{B}(X, Y)$ *satisfies the complements condition* if
$\ker D$ is topologically complemented in $X$ and $\mathcal{R}(D)$ is closed and topologically
complemented in $Y$. -/
def SatisfiesComplementsCond (D : X →L[ℂ] Y) : Prop :=
  D.ker.ClosedComplemented ∧ IsClosed (D.range : Set Y) ∧ D.range.ClosedComplemented

/-- Definitional unfolding of `SatisfiesComplementsCond`. -/
theorem satisfiesComplementsCond_def (D : X →L[ℂ] Y) :
    SatisfiesComplementsCond D =
      (D.ker.ClosedComplemented ∧ IsClosed (D.range : Set Y) ∧ D.range.ClosedComplemented) := rfl

/-- Characterization of `SatisfiesComplementsCond`. -/
@[simp, grind =] theorem satisfiesComplementsCond_iff (D : X →L[ℂ] Y) :
    SatisfiesComplementsCond D ↔
      D.ker.ClosedComplemented ∧ IsClosed (D.range : Set Y) ∧ D.range.ClosedComplemented :=
  Iff.rfl

/-- An operator $T \in \mathcal{B}(X, Y)$ is *(relatively) regular* if there exists an inner
generalized inverse $T' \in \mathcal{B}(Y, X)$ satisfying $T T' T = T$. -/
def IsRelativelyRegular (T : X →L[ℂ] Y) : Prop :=
  ∃ T' : Y →L[ℂ] X, T.comp (T'.comp T) = T

/-- Definitional unfolding of `IsRelativelyRegular`. -/
theorem isRelativelyRegular_def (T : X →L[ℂ] Y) :
    IsRelativelyRegular T = ∃ T' : Y →L[ℂ] X, T.comp (T'.comp T) = T := rfl

/-- Characterization of `IsRelativelyRegular`. -/
@[simp, grind =] theorem isRelativelyRegular_iff (T : X →L[ℂ] Y) :
    IsRelativelyRegular T ↔ ∃ T' : Y →L[ℂ] X, T.comp (T'.comp T) = T := Iff.rfl

end EmbeddingsAndComplements

/-! ### 4. Upper Triangular Block Operator Matrices -/

section UpperTriangularMatrix

variable {n : ℕ} (X : Fin n → Type*)
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]

/-- The space $\mathcal{B}_n$ of strictly upper-triangular operator tuples
$A = (A_{ij})_{i < j}$ with $A_{ij} \in \mathcal{B}(X_j, X_i)$. -/
abbrev UpperTriangularTuple : Type _ :=
  ∀ (i j : Fin n), i < j → (X j →L[ℂ] X i)

/-- The $n \times n$ upper-triangular block operator matrix $T_n^d(A)$ on $\bigoplus_{i=1}^n X_i$
with diagonal entries $D_i \in \mathcal{B}(X_i)$ and strictly upper-triangular entries
$A_{ij} \in \mathcal{B}(X_j, X_i)$ ($i < j$). -/
noncomputable def upperTriangularOp {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    (∀ i : Fin n, X i) →L[ℂ] (∀ i : Fin n, X i) :=
  ContinuousLinearMap.pi fun i ↦
    (D i).comp (ContinuousLinearMap.proj i) +
      ∑ j : Fin n, if h : i < j then (A i j h).comp (ContinuousLinearMap.proj j) else 0

/-- Definitional unfolding of `upperTriangularOp`. -/
theorem upperTriangularOp_def {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    upperTriangularOp D A = ContinuousLinearMap.pi fun i ↦
      (D i).comp (ContinuousLinearMap.proj i) +
        ∑ j : Fin n, if h : i < j then (A i j h).comp (ContinuousLinearMap.proj j) else 0 := rfl

/-- Coordinate evaluation of `upperTriangularOp D A` on $x \in \bigoplus_{i=1}^n X_i$. -/
@[simp, grind =] theorem upperTriangularOp_apply {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X)
    (x : ∀ i : Fin n, X i) (i : Fin n) :
    upperTriangularOp D A x i =
      D i (x i) + ∑ j : Fin n, if h : i < j then A i j h (x j) else 0 := by
  simp only [upperTriangularOp_def, pi_apply, add_apply, sum_apply, comp_apply, proj_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- Shifting $T_n^d(A)$ by $\mu I$ shifts the diagonal entries to $D_i - \mu I$ while preserving
the off-diagonal entries $A$. -/
theorem upperTriangularOp_sub_smul {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) (μ : ℂ) :
    upperTriangularOp D A - μ • (1 : (∀ i, X i) →L[ℂ] (∀ i, X i)) =
      upperTriangularOp (fun i ↦ D i - μ • (1 : X i →L[ℂ] X i)) A := by
  ext x i
  simp only [sub_apply, smul_apply, Pi.sub_apply, Pi.smul_apply, upperTriangularOp_apply]
  abel

/-- Applying `shiftOp` to $T_n^d(A)$ yields $T_n^{\lambda I - D}(-A)$. -/
theorem shiftOp_upperTriangularOp {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) (μ : ℂ) :
    shiftOp (upperTriangularOp D A) μ =
      upperTriangularOp (fun i ↦ shiftOp (D i) μ) (fun i j h ↦ -A i j h) := by
  ext x i
  simp only [shiftOp_apply, Pi.sub_apply, Pi.smul_apply, upperTriangularOp_apply, neg_apply]
  rw [sub_add_eq_sub_sub, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

end UpperTriangularMatrix

end Papers.arxiv_2108_12310

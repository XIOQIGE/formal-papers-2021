module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "On
   foundational discretization barriers in STFT phase retrieval", arXiv:2111.02227,
   https://arxiv.org/abs/2111.02227, DOI: https://doi.org/10.1007/s00041-022-09935-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.GaussianWindow
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.Basic

import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis

/-!
# Sequence Spaces, Global Phase Equivalence, Hermite Normalization, and Uniqueness Sets

Foundational objects and lemmas for STFT phase retrieval (`arXiv:2111.02227`):

1. Global phase equivalence `Gabor.PhaseEquiv` and `Gabor.LpPhaseEquiv` expressed via unit-modulus
   scalars `‖ν‖ = 1`, the quotient space `lpPhaseQuotient` (`L²(ℝ) / ~`), and the phase-conjugate
   collinearity characterization `phaseEquiv_star_iff_isCollinearComplexMap`.
2. Sequence spaces `ℓ²_O(ℤ)` (`IsNonCollinearL2Seq`) and `ℓ²_H(ℤ)` (`IsHermitianL2Seq`), their
   closure properties under conjugation and scalar multiplication, concrete finitely supported
   witnesses (`twoPointNonCollinearFinsupp`), and the infinite-dimensionality of the cone
   `ℓ²_O(ℤ) ∩ c₀₀(ℤ)` (`nonCollinearCone_infiniteDimensional`).
3. Hermite Rodrigues normalization verification (`hermiteRepaired_eq_twoPiHermiteFunction`) and
   normalization discrepancy witness (`hermiteRaw`, `hermiteRaw_eq_pow_mul_twoPiHermiteFunction`,
   `integral_hermiteRaw_one_sq_ne_one`).
4. Separated sets (`IsSeparatedSet`, `IsSeparatedPlaneSet`), uniqueness sets (`IsUniquenessSet`),
   exactness (`IsExactSet`), excess (`HasExcess`), and deficiency (`HasDeficiency`) with basic
   stability lemmas and concrete witnesses.

## Main declarations

- **Global phase equivalence and collinear complex maps (`Papers.arxiv_2111_02227`)**:
  `phaseEquiv_iff_exists_norm_eq_one`, `lpPhaseEquiv_iff_exists_norm_eq_one`, `lpPhaseSetoid`,
  `lpPhaseQuotient`, `lpPhaseMk`, `IsCollinearComplexMap`,
  `phaseEquiv_star_iff_isCollinearComplexMap`.
- **Sequence spaces `ℓ²_O(ℤ)` and `ℓ²_H(ℤ)` (`Papers.arxiv_2111_02227`)**:
  `IsNonCollinearL2Seq`, `IsNonCollinearL2Seq.star_iff`, `IsNonCollinearL2Seq.smul_pos`,
  `IsHermitianL2Seq`, `IsHermitianL2Seq.star_iff`, `IsHermitianL2Seq.im_zero_eq_zero`,
  `IsHermitianL2Seq.smul_real`, `twoPointNonCollinearFinsupp`,
  `exists_finsupp_isNonCollinearL2Seq_isHermitianL2Seq`, `nonCollinearFinsuppCone`,
  `nonCollinearCone_infiniteDimensional`, `nonCollinearFinsuppConeLp`,
  `nonCollinearFinsuppConeLp_infiniteDimensional`.
- **Hermite Rodrigues normalization (`Papers.arxiv_2111_02227`)**: `hermiteRaw`, `hermiteRepaired`,
  `hermiteRepaired_eq_twoPiHermiteFunction`, `hermiteRaw_eq_pow_mul_twoPiHermiteFunction`,
  `integral_hermiteRaw_one_sq_ne_one`.
- **Separated sets, uniqueness sets, exactness, excess, and deficiency
  (`Papers.arxiv_2111_02227`)**:
  `IsSeparatedSet`, `IsSeparatedSet.union_finset`, `IsSeparatedPlaneSet`,
  `isSeparatedPlaneSet_iff_isSeparatedSet`, `IsUniquenessSet`, `IsExactSet`, `HasExcess`,
  `HasDeficiency`, and concrete separated/non-separated and exact/excess/deficiency witnesses.

## Source correspondence

From `main.tex`:
- Section 1.1 (lines 197–210): `phaseEquiv_iff_exists_norm_eq_one`,
  `lpPhaseEquiv_iff_exists_norm_eq_one`, `lpPhaseSetoid`, `lpPhaseQuotient`.
- Section 2.2 (lines 302–306): `hermiteRaw`, `hermiteRepaired`,
  `hermiteRepaired_eq_twoPiHermiteFunction`, `hermiteRaw_eq_pow_mul_twoPiHermiteFunction`,
  `integral_hermiteRaw_one_sq_ne_one`.
- Section 3.1 (lines 511–533, `\label{lemma:funcion_values_lines}`): `IsCollinearComplexMap`,
  `phaseEquiv_star_iff_isCollinearComplexMap`, `IsNonCollinearL2Seq`,
  `IsNonCollinearL2Seq.star_iff`.
- Section 3.2 (lines 682–686): `IsNonCollinearL2Seq.smul_pos`, `nonCollinearFinsuppCone`,
  `nonCollinearCone_infiniteDimensional`.
- Section 3.3 (lines 703–710, 746) & Section 4.1 (lines 797–806): `IsHermitianL2Seq`,
  `IsHermitianL2Seq.star_iff`, `IsHermitianL2Seq.im_zero_eq_zero`,
  `twoPointNonCollinearFinsupp`, `exists_finsupp_isNonCollinearL2Seq_isHermitianL2Seq`.
- Section 4.3 (lines 819–841, `\label{definition:deficiency}`): `IsSeparatedSet`,
  `IsSeparatedSet.union_finset`, `IsSeparatedPlaneSet`, `IsUniquenessSet`, `IsExactSet`,
  `HasExcess`, `HasDeficiency`.

## Formalization notes

In `main.tex` (Section 2.2, lines 302–306), the Rodrigues formula
for the Hermite basis functions writes the prefactor `(-1 / \sqrt{2\pi})^n` instead of
`(-1 / (2\sqrt{\pi}))^n`. As proved in `hermiteRaw_eq_pow_mul_twoPiHermiteFunction` and
`integral_hermiteRaw_one_sq_ne_one`, the formula as printed equals `(√2)^n * Φ_n` (where `Φ_n`
is the orthonormal Hermite system `TauCeti.twoPiHermiteFunction`), giving `‖H_1‖_{L²}² = 2 ≠ 1`,
whereas replacing the factor by `(-1 / (2\sqrt{\pi}))^n` (`hermiteRepaired`) recovers `Φ_n`
(`hermiteRepaired_eq_twoPiHermiteFunction`).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace Papers.arxiv_2111_02227

/-! ### 1. Global phase equivalence and collinear complex maps -/

/-- Pointwise global phase equivalence `Gabor.PhaseEquiv f h` holds iff there exists a unimodular
complex constant `ν` (`‖ν‖ = 1`) such that `f y = ν * h y` for all `y`. -/
theorem phaseEquiv_iff_exists_norm_eq_one {Y : Type*} {f h : Y → ℂ} :
    Gabor.PhaseEquiv f h ↔ ∃ ν : ℂ, ‖ν‖ = 1 ∧ ∀ y, f y = ν * h y := by
  constructor
  · intro hfh
    rw [Gabor.phaseEquiv_iff] at hfh
    obtain ⟨θ, hθ⟩ := hfh
    refine ⟨Complex.exp (Complex.I * θ), ?_, hθ⟩
    rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  · rintro ⟨ν, hν, heq⟩
    exact Gabor.phaseEquiv_of_const_mul_unit_norm hν heq

/-- Global phase equivalence `Gabor.LpPhaseEquiv f h` on `L²(ℝ, ℂ)` holds iff there exists a
unimodular complex constant `ν` (`‖ν‖ = 1`) such that `f = ν • h`. -/
theorem lpPhaseEquiv_iff_exists_norm_eq_one {f h : Lp ℂ 2 (volume : Measure ℝ)} :
    Gabor.LpPhaseEquiv f h ↔ ∃ ν : ℂ, ‖ν‖ = 1 ∧ f = ν • h := by
  constructor
  · intro hfh
    rw [Gabor.lpPhaseEquiv_iff] at hfh
    obtain ⟨θ, hθ⟩ := hfh
    refine ⟨Complex.exp (Complex.I * θ), ?_, hθ⟩
    rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  · rintro ⟨ν, hν, heq⟩
    exact Gabor.lpPhaseEquiv_of_const_smul_unit_norm hν heq

/-- Setoid on `L²(ℝ, ℂ)` induced by global phase equivalence `Gabor.LpPhaseEquiv`. -/
def lpPhaseSetoid : Setoid (Lp ℂ 2 (volume : Measure ℝ)) where
  r := Gabor.LpPhaseEquiv
  iseqv := Gabor.equivalence_lpPhaseEquiv volume 2

/-- Characterization of the relation of `lpPhaseSetoid`. -/
@[simp, grind =]
theorem lpPhaseSetoid_r_iff {f h : Lp ℂ 2 (volume : Measure ℝ)} :
    lpPhaseSetoid.r f h ↔ Gabor.LpPhaseEquiv f h :=
  Iff.rfl

/-- Quotient space `L²(ℝ, ℂ) / ~` modulo global phase equivalence. -/
abbrev lpPhaseQuotient : Type _ :=
  Quotient lpPhaseSetoid

/-- Canonical projection from `L²(ℝ, ℂ)` onto the global-phase quotient `lpPhaseQuotient`. -/
def lpPhaseMk (f : Lp ℂ 2 (volume : Measure ℝ)) : lpPhaseQuotient :=
  Quotient.mk lpPhaseSetoid f

theorem lpPhaseMk_def (f : Lp ℂ 2 (volume : Measure ℝ)) :
    lpPhaseMk f = Quotient.mk lpPhaseSetoid f := by rfl

/-- Equality in `lpPhaseQuotient` is `Gabor.LpPhaseEquiv`. -/
@[simp, grind =]
theorem lpPhaseMk_eq_iff {f h : Lp ℂ 2 (volume : Measure ℝ)} :
    lpPhaseMk f = lpPhaseMk h ↔ Gabor.LpPhaseEquiv f h :=
  Quotient.eq

/-- The canonical projection `lpPhaseMk` onto `lpPhaseQuotient` is surjective. -/
theorem lpPhaseMk_surjective : Function.Surjective lpPhaseMk :=
  Quotient.mk_surjective

/-- Default inhabitant of `lpPhaseQuotient` given by the equivalence class of `0`. -/
instance instInhabitedLpPhaseQuotient : Inhabited lpPhaseQuotient :=
  ⟨lpPhaseMk 0⟩

/-- A complex-valued map `f : Y → ℂ` takes values on a single line through the origin in `ℂ`
if there exists `α : ℝ` such that `f y ∈ exp (I * α) • ℝ` for every `y : Y`. -/
def IsCollinearComplexMap {Y : Type*} (f : Y → ℂ) : Prop :=
  ∃ α : ℝ, ∀ y : Y, ∃ r : ℝ, f y = Complex.exp (Complex.I * α) * r

theorem isCollinearComplexMap_def {Y : Type*} (f : Y → ℂ) :
    IsCollinearComplexMap f =
      (∃ α : ℝ, ∀ y : Y, ∃ r : ℝ, f y = Complex.exp (Complex.I * α) * r) := by rfl

@[simp, grind =]
theorem isCollinearComplexMap_iff {Y : Type*} {f : Y → ℂ} :
    IsCollinearComplexMap f ↔
      ∃ α : ℝ, ∀ y : Y, ∃ r : ℝ, f y = Complex.exp (Complex.I * α) * r := by rfl

/-- Collinearity of `f : Y → ℂ` is invariant under pointwise complex conjugation. -/
theorem IsCollinearComplexMap.star_iff {Y : Type*} {f : Y → ℂ} :
    IsCollinearComplexMap (fun y ↦ star (f y)) ↔ IsCollinearComplexMap f := by
  have hdir : ∀ g : Y → ℂ, IsCollinearComplexMap g →
      IsCollinearComplexMap (fun y ↦ star (g y)) := by
    rintro g ⟨α, hα⟩
    refine ⟨-α, fun y ↦ ?_⟩
    obtain ⟨r, hr⟩ := hα y
    refine ⟨r, ?_⟩
    dsimp only
    rw [hr, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [Complex.ofReal_neg, mul_neg, neg_mul]
  exact ⟨fun h ↦ by simpa only [star_star] using hdir _ h, hdir f⟩

/-- Collinearity of `f : Y → ℂ` is invariant under nonzero real scaling. -/
theorem isCollinearComplexMap_smul_real_iff {Y : Type*} {f : Y → ℂ} {κ : ℝ} (hκ : κ ≠ 0) :
    IsCollinearComplexMap (κ • f) ↔ IsCollinearComplexMap f := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α, fun y ↦ ?_⟩
    obtain ⟨r, hr⟩ := hα y
    refine ⟨r / κ, ?_⟩
    have hmul : (κ : ℂ) * f y = Complex.exp (Complex.I * α) * r := by
      simpa [Pi.smul_apply, Complex.real_smul] using hr
    have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
    rw [Complex.ofReal_div]
    calc f y = (κ : ℂ)⁻¹ * ((κ : ℂ) * f y) := by field_simp [hκc]
      _ = (κ : ℂ)⁻¹ * (Complex.exp (Complex.I * α) * r) := by rw [hmul]
      _ = Complex.exp (Complex.I * α) * (r / κ) := by ring
  · rintro ⟨α, hα⟩
    refine ⟨α, fun y ↦ ?_⟩
    obtain ⟨r, hr⟩ := hα y
    refine ⟨κ * r, ?_⟩
    simp only [Pi.smul_apply, Complex.real_smul, hr, Complex.ofReal_mul]
    ring

/-- **Phase-conjugate collinearity lemma**: a complex-valued function `f : Y → ℂ` is globally
phase-equivalent to its pointwise complex conjugate `fun y ↦ star (f y)` if and only if all
values of `f` lie on a line through the origin in `ℂ`. -/
theorem phaseEquiv_star_iff_isCollinearComplexMap {Y : Type*} (f : Y → ℂ) :
    Gabor.PhaseEquiv f (fun y ↦ star (f y)) ↔ IsCollinearComplexMap f := by
  rw [Gabor.phaseEquiv_iff, isCollinearComplexMap_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ / 2, fun y ↦ ?_⟩
    let u : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
    have hu_star : star u = Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
      dsimp only [u]
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
    have hu_mul : u * star u = 1 := by
      rw [hu_star, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hu_sq : u * u = Complex.exp (Complex.I * (θ : ℂ)) := by
      dsimp only [u]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    let z : ℂ := star u * f y
    have hz_star : star z = z := by
      have hy := hθ y
      calc star z = star (f y) * u := by dsimp only [z]; rw [star_mul', star_star, mul_comm]
        _ = 1 * (u * star (f y)) := by ring
        _ = (star u * u) * (u * star (f y)) := by rw [mul_comm (star u) u, hu_mul]
        _ = star u * ((u * u) * star (f y)) := by ring
        _ = star u * (Complex.exp (Complex.I * (θ : ℂ)) * star (f y)) := by rw [hu_sq]
        _ = z := by rw [← hy]
    have hz_im : z.im = 0 := by
      have him := congrArg Complex.im hz_star
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    refine ⟨z.re, ?_⟩
    have hz_re : (z.re : ℂ) = z := Complex.ext rfl (by simp [hz_im])
    rw [hz_re]
    calc f y = (u * star u) * f y := by rw [hu_mul, one_mul]
      _ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * z := by rw [mul_assoc]
  · rintro ⟨α, hα⟩
    refine ⟨2 * α, fun y ↦ ?_⟩
    obtain ⟨r, hr⟩ := hα y
    rw [hr, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-! ### 2. Non-collinear and Hermitian sequence spaces `ℓ²_O(ℤ)` and `ℓ²_H(ℤ)` -/

private lemma summable_sq_finsupp (c : ℤ →₀ ℂ) : Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) := by
  refine summable_of_ne_finset_zero (s := c.support) fun k hk ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hk, norm_zero, sq_eq_zero_iff]

/-- The set `ℓ²_O(ℤ)` of square-summable sequences `c : ℤ → ℂ` whose entries do not all lie on
a single line through the origin in `ℂ`. -/
def IsNonCollinearL2Seq (c : ℤ → ℂ) : Prop :=
  Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) ∧ ¬ IsCollinearComplexMap c

theorem isNonCollinearL2Seq_def (c : ℤ → ℂ) :
    IsNonCollinearL2Seq c =
      (Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) ∧ ¬ IsCollinearComplexMap c) := by rfl

@[simp, grind =]
theorem isNonCollinearL2Seq_iff {c : ℤ → ℂ} :
    IsNonCollinearL2Seq c ↔
      Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) ∧ ¬ IsCollinearComplexMap c := by rfl

/-- Any sequence in `ℓ²_O(ℤ)` is square-summable. -/
theorem IsNonCollinearL2Seq.summable_sq {c : ℤ → ℂ} (hc : IsNonCollinearL2Seq c) :
    Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) :=
  hc.1

/-- `ℓ²_O(ℤ)` is invariant under termwise complex conjugation. -/
theorem IsNonCollinearL2Seq.star_iff {c : ℤ → ℂ} :
    IsNonCollinearL2Seq (fun k ↦ star (c k)) ↔ IsNonCollinearL2Seq c := by
  simp only [isNonCollinearL2Seq_iff, norm_star, IsCollinearComplexMap.star_iff]

/-- `ℓ²_O(ℤ)` is closed under multiplication by any positive real scalar `κ > 0`. -/
theorem IsNonCollinearL2Seq.smul_pos {c : ℤ → ℂ} (hc : IsNonCollinearL2Seq c) {κ : ℝ}
    (hκ : 0 < κ) : IsNonCollinearL2Seq (κ • c) := by
  refine ⟨?_, ?_⟩
  · have hnorm : (fun k : ℤ ↦ ‖(κ • c) k‖ ^ 2) = fun k : ℤ ↦ κ ^ 2 * ‖c k‖ ^ 2 := by
      funext k
      simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hκ.le, mul_pow]
    rw [hnorm]
    exact hc.summable_sq.mul_left _
  · rw [isCollinearComplexMap_smul_real_iff hκ.ne']
    exact hc.2

/-- The subspace `ℓ²_H(ℤ)` of square-summable Hermitian sequences `c : ℤ → ℂ` satisfying
`c k = star (c (-k))` for all `k : ℤ`. -/
def IsHermitianL2Seq (c : ℤ → ℂ) : Prop :=
  Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) ∧ ∀ k : ℤ, c k = star (c (-k))

theorem isHermitianL2Seq_def (c : ℤ → ℂ) :
    IsHermitianL2Seq c =
      (Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) ∧ ∀ k : ℤ, c k = star (c (-k))) := by rfl

@[simp, grind =]
theorem isHermitianL2Seq_iff {c : ℤ → ℂ} :
    IsHermitianL2Seq c ↔
      Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) ∧ ∀ k : ℤ, c k = star (c (-k)) := by rfl

/-- Any sequence in `ℓ²_H(ℤ)` is square-summable. -/
theorem IsHermitianL2Seq.summable_sq {c : ℤ → ℂ} (hc : IsHermitianL2Seq c) :
    Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) :=
  hc.1

/-- `ℓ²_H(ℤ)` is invariant under termwise complex conjugation. -/
theorem IsHermitianL2Seq.star_iff {c : ℤ → ℂ} :
    IsHermitianL2Seq (fun k ↦ star (c k)) ↔ IsHermitianL2Seq c := by
  simp only [isHermitianL2Seq_iff, norm_star, star_inj]

/-- The central entry `c 0` of a Hermitian sequence is real: `(c 0).im = 0`. -/
theorem IsHermitianL2Seq.im_zero_eq_zero {c : ℤ → ℂ} (hc : IsHermitianL2Seq c) :
    (c 0).im = 0 := by
  have h0 := hc.2 0
  rw [neg_zero] at h0
  have him := congrArg Complex.im h0
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- `ℓ²_H(ℤ)` is closed under multiplication by any real scalar `r : ℝ`. -/
theorem IsHermitianL2Seq.smul_real {c : ℤ → ℂ} (hc : IsHermitianL2Seq c) (r : ℝ) :
    IsHermitianL2Seq (r • c) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · have hnorm : (fun k : ℤ ↦ ‖(r • c) k‖ ^ 2) = fun k : ℤ ↦ ‖r‖ ^ 2 * ‖c k‖ ^ 2 := by
      funext k
      simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real, mul_pow]
    rw [hnorm]
    exact hc.summable_sq.mul_left _
  · simp only [Pi.smul_apply, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm, ← Complex.star_def, ← hc.2 k, mul_comm]

/-- Explicit finitely supported two-point sequence `c(-1) = 1 - i`, `c(1) = 1 + i` lying in
`ℓ²_O(ℤ) ∩ ℓ²_H(ℤ) ∩ c₀₀(ℤ)`. -/
def twoPointNonCollinearFinsupp : ℤ →₀ ℂ :=
  Finsupp.single (-1 : ℤ) (1 - Complex.I) + Finsupp.single (1 : ℤ) (1 + Complex.I)

theorem twoPointNonCollinearFinsupp_def :
    twoPointNonCollinearFinsupp =
      Finsupp.single (-1 : ℤ) (1 - Complex.I) + Finsupp.single (1 : ℤ) (1 + Complex.I) := by rfl

@[simp, grind =]
theorem twoPointNonCollinearFinsupp_apply (k : ℤ) :
    twoPointNonCollinearFinsupp k =
      (if k = -1 then 1 - Complex.I else 0) + (if k = 1 then 1 + Complex.I else 0) := by
  simp only [twoPointNonCollinearFinsupp, Finsupp.add_apply, Finsupp.single_apply]
  congr 1 <;> split_ifs <;> simp_all

/-- `twoPointNonCollinearFinsupp` belongs to `ℓ²_O(ℤ)`. -/
theorem twoPointNonCollinearFinsupp_isNonCollinearL2Seq :
    IsNonCollinearL2Seq twoPointNonCollinearFinsupp := by
  refine ⟨summable_sq_finsupp twoPointNonCollinearFinsupp, ?_⟩
  rintro ⟨α, hα⟩
  obtain ⟨r₁, hr₁⟩ := hα (-1)
  obtain ⟨r₂, hr₂⟩ := hα 1
  have h1 : (1 - Complex.I : ℂ) = Complex.exp (Complex.I * α) * r₁ := by
    simpa [twoPointNonCollinearFinsupp_apply] using hr₁
  have h2 : (1 + Complex.I : ℂ) = Complex.exp (Complex.I * α) * r₂ := by
    simpa [twoPointNonCollinearFinsupp_apply] using hr₂
  have hcross : (1 - Complex.I) * (r₂ : ℂ) = (1 + Complex.I) * (r₁ : ℂ) := by
    calc (1 - Complex.I) * (r₂ : ℂ) = Complex.exp (Complex.I * α) * r₁ * r₂ := by rw [h1]
      _ = Complex.exp (Complex.I * α) * r₂ * r₁ := by ring
      _ = (1 + Complex.I) * (r₁ : ℂ) := by rw [h2]
  have hre := congrArg Complex.re hcross
  have him := congrArg Complex.im hcross
  simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.sub_im, Complex.add_im,
    Complex.one_im, Complex.I_im, sub_zero, add_zero, mul_zero] at hre him
  have hr₂_zero : r₂ = 0 := by linarith
  rw [hr₂_zero, Complex.ofReal_zero, mul_zero] at h2
  have him2 := congrArg Complex.im h2
  simp at him2

/-- `twoPointNonCollinearFinsupp` belongs to `ℓ²_H(ℤ)`. -/
theorem twoPointNonCollinearFinsupp_isHermitianL2Seq :
    IsHermitianL2Seq twoPointNonCollinearFinsupp := by
  refine ⟨summable_sq_finsupp twoPointNonCollinearFinsupp, fun k ↦ ?_⟩
  simp only [twoPointNonCollinearFinsupp_apply]
  by_cases hk1 : k = -1
  · subst hk1
    simp [sub_eq_add_neg]
  · by_cases hk2 : k = 1
    · subst hk2
      simp [sub_eq_add_neg]
    · have hnk1 : -k ≠ -1 := fun h ↦ hk2 (by omega)
      have hnk2 : -k ≠ 1 := fun h ↦ hk1 (by omega)
      simp [hk1, hk2, hnk1, hnk2]

/-- The intersection `ℓ²_O(ℤ) ∩ ℓ²_H(ℤ) ∩ c₀₀(ℤ)` is nonempty. -/
theorem exists_finsupp_isNonCollinearL2Seq_isHermitianL2Seq :
    ∃ c : ℤ →₀ ℂ, IsNonCollinearL2Seq c ∧ IsHermitianL2Seq c :=
  ⟨twoPointNonCollinearFinsupp, twoPointNonCollinearFinsupp_isNonCollinearL2Seq,
    twoPointNonCollinearFinsupp_isHermitianL2Seq⟩

/-- The cone `ℓ²_O(ℤ) ∩ c₀₀(ℤ)` of finitely supported non-collinear complex sequences on `ℤ`. -/
def nonCollinearFinsuppCone : Set (ℤ → ℂ) :=
  {c : ℤ → ℂ | (Function.support c).Finite ∧ IsNonCollinearL2Seq c}

theorem nonCollinearFinsuppCone_def :
    nonCollinearFinsuppCone =
      {c : ℤ → ℂ | (Function.support c).Finite ∧ IsNonCollinearL2Seq c} := by rfl

@[simp, grind =]
theorem mem_nonCollinearFinsuppCone_iff {c : ℤ → ℂ} :
    c ∈ nonCollinearFinsuppCone ↔ (Function.support c).Finite ∧ IsNonCollinearL2Seq c := by rfl

/-- `nonCollinearFinsuppCone` is closed under positive real scalar multiplication. -/
theorem nonCollinearFinsuppCone_isCone :
    ∀ ⦃κ : ℝ⦄, 0 < κ → ∀ ⦃c : ℤ → ℂ⦄,
      c ∈ nonCollinearFinsuppCone → κ • c ∈ nonCollinearFinsuppCone := by
  intro κ hκ c ⟨hfin, hc⟩
  refine ⟨hfin.subset fun k hk ↦ ?_, hc.smul_pos hκ⟩
  simp only [Function.mem_support, Pi.smul_apply, Complex.real_smul, ne_eq, mul_eq_zero,
    Complex.ofReal_eq_zero, hκ.ne', false_or] at hk ⊢
  exact hk

private def coneWitnessFinsupp (n : ℕ) : ℤ →₀ ℂ :=
  Finsupp.single (0 : ℤ) (1 : ℂ) + Finsupp.single ((n : ℤ) + 1) Complex.I

private lemma coneWitnessFinsupp_apply (n : ℕ) (k : ℤ) :
    coneWitnessFinsupp n k =
      (if k = 0 then (1 : ℂ) else 0) + (if k = (n : ℤ) + 1 then Complex.I else 0) := by
  simp only [coneWitnessFinsupp, Finsupp.add_apply, Finsupp.single_apply]
  congr 1 <;> split_ifs <;> simp_all

private lemma coneWitnessFinsupp_mem_cone (n : ℕ) :
    (coneWitnessFinsupp n : ℤ → ℂ) ∈ nonCollinearFinsuppCone := by
  refine ⟨(coneWitnessFinsupp n).support.finite_toSet.subset (fun k hk ↦ ?_),
    summable_sq_finsupp (coneWitnessFinsupp n), ?_⟩
  · exact Finsupp.mem_support_iff.mpr hk
  rintro ⟨α, hα⟩
  obtain ⟨r₀, hr₀⟩ := hα 0
  obtain ⟨r₁, hr₁⟩ := hα ((n : ℤ) + 1)
  have h0 : (1 : ℂ) = Complex.exp (Complex.I * α) * r₀ := by
    have hne : (0 : ℤ) ≠ (n : ℤ) + 1 := by omega
    simpa [coneWitnessFinsupp_apply, hne] using hr₀
  have h1 : Complex.I = Complex.exp (Complex.I * α) * r₁ := by
    have hne : (n : ℤ) + 1 ≠ 0 := by omega
    simpa [coneWitnessFinsupp_apply, hne] using hr₁
  have hcross : (r₁ : ℂ) = (r₀ : ℂ) * Complex.I := by
    calc (r₁ : ℂ) = (1 : ℂ) * r₁ := (one_mul _).symm
      _ = (Complex.exp (Complex.I * α) * r₀) * r₁ := by rw [← h0]
      _ = (r₀ : ℂ) * (Complex.exp (Complex.I * α) * r₁) := by ring
      _ = (r₀ : ℂ) * Complex.I := by rw [← h1]
  have him := congrArg Complex.im hcross
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, zero_mul, add_zero] at him
  rw [← him, Complex.ofReal_zero, mul_zero] at h0
  exact one_ne_zero h0

private lemma linearIndependent_coneWitnessFinsupp :
    LinearIndependent ℂ (fun n : ℕ ↦ (coneWitnessFinsupp n : ℤ → ℂ)) := by
  refine linearIndependent_iff'.mpr fun s g hg m hm ↦ ?_
  have heval := congrFun hg ((m : ℤ) + 1)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hcoord : ∀ n ∈ s, g n * coneWitnessFinsupp n ((m : ℤ) + 1) =
      if n = m then g m * Complex.I else 0 := by
    intro n _
    rw [coneWitnessFinsupp_apply]
    have h0 : (m : ℤ) + 1 ≠ 0 := by omega
    simp only [h0, ↓reduceIte, zero_add]
    by_cases hnm : n = m
    · subst hnm
      simp
    · have hne : (m : ℤ) + 1 ≠ (n : ℤ) + 1 := by omega
      simp [hne, hnm]
  rw [Finset.sum_congr rfl hcoord, Finset.sum_ite_eq'] at heval
  simp only [hm, ↓reduceIte] at heval
  exact (mul_eq_zero.mp heval).resolve_right Complex.I_ne_zero

/-- The cone `ℓ²_O(ℤ) ∩ c₀₀(ℤ)` in `ℤ → ℂ` is closed under positive real scalar scaling and is
infinite-dimensional (not contained in any finite-dimensional `ℂ`-subspace of `ℤ → ℂ`). -/
theorem nonCollinearCone_infiniteDimensional :
    (∀ ⦃κ : ℝ⦄, 0 < κ → ∀ ⦃c : ℤ → ℂ⦄,
      c ∈ nonCollinearFinsuppCone → κ • c ∈ nonCollinearFinsuppCone) ∧
    ∀ V : Submodule ℂ (ℤ → ℂ), Module.Finite ℂ V →
      ¬ nonCollinearFinsuppCone ⊆ (V : Set (ℤ → ℂ)) := by
  refine ⟨nonCollinearFinsuppCone_isCone, fun V hV hsub ↦ ?_⟩
  let v : ℕ → V := fun n ↦ ⟨coneWitnessFinsupp n, hsub (coneWitnessFinsupp_mem_cone n)⟩
  have hv : LinearIndependent ℂ v := by
    refine linearIndependent_iff'.mpr fun s g hg m hm ↦ ?_
    have hg' : ∑ n ∈ s, g n • (coneWitnessFinsupp n : ℤ → ℂ) = 0 := by
      simpa only [v, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
        congrArg Subtype.val hg
    exact linearIndependent_iff'.mp linearIndependent_coneWitnessFinsupp s g hg' m hm
  exact Module.Finite.not_linearIndependent_of_infinite v hv

/-- The cone `ℓ²_O(ℤ) ∩ c₀₀(ℤ)` inside the Hilbert space `ℓ²(ℤ, ℂ)`. -/
def nonCollinearFinsuppConeLp : Set (lp (fun _ : ℤ ↦ ℂ) 2) :=
  {c : lp (fun _ : ℤ ↦ ℂ) 2 | (c : ℤ → ℂ) ∈ nonCollinearFinsuppCone}

theorem nonCollinearFinsuppConeLp_def :
    nonCollinearFinsuppConeLp =
      {c : lp (fun _ : ℤ ↦ ℂ) 2 | (c : ℤ → ℂ) ∈ nonCollinearFinsuppCone} := by rfl

@[simp, grind =]
theorem mem_nonCollinearFinsuppConeLp_iff {c : lp (fun _ : ℤ ↦ ℂ) 2} :
    c ∈ nonCollinearFinsuppConeLp ↔ (c : ℤ → ℂ) ∈ nonCollinearFinsuppCone := by rfl

private lemma memLp_two_coneWitnessFinsupp (n : ℕ) :
    Memℓp (coneWitnessFinsupp n : ℤ → ℂ) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [h2]; positivity
  rw [memℓp_gen_iff (E := fun _ : ℤ ↦ ℂ) (p := 2) hpos]
  simpa [h2, Real.rpow_two] using summable_sq_finsupp (coneWitnessFinsupp n)

/-- The cone `ℓ²_O(ℤ) ∩ c₀₀(ℤ)` in `lp (fun _ : ℤ ↦ ℂ) 2` is closed under positive real scaling
and is not contained in any finite-dimensional `ℂ`-subspace of `ℓ²(ℤ, ℂ)`. -/
theorem nonCollinearFinsuppConeLp_infiniteDimensional :
    (∀ ⦃κ : ℝ⦄, 0 < κ → ∀ ⦃c : lp (fun _ : ℤ ↦ ℂ) 2⦄,
      c ∈ nonCollinearFinsuppConeLp → κ • c ∈ nonCollinearFinsuppConeLp) ∧
    ∀ V : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2), Module.Finite ℂ V →
      ¬ nonCollinearFinsuppConeLp ⊆ (V : Set (lp (fun _ : ℤ ↦ ℂ) 2)) := by
  constructor
  · intro κ hκ c hc
    rw [mem_nonCollinearFinsuppConeLp_iff, lp.coeFn_smul]
    exact nonCollinearFinsuppCone_isCone hκ hc
  · intro V hV hsub
    let vLp : ℕ → lp (fun _ : ℤ ↦ ℂ) 2 := fun n ↦
      ⟨(coneWitnessFinsupp n : ℤ → ℂ), memLp_two_coneWitnessFinsupp n⟩
    have hv_mem : ∀ n : ℕ, vLp n ∈ V := fun n ↦
      hsub (mem_nonCollinearFinsuppConeLp_iff.mpr (coneWitnessFinsupp_mem_cone n))
    let v : ℕ → V := fun n ↦ ⟨vLp n, hv_mem n⟩
    have hv : LinearIndependent ℂ v := by
      refine linearIndependent_iff'.mpr fun s g hg m hm ↦ ?_
      have hg1 : ∑ n ∈ s, g n • vLp n = 0 := by
        simpa only [v, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
          congrArg Subtype.val hg
      have hg2 : ∑ n ∈ s, g n • (coneWitnessFinsupp n : ℤ → ℂ) = 0 := by
        have hfun := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ (x : ℤ → ℂ)) hg1
        simpa only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero] using hfun
      exact linearIndependent_iff'.mp linearIndependent_coneWitnessFinsupp s g hg2 m hm
    exact Module.Finite.not_linearIndependent_of_infinite v hv

/-! ### 3. Hermite Rodrigues normalization and statement discrepancy -/

/-- Unnormalized Rodrigues-style Hermite formula `H_n(t)` using the prefactor
`(-1 / √(2π)) ^ n`. -/
def hermiteRaw (n : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (n.factorial : ℝ) * (-1 / Real.sqrt (2 * Real.pi)) ^ n *
    Real.exp (Real.pi * t ^ 2) * iteratedDeriv n (fun y ↦ Real.exp (-2 * Real.pi * y ^ 2)) t

theorem hermiteRaw_def (n : ℕ) (t : ℝ) :
    hermiteRaw n t =
      (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (n.factorial : ℝ) * (-1 / Real.sqrt (2 * Real.pi)) ^ n *
        Real.exp (Real.pi * t ^ 2) *
        iteratedDeriv n (fun y ↦ Real.exp (-2 * Real.pi * y ^ 2)) t := by rfl

@[simp, grind =]
theorem hermiteRaw_apply (n : ℕ) (t : ℝ) :
    hermiteRaw n t =
      (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (n.factorial : ℝ) * (-1 / Real.sqrt (2 * Real.pi)) ^ n *
        Real.exp (Real.pi * t ^ 2) *
        iteratedDeriv n (fun y ↦ Real.exp (-2 * Real.pi * y ^ 2)) t := by rfl

/-- The corrected Rodrigues formula for the `L²`-orthonormal Hermite basis functions, using
`(-1 / (2 √π)) ^ n` instead of `(-1 / √(2π)) ^ n`. -/
def hermiteRepaired (n : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (n.factorial : ℝ) * (-1 / (2 * Real.sqrt Real.pi)) ^ n *
    Real.exp (Real.pi * t ^ 2) * iteratedDeriv n (fun y ↦ Real.exp (-2 * Real.pi * y ^ 2)) t

theorem hermiteRepaired_def (n : ℕ) (t : ℝ) :
    hermiteRepaired n t =
      (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (n.factorial : ℝ) * (-1 / (2 * Real.sqrt Real.pi)) ^ n *
        Real.exp (Real.pi * t ^ 2) *
        iteratedDeriv n (fun y ↦ Real.exp (-2 * Real.pi * y ^ 2)) t := by rfl

@[simp, grind =]
theorem hermiteRepaired_apply (n : ℕ) (t : ℝ) :
    hermiteRepaired n t =
      (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (n.factorial : ℝ) * (-1 / (2 * Real.sqrt Real.pi)) ^ n *
        Real.exp (Real.pi * t ^ 2) *
        iteratedDeriv n (fun y ↦ Real.exp (-2 * Real.pi * y ^ 2)) t := by rfl

/-- The repaired Rodrigues formula `hermiteRepaired n t` equals `TauCeti.twoPiHermiteFunction n t`
for every `n : ℕ` and `t : ℝ`. -/
theorem hermiteRepaired_eq_twoPiHermiteFunction (n : ℕ) (t : ℝ) :
    hermiteRepaired n t = TauCeti.twoPiHermiteFunction n t := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(u ^ 2 / 2))
  let c : ℝ := 2 * Real.sqrt Real.pi
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hg_smooth : ContDiff ℝ n g :=
    (Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg)).of_le le_top
  have hcomp : (fun y : ℝ ↦ Real.exp (-2 * Real.pi * y ^ 2)) = fun y : ℝ ↦ g (c * y) := by
    funext y
    dsimp only [g, c]
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  have hderiv :
      iteratedDeriv n (fun y : ℝ ↦ Real.exp (-2 * Real.pi * y ^ 2)) t =
        c ^ n * ((-1 : ℝ) ^ n * Polynomial.aeval (c * t) (Polynomial.hermite n) *
          Real.exp (-((c * t) ^ 2 / 2))) := by
    rw [hcomp, congrFun (iteratedDeriv_comp_const_mul hg_smooth c) t, iteratedDeriv_eq_iterate,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  have hpow : (-1 / c) ^ n * c ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow, ← mul_pow]
    have hbase : (-1 / c) * c * (-1 : ℝ) = 1 := by
      field_simp [hc_pos.ne']
    rw [hbase, one_pow]
  have hexp : Real.exp (Real.pi * t ^ 2) * Real.exp (-((c * t) ^ 2 / 2)) =
      Real.exp (-(Real.pi * t ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [c]
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  have hscale_poly : Real.sqrt (2 * Real.pi) * t * Real.sqrt 2 = c * t := by
    dsimp only [c]
    rw [Real.sqrt_mul zero_le_two Real.pi]
    calc Real.sqrt 2 * Real.sqrt Real.pi * t * Real.sqrt 2
        = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi * t := by ring
      _ = 2 * Real.sqrt Real.pi * t := by rw [Real.mul_self_sqrt zero_le_two]
  have hexp_rhs : Real.exp (-((Real.sqrt (2 * Real.pi) * t) ^ 2 / 2)) =
      Real.exp (-(Real.pi * t ^ 2)) := by
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hnorm_eq : (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (n.factorial : ℝ) =
      Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt 2) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
      norm_num
    have hsqrt2pi : Real.sqrt (Real.sqrt (2 * Real.pi)) =
        Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt Real.pi) := by
      rw [Real.sqrt_mul zero_le_two Real.pi, Real.sqrt_mul (Real.sqrt_nonneg 2)]
    have hden : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) =
        Real.sqrt (n.factorial : ℝ) * Real.sqrt (Real.sqrt Real.pi) :=
      Real.sqrt_mul (Nat.cast_nonneg _) _
    have hpi4 : Real.sqrt (Real.sqrt Real.pi) ≠ 0 := by positivity
    rw [h2, hsqrt2pi, hden]
    field_simp [hpi4]
  rw [hermiteRepaired_apply, hderiv, TauCeti.twoPiHermiteFunction_def, TauCeti.hermiteFunction_def,
    hscale_poly, hexp_rhs]
  calc (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (n.factorial : ℝ) * (-1 / c) ^ n *
        Real.exp (Real.pi * t ^ 2) *
        (c ^ n * ((-1 : ℝ) ^ n * Polynomial.aeval (c * t) (Polynomial.hermite n) *
          Real.exp (-((c * t) ^ 2 / 2))))
      = ((2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (n.factorial : ℝ)) *
          ((-1 / c) ^ n * c ^ n * (-1 : ℝ) ^ n) *
          Polynomial.aeval (c * t) (Polynomial.hermite n) *
          (Real.exp (Real.pi * t ^ 2) * Real.exp (-((c * t) ^ 2 / 2))) := by ring
    _ = ((2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (n.factorial : ℝ)) *
          Polynomial.aeval (c * t) (Polynomial.hermite n) *
          Real.exp (-(Real.pi * t ^ 2)) := by rw [hpow, mul_one, hexp]
    _ = Real.sqrt (Real.sqrt (2 * Real.pi)) *
          (Polynomial.aeval (c * t) (Polynomial.hermite n) * Real.exp (-(Real.pi * t ^ 2)) /
            Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)) := by
          rw [hnorm_eq]; ring

/-- Exact identity relating `hermiteRaw` to the orthonormal Hermite system:
`hermiteRaw n t = (√2) ^ n * TauCeti.twoPiHermiteFunction n t`. -/
theorem hermiteRaw_eq_pow_mul_twoPiHermiteFunction (n : ℕ) (t : ℝ) :
    hermiteRaw n t = (Real.sqrt 2) ^ n * TauCeti.twoPiHermiteFunction n t := by
  have hbase : (-1 / Real.sqrt (2 * Real.pi)) ^ n =
      (Real.sqrt 2) ^ n * (-1 / (2 * Real.sqrt Real.pi)) ^ n := by
    rw [← mul_pow]
    congr 1
    rw [Real.sqrt_mul zero_le_two Real.pi]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
    calc -1 / (Real.sqrt 2 * Real.sqrt Real.pi)
        = -(Real.sqrt 2 / (2 * Real.sqrt Real.pi)) := by
          field_simp [hs2, hspi]
          rw [Real.sq_sqrt zero_le_two]
      _ = Real.sqrt 2 * (-1 / (2 * Real.sqrt Real.pi)) := by ring
  rw [← hermiteRepaired_eq_twoPiHermiteFunction n t, hermiteRaw_apply, hermiteRepaired_apply, hbase]
  ring

/-- The square of `hermiteRaw n` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sq_hermiteRaw (n : ℕ) :
    Integrable (fun t : ℝ ↦ (hermiteRaw n t) ^ 2) volume := by
  have h2 : Integrable (fun t : ℝ ↦ (TauCeti.twoPiHermiteFunction n t) ^ 2) volume :=
    (TauCeti.memLp_two_twoPiHermiteFunction n).integrable_sq
  have heq : (fun t : ℝ ↦ (hermiteRaw n t) ^ 2) =
      fun t : ℝ ↦ ((Real.sqrt 2) ^ n) ^ 2 * (TauCeti.twoPiHermiteFunction n t) ^ 2 := by
    funext t
    rw [hermiteRaw_eq_pow_mul_twoPiHermiteFunction, mul_pow]
  rw [heq]
  exact h2.const_mul _

/-- Witness refuting `L²`-normalization of `hermiteRaw 1`:
`∫ t, (hermiteRaw 1 t) ^ 2 = 2 ≠ 1`. -/
theorem integral_hermiteRaw_one_sq_ne_one :
    (∫ t : ℝ, (hermiteRaw 1 t) ^ 2) = 2 ∧ (∫ t : ℝ, (hermiteRaw 1 t) ^ 2) ≠ 1 := by
  have heq : (fun t : ℝ ↦ (hermiteRaw 1 t) ^ 2) =
      fun t : ℝ ↦ 2 * (TauCeti.twoPiHermiteFunction 1 t * TauCeti.twoPiHermiteFunction 1 t) := by
    funext t
    rw [hermiteRaw_eq_pow_mul_twoPiHermiteFunction, pow_one, mul_pow, Real.sq_sqrt zero_le_two,
      sq]
  have hint : ∫ t : ℝ, (hermiteRaw 1 t) ^ 2 = 2 := by
    rw [heq, integral_const_mul, TauCeti.integral_twoPiHermiteFunction_mul_twoPiHermiteFunction 1 1]
    simp
  exact ⟨hint, by rw [hint]; norm_num⟩

/-! ### 4. Separated sets, uniqueness sets, exactness, excess, and deficiency -/

/-- A subset `L ⊆ ℝ^d` (`EuclideanSpace ℝ (Fin d)`) is separated (uniformly discrete) if distinct
points of `L` are separated by a uniform positive distance `δ > 0`. -/
def IsSeparatedSet {d : ℕ} (L : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → δ ≤ dist x y

theorem isSeparatedSet_def {d : ℕ} (L : Set (EuclideanSpace ℝ (Fin d))) :
    IsSeparatedSet L = (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → δ ≤ dist x y) := by rfl

@[simp, grind =]
theorem isSeparatedSet_iff {d : ℕ} {L : Set (EuclideanSpace ℝ (Fin d))} :
    IsSeparatedSet L ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → δ ≤ dist x y := by rfl

/-- Any subset of a separated set in `ℝ^d` is separated. -/
theorem IsSeparatedSet.mono {d : ℕ} {L₁ L₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : L₁ ⊆ L₂) (hL₂ : IsSeparatedSet L₂) : IsSeparatedSet L₁ := by
  obtain ⟨δ, hδ, hdist⟩ := hL₂
  exact ⟨δ, hδ, fun x hx y hy hxy ↦ hdist x (hsub hx) y (hsub hy) hxy⟩

private lemma isSeparatedSet_insert {d : ℕ} {L : Set (EuclideanSpace ℝ (Fin d))}
    (hL : IsSeparatedSet L) (s : EuclideanSpace ℝ (Fin d)) :
    IsSeparatedSet (insert s L) := by
  classical
  obtain ⟨δ₁, hδ₁, hdist₁⟩ := hL
  let gap : ℝ := if h : ∃ y ∈ L, y ≠ s ∧ dist s y < δ₁ / 2 then dist s h.choose else δ₁ / 2
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    split_ifs with h
    · exact dist_pos.mpr h.choose_spec.2.1.symm
    · positivity
  have hgap_le : ∀ y ∈ L, y ≠ s → gap ≤ dist s y := fun y hy hys ↦ by
    dsimp only [gap]
    split_ifs with h
    · by_cases hlt : dist s y < δ₁ / 2
      · have hy0 := h.choose_spec
        have htri : dist y h.choose < δ₁ := by
          calc dist y h.choose ≤ dist y s + dist s h.choose := dist_triangle y s h.choose
            _ = dist s y + dist s h.choose := by rw [dist_comm y s]
            _ < δ₁ / 2 + δ₁ / 2 := add_lt_add hlt hy0.2.2
            _ = δ₁ := add_halves δ₁
        have heq : y = h.choose := by
          by_contra hne
          exact htri.not_ge (hdist₁ y hy h.choose hy0.1 hne)
        rw [heq]
      · exact (le_of_lt h.choose_spec.2.2).trans (not_lt.mp hlt)
    · exact not_lt.mp fun hlt ↦ h ⟨y, hy, hys, hlt⟩
  refine ⟨min δ₁ gap, lt_min hδ₁ hgap_pos, fun x hx y hy hxy ↦ ?_⟩
  rcases hx with rfl | hxL <;> rcases hy with rfl | hyL
  · exact False.elim (hxy rfl)
  · exact (min_le_right _ _).trans (hgap_le y hyL hxy.symm)
  · rw [dist_comm]
    exact (min_le_right _ _).trans (hgap_le x hxL hxy)
  · exact (min_le_left _ _).trans (hdist₁ x hxL y hyL hxy)

/-- Adjoining finitely many points `S : Finset (EuclideanSpace ℝ (Fin d))` to a separated set `L`
preserves separation. -/
theorem IsSeparatedSet.union_finset {d : ℕ} {L : Set (EuclideanSpace ℝ (Fin d))}
    (hL : IsSeparatedSet L) (S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsSeparatedSet (L ∪ (S : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.coe_empty, Set.union_empty] using hL
  | @insert s S _ ih =>
      rw [Finset.coe_insert, Set.union_insert]
      exact isSeparatedSet_insert ih s

/-- A subset `L ⊆ ℝ × ℝ` of the time-frequency plane is separated (uniformly discrete) if
distinct points of `L` have Euclidean distance bounded below by some `δ > 0`. -/
def IsSeparatedPlaneSet (L : Set (ℝ × ℝ)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ L, ∀ q ∈ L, p ≠ q →
    δ ≤ Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

theorem isSeparatedPlaneSet_def (L : Set (ℝ × ℝ)) :
    IsSeparatedPlaneSet L =
      (∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ L, ∀ q ∈ L, p ≠ q →
        δ ≤ Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) := by rfl

@[simp, grind =]
theorem isSeparatedPlaneSet_iff {L : Set (ℝ × ℝ)} :
    IsSeparatedPlaneSet L ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ L, ∀ q ∈ L, p ≠ q →
        δ ≤ Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by rfl

/-- Any subset of a separated plane set in `ℝ × ℝ` is separated. -/
theorem IsSeparatedPlaneSet.mono {L₁ L₂ : Set (ℝ × ℝ)} (hsub : L₁ ⊆ L₂)
    (hL₂ : IsSeparatedPlaneSet L₂) : IsSeparatedPlaneSet L₁ := by
  obtain ⟨δ, hδ, hdist⟩ := hL₂
  exact ⟨δ, hδ, fun p hp q hq hpq ↦ hdist p (hsub hp) q (hsub hq) hpq⟩

private def planeToEuclidean (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]

private lemma planeToEuclidean_injective : Function.Injective planeToEuclidean := by
  intro p q hpq
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hpq
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hpq
  simp only [planeToEuclidean, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  exact Prod.ext h0 h1

private lemma dist_planeToEuclidean (p q : ℝ × ℝ) :
    dist (planeToEuclidean p) (planeToEuclidean q) =
      Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [planeToEuclidean, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.dist_eq, sq_abs]

/-- `IsSeparatedPlaneSet L` is equivalent to `IsSeparatedSet` of the image of `L` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isSeparatedPlaneSet_iff_isSeparatedSet (L : Set (ℝ × ℝ)) :
    IsSeparatedPlaneSet L ↔
      IsSeparatedSet (Set.image (fun p : ℝ × ℝ ↦
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]) L) := by
  change IsSeparatedPlaneSet L ↔ IsSeparatedSet (planeToEuclidean '' L)
  constructor
  · rintro ⟨δ, hδ, hdist⟩
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [dist_planeToEuclidean]
    exact hdist p hp q hq (fun heq ↦ hpq (by rw [heq]))
  · rintro ⟨δ, hδ, hdist⟩
    refine ⟨δ, hδ, fun p hp q hq hpq ↦ ?_⟩
    rw [← dist_planeToEuclidean]
    exact hdist _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ (fun heq ↦ hpq (planeToEuclidean_injective heq))

/-- Positive separated-set witness: the integer lattice `ℤ × ℤ ⊂ ℝ × ℝ` is separated. -/
theorem isSeparatedPlaneSet_intLattice :
    IsSeparatedPlaneSet {p : ℝ × ℝ | ∃ m n : ℤ, p = ((m : ℝ), (n : ℝ))} := by
  refine ⟨1, one_pos, ?_⟩
  rintro _ ⟨m₁, n₁, rfl⟩ _ ⟨m₂, n₂, rfl⟩ hne
  have hmn : m₁ ≠ m₂ ∨ n₁ ≠ n₂ := by
    by_contra h
    push Not at h
    exact hne (by rw [h.1, h.2])
  have hsq : (1 : ℝ) ≤ ((m₁ : ℝ) - m₂) ^ 2 + ((n₁ : ℝ) - n₂) ^ 2 := by
    rcases hmn with hm | hn
    · have h1 : (1 : ℝ) ≤ |(m₁ : ℝ) - m₂| := by
        have hsub : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
        have hge : (1 : ℤ) ≤ |m₁ - m₂| := Int.one_le_abs hsub
        exact_mod_cast hge
      have hsq1 : (1 : ℝ) ≤ ((m₁ : ℝ) - m₂) ^ 2 := by
        calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
          _ ≤ |(m₁ : ℝ) - m₂| ^ 2 := by gcongr
          _ = ((m₁ : ℝ) - m₂) ^ 2 := sq_abs _
      linarith [sq_nonneg ((n₁ : ℝ) - n₂)]
    · have h1 : (1 : ℝ) ≤ |(n₁ : ℝ) - n₂| := by
        have hsub : n₁ - n₂ ≠ 0 := sub_ne_zero.mpr hn
        have hge : (1 : ℤ) ≤ |n₁ - n₂| := Int.one_le_abs hsub
        exact_mod_cast hge
      have hsq1 : (1 : ℝ) ≤ ((n₁ : ℝ) - n₂) ^ 2 := by
        calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
          _ ≤ |(n₁ : ℝ) - n₂| ^ 2 := by gcongr
          _ = ((n₁ : ℝ) - n₂) ^ 2 := sq_abs _
      linarith [sq_nonneg ((m₁ : ℝ) - m₂)]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (((m₁ : ℝ) - m₂) ^ 2 + ((n₁ : ℝ) - n₂) ^ 2) := Real.sqrt_le_sqrt hsq

/-- Negative separated-set witness: `{(0, 0)} ∪ {(0, 1 / (n + 1)) : n ∈ ℕ}` is not separated. -/
theorem not_isSeparatedPlaneSet_harmonicOrigin :
    ¬ IsSeparatedPlaneSet
      ({((0 : ℝ), (0 : ℝ))} ∪ Set.range (fun n : ℕ ↦ ((0 : ℝ), 1 / ((n : ℝ) + 1)))) := by
  rintro ⟨δ, hδ, hdist⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hmem0 : ((0 : ℝ), (0 : ℝ)) ∈
      ({((0 : ℝ), (0 : ℝ))} ∪ Set.range (fun n : ℕ ↦ ((0 : ℝ), 1 / ((n : ℝ) + 1)))) :=
    Set.mem_union_left _ (Set.mem_singleton _)
  have hmemn : ((0 : ℝ), 1 / ((n : ℝ) + 1)) ∈
      ({((0 : ℝ), (0 : ℝ))} ∪ Set.range (fun n : ℕ ↦ ((0 : ℝ), 1 / ((n : ℝ) + 1)))) :=
    Set.mem_union_right _ ⟨n, rfl⟩
  have hne : ((0 : ℝ), (0 : ℝ)) ≠ ((0 : ℝ), 1 / ((n : ℝ) + 1)) := by
    intro h
    have h2 := congrArg Prod.snd h
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hle := hdist _ hmem0 _ hmemn hne
  have hsqrt : Real.sqrt (((0 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 1 / ((n : ℝ) + 1)) ^ 2) =
      1 / ((n : ℝ) + 1) := by
    rw [sub_zero, zero_sub, zero_pow two_ne_zero, zero_add, neg_sq,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hle
  linarith

/-- A set `Λ ⊆ ℝ^d` is a uniqueness set for a class `Q ⊆ C(ℝ^d, ℂ)` if every `f, h ∈ Q`
agreeing on `Λ` are equal everywhere. -/
def IsUniquenessSet {d : ℕ} (Q : Set C(EuclideanSpace ℝ (Fin d), ℂ))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ f ∈ Q, ∀ h ∈ Q, (∀ x ∈ Λ, f x = h x) → f = h

theorem isUniquenessSet_def {d : ℕ} (Q : Set C(EuclideanSpace ℝ (Fin d), ℂ))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniquenessSet Q Λ = (∀ f ∈ Q, ∀ h ∈ Q, (∀ x ∈ Λ, f x = h x) → f = h) := by rfl

@[simp, grind =]
theorem isUniquenessSet_iff {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsUniquenessSet Q Λ ↔ ∀ f ∈ Q, ∀ h ∈ Q, (∀ x ∈ Λ, f x = h x) → f = h := by rfl

/-- Enlarging a uniqueness set preserves the uniqueness property. -/
theorem IsUniquenessSet.mono {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : Λ₁ ⊆ Λ₂)
    (hΛ₁ : IsUniquenessSet Q Λ₁) : IsUniquenessSet Q Λ₂ :=
  fun f hf h hh heq ↦ hΛ₁ f hf h hh fun x hx ↦ heq x (hsub hx)

/-- Shrinking the function class `Q` preserves the uniqueness property. -/
theorem IsUniquenessSet.antitone_class {d : ℕ} {Q₁ Q₂ : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hsub : Q₁ ⊆ Q₂)
    (hQ₂ : IsUniquenessSet Q₂ Λ) : IsUniquenessSet Q₁ Λ :=
  fun f hf h hh heq ↦ hQ₂ f (hsub hf) h (hsub hh) heq

/-- A set `Λ ⊆ ℝ^d` is exact in `Q` if it is a uniqueness set for `Q` and ceases to be a
uniqueness set upon removing any single point `x ∈ Λ`. -/
def IsExactSet {d : ℕ} (Q : Set C(EuclideanSpace ℝ (Fin d), ℂ))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsUniquenessSet Q Λ ∧ ∀ x ∈ Λ, ¬ IsUniquenessSet Q (Λ \ {x})

theorem isExactSet_def {d : ℕ} (Q : Set C(EuclideanSpace ℝ (Fin d), ℂ))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExactSet Q Λ = (IsUniquenessSet Q Λ ∧ ∀ x ∈ Λ, ¬ IsUniquenessSet Q (Λ \ {x})) := by rfl

@[simp, grind =]
theorem isExactSet_iff {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExactSet Q Λ ↔ IsUniquenessSet Q Λ ∧ ∀ x ∈ Λ, ¬ IsUniquenessSet Q (Λ \ {x}) := by rfl

/-- Every exact set is a uniqueness set. -/
theorem IsExactSet.isUniquenessSet {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsExactSet Q Λ) : IsUniquenessSet Q Λ :=
  hΛ.1

/-- A set `Λ ⊆ ℝ^d` has excess `N : ℕ` in `Q` if removing some `N`-element subset `S ⊆ Λ`
leaves an exact set `Λ \ S`. -/
def HasExcess {d : ℕ} (Q : Set C(EuclideanSpace ℝ (Fin d), ℂ))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) : Prop :=
  ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
    (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ ∧ S.card = N ∧
      IsExactSet Q (Λ \ (S : Set (EuclideanSpace ℝ (Fin d))))

theorem hasExcess_def {d : ℕ} (Q : Set C(EuclideanSpace ℝ (Fin d), ℂ))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    HasExcess Q Λ N =
      (∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ ∧ S.card = N ∧
          IsExactSet Q (Λ \ (S : Set (EuclideanSpace ℝ (Fin d))))) := by rfl

@[simp, grind =]
theorem hasExcess_iff {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ} :
    HasExcess Q Λ N ↔
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ ∧ S.card = N ∧
          IsExactSet Q (Λ \ (S : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

/-- A set has excess `0` in `Q` iff it is exact in `Q`. -/
theorem hasExcess_zero_iff {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    HasExcess Q Λ 0 ↔ IsExactSet Q Λ := by
  constructor
  · rintro ⟨S, _, hcard, hexact⟩
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    simpa only [Finset.coe_empty, Set.sdiff_empty] using hexact
  · intro hexact
    exact ⟨∅, by simp, Finset.card_empty, by simpa using hexact⟩

/-- Any set with finite excess `N` in `Q` is a uniqueness set for `Q`. -/
theorem HasExcess.isUniquenessSet {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ} (h : HasExcess Q Λ N) :
    IsUniquenessSet Q Λ := by
  obtain ⟨S, _, _, hexact⟩ := h
  exact hexact.isUniquenessSet.mono Set.sdiff_subset

/-- If `Λ` is exact in `Q` and has excess `N`, then `N = 0`. -/
theorem HasExcess.eq_zero_of_isExactSet {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ} (hΛ : IsExactSet Q Λ)
    (hN : HasExcess Q Λ N) : N = 0 := by
  obtain ⟨S, hsub, hcard, hexact⟩ := hN
  by_contra hne
  obtain ⟨x, hxS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne |> fun h ↦ hcard.symm ▸ h)
  have hxΛ : x ∈ Λ := hsub hxS
  have hdiff_sub : Λ \ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ \ {x} := by
    intro y ⟨hyΛ, hyS⟩
    refine ⟨hyΛ, fun hyx ↦ hyS ?_⟩
    rw [Set.mem_singleton_iff.mp hyx]
    exact hxS
  exact hΛ.2 x hxΛ (hexact.isUniquenessSet.mono hdiff_sub)

/-- A set `Λ ⊆ ℝ^d` has deficiency `N : WithTop ℕ` in `Q` if either `N = (n : ℕ)` and
adjoining some `n` new points `S` yields an exact set `Λ ∪ S`, or `N = ⊤` and no finite
adjunction makes `Λ ∪ S` exact. -/
def HasDeficiency {d : ℕ} (Q : Set C(EuclideanSpace ℝ (Fin d), ℂ))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (N : WithTop ℕ) : Prop :=
  match N with
  | (n : ℕ) =>
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        Disjoint (S : Set (EuclideanSpace ℝ (Fin d))) Λ ∧
          S.card = n ∧ IsExactSet Q (Λ ∪ (S : Set (EuclideanSpace ℝ (Fin d))))
  | ⊤ =>
      ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        ¬ IsExactSet Q (Λ ∪ (S : Set (EuclideanSpace ℝ (Fin d))))

theorem hasDeficiency_def {d : ℕ} (Q : Set C(EuclideanSpace ℝ (Fin d), ℂ))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (N : WithTop ℕ) :
    HasDeficiency Q Λ N =
      match N with
      | (n : ℕ) =>
          ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint (S : Set (EuclideanSpace ℝ (Fin d))) Λ ∧
              S.card = n ∧ IsExactSet Q (Λ ∪ (S : Set (EuclideanSpace ℝ (Fin d))))
      | ⊤ =>
          ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
            ¬ IsExactSet Q (Λ ∪ (S : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

@[simp, grind =]
theorem hasDeficiency_coe {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ} :
    HasDeficiency Q Λ (n : WithTop ℕ) ↔
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        Disjoint (S : Set (EuclideanSpace ℝ (Fin d))) Λ ∧
          S.card = n ∧ IsExactSet Q (Λ ∪ (S : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

@[simp, grind =]
theorem hasDeficiency_top {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    HasDeficiency Q Λ ⊤ ↔
      ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        ¬ IsExactSet Q (Λ ∪ (S : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

/-- A set has deficiency `0` in `Q` iff it is exact in `Q`. -/
theorem hasDeficiency_zero_iff {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    HasDeficiency Q Λ 0 ↔ IsExactSet Q Λ := by
  change HasDeficiency Q Λ ((0 : ℕ) : WithTop ℕ) ↔ IsExactSet Q Λ
  rw [hasDeficiency_coe]
  constructor
  · rintro ⟨S, _, hcard, hexact⟩
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    simpa only [Finset.coe_empty, Set.union_empty] using hexact
  · intro hexact
    exact ⟨∅, by simp, Finset.card_empty, by simpa using hexact⟩

/-- A set with positive finite deficiency `n > 0` in `Q` cannot be a uniqueness set for `Q`. -/
theorem HasDeficiency.not_isUniquenessSet_of_pos {d : ℕ}
    {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)} {Λ : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (hn : 0 < n) (hdef : HasDeficiency Q Λ (n : WithTop ℕ)) : ¬ IsUniquenessSet Q Λ := by
  rw [hasDeficiency_coe] at hdef
  obtain ⟨S, hdisj, hcard, hexact⟩ := hdef
  obtain ⟨x, hxS⟩ := Finset.card_pos.mp (hcard.symm ▸ hn)
  have hxΛ : x ∉ Λ := Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr hxS)
  have hsub : Λ ⊆ (Λ ∪ (S : Set (EuclideanSpace ℝ (Fin d)))) \ {x} := fun y hy ↦
    ⟨Set.mem_union_left _ hy, fun hyx ↦ hxΛ (Set.mem_singleton_iff.mp hyx ▸ hy)⟩
  intro huniq
  exact hexact.2 x (Set.mem_union_right _ hxS) (huniq.mono hsub)

/-- If `Λ` is exact in `Q` and has deficiency `N`, then `N = 0`. -/
theorem HasDeficiency.eq_zero_of_isExactSet {d : ℕ} {Q : Set C(EuclideanSpace ℝ (Fin d), ℂ)}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {N : WithTop ℕ} (hΛ : IsExactSet Q Λ)
    (hN : HasDeficiency Q Λ N) : N = 0 := by
  cases N with
  | top =>
      rw [hasDeficiency_top] at hN
      exact False.elim (hN ∅ (by simpa using hΛ))
  | coe n =>
      by_cases hn : n = 0
      · subst hn; rfl
      · exact False.elim
          (HasDeficiency.not_isUniquenessSet_of_pos (Nat.pos_of_ne_zero hn) hN hΛ.isUniquenessSet)

/-- Witness for `IsExactSet`, `HasExcess`, and `HasDeficiency` on the class of constant
continuous functions `ℂ → C(EuclideanSpace ℝ (Fin 1), ℂ)`: `{0}` is exact, `{0, e₁}` has excess `1`,
and `∅` has deficiency `1`. -/
theorem constClass_exact_excess_deficiency_witness :
    let Q : Set C(EuclideanSpace ℝ (Fin 1), ℂ) :=
      Set.range (ContinuousMap.const (EuclideanSpace ℝ (Fin 1)))
    let e₁ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
    IsExactSet Q {(0 : EuclideanSpace ℝ (Fin 1))} ∧
      HasExcess Q ({0, e₁} : Set (EuclideanSpace ℝ (Fin 1))) 1 ∧
      HasDeficiency Q (∅ : Set (EuclideanSpace ℝ (Fin 1))) 1 := by
  intro Q e₁
  have hexact0 : IsExactSet Q {(0 : EuclideanSpace ℝ (Fin 1))} := by
    refine ⟨?_, fun x hx huniq ↦ ?_⟩
    · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ heq
      have h0 := heq 0 (Set.mem_singleton 0)
      simpa only [ContinuousMap.const_apply] using congrArg (ContinuousMap.const _) h0
    · rw [Set.mem_singleton_iff.mp hx, Set.sdiff_self] at huniq
      have hconst := huniq (ContinuousMap.const _ 0) ⟨0, rfl⟩ (ContinuousMap.const _ 1) ⟨1, rfl⟩
        fun y hy ↦ False.elim hy
      have h01 := congrArg (fun f : C(EuclideanSpace ℝ (Fin 1), ℂ) ↦ f 0) hconst
      simp only [ContinuousMap.const_apply, zero_ne_one] at h01
  have he1_ne : e₁ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp [e₁] at h0
  refine ⟨hexact0, ⟨{e₁}, ?_, Finset.card_singleton e₁, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    simp [hx]
  · have hdiff : ({0, e₁} : Set (EuclideanSpace ℝ (Fin 1))) \ ({e₁} : Finset _) = {0} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_singleton]
      exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_right hne, fun hx ↦ ⟨Or.inl hx, hx ▸ he1_ne.symm⟩⟩
    rw [hdiff]
    exact hexact0
  · change HasDeficiency Q ∅ ((1 : ℕ) : WithTop ℕ)
    rw [hasDeficiency_coe]
    refine ⟨{0}, by simp, Finset.card_singleton 0, ?_⟩
    simpa only [Set.empty_union, Finset.coe_singleton] using hexact0

end Papers.arxiv_2111_02227

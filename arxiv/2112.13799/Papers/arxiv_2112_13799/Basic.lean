module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Majorant
public import PaperLib.Analysis.HarmonicIdempotentConcentration.TaylorIdempotent
public import Mathlib.Basic.Real.ConjExponents

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Basic.ENNReal.Holder
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Core Definitions and Power-Sign Duality Maps

Foundational definitions, predicates, and power-sign duality maps for John J. F. Fournier and
Dean Vrecko, *"Minimal Fourier majorants in $L^p$"* (`arXiv:2112.13799`, 2021-12-24), on
`AddCircle T` (`0 < T`) with Haar probability measure `haarAddCircle`.

## Main declarations

* `specialExponent`, `holderConjugate_specialExponent`, `ennreal_holderConjugate_ofReal`:
  special exponents $p = 2j/(2j-1)$ and their Hölder conjugates $p' = 2j$.
* `HasNonnegFourierCoeff`, `IsExactMajorant`, `IsTrigPoly`, `IsMinimalMajorant`: Fourier
  nonnegativity, exact majorants, trigonometric polynomials, and minimal-$L^p$-norm majorants.
* `powSign`, `LpPowDual`, `conjPowFactor`, `IsPConjugate`: power-sign duality maps
  $|F|^{p-1}\mathrm{sgn}(F)$, factored conjugate $(\overline{G})^{j-1} G^j$, and $p$-conjugates.

## Source correspondence

* Section 1 (L151–162, L414–462,  L541–578)
* Section 2 (, L1330–1350)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

/-! ### 1. Special Exponents and Fourier Majorant Predicates -/

section BasicDefs

/-- The special exponent $p = \frac{2j}{2j - 1}$ associated with an integer $j > 1$. -/
noncomputable def specialExponent (j : ℕ) : ℝ :=
  (2 * (j : ℝ)) / (2 * (j : ℝ) - 1)

theorem specialExponent_def (j : ℕ) :
    specialExponent j = (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) :=
  rfl

/-- For `1 < j`, `specialExponent j` and `2 * j` are Hölder conjugate. -/
theorem holderConjugate_specialExponent {j : ℕ} (hj : 1 < j) :
    Real.HolderConjugate (specialExponent j) (2 * (j : ℝ)) := by
  have hj_pos : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hden : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  have hp_pos : 0 < specialExponent j := by rw [specialExponent_def]; positivity
  refine ⟨?_, hp_pos, by positivity⟩
  rw [specialExponent_def, inv_one]
  field_simp
  ring

theorem one_lt_specialExponent {j : ℕ} (hj : 1 < j) : 1 < specialExponent j :=
  (holderConjugate_specialExponent hj).lt

theorem specialExponent_lt_two {j : ℕ} (hj : 1 < j) : specialExponent j < 2 := by
  have hj_pos : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rw [specialExponent_def, div_lt_iff₀ (by linarith)]
  linarith

/-- Helper casting `Real.HolderConjugate p q` to `ENNReal.HolderConjugate`. -/
theorem ennreal_holderConjugate_ofReal {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
  ⟨by simpa using hpq.inv_add_inv_ennreal⟩

/-- A function on `AddCircle T` has nonnegative Fourier coefficients if every coefficient is real
and nonnegative. -/
def HasNonnegFourierCoeff {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℂ) : Prop :=
  ∀ n : ℤ, (fourierCoeff f n).im = 0 ∧ 0 ≤ (fourierCoeff f n).re

@[simp, grind =]
theorem hasNonnegFourierCoeff_iff {T : ℝ} [Fact (0 < T)] (f : AddCircle T → ℂ) :
    HasNonnegFourierCoeff f ↔
      ∀ n : ℤ, (fourierCoeff f n).im = 0 ∧ 0 ≤ (fourierCoeff f n).re :=
  Iff.rfl

theorem hasNonnegFourierCoeff_congr_ae {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℂ}
    (h : f =ᵐ[AddCircle.haarAddCircle] g) :
    HasNonnegFourierCoeff f ↔ HasNonnegFourierCoeff g := by
  simp only [hasNonnegFourierCoeff_iff]
  refine forall_congr' fun n ↦ ?_
  rw [fourierCoeff_congr_ae h]

theorem isFourierMajorant_self_iff_hasNonnegFourierCoeff {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → ℂ) :
    AddCircle.IsFourierMajorant f f ↔
      Integrable f AddCircle.haarAddCircle ∧ HasNonnegFourierCoeff f :=
  AddCircle.isFourierMajorant_self_iff f

/-- Pointwise complex conjugation preserves `HasNonnegFourierCoeff` for integrable functions. -/
theorem HasNonnegFourierCoeff.conj {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) (h : HasNonnegFourierCoeff f) :
    HasNonnegFourierCoeff (fun x ↦ starRingEnd ℂ (f x)) := by
  have hm := (isFourierMajorant_self_iff_hasNonnegFourierCoeff f).mpr ⟨hf, h⟩
  exact ((isFourierMajorant_self_iff_hasNonnegFourierCoeff _).mp hm.conj).2

/-- Multiplication in $L^2$ preserves `HasNonnegFourierCoeff`. -/
theorem HasNonnegFourierCoeff.mul_of_memLp_two {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) (hg : MemLp g 2 AddCircle.haarAddCircle)
    (hf_nn : HasNonnegFourierCoeff f) (hg_nn : HasNonnegFourierCoeff g) :
    HasNonnegFourierCoeff (f * g) := by
  have hmf := (isFourierMajorant_self_iff_hasNonnegFourierCoeff f).mpr
    ⟨hf.integrable one_le_two, hf_nn⟩
  have hmg := (isFourierMajorant_self_iff_hasNonnegFourierCoeff g).mpr
    ⟨hg.integrable one_le_two, hg_nn⟩
  exact ((isFourierMajorant_self_iff_hasNonnegFourierCoeff _).mp
    (hmf.mul_of_memLp_two hf hf hg hg hmg)).2

/-- `F` is an *exact majorant* of `f` (`\hat F(n) = |\hat f(n)|` for all `n`). -/
def IsExactMajorant {T : ℝ} [Fact (0 < T)] (f F : AddCircle T → ℂ) : Prop :=
  Integrable f AddCircle.haarAddCircle ∧ Integrable F AddCircle.haarAddCircle ∧
    ∀ n : ℤ, fourierCoeff F n = ((‖fourierCoeff f n‖ : ℝ) : ℂ)

@[simp, grind =]
theorem isExactMajorant_iff {T : ℝ} [Fact (0 < T)] (f F : AddCircle T → ℂ) :
    IsExactMajorant f F ↔
      Integrable f AddCircle.haarAddCircle ∧ Integrable F AddCircle.haarAddCircle ∧
        ∀ n : ℤ, fourierCoeff F n = ((‖fourierCoeff f n‖ : ℝ) : ℂ) :=
  Iff.rfl

theorem IsExactMajorant.isFourierMajorant {T : ℝ} [Fact (0 < T)] {f F : AddCircle T → ℂ}
    (h : IsExactMajorant f F) : AddCircle.IsFourierMajorant f F := by
  refine ⟨h.1, h.2.1, fun n ↦ ?_⟩
  rw [h.2.2 n, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, le_rfl⟩

theorem IsExactMajorant.hasNonnegFourierCoeff {T : ℝ} [Fact (0 < T)] {f F : AddCircle T → ℂ}
    (h : IsExactMajorant f F) : HasNonnegFourierCoeff F := by
  intro n
  rw [h.2.2 n, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, norm_nonneg _⟩

/-- A trigonometric polynomial on `AddCircle T` is a finite linear combination of `fourier n`. -/
def IsTrigPoly {T : ℝ} (f : AddCircle T → ℂ) : Prop :=
  ∃ (S : Finset ℤ) (c : ℤ → ℂ), f = AddCircle.trigExpSum S c

@[simp, grind =]
theorem isTrigPoly_iff {T : ℝ} (f : AddCircle T → ℂ) :
    IsTrigPoly f ↔ ∃ (S : Finset ℤ) (c : ℤ → ℂ), f = AddCircle.trigExpSum S c :=
  Iff.rfl

theorem isTrigPoly_trigExpSum {T : ℝ} (S : Finset ℤ) (c : ℤ → ℂ) :
    IsTrigPoly (AddCircle.trigExpSum (T := T) S c) :=
  ⟨S, c, rfl⟩

theorem IsTrigPoly.continuous {T : ℝ} {f : AddCircle T → ℂ} (hf : IsTrigPoly f) :
    Continuous f := by
  rcases hf with ⟨S, c, rfl⟩
  exact AddCircle.continuous_trigExpSum S c

theorem IsTrigPoly.integrable {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ} (hf : IsTrigPoly f) :
    Integrable f AddCircle.haarAddCircle := by
  rcases hf with ⟨S, c, rfl⟩
  exact AddCircle.integrable_trigExpSum S c

theorem IsTrigPoly.memLp {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ} (hf : IsTrigPoly f)
    (q : ℝ≥0∞) : MemLp f q AddCircle.haarAddCircle := by
  rcases hf with ⟨S, c, rfl⟩
  exact AddCircle.memLp_trigExpSum S c q

theorem IsTrigPoly.finite_support_fourierCoeff {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : IsTrigPoly f) : (Function.support (fourierCoeff f)).Finite := by
  rcases hf with ⟨S, c, rfl⟩
  refine Set.Finite.subset S.finite_toSet fun n hn ↦ ?_
  rw [Function.mem_support, AddCircle.fourierCoeff_trigExpSum] at hn
  exact (ite_ne_right_iff.mp hn).1

/-- `F` is a minimal Fourier majorant of `f` in $L^p$ (`1 ≤ p < \infty` typically) if `F` is in
`L^p`, majorizes `f`, and minimizes `eLpNorm · (ENNReal.ofReal p)` among all `L^p` majorants
of `f`. -/
def IsMinimalMajorant {T : ℝ} [Fact (0 < T)] (p : ℝ) (f F : AddCircle T → ℂ) : Prop :=
  AddCircle.IsFourierMajorant f F ∧ MemLp F (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
    ∀ E : AddCircle T → ℂ, AddCircle.IsFourierMajorant f E →
      MemLp E (ENNReal.ofReal p) AddCircle.haarAddCircle →
      eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle

@[simp, grind =]
theorem isMinimalMajorant_iff {T : ℝ} [Fact (0 < T)] (p : ℝ) (f F : AddCircle T → ℂ) :
    IsMinimalMajorant p f F ↔
      AddCircle.IsFourierMajorant f F ∧ MemLp F (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
        ∀ E : AddCircle T → ℂ, AddCircle.IsFourierMajorant f E →
          MemLp E (ENNReal.ofReal p) AddCircle.haarAddCircle →
          eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
            eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle :=
  Iff.rfl

theorem IsMinimalMajorant.congr_ae {T : ℝ} [Fact (0 < T)] {p : ℝ} {f F F' : AddCircle T → ℂ}
    (hF : IsMinimalMajorant p f F) (hae : F =ᵐ[AddCircle.haarAddCircle] F') :
    IsMinimalMajorant p f F' := by
  refine ⟨?_, hF.2.1.ae_eq hae, fun E hE hmE ↦ ?_⟩
  · refine ⟨hF.1.integrable_left, hF.1.integrable_right.congr hae, fun n ↦ ?_⟩
    rw [← fourierCoeff_congr_ae hae]
    exact ⟨hF.1.im_fourierCoeff_eq_zero n, hF.1.norm_fourierCoeff_le_re n⟩
  · rw [← eLpNorm_congr_ae hae]
    exact hF.2.2 E hE hmE

end BasicDefs

/-! ### 2. Power-Sign Duality Maps and Factored Conjugates -/

section PowerSign

/-- Complex power-sign map $|z|^{\alpha} \mathrm{sgn}(z)$ sending $0 \mapsto 0$ and nonzero
$z \mapsto \|z\|^{\alpha - 1} z$. -/
noncomputable def powSign (α : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ((‖z‖ ^ (α - 1) : ℝ) : ℂ) * z

@[simp]
theorem powSign_zero (α : ℝ) : powSign α 0 = 0 := by
  simp [powSign]

theorem powSign_of_ne_zero {α : ℝ} {z : ℂ} (hz : z ≠ 0) :
    powSign α z = ((‖z‖ ^ (α - 1) : ℝ) : ℂ) * z := by
  simp [powSign, hz]

@[simp]
theorem powSign_one (z : ℂ) : powSign 1 z = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [powSign_of_ne_zero hz, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul]

theorem norm_powSign {α : ℝ} (hα : 0 < α) (z : ℂ) : ‖powSign α z‖ = ‖z‖ ^ α := by
  by_cases hz : z = 0
  · subst hz; simp [Real.zero_rpow hα.ne']
  · rw [powSign_of_ne_zero hz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
      ← Real.rpow_add_one (norm_pos_iff.mpr hz).ne']
    ring_nf

theorem norm_powSign_le {α : ℝ} (hα : 0 ≤ α) (z : ℂ) : ‖powSign α z‖ ≤ ‖z‖ ^ α := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · by_cases hz : z = 0
    · subst hz; simp
    · rw [powSign_of_ne_zero hz, zero_sub, Real.rpow_neg_one, Real.rpow_zero, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  · exact (norm_powSign hpos z).le

theorem powSign_conj (α : ℝ) (z : ℂ) :
    powSign α (starRingEnd ℂ z) = starRingEnd ℂ (powSign α z) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hzc : starRingEnd ℂ z ≠ 0 := by simpa using hz
    rw [powSign_of_ne_zero hzc, powSign_of_ne_zero hz, map_mul, Complex.conj_ofReal,
      RCLike.norm_conj]

theorem powSign_neg (α : ℝ) (z : ℂ) : powSign α (-z) = -powSign α z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hzn : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [powSign_of_ne_zero hzn, powSign_of_ne_zero hz, norm_neg, mul_neg]

theorem powSign_smul_pos {α c : ℝ} (hc : 0 < c) (z : ℂ) :
    powSign α ((c : ℂ) * z) = ((c ^ α : ℝ) : ℂ) * powSign α z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hcz : (c : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hz
    rw [powSign_of_ne_zero hcz, powSign_of_ne_zero hz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg z), Complex.ofReal_mul]
    have hmul : ((c ^ (α - 1) : ℝ) : ℂ) * (c : ℂ) = ((c ^ α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add_one hc.ne']
      ring_nf
    calc
      ((c ^ (α - 1) : ℝ) : ℂ) * ((‖z‖ ^ (α - 1) : ℝ) : ℂ) * ((c : ℂ) * z) =
          (((c ^ (α - 1) : ℝ) : ℂ) * (c : ℂ)) * (((‖z‖ ^ (α - 1) : ℝ) : ℂ) * z) := by ring
      _ = ((c ^ α : ℝ) : ℂ) * (((‖z‖ ^ (α - 1) : ℝ) : ℂ) * z) := by rw [hmul]

theorem powSign_smul_complex {α : ℝ} (c z : ℂ) :
    powSign α (c * z) = ((‖c‖ ^ (α - 1) : ℝ) : ℂ) * c * powSign α z := by
  by_cases hc : c = 0
  · subst hc; simp [powSign]
  by_cases hz : z = 0
  · subst hz; simp
  have hcz : c * z ≠ 0 := mul_ne_zero hc hz
  rw [powSign_of_ne_zero hcz, powSign_of_ne_zero hz, norm_mul,
    Real.mul_rpow (norm_nonneg c) (norm_nonneg z), Complex.ofReal_mul]
  ring

theorem powSign_powSign {α β : ℝ} (hα : 0 < α) (hαβ : α * β = 1) (z : ℂ) :
    powSign β (powSign α z) = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnz : powSign α z ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_powSign hα z]
      exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) α).ne'
    rw [powSign_of_ne_zero hnz, norm_powSign hα z, powSign_of_ne_zero hz]
    have hnorm : (‖z‖ ^ α) ^ (β - 1) * ‖z‖ ^ (α - 1) = 1 := by
      rw [← Real.rpow_mul (norm_nonneg z), ← Real.rpow_add (norm_pos_iff.mpr hz)]
      have hexp : α * (β - 1) + (α - 1) = 0 := by linarith
      rw [hexp, Real.rpow_zero]
    rw [← mul_assoc, ← Complex.ofReal_mul, hnorm, Complex.ofReal_one, one_mul]

theorem powSign_mul_conj_self {α : ℝ} (hα : 0 < α + 1) (z : ℂ) :
    powSign α z * starRingEnd ℂ z = ((‖z‖ ^ (α + 1) : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · subst hz; simp [Real.zero_rpow hα.ne']
  · rw [powSign_of_ne_zero hz, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Real.rpow_natCast ‖z‖ 2,
      ← Real.rpow_add (norm_pos_iff.mpr hz)]
    ring_nf

theorem powSign_eq_iff {α : ℝ} (hα : 0 < α) {w z : ℂ} :
    powSign α w = z ↔ w = powSign α⁻¹ z := by
  have hαi : 0 < α⁻¹ := inv_pos.mpr hα
  constructor
  · rintro rfl
    exact (powSign_powSign hα (mul_inv_cancel₀ hα.ne') w).symm
  · rintro rfl
    exact powSign_powSign hαi (inv_mul_cancel₀ hα.ne') z

/-- The $L^p$ dual partner map $x \mapsto |f(x)|^{p - 1} \mathrm{sgn}(f(x))$. -/
noncomputable def LpPowDual {T : ℝ} (p : ℝ) (f : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  powSign (p - 1) (f x)

theorem LpPowDual_def {T : ℝ} (p : ℝ) (f : AddCircle T → ℂ) :
    LpPowDual p f = fun x ↦ powSign (p - 1) (f x) :=
  rfl

@[simp, grind =]
theorem LpPowDual_apply {T : ℝ} (p : ℝ) (f : AddCircle T → ℂ) (x : AddCircle T) :
    LpPowDual p f x = powSign (p - 1) (f x) :=
  rfl

theorem LpPowDual_congr_ae {T : ℝ} [Fact (0 < T)] {p : ℝ} {f g : AddCircle T → ℂ}
    (h : f =ᵐ[AddCircle.haarAddCircle] g) :
    LpPowDual p f =ᵐ[AddCircle.haarAddCircle] LpPowDual p g :=
  h.mono fun _ hx ↦ by simp [LpPowDual_apply, hx]

theorem aestronglyMeasurable_LpPowDual {T : ℝ} [Fact (0 < T)] {p : ℝ} {f : AddCircle T → ℂ}
    (hf : AEStronglyMeasurable f AddCircle.haarAddCircle) :
    AEStronglyMeasurable (LpPowDual p f) AddCircle.haarAddCircle := by
  have h1 : Measurable (fun z : ℂ ↦ powSign (p - 1) z) := by
    refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
    exact (Complex.continuous_ofReal.measurable.comp
      ((continuous_norm.measurable).pow_const _)).mul measurable_id
  exact h1.comp_aemeasurable hf.aemeasurable |>.aestronglyMeasurable

theorem memLp_LpPowDual {T : ℝ} [Fact (0 < T)] {p q : ℝ} (hpq : Real.HolderConjugate p q)
    {f : AddCircle T → ℂ} (hf : MemLp f (ENNReal.ofReal p) AddCircle.haarAddCircle) :
    MemLp (LpPowDual p f) (ENNReal.ofReal q) AddCircle.haarAddCircle := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hpq.lt
  have hq0 : 0 < q := hpq.symm.pos
  have hmeas : AEStronglyMeasurable (LpPowDual p f) AddCircle.haarAddCircle :=
    aestronglyMeasurable_LpPowDual hf.aestronglyMeasurable
  have hmul_exp : (p - 1) * q = p := by
    have hinv := hpq.inv_add_inv_eq_one
    field_simp [hpq.pos.ne', hq0.ne'] at hinv
    linarith
  have heq : (fun x ↦ ‖LpPowDual p f x‖ ^ q) = fun x ↦ ‖f x‖ ^ p := by
    ext x
    rw [LpPowDual_apply, norm_powSign hp1, ← Real.rpow_mul (norm_nonneg _), hmul_exp]
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hq0.le]
  have hf_lt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hpq.pos.le] at hf_lt
  refine lt_of_le_of_lt (le_of_eq ?_) hf_lt
  congr 1 with x
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.pos.le]
  exact congrArg ENNReal.ofReal (congrFun heq x)

theorem eLpNorm_LpPowDual {T : ℝ} [Fact (0 < T)] {p q : ℝ} (hpq : Real.HolderConjugate p q)
    {f : AddCircle T → ℂ} (hf : MemLp f (ENNReal.ofReal p) AddCircle.haarAddCircle) :
    eLpNorm (LpPowDual p f) (ENNReal.ofReal q) AddCircle.haarAddCircle =
      eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle ^ (p / q) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hpq.lt
  have hq0 : 0 < q := hpq.symm.pos
  have hp0 : 0 < p := hpq.pos
  have hmul_exp : (p - 1) * q = p := by
    have hinv := hpq.inv_add_inv_eq_one
    field_simp [hp0.ne', hq0.ne'] at hinv
    linarith
  have hLp : MemLp (LpPowDual p f) (ENNReal.ofReal q) AddCircle.haarAddCircle :=
    memLp_LpPowDual hpq hf
  rw [hLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
    hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le]
  have hint : (∫ x, ‖LpPowDual p f x‖ ^ q ∂AddCircle.haarAddCircle) =
      ∫ x, ‖f x‖ ^ p ∂AddCircle.haarAddCircle := by
    congr 1 with x
    rw [LpPowDual_apply, norm_powSign hp1, ← Real.rpow_mul (norm_nonneg _), hmul_exp]
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ p ∂AddCircle.haarAddCircle := integral_nonneg fun _ ↦ by positivity
  rw [hint]
  calc ENNReal.ofReal ((∫ x, ‖f x‖ ^ p ∂AddCircle.haarAddCircle) ^ q⁻¹)
      = ENNReal.ofReal (((∫ x, ‖f x‖ ^ p ∂AddCircle.haarAddCircle) ^ p⁻¹) ^ (p / q)) := by
        congr 1
        rw [← Real.rpow_mul hI, ← mul_div_assoc, inv_mul_cancel₀ hp0.ne', one_div]
    _ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ p ∂AddCircle.haarAddCircle) ^ p⁻¹) ^ (p / q) :=
        (ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI p⁻¹) (div_nonneg hp0.le hq0.le)).symm

theorem integral_mul_conj_LpPowDual {T : ℝ} [Fact (0 < T)] {p : ℝ} (hp : 1 < p)
    (f : AddCircle T → ℂ) :
    (∫ x, LpPowDual p f x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle) =
      ((∫ x, ‖f x‖ ^ p ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
  have heq : (fun x ↦ LpPowDual p f x * starRingEnd ℂ (f x)) =
      fun x ↦ ((‖f x‖ ^ p : ℝ) : ℂ) := by
    ext x
    rw [LpPowDual_apply, powSign_mul_conj_self (by linarith : 0 < (p - 1) + 1)]
    ring_nf
  rw [heq, integral_complex_ofReal]

theorem LpPowDual_LpPowDual {T : ℝ} {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (f : AddCircle T → ℂ) :
    LpPowDual q (LpPowDual p f) = f := by
  ext x
  have hinv : (p - 1) * (q - 1) = 1 := by
    have h1 := hpq.inv_add_inv_eq_one
    field_simp [hpq.pos.ne', hpq.symm.pos.ne'] at h1
    linarith
  exact powSign_powSign (sub_pos.mpr hpq.lt) hinv (f x)

theorem LpPowDual_smul_pos {T : ℝ} {p c : ℝ} (hc : 0 < c) (f : AddCircle T → ℂ) :
    LpPowDual p (fun x ↦ (c : ℂ) * f x) = fun x ↦ ((c ^ (p - 1) : ℝ) : ℂ) * LpPowDual p f x := by
  ext x
  exact powSign_smul_pos hc (f x)

theorem LpPowDual_conj {T : ℝ} (p : ℝ) (f : AddCircle T → ℂ) :
    LpPowDual p (fun x ↦ starRingEnd ℂ (f x)) = fun x ↦ starRingEnd ℂ (LpPowDual p f x) := by
  ext x
  exact powSign_conj (p - 1) (f x)

theorem LpPowDual_comp_neg {T : ℝ} (p : ℝ) (f : AddCircle T → ℂ) :
    LpPowDual p (fun x ↦ f (-x)) = fun x ↦ LpPowDual p f (-x) :=
  rfl

/-- The factored conjugate $(\overline{G})^{j - 1} G^j$. -/
def conjPowFactor {T : ℝ} (j : ℕ) (G : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  (starRingEnd ℂ (G x)) ^ (j - 1) * (G x) ^ j

theorem conjPowFactor_def {T : ℝ} (j : ℕ) (G : AddCircle T → ℂ) :
    conjPowFactor j G = fun x ↦ (starRingEnd ℂ (G x)) ^ (j - 1) * (G x) ^ j :=
  rfl

@[simp, grind =]
theorem conjPowFactor_apply {T : ℝ} (j : ℕ) (G : AddCircle T → ℂ) (x : AddCircle T) :
    conjPowFactor j G x = (starRingEnd ℂ (G x)) ^ (j - 1) * (G x) ^ j :=
  rfl

theorem conjPowFactor_eq_LpPowDual {T : ℝ} {j : ℕ} (hj : 1 ≤ j) (G : AddCircle T → ℂ) :
    conjPowFactor j G = LpPowDual (2 * (j : ℝ)) G := by
  ext x
  rw [conjPowFactor_apply, LpPowDual_apply]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  by_cases hG : G x = 0
  · simp [hG]
  · rw [powSign_of_ne_zero hG]
    have hmul : (starRingEnd ℂ (G x)) ^ k * (G x) ^ (k + 1) =
        (starRingEnd ℂ (G x) * G x) ^ k * G x := by
      rw [pow_succ, mul_pow, mul_assoc]
    rw [Nat.succ_sub_one, hmul, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow]
    congr 1
    rw [show 2 * ((k.succ : ℕ) : ℝ) - 1 - 1 = ((2 * k : ℕ) : ℝ) by simp; ring,
      Real.rpow_natCast, pow_mul]

theorem LpPowDual_conjPowFactor {T : ℝ} {j : ℕ} (hj : 1 < j) (G : AddCircle T → ℂ) :
    LpPowDual (specialExponent j) (conjPowFactor j G) = G := by
  rw [conjPowFactor_eq_LpPowDual (by omega : 1 ≤ j)]
  exact LpPowDual_LpPowDual (holderConjugate_specialExponent hj).symm G

theorem memLp_conjPowFactor {T : ℝ} [Fact (0 < T)] {j : ℕ} (hj : 1 < j)
    {G : AddCircle T → ℂ} (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    MemLp (conjPowFactor j G) (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle := by
  rw [conjPowFactor_eq_LpPowDual (by omega : 1 ≤ j)]
  exact memLp_LpPowDual (holderConjugate_specialExponent hj).symm hG

theorem eLpNorm_conjPowFactor {T : ℝ} [Fact (0 < T)] {j : ℕ} (hj : 1 < j)
    {G : AddCircle T → ℂ} (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    eLpNorm (conjPowFactor j G) (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle =
      eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle ^ (2 * (j : ℝ) - 1) := by
  rw [conjPowFactor_eq_LpPowDual (by omega : 1 ≤ j),
    eLpNorm_LpPowDual (holderConjugate_specialExponent hj).symm hG]
  congr 1
  have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rw [specialExponent_def]
  field_simp

theorem toReal_eLpNorm_conjPowFactor {T : ℝ} [Fact (0 < T)] {j : ℕ} (hj : 1 < j)
    {G : AddCircle T → ℂ} (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    (eLpNorm (conjPowFactor j G) (ENNReal.ofReal (specialExponent j))
        AddCircle.haarAddCircle).toReal =
      (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^ (2 * j - 1) := by
  rw [eLpNorm_conjPowFactor hj hG, ← ENNReal.toReal_rpow]
  have h2j : 2 * (j : ℝ) - 1 = ((2 * j - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 * j := by omega
    rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [h2j, Real.rpow_natCast]

theorem conjPowFactor_congr_ae {T : ℝ} [Fact (0 < T)] {j : ℕ} {G₁ G₂ : AddCircle T → ℂ}
    (h : G₁ =ᵐ[AddCircle.haarAddCircle] G₂) :
    conjPowFactor j G₁ =ᵐ[AddCircle.haarAddCircle] conjPowFactor j G₂ :=
  h.mono fun _ hx ↦ by simp [conjPowFactor_apply, hx]

theorem integral_conjPowFactor_mul_conj_self {T : ℝ} [Fact (0 < T)] {j : ℕ} (hj : 1 ≤ j)
    (G : AddCircle T → ℂ) :
    (∫ x, conjPowFactor j G x * starRingEnd ℂ (G x) ∂AddCircle.haarAddCircle) =
      ((∫ x, ‖G x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
  rw [conjPowFactor_eq_LpPowDual hj]
  exact integral_mul_conj_LpPowDual (by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith) G

/-- Definition of a $p$-conjugate $H \in L^{2j}$ of $f \in L^p$ for $p = \frac{2j}{2j - 1}$. -/
def IsPConjugate {T : ℝ} [Fact (0 < T)] (j : ℕ) (f H : AddCircle T → ℂ) : Prop :=
  MemLp H (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle ∧
    HasNonnegFourierCoeff H ∧
    AddCircle.IsFourierMajorant f (conjPowFactor j H) ∧
    (∀ n : ℤ,
      ‖fourierCoeff f n‖ < (fourierCoeff (conjPowFactor j H) n).re →
        fourierCoeff H n = 0) ∧
    (∀ n : ℤ, fourierCoeff f n = 0 → fourierCoeff H n = 0)

@[simp, grind =]
theorem isPConjugate_iff {T : ℝ} [Fact (0 < T)] (j : ℕ) (f H : AddCircle T → ℂ) :
    IsPConjugate j f H ↔
      MemLp H (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle ∧
        HasNonnegFourierCoeff H ∧
        AddCircle.IsFourierMajorant f (conjPowFactor j H) ∧
        (∀ n : ℤ,
          ‖fourierCoeff f n‖ < (fourierCoeff (conjPowFactor j H) n).re →
            fourierCoeff H n = 0) ∧
        (∀ n : ℤ, fourierCoeff f n = 0 → fourierCoeff H n = 0) :=
  Iff.rfl

end PowerSign

end Papers.arxiv_2112_13799

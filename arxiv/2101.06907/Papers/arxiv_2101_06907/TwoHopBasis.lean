module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Sherry Xue-Ying Ni,
   Jiaying Li, Anthony Man-Cho So, "Quartic Perturbation-based Outage-constrained Robust Design
   in Two-hop One-way Relay Networks", arXiv:2101.06907 (v1), https://arxiv.org/abs/2101.06907.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2101_06907.GaussianRealification

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthonormal Two-Hop Complex Gaussian Chaos Basis

Orthonormal basis `twoHopBasis` of degree-`≤ 4` complex-Gaussian perturbation monomials on
`((Fin L → ℂ) × (Fin L → ℂ), channelPerturbMeasure L)`, together with finite linear-combination
inner-product formulas, Bessel lower bounds on second moments, and `MvPolynomial (PerturbIdx L) ℝ`
degree-`≤ 4` coordinate representations used to compute `U` and `U^{quad}` in Sections III.A–III.B
of `arXiv:2101.06907v1`.

## Main declarations

* `Papers.«arxiv-2101.06907».HopBasisIdx`, `Papers.«arxiv-2101.06907».hopBasis`,
  `Papers.«arxiv-2101.06907».twoHopBasis`.
* `Papers.«arxiv-2101.06907».integral_hopBasis_mul_conj`,
  `Papers.«arxiv-2101.06907».integral_twoHopBasis_mul_conj`,
  `Papers.«arxiv-2101.06907».integral_sum_twoHopBasis_mul_conj`,
  `Papers.«arxiv-2101.06907».bessel_single_twoHopBasis_le`.
* `Papers.«arxiv-2101.06907».twoHopPolyRe`, `Papers.«arxiv-2101.06907».twoHopPolyIm`,
  `Papers.«arxiv-2101.06907».eval_twoHopPolyRe`, `Papers.«arxiv-2101.06907».eval_twoHopPolyIm`,
  `Papers.«arxiv-2101.06907».totalDegree_twoHopPolyRe_le`,
  `Papers.«arxiv-2101.06907».totalDegree_twoHopPolyIm_le`.

## Source correspondence

* `Outage_Constrained_BF.tex` (`\label{sec:3}`, `Tab. I`,
  `Tab. II`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06907

open MeasureTheory MvPolynomial ProbabilityTheory Real
open scoped BigOperators

/-! ### Single-hop and two-hop complex Gaussian basis functions -/

/-- Index type for orthonormal degree-`≤ 2` basis functions on a single hop `z ~ CN(0, I_L)`. -/
inductive HopBasisIdx (L : ℕ) : Type
  | const : HopBasisIdx L
  | lin : Fin L → HopBasisIdx L
  | conj : Fin L → HopBasisIdx L
  | quadDiag : Fin L → HopBasisIdx L
  | quadOff : {kl : Fin L × Fin L // kl.1 ≠ kl.2} → HopBasisIdx L
  deriving DecidableEq

/-- Evaluation of a single-hop basis element on `z : Fin L → ℂ`. -/
def hopBasis {L : ℕ} : HopBasisIdx L → (Fin L → ℂ) → ℂ
  | .const, _ => 1
  | .lin i, z => z i
  | .conj i, z => star (z i)
  | .quadDiag i, z => ((‖z i‖ ^ 2 - 1 : ℝ) : ℂ)
  | .quadOff kl, z => z kl.1.1 * star (z kl.1.2)

@[simp] theorem hopBasis_const {L : ℕ} (z : Fin L → ℂ) : hopBasis .const z = 1 := by rfl
@[simp] theorem hopBasis_lin {L : ℕ} (i : Fin L) (z : Fin L → ℂ) : hopBasis (.lin i) z = z i := by
  rfl
@[simp] theorem hopBasis_conj {L : ℕ} (i : Fin L) (z : Fin L → ℂ) :
    hopBasis (.conj i) z = star (z i) := by rfl
@[simp] theorem hopBasis_quadDiag {L : ℕ} (i : Fin L) (z : Fin L → ℂ) :
    hopBasis (.quadDiag i) z = ((‖z i‖ ^ 2 - 1 : ℝ) : ℂ) := by rfl
@[simp] theorem hopBasis_quadOff {L : ℕ} (kl : {kl : Fin L × Fin L // kl.1 ≠ kl.2})
    (z : Fin L → ℂ) : hopBasis (.quadOff kl) z = z kl.1.1 * star (z kl.1.2) := by rfl

/-- Tensor-product basis element `(x, y) ↦ hopBasis ab.1 x * hopBasis ab.2 y` on two hops. -/
def twoHopBasis {L : ℕ} (ab : HopBasisIdx L × HopBasisIdx L)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) : ℂ :=
  hopBasis ab.1 p.1 * hopBasis ab.2 p.2

@[simp] theorem twoHopBasis_apply {L : ℕ} (ab : HopBasisIdx L × HopBasisIdx L)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) :
    twoHopBasis ab p = hopBasis ab.1 p.1 * hopBasis ab.2 p.2 := by rfl

theorem allFiniteMemLp_hopBasis (L : ℕ) (a : HopBasisIdx L) :
    AllFiniteMemLp (hopBasis a) (stdComplexGaussian L) := by
  cases a with
  | const => exact allFiniteMemLp_const _ 1
  | lin i => exact allFiniteMemLp_eval_stdComplexGaussian L i
  | conj i => exact (allFiniteMemLp_eval_stdComplexGaussian L i).star
  | quadDiag i =>
    have heq : hopBasis (.quadDiag i) = fun z : Fin L → ℂ ↦ z i * star (z i) - 1 := by
      ext z
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [heq]
    exact ((allFiniteMemLp_eval_stdComplexGaussian L i).mul
      (allFiniteMemLp_eval_stdComplexGaussian L i).star).sub (allFiniteMemLp_const _ 1)
  | quadOff kl =>
    exact (allFiniteMemLp_eval_stdComplexGaussian L kl.1.1).mul
      (allFiniteMemLp_eval_stdComplexGaussian L kl.1.2).star

theorem allFiniteMemLp_twoHopBasis (L : ℕ) (ab : HopBasisIdx L × HopBasisIdx L) :
    AllFiniteMemLp (twoHopBasis ab) (channelPerturbMeasure L) := by
  have hfst (a : HopBasisIdx L) :
      AllFiniteMemLp (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ hopBasis a p.1)
        (channelPerturbMeasure L) := by
    cases a with
    | const => exact allFiniteMemLp_const _ 1
    | lin i => exact allFiniteMemLp_fst_eval_channelPerturb L i
    | conj i => exact (allFiniteMemLp_fst_eval_channelPerturb L i).star
    | quadDiag i =>
      have heq : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ hopBasis (.quadDiag i) p.1) =
          fun p ↦ p.1 i * star (p.1 i) - 1 := by
        ext p; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [heq]
      exact ((allFiniteMemLp_fst_eval_channelPerturb L i).mul
        (allFiniteMemLp_fst_eval_channelPerturb L i).star).sub (allFiniteMemLp_const _ 1)
    | quadOff kl =>
      exact (allFiniteMemLp_fst_eval_channelPerturb L kl.1.1).mul
        (allFiniteMemLp_fst_eval_channelPerturb L kl.1.2).star
  have hsnd (b : HopBasisIdx L) :
      AllFiniteMemLp (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ hopBasis b p.2)
        (channelPerturbMeasure L) := by
    cases b with
    | const => exact allFiniteMemLp_const _ 1
    | lin i => exact allFiniteMemLp_snd_eval_channelPerturb L i
    | conj i => exact (allFiniteMemLp_snd_eval_channelPerturb L i).star
    | quadDiag i =>
      have heq : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ hopBasis (.quadDiag i) p.2) =
          fun p ↦ p.2 i * star (p.2 i) - 1 := by
        ext p; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [heq]
      exact ((allFiniteMemLp_snd_eval_channelPerturb L i).mul
        (allFiniteMemLp_snd_eval_channelPerturb L i).star).sub (allFiniteMemLp_const _ 1)
    | quadOff kl =>
      exact (allFiniteMemLp_snd_eval_channelPerturb L kl.1.1).mul
        (allFiniteMemLp_snd_eval_channelPerturb L kl.1.2).star
  exact (hfst ab.1).mul (hsnd ab.2)

/-! ### Coordinate-product factorization and L² orthonormality -/

private inductive CoordMode : Type
  | one : CoordMode
  | lin : CoordMode
  | conj : CoordMode
  | centeredSq : CoordMode
  deriving DecidableEq

private def coordEval : CoordMode → ℂ → ℂ
  | .one, _ => 1
  | .lin, w => w
  | .conj, w => star w
  | .centeredSq, w => ((‖w‖ ^ 2 - 1 : ℝ) : ℂ)

private def hopCoord {L : ℕ} : HopBasisIdx L → Fin L → CoordMode
  | .const, _ => .one
  | .lin i, r => if r = i then .lin else .one
  | .conj i, r => if r = i then .conj else .one
  | .quadDiag i, r => if r = i then .centeredSq else .one
  | .quadOff kl, r => if r = kl.1.1 then .lin else if r = kl.1.2 then .conj else .one

private lemma prod_coordEval_hopCoord {L : ℕ} (a : HopBasisIdx L) (z : Fin L → ℂ) :
    (∏ r : Fin L, coordEval (hopCoord a r) (z r)) = hopBasis a z := by
  cases a with
  | const => simp [hopCoord, coordEval]
  | lin i =>
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ r ∈ Finset.univ.erase i, coordEval (hopCoord (.lin i) r) (z r) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by simp [hopCoord, coordEval, Finset.ne_of_mem_erase hr]
    rw [hrest, mul_one]; simp [hopCoord, coordEval]
  | conj i =>
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ r ∈ Finset.univ.erase i, coordEval (hopCoord (.conj i) r) (z r) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by simp [hopCoord, coordEval, Finset.ne_of_mem_erase hr]
    rw [hrest, mul_one]; simp [hopCoord, coordEval]
  | quadDiag i =>
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ r ∈ Finset.univ.erase i, coordEval (hopCoord (.quadDiag i) r) (z r) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by simp [hopCoord, coordEval, Finset.ne_of_mem_erase hr]
    rw [hrest, mul_one]; simp [hopCoord, coordEval]
  | quadOff kl =>
    rcases kl with ⟨⟨k, l⟩, hkl⟩
    have hkl' : l ≠ k := Ne.symm hkl
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase (Finset.univ.erase k) _
        (Finset.mem_erase.mpr ⟨hkl', Finset.mem_univ l⟩)]
    have hrest : ∏ r ∈ (Finset.univ.erase k).erase l,
        coordEval (hopCoord (.quadOff ⟨(k, l), hkl⟩) r) (z r) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by
        have hrl : r ≠ l := (Finset.mem_erase.mp hr).1
        have hrk : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [hopCoord, coordEval, hrk, hrl]
    rw [hrest, mul_one]; simp [hopCoord, coordEval, hkl']

private lemma hopCoord_injective {L : ℕ} : Function.Injective (hopCoord (L := L)) := by
  intro a b h
  have hr (r : Fin L) : hopCoord a r = hopCoord b r := congrFun h r
  cases a with
  | const =>
    cases b with
    | const => rfl
    | lin j => have := hr j; simp [hopCoord] at this
    | conj j => have := hr j; simp [hopCoord] at this
    | quadDiag j => have := hr j; simp [hopCoord] at this
    | quadOff kl => have := hr kl.1.1; simp [hopCoord] at this
  | lin i =>
    cases b with
    | const => have := hr i; simp [hopCoord] at this
    | lin j =>
      by_cases hij : i = j
      · subst hij; rfl
      · have := hr i; simp [hopCoord, hij] at this
    | conj j => have := hr i; by_cases hij : i = j <;> simp [hopCoord, hij] at this
    | quadDiag j => have := hr i; by_cases hij : i = j <;> simp [hopCoord, hij] at this
    | quadOff kl =>
      have := hr kl.1.2
      have hlk : kl.1.2 ≠ kl.1.1 := kl.2.symm
      by_cases hil : kl.1.2 = i
      · subst hil
        have h1 := hr kl.1.1
        simp [hopCoord, kl.2] at h1
      · simp [hopCoord, hlk, hil] at this
  | conj i =>
    cases b with
    | const => have := hr i; simp [hopCoord] at this
    | lin j => have := hr i; by_cases hij : i = j <;> simp [hopCoord, hij] at this
    | conj j =>
      by_cases hij : i = j
      · subst hij; rfl
      · have := hr i; simp [hopCoord, hij] at this
    | quadDiag j => have := hr i; by_cases hij : i = j <;> simp [hopCoord, hij] at this
    | quadOff kl =>
      have := hr kl.1.1
      by_cases hik : kl.1.1 = i <;> simp [hopCoord, hik] at this
  | quadDiag i =>
    cases b with
    | const => have := hr i; simp [hopCoord] at this
    | lin j => have := hr i; by_cases hij : i = j <;> simp [hopCoord, hij] at this
    | conj j => have := hr i; by_cases hij : i = j <;> simp [hopCoord, hij] at this
    | quadDiag j =>
      by_cases hij : i = j
      · subst hij; rfl
      · have := hr i; simp [hopCoord, hij] at this
    | quadOff kl =>
      have := hr i
      by_cases hik : i = kl.1.1
      · simp [hopCoord, hik] at this
      · by_cases hil : i = kl.1.2
        · simp [hopCoord, hil, kl.2.symm] at this
        · simp [hopCoord, hik, hil] at this
  | quadOff kl =>
    cases b with
    | const => have := hr kl.1.1; simp [hopCoord] at this
    | lin j =>
      have := hr kl.1.2
      have hlk : kl.1.2 ≠ kl.1.1 := kl.2.symm
      by_cases hlj : kl.1.2 = j
      · subst hlj
        have h1 := hr kl.1.1
        simp [hopCoord, kl.2] at h1
      · simp [hopCoord, hlk, hlj] at this
    | conj j =>
      have := hr kl.1.1
      by_cases hkj : kl.1.1 = j <;> simp [hopCoord, hkj] at this
    | quadDiag j =>
      have := hr j
      by_cases hjk : j = kl.1.1
      · simp [hopCoord, hjk] at this
      · by_cases hjl : j = kl.1.2
        · simp [hopCoord, hjl, kl.2.symm] at this
        · simp [hopCoord, hjk, hjl] at this
    | quadOff mn =>
      apply congrArg HopBasisIdx.quadOff
      apply Subtype.ext
      apply Prod.ext
      · by_contra hkm
        have := hr kl.1.1
        by_cases hkn : kl.1.1 = mn.1.2
        · simp [hopCoord, hkn, mn.2.symm] at this
        · simp [hopCoord, hkm, hkn] at this
      · by_contra hln
        have := hr kl.1.2
        have hlk : kl.1.2 ≠ kl.1.1 := kl.2.symm
        by_cases hlm : kl.1.2 = mn.1.1
        · have hmk : mn.1.1 ≠ kl.1.1 := fun heq ↦ hlk (hlm.trans heq)
          simp [hopCoord, hlm, hmk] at this
        · simp [hopCoord, hlk, hlm, hln] at this

private lemma integral_coordEval_mul_conj (L : ℕ) (r : Fin L) (m₁ m₂ : CoordMode) :
    ∫ z : Fin L → ℂ, coordEval m₁ (z r) * star (coordEval m₂ (z r)) ∂stdComplexGaussian L =
      if m₁ = m₂ then 1 else 0 := by
  have h10 : ∫ z : Fin L → ℂ, z r ∂stdComplexGaussian L = 0 := by
    simpa using integral_pow_mul_conj_pow_eq_zero_stdComplexGaussian L r (p := 1) (q := 0)
      (by omega) ⟨by omega, by omega⟩
  have h01 : ∫ z : Fin L → ℂ, star (z r) ∂stdComplexGaussian L = 0 := by
    simpa using integral_pow_mul_conj_pow_eq_zero_stdComplexGaussian L r (p := 0) (q := 1)
      (by omega) ⟨by omega, by omega⟩
  have h20 : ∫ z : Fin L → ℂ, z r * z r ∂stdComplexGaussian L = 0 := by
    simpa [sq] using integral_pow_mul_conj_pow_eq_zero_stdComplexGaussian L r (p := 2) (q := 0)
      (by omega) ⟨by omega, by omega⟩
  have h02 : ∫ z : Fin L → ℂ, star (z r) * star (z r) ∂stdComplexGaussian L = 0 := by
    simpa [sq] using integral_pow_mul_conj_pow_eq_zero_stdComplexGaussian L r (p := 0) (q := 2)
      (by omega) ⟨by omega, by omega⟩
  have h21 : ∫ z : Fin L → ℂ, z r ^ 2 * star (z r) ∂stdComplexGaussian L = 0 := by
    simpa using integral_pow_mul_conj_pow_eq_zero_stdComplexGaussian L r (p := 2) (q := 1)
      (by omega) ⟨by omega, by omega⟩
  have h12 : ∫ z : Fin L → ℂ, z r * star (z r) ^ 2 ∂stdComplexGaussian L = 0 := by
    simpa using integral_pow_mul_conj_pow_eq_zero_stdComplexGaussian L r (p := 1) (q := 2)
      (by omega) ⟨by omega, by omega⟩
  have hnorm1 : ∫ z : Fin L → ℂ, z r * star (z r) ∂stdComplexGaussian L = 1 := by
    have hfn : (fun z : Fin L → ℂ ↦ z r * star (z r)) = fun z ↦ ((‖z r‖ ^ 2 : ℝ) : ℂ) := by
      ext z; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hr : ∫ z : Fin L → ℂ, ((‖z r‖ ^ 2 : ℝ) : ℂ) ∂stdComplexGaussian L =
        ((∫ z : Fin L → ℂ, ‖z r‖ ^ 2 ∂stdComplexGaussian L : ℝ) : ℂ) := _root_.integral_ofReal
    rw [hfn, hr, integral_normSq_stdComplexGaussian]; simp
  have hcsq0 : ∫ z : Fin L → ℂ, ((‖z r‖ ^ 2 - 1 : ℝ) : ℂ) ∂stdComplexGaussian L = 0 := by
    have h2 : Integrable (fun z : Fin L → ℂ ↦ ‖z r‖ ^ 2) (stdComplexGaussian L) := by
      rw [stdComplexGaussian_def]
      simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ) r
    have hr : ∫ z : Fin L → ℂ, ((‖z r‖ ^ 2 - 1 : ℝ) : ℂ) ∂stdComplexGaussian L =
        ((∫ z : Fin L → ℂ, (‖z r‖ ^ 2 - 1) ∂stdComplexGaussian L : ℝ) : ℂ) := _root_.integral_ofReal
    rw [hr, integral_sub h2 (integrable_const 1),
      integral_normSq_stdComplexGaussian, integral_const]
    simp [Measure.real]
  have hint_zr : AllFiniteMemLp (fun z : Fin L → ℂ ↦ z r) (stdComplexGaussian L) :=
    allFiniteMemLp_eval_stdComplexGaussian L r
  have hint21 : Integrable (fun z : Fin L → ℂ ↦ z r ^ 2 * star (z r)) (stdComplexGaussian L) := by
    simpa [sq] using ((hint_zr.mul hint_zr).mul hint_zr.star).integrable
  have hint12 : Integrable (fun z : Fin L → ℂ ↦ z r * star (z r) ^ 2) (stdComplexGaussian L) := by
    simpa [sq] using (hint_zr.mul (hint_zr.star.mul hint_zr.star)).integrable
  have hint10 : Integrable (fun z : Fin L → ℂ ↦ z r) (stdComplexGaussian L) := hint_zr.integrable
  have hint01 : Integrable (fun z : Fin L → ℂ ↦ star (z r)) (stdComplexGaussian L) :=
    hint_zr.star.integrable
  cases m₁ <;> cases m₂
  · simp [coordEval, Measure.real]
  · simp only [coordEval, one_mul, reduceCtorEq, ↓reduceIte]; exact h01
  · simp only [coordEval, one_mul, star_star, reduceCtorEq, ↓reduceIte]; exact h10
  · simp only [coordEval, one_mul, Complex.star_def, Complex.conj_ofReal, reduceCtorEq,
      ↓reduceIte]
    exact hcsq0
  · simp only [coordEval, star_one, mul_one, reduceCtorEq, ↓reduceIte]; exact h10
  · simp only [coordEval, ↓reduceIte]; exact hnorm1
  · simp only [coordEval, star_star, reduceCtorEq, ↓reduceIte]; exact h20
  · simp only [coordEval, reduceCtorEq, ↓reduceIte]
    have hfn : (fun z : Fin L → ℂ ↦ z r * star ((‖z r‖ ^ 2 - 1 : ℝ) : ℂ)) =
        fun z ↦ z r ^ 2 * star (z r) - z r := by
      ext z
      have hsq : ((‖z r‖ ^ 2 : ℝ) : ℂ) = z r * star (z r) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, star_sub, star_one, hsq, star_mul,
        star_star]
      ring
    rw [hfn, integral_sub hint21 hint10, h21, h10, sub_zero]
  · simp only [coordEval, star_one, mul_one, reduceCtorEq, ↓reduceIte]; exact h01
  · simp only [coordEval, reduceCtorEq, ↓reduceIte]; exact h02
  · simp only [coordEval, star_star, ↓reduceIte]
    simpa [mul_comm] using hnorm1
  · simp only [coordEval, reduceCtorEq, ↓reduceIte]
    have hfn : (fun z : Fin L → ℂ ↦ star (z r) * star ((‖z r‖ ^ 2 - 1 : ℝ) : ℂ)) =
        fun z ↦ z r * star (z r) ^ 2 - star (z r) := by
      ext z
      have hsq : ((‖z r‖ ^ 2 : ℝ) : ℂ) = z r * star (z r) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, star_sub, star_one, hsq, star_mul,
        star_star]
      ring
    rw [hfn, integral_sub hint12 hint01, h12, h01, sub_zero]
  · simp only [coordEval, star_one, mul_one, reduceCtorEq, ↓reduceIte]; exact hcsq0
  · simp only [coordEval, reduceCtorEq, ↓reduceIte]
    have hfn : (fun z : Fin L → ℂ ↦ ((‖z r‖ ^ 2 - 1 : ℝ) : ℂ) * star (z r)) =
        fun z ↦ z r * star (z r) ^ 2 - star (z r) := by
      ext z
      have hsq : ((‖z r‖ ^ 2 : ℝ) : ℂ) = z r * star (z r) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, hsq]
      ring
    rw [hfn, integral_sub hint12 hint01, h12, h01, sub_zero]
  · simp only [coordEval, reduceCtorEq, ↓reduceIte]
    have hfn : (fun z : Fin L → ℂ ↦ ((‖z r‖ ^ 2 - 1 : ℝ) : ℂ) * star (star (z r))) =
        fun z ↦ z r ^ 2 * star (z r) - z r := by
      ext z
      have hsq : ((‖z r‖ ^ 2 : ℝ) : ℂ) = z r * star (z r) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, star_star, hsq]
      ring
    rw [hfn, integral_sub hint21 hint10, h21, h10, sub_zero]
  · simp only [coordEval, ↓reduceIte]
    have hfn : (fun z : Fin L → ℂ ↦
        ((‖z r‖ ^ 2 - 1 : ℝ) : ℂ) * star ((‖z r‖ ^ 2 - 1 : ℝ) : ℂ)) =
        fun z ↦ (((‖z r‖ ^ 2 - 1) ^ 2 : ℝ) : ℂ) := by
      ext z; simp [sq]
    have hr : ∫ z : Fin L → ℂ, (((‖z r‖ ^ 2 - 1) ^ 2 : ℝ) : ℂ) ∂stdComplexGaussian L =
        ((∫ z : Fin L → ℂ, (‖z r‖ ^ 2 - 1) ^ 2 ∂stdComplexGaussian L : ℝ) : ℂ) :=
      _root_.integral_ofReal
    rw [hfn, hr, integral_normSq_sub_one_sq_stdComplexGaussian]; simp

/-- Orthonormality of `hopBasis` in `L^2(stdComplexGaussian L)`. -/
theorem integral_hopBasis_mul_conj (L : ℕ) (a b : HopBasisIdx L) :
    ∫ z : Fin L → ℂ, hopBasis a z * star (hopBasis b z) ∂stdComplexGaussian L =
      if a = b then 1 else 0 := by
  have hprod : (fun z : Fin L → ℂ ↦ hopBasis a z * star (hopBasis b z)) =
      fun z ↦ ∏ r : Fin L, (coordEval (hopCoord a r) (z r) *
        star (coordEval (hopCoord b r) (z r))) := by
    ext z
    rw [← prod_coordEval_hopCoord a z, ← prod_coordEval_hopCoord b z, star_prod,
      Finset.prod_mul_distrib]
  have hcont_mode (m : CoordMode) : Continuous (coordEval m) := by
    cases m
    · exact continuous_const
    · exact continuous_id
    · exact continuous_star
    · exact Complex.continuous_ofReal.comp ((continuous_norm.pow 2).sub continuous_const)
  rw [hprod, integral_prod_eval_stdComplexGaussian L
    (fun r w ↦ coordEval (hopCoord a r) w * star (coordEval (hopCoord b r) w))
    (fun r ↦ ((hcont_mode _).mul (hcont_mode _).star).aestronglyMeasurable)]
  simp_rw [integral_coordEval_mul_conj]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    have hne : ∃ r : Fin L, hopCoord a r ≠ hopCoord b r := by
      by_contra hall
      push Not at hall
      exact hab (hopCoord_injective (funext hall))
    rcases hne with ⟨r₀, hr₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

/-- Orthonormality of `twoHopBasis` in `L^2(channelPerturbMeasure L)`. -/
theorem integral_twoHopBasis_mul_conj (L : ℕ) (ab cd : HopBasisIdx L × HopBasisIdx L) :
    ∫ p : (Fin L → ℂ) × (Fin L → ℂ), twoHopBasis ab p * star (twoHopBasis cd p)
      ∂channelPerturbMeasure L = if ab = cd then 1 else 0 := by
  have hrew : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ twoHopBasis ab p * star (twoHopBasis cd p)) =
      fun p ↦ (hopBasis ab.1 p.1 * star (hopBasis cd.1 p.1)) *
        (hopBasis ab.2 p.2 * star (hopBasis cd.2 p.2)) := by
    ext p; simp only [twoHopBasis_apply, star_mul]; ring
  rw [channelPerturbMeasure_def, hrew,
    integral_prod_mul (fun x : Fin L → ℂ ↦ hopBasis ab.1 x * star (hopBasis cd.1 x))
      (fun y : Fin L → ℂ ↦ hopBasis ab.2 y * star (hopBasis cd.2 y)),
    integral_hopBasis_mul_conj, integral_hopBasis_mul_conj]
  rcases ab with ⟨a₁, a₂⟩; rcases cd with ⟨c₁, c₂⟩
  by_cases h1 : a₁ = c₁ <;> by_cases h2 : a₂ = c₂ <;> simp [h1, h2]

/-- Exact `L^2` inner product of two finite linear combinations of `twoHopBasis`. -/
theorem integral_sum_twoHopBasis_mul_conj {L : ℕ} {α β : Type*}
    (S₁ : Finset α) (c₁ : α → ℂ) (t₁ : α → HopBasisIdx L × HopBasisIdx L)
    (S₂ : Finset β) (c₂ : β → ℂ) (t₂ : β → HopBasisIdx L × HopBasisIdx L) :
    ∫ p : (Fin L → ℂ) × (Fin L → ℂ),
        (∑ i ∈ S₁, c₁ i * twoHopBasis (t₁ i) p) *
          star (∑ j ∈ S₂, c₂ j * twoHopBasis (t₂ j) p) ∂channelPerturbMeasure L =
      ∑ i ∈ S₁, ∑ j ∈ S₂, if t₁ i = t₂ j then c₁ i * star (c₂ j) else 0 := by
  have hpt : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦
      (∑ i ∈ S₁, c₁ i * twoHopBasis (t₁ i) p) *
        star (∑ j ∈ S₂, c₂ j * twoHopBasis (t₂ j) p)) =
      fun p ↦ ∑ i ∈ S₁, ∑ j ∈ S₂,
        (c₁ i * star (c₂ j)) * (twoHopBasis (t₁ i) p * star (twoHopBasis (t₂ j) p)) := by
    ext p
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [star_mul]; ring
  have hint (i : α) (j : β) : Integrable
      (fun p ↦ (c₁ i * star (c₂ j)) * (twoHopBasis (t₁ i) p * star (twoHopBasis (t₂ j) p)))
      (channelPerturbMeasure L) :=
    ((allFiniteMemLp_twoHopBasis L (t₁ i)).mul
      (allFiniteMemLp_twoHopBasis L (t₂ j)).star).integrable.const_mul _
  rw [hpt, integral_finsetSum S₁ fun i _ ↦ integrable_finsetSum S₂ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum S₂ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_twoHopBasis_mul_conj]
  split_ifs <;> simp

/-- Bessel single-mode lower bound: for any `F` in `AllFiniteMemLp` and any basis mode `ab`,
`‖∫ p, F p * star (twoHopBasis ab p)‖ ^ 2 ≤ ∫ p, ‖F p‖ ^ 2`. -/
theorem bessel_single_twoHopBasis_le {L : ℕ}
    {F : (Fin L → ℂ) × (Fin L → ℂ) → ℂ}
    (hF : AllFiniteMemLp F (channelPerturbMeasure L))
    (ab : HopBasisIdx L × HopBasisIdx L) :
    ‖∫ p, F p * star (twoHopBasis ab p) ∂channelPerturbMeasure L‖ ^ 2 ≤
      ∫ p, ‖F p‖ ^ 2 ∂channelPerturbMeasure L := by
  set c : ℂ := ∫ p, F p * star (twoHopBasis ab p) ∂channelPerturbMeasure L
  let φ := twoHopBasis ab
  have hφ : AllFiniteMemLp φ (channelPerturbMeasure L) := allFiniteMemLp_twoHopBasis L ab
  have hnorm_re (G : (Fin L → ℂ) × (Fin L → ℂ) → ℂ) (p) :
      RCLike.re (G p * star (G p)) = ‖G p‖ ^ 2 := by
    rw [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hF2 : Integrable (fun p ↦ ‖F p‖ ^ 2) (channelPerturbMeasure L) :=
    (hF.mul hF.star).integrable.re.congr (.of_forall (hnorm_re F))
  have hφ2_int : Integrable (fun p ↦ ‖φ p‖ ^ 2) (channelPerturbMeasure L) :=
    (hφ.mul hφ.star).integrable.re.congr (.of_forall (hnorm_re φ))
  have hφ2_eq : ∫ p, ‖φ p‖ ^ 2 ∂channelPerturbMeasure L = 1 := by
    have h1 := congrArg Complex.re (integral_twoHopBasis_mul_conj L ab ab)
    simp only [↓reduceIte, Complex.one_re] at h1
    rw [← h1, ← RCLike.re_eq_complex_re, ← integral_re (hφ.mul hφ.star).integrable]
    exact integral_congr_ae (.of_forall fun p ↦ (hnorm_re φ p).symm)
  have hcross_int : Integrable (fun p ↦ F p * star (φ p)) (channelPerturbMeasure L) :=
    (hF.mul hφ.star).integrable
  have hdiff_nn : 0 ≤ ∫ p, ‖F p - c * φ p‖ ^ 2 ∂channelPerturbMeasure L :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : (fun p ↦ ‖F p - c * φ p‖ ^ 2) =
      fun p ↦ (‖F p‖ ^ 2 + ‖c‖ ^ 2 * ‖φ p‖ ^ 2) - 2 * (star c * (F p * star (φ p))).re := by
    ext p
    rw [← Complex.normSq_eq_norm_sq, sub_eq_add_neg, Complex.normSq_add, Complex.normSq_neg,
      Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    have hre : (F p * (starRingEnd ℂ) (-(c * φ p))).re = -(star c * (F p * star (φ p))).re := by
      simp only [map_neg, map_mul, mul_neg, Complex.neg_re, Complex.star_def,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hre]; ring
  rw [hexpand,
    integral_sub
      (f := fun p ↦ ‖F p‖ ^ 2 + ‖c‖ ^ 2 * ‖φ p‖ ^ 2)
      (g := fun p ↦ 2 * (star c * (F p * star (φ p))).re)
      (hF2.add (hφ2_int.const_mul _))
      (((hcross_int.const_mul (star c)).re).const_mul 2),
    integral_add (f := fun p ↦ ‖F p‖ ^ 2) (g := fun p ↦ ‖c‖ ^ 2 * ‖φ p‖ ^ 2)
      hF2 (hφ2_int.const_mul _),
    integral_const_mul, hφ2_eq, mul_one, integral_const_mul,
    ← RCLike.re_eq_complex_re, integral_re (hcross_int.const_mul (star c)),
    integral_const_mul] at hdiff_nn
  have hc_re : RCLike.re (star c * c) = ‖c‖ ^ 2 := by
    rw [RCLike.re_eq_complex_re, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change 0 ≤ (∫ p, ‖F p‖ ^ 2 ∂channelPerturbMeasure L) + ‖c‖ ^ 2 - 2 * RCLike.re (star c * c)
    at hdiff_nn
  rw [hc_re] at hdiff_nn
  linarith

/-! ### Real multivariate polynomial representations of degree ≤ 4 -/

private def hopPolyRe {L : ℕ} (emb : Fin L ⊕ Fin L → PerturbIdx L) :
    HopBasisIdx L → MvPolynomial (PerturbIdx L) ℝ
  | .const => 1
  | .lin i => MvPolynomial.C (√2)⁻¹ * MvPolynomial.X (emb (Sum.inl i))
  | .conj i => MvPolynomial.C (√2)⁻¹ * MvPolynomial.X (emb (Sum.inl i))
  | .quadDiag i =>
      MvPolynomial.C (1 / 2 : ℝ) *
        (MvPolynomial.X (emb (Sum.inl i)) * MvPolynomial.X (emb (Sum.inl i)) +
          MvPolynomial.X (emb (Sum.inr i)) * MvPolynomial.X (emb (Sum.inr i))) - 1
  | .quadOff kl =>
      MvPolynomial.C (1 / 2 : ℝ) *
        (MvPolynomial.X (emb (Sum.inl kl.1.1)) * MvPolynomial.X (emb (Sum.inl kl.1.2)) +
          MvPolynomial.X (emb (Sum.inr kl.1.1)) * MvPolynomial.X (emb (Sum.inr kl.1.2)))

private def hopPolyIm {L : ℕ} (emb : Fin L ⊕ Fin L → PerturbIdx L) :
    HopBasisIdx L → MvPolynomial (PerturbIdx L) ℝ
  | .const => 0
  | .lin i => MvPolynomial.C (√2)⁻¹ * MvPolynomial.X (emb (Sum.inr i))
  | .conj i => -(MvPolynomial.C (√2)⁻¹ * MvPolynomial.X (emb (Sum.inr i)))
  | .quadDiag _ => 0
  | .quadOff kl =>
      MvPolynomial.C (1 / 2 : ℝ) *
        (MvPolynomial.X (emb (Sum.inr kl.1.1)) * MvPolynomial.X (emb (Sum.inl kl.1.2)) -
          MvPolynomial.X (emb (Sum.inl kl.1.1)) * MvPolynomial.X (emb (Sum.inr kl.1.2)))

private lemma totalDegree_hopPolyRe_le {L : ℕ} (emb : Fin L ⊕ Fin L → PerturbIdx L)
    (a : HopBasisIdx L) : (hopPolyRe emb a).totalDegree ≤ 2 := by
  have hX (u : PerturbIdx L) : (MvPolynomial.X u : MvPolynomial (PerturbIdx L) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X (R := ℝ) u).le
  have hXX (u v : PerturbIdx L) :
      (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (PerturbIdx L) ℝ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by linarith [hX u, hX v])
  cases a with
  | const => simp [hopPolyRe]
  | lin i =>
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (hX _).trans (by omega))
  | conj i =>
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (hX _).trans (by omega))
  | quadDiag i =>
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hXX _ _) (hXX _ _))
  | quadOff kl =>
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hXX _ _) (hXX _ _))

private lemma totalDegree_hopPolyIm_le {L : ℕ} (emb : Fin L ⊕ Fin L → PerturbIdx L)
    (a : HopBasisIdx L) : (hopPolyIm emb a).totalDegree ≤ 2 := by
  have hX (u : PerturbIdx L) : (MvPolynomial.X u : MvPolynomial (PerturbIdx L) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X (R := ℝ) u).le
  have hXX (u v : PerturbIdx L) :
      (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (PerturbIdx L) ℝ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by linarith [hX u, hX v])
  cases a with
  | const => simp [hopPolyIm]
  | lin i =>
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (hX _).trans (by omega))
  | conj i =>
    rw [hopPolyIm, MvPolynomial.totalDegree_neg]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (hX _).trans (by omega))
  | quadDiag _ => simp [hopPolyIm]
  | quadOff kl =>
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hXX _ _) (hXX _ _))

private lemma eval_hopPoly {L : ℕ} (emb : Fin L ⊕ Fin L → PerturbIdx L)
    (z : Fin L → ℂ) (ξ : PerturbIdx L → ℝ)
    (hre : ∀ i, ξ (emb (Sum.inl i)) = √2 * (z i).re)
    (him : ∀ i, ξ (emb (Sum.inr i)) = √2 * (z i).im)
    (a : HopBasisIdx L) :
    MvPolynomial.eval ξ (hopPolyRe emb a) = (hopBasis a z).re ∧
      MvPolynomial.eval ξ (hopPolyIm emb a) = (hopBasis a z).im := by
  have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hmul2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  cases a with
  | const => simp [hopPolyRe, hopPolyIm]
  | lin i =>
    simp only [hopPolyRe, hopPolyIm, hopBasis_lin, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, hre, him, ← mul_assoc, inv_mul_cancel₀ hsq2, one_mul, true_and]
  | conj i =>
    simp only [hopPolyRe, hopPolyIm, hopBasis_conj, map_neg, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, hre, him, ← mul_assoc, inv_mul_cancel₀ hsq2, one_mul,
      Complex.star_def, Complex.conj_re, Complex.conj_im, and_self]
  | quadDiag i =>
    refine ⟨?_, by simp [hopPolyIm, -Complex.ofReal_pow]⟩
    simp only [hopPolyRe, hopBasis_quadDiag, map_sub, map_one, map_mul, map_add,
      MvPolynomial.eval_C, MvPolynomial.eval_X, hre, him, Complex.ofReal_re,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    calc 1 / 2 * (√2 * (z i).re * (√2 * (z i).re) + √2 * (z i).im * (√2 * (z i).im)) - 1
        = 1 / 2 * ((√2 * √2) * ((z i).re * (z i).re + (z i).im * (z i).im)) - 1 := by ring
      _ = (z i).re * (z i).re + (z i).im * (z i).im - 1 := by rw [hmul2]; ring
  | quadOff kl =>
    simp only [hopPolyRe, hopPolyIm, hopBasis_quadOff, map_mul, map_add, map_sub,
      MvPolynomial.eval_C, MvPolynomial.eval_X, hre, him, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    constructor
    · calc 1 / 2 * (√2 * (z kl.1.1).re * (√2 * (z kl.1.2).re) +
              √2 * (z kl.1.1).im * (√2 * (z kl.1.2).im))
          = 1 / 2 * ((√2 * √2) *
              ((z kl.1.1).re * (z kl.1.2).re + (z kl.1.1).im * (z kl.1.2).im)) := by ring
        _ = (z kl.1.1).re * (z kl.1.2).re - (z kl.1.1).im * -(z kl.1.2).im := by rw [hmul2]; ring
    · calc 1 / 2 * (√2 * (z kl.1.1).im * (√2 * (z kl.1.2).re) -
              √2 * (z kl.1.1).re * (√2 * (z kl.1.2).im))
          = 1 / 2 * ((√2 * √2) *
              ((z kl.1.1).im * (z kl.1.2).re - (z kl.1.1).re * (z kl.1.2).im)) := by ring
        _ = (z kl.1.1).re * -(z kl.1.2).im + (z kl.1.1).im * (z kl.1.2).re := by rw [hmul2]; ring

/-- Real-part `MvPolynomial (PerturbIdx L) ℝ` of `twoHopBasis ab`. -/
def twoHopPolyRe {L : ℕ} (ab : HopBasisIdx L × HopBasisIdx L) : MvPolynomial (PerturbIdx L) ℝ :=
  hopPolyRe Sum.inl ab.1 * hopPolyRe Sum.inr ab.2 -
    hopPolyIm Sum.inl ab.1 * hopPolyIm Sum.inr ab.2

/-- Imaginary-part `MvPolynomial (PerturbIdx L) ℝ` of `twoHopBasis ab`. -/
def twoHopPolyIm {L : ℕ} (ab : HopBasisIdx L × HopBasisIdx L) : MvPolynomial (PerturbIdx L) ℝ :=
  hopPolyRe Sum.inl ab.1 * hopPolyIm Sum.inr ab.2 +
    hopPolyIm Sum.inl ab.1 * hopPolyRe Sum.inr ab.2

theorem eval_twoHopPolyRe {L : ℕ} (ab : HopBasisIdx L × HopBasisIdx L)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) :
    MvPolynomial.eval (perturbToReal L p).ofLp (twoHopPolyRe ab) = (twoHopBasis ab p).re := by
  have h1 := eval_hopPoly Sum.inl p.1 (perturbToReal L p).ofLp
    (fun i ↦ perturbToReal_apply_inl_inl L p i) (fun i ↦ perturbToReal_apply_inl_inr L p i) ab.1
  have h2 := eval_hopPoly Sum.inr p.2 (perturbToReal L p).ofLp
    (fun i ↦ perturbToReal_apply_inr_inl L p i) (fun i ↦ perturbToReal_apply_inr_inr L p i) ab.2
  simp only [twoHopPolyRe, twoHopBasis_apply, map_sub, map_mul, h1.1, h1.2, h2.1, h2.2,
    Complex.mul_re]

theorem eval_twoHopPolyIm {L : ℕ} (ab : HopBasisIdx L × HopBasisIdx L)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) :
    MvPolynomial.eval (perturbToReal L p).ofLp (twoHopPolyIm ab) = (twoHopBasis ab p).im := by
  have h1 := eval_hopPoly Sum.inl p.1 (perturbToReal L p).ofLp
    (fun i ↦ perturbToReal_apply_inl_inl L p i) (fun i ↦ perturbToReal_apply_inl_inr L p i) ab.1
  have h2 := eval_hopPoly Sum.inr p.2 (perturbToReal L p).ofLp
    (fun i ↦ perturbToReal_apply_inr_inl L p i) (fun i ↦ perturbToReal_apply_inr_inr L p i) ab.2
  simp only [twoHopPolyIm, twoHopBasis_apply, map_add, map_mul, h1.1, h1.2, h2.1, h2.2,
    Complex.mul_im]

theorem totalDegree_twoHopPolyRe_le {L : ℕ} (ab : HopBasisIdx L × HopBasisIdx L) :
    (twoHopPolyRe ab).totalDegree ≤ 4 :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_mul _ _).trans
      (by linarith [totalDegree_hopPolyRe_le Sum.inl ab.1, totalDegree_hopPolyRe_le Sum.inr ab.2]))
    ((MvPolynomial.totalDegree_mul _ _).trans
      (by linarith [totalDegree_hopPolyIm_le Sum.inl ab.1, totalDegree_hopPolyIm_le Sum.inr ab.2])))

theorem totalDegree_twoHopPolyIm_le {L : ℕ} (ab : HopBasisIdx L × HopBasisIdx L) :
    (twoHopPolyIm ab).totalDegree ≤ 4 :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_mul _ _).trans
      (by linarith [totalDegree_hopPolyRe_le Sum.inl ab.1, totalDegree_hopPolyIm_le Sum.inr ab.2]))
    ((MvPolynomial.totalDegree_mul _ _).trans
      (by linarith [totalDegree_hopPolyIm_le Sum.inl ab.1, totalDegree_hopPolyRe_le Sum.inr ab.2])))

/-- Real-part `MvPolynomial` of a finite linear combination `∑ k ∈ S, c k * twoHopBasis (t k) p`. -/
def sumTwoHopPolyRe {L : ℕ} {α : Type*} (S : Finset α) (c : α → ℂ)
    (t : α → HopBasisIdx L × HopBasisIdx L) : MvPolynomial (PerturbIdx L) ℝ :=
  ∑ k ∈ S, (MvPolynomial.C (c k).re * twoHopPolyRe (t k) -
    MvPolynomial.C (c k).im * twoHopPolyIm (t k))

/-- Imaginary-part `MvPolynomial` of a finite linear combination
`∑ k ∈ S, c k * twoHopBasis (t k) p`. -/
def sumTwoHopPolyIm {L : ℕ} {α : Type*} (S : Finset α) (c : α → ℂ)
    (t : α → HopBasisIdx L × HopBasisIdx L) : MvPolynomial (PerturbIdx L) ℝ :=
  ∑ k ∈ S, (MvPolynomial.C (c k).re * twoHopPolyIm (t k) +
    MvPolynomial.C (c k).im * twoHopPolyRe (t k))

theorem eval_sumTwoHopPolyRe {L : ℕ} {α : Type*} (S : Finset α) (c : α → ℂ)
    (t : α → HopBasisIdx L × HopBasisIdx L) (p : (Fin L → ℂ) × (Fin L → ℂ)) :
    MvPolynomial.eval (perturbToReal L p).ofLp (sumTwoHopPolyRe S c t) =
      (∑ k ∈ S, c k * twoHopBasis (t k) p).re := by
  simp only [sumTwoHopPolyRe, map_sum, map_sub, map_mul, MvPolynomial.eval_C,
    eval_twoHopPolyRe, eval_twoHopPolyIm, Complex.re_sum, Complex.mul_re]

theorem eval_sumTwoHopPolyIm {L : ℕ} {α : Type*} (S : Finset α) (c : α → ℂ)
    (t : α → HopBasisIdx L × HopBasisIdx L) (p : (Fin L → ℂ) × (Fin L → ℂ)) :
    MvPolynomial.eval (perturbToReal L p).ofLp (sumTwoHopPolyIm S c t) =
      (∑ k ∈ S, c k * twoHopBasis (t k) p).im := by
  simp only [sumTwoHopPolyIm, map_sum, map_add, map_mul, MvPolynomial.eval_C,
    eval_twoHopPolyRe, eval_twoHopPolyIm, Complex.im_sum, Complex.mul_im]

theorem totalDegree_sumTwoHopPolyRe_le {L : ℕ} {α : Type*} (S : Finset α) (c : α → ℂ)
    (t : α → HopBasisIdx L × HopBasisIdx L) :
    (sumTwoHopPolyRe S c t).totalDegree ≤ 4 := by
  classical
  unfold sumTwoHopPolyRe
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_twoHopPolyRe_le (t k))
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_twoHopPolyIm_le (t k))

theorem totalDegree_sumTwoHopPolyIm_le {L : ℕ} {α : Type*} (S : Finset α) (c : α → ℂ)
    (t : α → HopBasisIdx L × HopBasisIdx L) :
    (sumTwoHopPolyIm S c t).totalDegree ≤ 4 := by
  classical
  unfold sumTwoHopPolyIm
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_twoHopPolyIm_le (t k))
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_twoHopPolyRe_le (t k))

end Papers.arxiv_2101_06907

end

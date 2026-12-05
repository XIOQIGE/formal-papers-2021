module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. Kaicher, "Low-rank decomposition
   for quantum simulations with complex basis functions", arXiv:2109.09404 (v1),
   https://arxiv.org/abs/2109.09404. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09404.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Normal Ordering, Integral Symmetries, and Eight-Fold Tensor Symmetry

This module formalizes the normal-ordering identity for the two-body fermionic Hamiltonian, the
conjugation and particle-exchange symmetries of two-electron overlap integrals, the derivation of
eight-fold symmetry from antisymmetrization and reality, the resulting properties of the flattened
interaction matrix, and a non-vacuity witness with genuinely complex-valued basis functions. All
results are proved using only the standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_09404.twoBodyOp_eq_normalOrdered_add_oneBody`: rewrites the two-body
  Hamiltonian into its normal-ordered quadratic-pair form plus a one-body correction.
- `Papers.arxiv_2109_09404.star_twoElectronIntegral` and
  `Papers.arxiv_2109_09404.twoElectronIntegral_swap`: complex-conjugation and particle-swap
  symmetries of `twoElectronIntegral`.
- `Papers.arxiv_2109_09404.antisymmetrizedTwoBody_swap_fst`,
  `Papers.arxiv_2109_09404.antisymmetrizedTwoBody_swap_snd`,
  `Papers.arxiv_2109_09404.star_antisymmetrizedTwoBody_of_conj`,
  `Papers.arxiv_2109_09404.isEightfoldSymmetric_of_real_antisymmetrizedTwoBody`, and
  `Papers.arxiv_2109_09404.isEightfoldSymmetric_of_real_twoElectronIntegral`: symmetry
  properties of `antisymmetrizedTwoBody` and deduction of `IsEightfoldSymmetric`.
- `Papers.arxiv_2109_09404.IsEightfoldSymmetric.swap_fst`, `.swap_snd`, `.swap_both`,
  `.particle_conj`, `.particle_conj_swap_fst`, `.particle_conj_swap_snd`,
  `.particle_conj_swap_both`, `.flattenTensor_isSymm`, `.flattenTensor_swap_transpose`,
  `.diag_eq_zero`, and `.trace_flattenTensor_eq_zero`: all eight symmetries and flattened matrix
  properties.
- `Papers.arxiv_2109_09404.exists_complex_basis_real_nonzero_eightfold`: explicit non-vacuity
  witness with genuinely complex single-particle basis functions and a nonzero real eight-fold
  symmetric interaction tensor.

## Source correspondence

- `kaicher_JMP_submission_1.tex` (`arXiv:2109.09404v1`), Section `\ref{low_rank}`:
  - Eqs. `\eqref{p1060}`–`\eqref{p1061}`: `twoBodyOp_eq_normalOrdered_add_oneBody`.
  - Eq. `\eqref{int2}`: `star_twoElectronIntegral`, `twoElectronIntegral_swap`.
  - Eqs. `\eqref{int0}` and `\eqref{p1078}`: `antisymmetrizedTwoBody_swap_fst`,
    `antisymmetrizedTwoBody_swap_snd`, `star_antisymmetrizedTwoBody_of_conj`,
    `isEightfoldSymmetric_of_real_twoElectronIntegral`, and the `IsEightfoldSymmetric` symmetry
    and flattened matrix lemmas.
-/

public section

namespace Papers.arxiv_2109_09404

open scoped BigOperators Matrix

section NormalOrdering

/-- Normal-ordering identity rewriting the two-body interaction operator as the reordered
quadratic-pair sum plus the one-body contraction correction. -/
theorem twoBodyOp_eq_normalOrdered_add_oneBody {N : ℕ} {A : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] {c : Fin N → A} (hc : IsFermionicCAR c)
    (h : Fin N → Fin N → Fin N → Fin N → ℂ) :
    twoBodyOp c h = normalOrderedTwoBodyOp c h + oneBodyOp c (oneBodyCorrection h) := by
  have hterm : ∀ p q r s : Fin N,
      star (c p) * star (c q) * c r * c s =
        star (c p) * c s * star (c q) * c r -
          if q = s then star (c p) * c r else 0 := by
    intro p q r s
    have hcre_ann :
        -(star (c q) * c s) = c s * star (c q) - if q = s then (1 : A) else 0 := by
      rw [eq_sub_of_add_eq (hc.anticomm_cre_ann q s), neg_sub]
    calc
      star (c p) * star (c q) * c r * c s
          = star (c p) * (star (c q) * (c r * c s)) := by simp only [mul_assoc]
      _ = star (c p) * (star (c q) * -(c s * c r)) := by rw [hc.ann_mul_swap r s]
      _ = star (c p) * (-(star (c q) * c s)) * c r := by
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = star (c p) * (c s * star (c q) - if q = s then (1 : A) else 0) * c r := by
            rw [hcre_ann]
      _ = star (c p) * c s * star (c q) * c r -
            star (c p) * (if q = s then (1 : A) else 0) * c r := by
            rw [mul_sub, sub_mul]
            simp only [mul_assoc]
      _ = star (c p) * c s * star (c q) * c r -
            if q = s then star (c p) * c r else 0 := by
            split_ifs <;> simp
  have hcorr :
      -((1 / 2 : ℂ) • ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
          h p q r s • (if q = s then star (c p) * c r else 0)) =
        ∑ p : Fin N, ∑ r : Fin N, oneBodyCorrection h p r • (star (c p) * c r) := by
    have hs : ∀ p q r : Fin N,
        (∑ s : Fin N, h p q r s • (if q = s then star (c p) * c r else 0)) =
          h p q r q • (star (c p) * c r) := by
      intro p q r
      rw [Finset.sum_eq_single q]
      · simp
      · intro s _ hsq
        simp [Ne.symm hsq]
      · simp
    simp_rw [hs]
    have hswap : ∀ p : Fin N,
        (∑ q : Fin N, ∑ r : Fin N, h p q r q • (star (c p) * c r)) =
          ∑ r : Fin N, (∑ q : Fin N, h p q r q) • (star (c p) * c r) := by
      intro p
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_smul]
    simp_rw [hswap]
    rw [← neg_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, oneBodyCorrection_def]
  rw [twoBodyOp_def, normalOrderedTwoBodyOp_def, oneBodyOp_def]
  simp_rw [hterm, smul_sub, Finset.sum_sub_distrib, smul_sub]
  rw [sub_eq_add_neg, hcorr]

end NormalOrdering

section IntegralSymmetries

/-- Complex conjugation of a two-electron overlap integral with a real potential swaps the
bra and ket orbital pairs. -/
theorem star_twoElectronIntegral {N : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (ψ : Fin N → X → ℂ) (V : X → X → ℝ)
    (p q r s : Fin N) :
    star (twoElectronIntegral μ ψ V p q r s) = twoElectronIntegral μ ψ V s r q p := by
  open scoped ComplexConjugate in
  rw [twoElectronIntegral_def, twoElectronIntegral_def]
  change starRingEnd ℂ
      (∫ r₁, (∫ r₂, star (ψ p r₁) * star (ψ q r₂) * (V r₁ r₂ : ℂ) * ψ s r₁ * ψ r r₂ ∂μ) ∂μ) =
    ∫ r₁, (∫ r₂, star (ψ s r₁) * star (ψ r r₂) * (V r₁ r₂ : ℂ) * ψ p r₁ * ψ q r₂ ∂μ) ∂μ
  rw [← integral_conj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r₁ ↦ ?_)
  dsimp only
  rw [← integral_conj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r₂ ↦ ?_)
  simp only [map_mul, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal]
  ring

/-- Particle-exchange symmetry of a two-electron overlap integral when the interaction potential
is symmetric and the integrand is integrable with respect to the product measure. -/
theorem twoElectronIntegral_swap {N : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.SFinite μ]
    (ψ : Fin N → X → ℂ) (V : X → X → ℝ) (hV : ∀ x y, V x y = V y x)
    (p q r s : Fin N)
    (hint : MeasureTheory.Integrable
      (fun z : X × X ↦
        star (ψ p z.1) * star (ψ q z.2) * (V z.1 z.2 : ℂ) * ψ s z.1 * ψ r z.2)
      (μ.prod μ)) :
    twoElectronIntegral μ ψ V p q r s = twoElectronIntegral μ ψ V q p s r := by
  rw [twoElectronIntegral_def, twoElectronIntegral_def]
  rw [MeasureTheory.integral_integral_swap (f := fun r₁ r₂ ↦
    star (ψ p r₁) * star (ψ q r₂) * (V r₁ r₂ : ℂ) * ψ s r₁ * ψ r r₂) hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r₂ ↦ ?_)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r₁ ↦ ?_)
  dsimp only
  rw [hV r₁ r₂]
  ring

end IntegralSymmetries

section AntisymmetrizedAndEightfold

/-- Swapping the first pair of indices negates `antisymmetrizedTwoBody`. -/
theorem antisymmetrizedTwoBody_swap_fst {N : ℕ}
    (v : Fin N → Fin N → Fin N → Fin N → ℂ) (p q r s : Fin N) :
    antisymmetrizedTwoBody v p q r s = -antisymmetrizedTwoBody v q p r s := by
  rw [antisymmetrizedTwoBody_def, antisymmetrizedTwoBody_def]
  ring

/-- Swapping the second pair of indices negates `antisymmetrizedTwoBody`. -/
theorem antisymmetrizedTwoBody_swap_snd {N : ℕ}
    (v : Fin N → Fin N → Fin N → Fin N → ℂ) (p q r s : Fin N) :
    antisymmetrizedTwoBody v p q r s = -antisymmetrizedTwoBody v p q s r := by
  rw [antisymmetrizedTwoBody_def, antisymmetrizedTwoBody_def]
  ring

/-- Conjugate symmetry of `v` transfers directly to `antisymmetrizedTwoBody v`. -/
theorem star_antisymmetrizedTwoBody_of_conj {N : ℕ}
    {v : Fin N → Fin N → Fin N → Fin N → ℂ}
    (hv : ∀ p q r s : Fin N, star (v p q r s) = v s r q p) (p q r s : Fin N) :
    star (antisymmetrizedTwoBody v p q r s) = antisymmetrizedTwoBody v s r q p := by
  rw [antisymmetrizedTwoBody_def, antisymmetrizedTwoBody_def]
  have hquarter : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by norm_num
  simp only [star_mul, star_sub, star_add, hquarter, hv]
  ring

/-- Any real tensor matching the antisymmetrization of a conjugate-symmetric four-index tensor
has eight-fold symmetry. -/
theorem isEightfoldSymmetric_of_real_antisymmetrizedTwoBody {N : ℕ}
    {v : Fin N → Fin N → Fin N → Fin N → ℂ}
    (hv : ∀ p q r s : Fin N, star (v p q r s) = v s r q p)
    {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : ∀ p q r s : Fin N, (h p q r s : ℂ) = antisymmetrizedTwoBody v p q r s) :
    IsEightfoldSymmetric h := by
  rw [isEightfoldSymmetric_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro p q r s
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg, hh p q r s, hh q p r s, antisymmetrizedTwoBody_swap_fst]
  · intro p q r s
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg, hh p q r s, hh p q s r, antisymmetrizedTwoBody_swap_snd]
  · intro p q r s
    apply Complex.ofReal_injective
    have hconj : star (h p q r s : ℂ) = (h p q r s : ℂ) := Complex.conj_ofReal _
    calc
      (h p q r s : ℂ) = star (h p q r s : ℂ) := hconj.symm
      _ = star (antisymmetrizedTwoBody v p q r s) := by rw [hh p q r s]
      _ = antisymmetrizedTwoBody v s r q p := star_antisymmetrizedTwoBody_of_conj hv p q r s
      _ = (h s r q p : ℂ) := (hh s r q p).symm

/-- Any real tensor matching the antisymmetrized two-electron overlap integrals has eight-fold
symmetry. -/
theorem isEightfoldSymmetric_of_real_twoElectronIntegral {N : ℕ} {X : Type*}
    [MeasurableSpace X] (μ : MeasureTheory.Measure X) (ψ : Fin N → X → ℂ) (V : X → X → ℝ)
    {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : ∀ p q r s : Fin N,
      (h p q r s : ℂ) = antisymmetrizedTwoBody (twoElectronIntegral μ ψ V) p q r s) :
    IsEightfoldSymmetric h :=
  isEightfoldSymmetric_of_real_antisymmetrizedTwoBody (star_twoElectronIntegral μ ψ V) hh

/-- Antisymmetry of an eight-fold symmetric tensor under swapping the first pair of indices. -/
theorem IsEightfoldSymmetric.swap_fst {N : ℕ} {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : IsEightfoldSymmetric h) (p q r s : Fin N) :
    h p q r s = -h q p r s :=
  (isEightfoldSymmetric_iff h).mp hh |>.1 p q r s

/-- Antisymmetry of an eight-fold symmetric tensor under swapping the second pair of indices. -/
theorem IsEightfoldSymmetric.swap_snd {N : ℕ} {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : IsEightfoldSymmetric h) (p q r s : Fin N) :
    h p q r s = -h p q s r :=
  (isEightfoldSymmetric_iff h).mp hh |>.2.1 p q r s

/-- Invariance of an eight-fold symmetric tensor under simultaneously swapping both pairs of
indices. -/
theorem IsEightfoldSymmetric.swap_both {N : ℕ} {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : IsEightfoldSymmetric h) (p q r s : Fin N) :
    h p q r s = h q p s r := by
  rw [hh.swap_fst p q r s, hh.swap_snd q p r s, neg_neg]

/-- Particle-conjugation symmetry `h p q r s = h s r q p` of an eight-fold symmetric tensor. -/
theorem IsEightfoldSymmetric.particle_conj {N : ℕ} {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : IsEightfoldSymmetric h) (p q r s : Fin N) :
    h p q r s = h s r q p :=
  (isEightfoldSymmetric_iff h).mp hh |>.2.2 p q r s

/-- Particle-conjugation combined with swapping the first conjugated pair:
`h p q r s = -h r s q p`. -/
theorem IsEightfoldSymmetric.particle_conj_swap_fst {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h) (p q r s : Fin N) :
    h p q r s = -h r s q p := by
  rw [hh.particle_conj p q r s, hh.swap_fst s r q p]

/-- Particle-conjugation combined with swapping the second conjugated pair:
`h p q r s = -h s r p q`. -/
theorem IsEightfoldSymmetric.particle_conj_swap_snd {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h) (p q r s : Fin N) :
    h p q r s = -h s r p q := by
  rw [hh.particle_conj p q r s, hh.swap_snd s r q p]

/-- Particle-conjugation combined with swapping both conjugated pairs:
`h p q r s = h r s p q`. -/
theorem IsEightfoldSymmetric.particle_conj_swap_both {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h) (p q r s : Fin N) :
    h p q r s = h r s p q := by
  rw [hh.particle_conj p q r s, hh.swap_both s r q p]

/-- Flattening an eight-fold symmetric tensor yields a symmetric matrix
`h_{ps,qr} = h_{qr,ps}`. -/
theorem IsEightfoldSymmetric.flattenTensor_isSymm {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h) :
    (flattenTensor h).IsSymm := by
  ext ⟨p, s⟩ ⟨q, r⟩
  simp only [Matrix.transpose_apply, flattenTensor_apply]
  exact (hh.swap_both p q r s).symm

/-- Flattening an eight-fold symmetric tensor satisfies the simultaneous pair-transpose identity
`h_{ps,qr} = h_{sp,rq}`. -/
theorem IsEightfoldSymmetric.flattenTensor_swap_transpose {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h)
    (p q r s : Fin N) :
    flattenTensor h (p, s) (q, r) = flattenTensor h (s, p) (r, q) := by
  simp only [flattenTensor_apply]
  exact hh.particle_conj p q r s

/-- Diagonal entries `h p p s s` of an eight-fold symmetric tensor vanish. -/
theorem IsEightfoldSymmetric.diag_eq_zero {N : ℕ} {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hh : IsEightfoldSymmetric h) (p s : Fin N) :
    h p p s s = 0 := by
  linarith [hh.swap_fst p p s s]

/-- The flattened matrix of an eight-fold symmetric tensor is traceless. -/
theorem IsEightfoldSymmetric.trace_flattenTensor_eq_zero {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h) :
    (flattenTensor h).trace = 0 := by
  simp [Matrix.trace, flattenTensor_apply, hh.diag_eq_zero]

end AntisymmetrizedAndEightfold

section NonVacuity

/-- Non-vacuity witness showing that genuinely complex-valued single-particle basis functions
and a symmetric real potential can produce a real, nonzero, eight-fold symmetric antisymmetrized
two-body tensor. -/
theorem exists_complex_basis_real_nonzero_eightfold :
    ∃ (ψ : Fin 2 → Fin 4 → ℂ) (V : Fin 4 → Fin 4 → ℝ),
      ψ 0 1 ∉ Set.range Complex.ofReal ∧
        (∀ x y, V x y = V y x) ∧
        ∃ h : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ,
          (∀ p q r s, (h p q r s : ℂ) =
            antisymmetrizedTwoBody
              (twoElectronIntegral MeasureTheory.Measure.count ψ V) p q r s) ∧
          IsEightfoldSymmetric h ∧ h 0 1 0 1 ≠ 0 := by
  let ψ : Fin 2 → Fin 4 → ℂ := fun p k ↦
    if p = 0 then Complex.I ^ (k : ℕ) else (-Complex.I) ^ (k : ℕ)
  let V : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
  have hnonreal : ψ 0 1 ∉ Set.range Complex.ofReal := by
    rintro ⟨x, hx⟩
    have him := congrArg Complex.im hx
    simp [ψ] at him
  have hsum : ∀ p s : Fin 2,
      (∑ k : Fin 4, star (ψ p k) * ψ s k) = if p = s then (4 : ℂ) else 0 := by
    intro p s
    fin_cases p <;> fin_cases s <;>
      simp [ψ, Fin.sum_univ_four, pow_succ, Complex.ext_iff] <;> norm_num
  have hv : ∀ p q r s : Fin 2,
      twoElectronIntegral MeasureTheory.Measure.count ψ V p q r s =
        if p = s ∧ q = r then (16 : ℂ) else 0 := by
    intro p q r s
    rw [twoElectronIntegral_def]
    simp only [MeasureTheory.integral_count, V, Complex.ofReal_one, mul_one]
    have hfac :
        (∑ r₁ : Fin 4, ∑ r₂ : Fin 4, star (ψ p r₁) * star (ψ q r₂) * ψ s r₁ * ψ r r₂) =
          (∑ r₁ : Fin 4, star (ψ p r₁) * ψ s r₁) * (∑ r₂ : Fin 4, star (ψ q r₂) * ψ r r₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      ring
    rw [hfac, hsum p s, hsum q r]
    by_cases hps : p = s <;> by_cases hqr : q = r <;> simp [hps, hqr]; norm_num
  let h : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun p q r s ↦
    (4 : ℝ) * ((if p = s ∧ q = r then 1 else 0) - (if q = s ∧ p = r then 1 else 0) +
      (if q = r ∧ p = s then 1 else 0) - (if p = r ∧ q = s then 1 else 0))
  have hh : ∀ p q r s,
      (h p q r s : ℂ) =
        antisymmetrizedTwoBody (twoElectronIntegral MeasureTheory.Measure.count ψ V) p q r s := by
    intro p q r s
    rw [antisymmetrizedTwoBody_def, hv p q r s, hv q p r s, hv q p s r, hv p q s r]
    simp only [h]
    push_cast
    split_ifs <;> norm_num
  have h8 : IsEightfoldSymmetric h :=
    isEightfoldSymmetric_of_real_twoElectronIntegral MeasureTheory.Measure.count ψ V hh
  have h0101 : h 0 1 0 1 ≠ 0 := by
    simp only [h]
    norm_num
  exact ⟨ψ, V, hnonreal, fun _ _ ↦ rfl, h, hh, h8, h0101⟩

end NonVacuity

end Papers.arxiv_2109_09404

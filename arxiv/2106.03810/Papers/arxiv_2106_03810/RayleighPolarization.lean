module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. A. Issa, B. Mourad, H. Abbass, "New
   applications to combinatorics and invariant matrix norms of an integral representation of
   natural powers of the numerical values", arXiv:2106.03810 (v1),
   https://arxiv.org/abs/2106.03810. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.ComplexSphereMoments
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Papers.arxiv_2106_03810.SphereRayleigh

import PaperLib.Analysis.InnerProductSpace.SymmetricPowerMoments
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# General `k`-Matrix Rayleigh Polarization and Exact Value of `Φ'_{2k}`

Multivariate polynomial Rayleigh polarization (`rayleighMvPoly`, `rayleighExpansionMvPoly`),
coefficient extraction, alternating subset-sum polarization formulas for `k`-matrix Rayleigh
product integrals against `complexSphereMeasure n`, and the exact symmetric-power trace formulas
for `Φ'_{2k}(A)^{2k}` and `Φ'_{2k}(A)` under standard Lean axioms for `arXiv:2106.03810v1`.

## Main declarations

- Multivariate Rayleigh polynomial and polarization: `rayleighMvPoly`, `rayleighMvPoly_def`,
  `rayleighMvPoly_coeff`, `rayleighMvPoly_eval`, `rayleighExpansionMvPoly`,
  `rayleighExpansionMvPoly_def`, `rayleighMvPoly_eq_rayleighExpansionMvPoly`,
  `integral_prod_rayleigh_eq_coeff_mvPolynomial`,
  `factorial_mul_integral_prod_rayleigh_eq_sum_subset`,
  `integral_norm_inner_pow_eq_sum_subset`.
- `k`-matrix polarization and `Φ'_{2k}`: `rayleighMvPoly_eval_eq_sum_piAntidiag`,
  `rayleighMvPoly_eval_eq_trace_symm`, `integral_prod_rayleighFn_eq_coeff`,
  `factorial_mul_integral_prod_rayleighFn_eq_sum_subset`,
  `integral_prod_rayleighFn_eq_sum_subset_trace_symm`, `integral_prod_rayleighFn_le_eq_pad_one`,
  `phiPrime_even_pow_eq_integral_prod_rayleighFn`, `phiPrime_even_pow_eq_sum_subset_trace_symm`,
  `phiPrime_even_eq_sum_subset_trace_symm`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.03810v1`, and `\label{mg}`).

## Formalization Notes

None in these results; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2106_03810

/-! ### Multivariate Polynomial Rayleigh Polarization -/

private lemma inner_toLp_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ⟪z, WithLp.toLp 2 (A *ᵥ z)⟫_ℂ =
      ∑ p : Fin n × Fin n, A p.1 p.2 * (z p.2 * star (z p.1)) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply]
  change (∑ j : Fin n, A i j * z j) * star (z i) = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma continuous_prod_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_sum_finset μ s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hadd, integral_add (hf a (Finset.mem_insert_self a s)) hs,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma mul_star_self_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Multivariate polynomial in `MvPolynomial (Fin m) ℂ` obtained by integrating
`(∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C ⟪ξ.val, (A i).toEuclideanLin ξ.val⟫_ℂ) ^ m`
coefficientwise against `complexSphereMeasure n`. -/
def rayleighMvPoly (n m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  ∑ d ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag m,
    MvPolynomial.monomial d
      (∫ ξ, ((∑ i : Fin m, MvPolynomial.X i *
        MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m).coeff d
        ∂(complexSphereMeasure n))

/-- Definitional expansion of `rayleighMvPoly`. -/
theorem rayleighMvPoly_def (n m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    rayleighMvPoly n m A =
      ∑ d ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag m,
        MvPolynomial.monomial d
          (∫ ξ, ((∑ i : Fin m, MvPolynomial.X i *
            MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m).coeff d
            ∂(complexSphereMeasure n)) := by
  rfl

private lemma isHomogeneous_rayleighLinearForm {n m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ((∑ i : Fin m, MvPolynomial.X i *
      MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m).IsHomogeneous m := by
  have h1 : (∑ i : Fin m, MvPolynomial.X i *
      MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ).IsHomogeneous 1 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    rw [mul_comm]
    exact MvPolynomial.isHomogeneous_C_mul_X _ _
  simpa only [one_mul] using h1.pow m

private lemma support_rayleighLinearForm_pow_subset {n m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ((∑ i : Fin m, MvPolynomial.X i *
      MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m).support ⊆
      (Finset.univ : Finset (Fin m)).finsuppAntidiag m := by
  intro d hd
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, Finset.subset_univ _⟩
  have hdeg := (isHomogeneous_rayleighLinearForm A ξ) (Finsupp.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at hdeg
  simpa [Finsupp.sum_fintype] using hdeg

/-- Coefficient formula for `rayleighMvPoly n m A` at multi-index `d : Fin m →₀ ℕ`. -/
@[simp]
theorem rayleighMvPoly_coeff (n m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (d : Fin m →₀ ℕ) :
    (rayleighMvPoly n m A).coeff d =
      ∫ ξ, ((∑ i : Fin m, MvPolynomial.X i *
        MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m).coeff d
        ∂(complexSphereMeasure n) := by
  rw [rayleighMvPoly_def, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag m
  · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
  · have hzero : (∑ e ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag m,
        if e = d then ∫ ξ, ((∑ i : Fin m, MvPolynomial.X i *
          MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m).coeff e
          ∂(complexSphereMeasure n)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [ite_eq_right_iff]
      rintro rfl
      exact absurd he hd
    rw [hzero]
    symm
    refine integral_eq_zero_of_ae (ae_of_all _ fun ξ ↦ ?_)
    exact MvPolynomial.notMem_support_iff.1
      (fun hmem ↦ hd (support_rayleighLinearForm_pow_subset A ξ hmem))

/-- Evaluation of `rayleighMvPoly n m A` at `x : Fin m → ℂ` equals the spherical integral of
`(∑ i, x i * ⟨ξ, A_i ξ⟩)^m`. -/
@[simp]
theorem rayleighMvPoly_eval (n m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin m → ℂ) :
    MvPolynomial.eval x (rayleighMvPoly n m A) =
      ∫ ξ, (∑ i : Fin m, x i * ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m
        ∂(complexSphereMeasure n) := by
  have hint_coeff (d : Fin m →₀ ℕ) :
      Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ((∑ i : Fin m, MvPolynomial.X i *
          MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m).coeff d *
          (∏ i : Fin m, x i ^ d i)) (complexSphereMeasure n) := by
    have heq_f : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ((∑ i : Fin m, MvPolynomial.X i *
          MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m).coeff d =
          ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) m,
            if (fun i ↦ d i) = α then
              (Nat.multinomial Finset.univ α : ℂ) *
                ∏ i : Fin m, ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ ^ α i
            else 0 := by
      intro ξ
      have hexp : (∑ i : Fin m, MvPolynomial.X i *
          MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m =
          ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) m,
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α)
              ((Nat.multinomial Finset.univ α : ℂ) *
                ∏ i : Fin m, ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ ^ α i) := by
        rw [Finset.sum_pow_eq_sum_piAntidiag]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp_rw [mul_pow, Finset.prod_mul_distrib, ← MvPolynomial.C_pow,
          ← map_prod MvPolynomial.C]
        have hX : (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) ^ α i) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := by
          simp_rw [MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_sum_one]
          have hsum_eq : (∑ i : Fin m, Finsupp.single i (α i)) =
              Finsupp.equivFunOnFinite.symm α := by
            ext j
            have haux : ∀ s : Finset (Fin m),
                (∑ i ∈ s, Finsupp.single i (α i)) j = if j ∈ s then α j else 0 := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih =>
                rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
                by_cases haj : a = j
                · subst haj
                  simp [ha]
                · simp [haj, Ne.symm haj]
            simpa using haux Finset.univ
          rw [hsum_eq]
        rw [hX, mul_comm (MvPolynomial.monomial _ 1), MvPolynomial.C_mul_monomial, mul_one,
          ← map_natCast MvPolynomial.C, MvPolynomial.C_mul_monomial]
      rw [hexp, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MvPolynomial.coeff_monomial]
      by_cases h : Finsupp.equivFunOnFinite.symm α = d
      · have h' : (fun i ↦ d i) = α := by rw [← h]; rfl
        simp only [h, ↓reduceIte, h']
      · have h' : (fun i ↦ d i) ≠ α := fun heq ↦ h (by ext i; exact (congrFun heq i).symm)
        simp only [h, ↓reduceIte, h']
    simp_rw [heq_f]
    have hcont_sum : ∀ s : Finset (Fin m → ℕ),
        Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ∑ α ∈ s, if (fun i ↦ d i) = α then
            (Nat.multinomial Finset.univ α : ℂ) *
              ∏ i : Fin m, ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ ^ α i
          else 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert α s hα ih =>
        simp_rw [Finset.sum_insert hα]
        refine Continuous.add ?_ ih
        by_cases hda : (fun i ↦ d i) = α
        · simp only [hda, ↓reduceIte]
          refine continuous_const.mul (continuous_prod_finset Finset.univ fun i _ ↦ ?_)
          exact ((rayleighFn n (A i)).continuous.pow (α i))
        · simp only [hda, ↓reduceIte]
          exact continuous_const
    exact integrable_complexSphereMeasure_of_continuous ((hcont_sum _).mul continuous_const)
  rw [MvPolynomial.eval_eq']
  simp_rw [rayleighMvPoly_coeff]
  have hsub : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ((∑ i : Fin m, MvPolynomial.X i *
        MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m).support ⊆
        (Finset.univ : Finset (Fin m)).finsuppAntidiag m :=
    support_rayleighLinearForm_pow_subset A
  have hsum_eq : (∑ d ∈ (rayleighMvPoly n m A).support,
      (∫ ξ, ((∑ i : Fin m, MvPolynomial.X i *
        MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m).coeff d
        ∂(complexSphereMeasure n)) * ∏ i : Fin m, x i ^ d i) =
      ∑ d ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag m,
        ∫ ξ, ((∑ i : Fin m, MvPolynomial.X i *
          MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m).coeff d *
          (∏ i : Fin m, x i ^ d i) ∂(complexSphereMeasure n) := by
    have hsupp_sub : (rayleighMvPoly n m A).support ⊆
        (Finset.univ : Finset (Fin m)).finsuppAntidiag m := by
      intro d hd
      by_contra hnot
      have hc0 : (rayleighMvPoly n m A).coeff d = 0 := by
        rw [rayleighMvPoly_coeff]
        exact integral_eq_zero_of_ae (ae_of_all _ fun ξ ↦
          MvPolynomial.notMem_support_iff.1 fun hmem ↦ hnot (hsub ξ hmem))
      exact (MvPolynomial.mem_support_iff.1 hd) hc0
    rw [Finset.sum_subset hsupp_sub]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← integral_mul_const]
    · intro d _ hd_not
      rw [← rayleighMvPoly_coeff, MvPolynomial.notMem_support_iff.1 hd_not, zero_mul]
  rw [hsum_eq, ← integral_finsetSum _ fun d _ ↦ hint_coeff d]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have heval_ξ : (∑ i : Fin m, x i * ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m =
      MvPolynomial.eval x ((∑ i : Fin m, MvPolynomial.X i *
        MvPolynomial.C ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m) := by
    simp only [map_pow, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [heval_ξ, MvPolynomial.eval_eq']
  refine (Finset.sum_subset (hsub ξ) fun d _ hd_not ↦ ?_).symm
  rw [MvPolynomial.notMem_support_iff.1 hd_not, zero_mul]

/-- Explicit combinatorial polynomial in `MvPolynomial (Fin m) ℂ` representing the Rayleigh power
expansion of `∑ i, X i • A i`. -/
def rayleighExpansionMvPoly (n m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) m,
    if (fun i ↦ ∑ r : Fin n, α (r, i)) = (fun i ↦ ∑ c : Fin n, α (i, c)) then
      MvPolynomial.C
        ((Nat.multinomial Finset.univ α : ℂ) *
          (((Nat.factorial (n - 1) *
            ∏ i : Fin n, Nat.factorial (∑ r : Fin n, α (r, i)) : ℕ) : ℂ) /
            (Nat.factorial (n - 1 + m) : ℂ))) *
        ∏ p : Fin n × Fin n,
          (∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (A i p.1 p.2)) ^ α p
    else 0

/-- Definitional expansion of `rayleighExpansionMvPoly`. -/
theorem rayleighExpansionMvPoly_def (n m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    rayleighExpansionMvPoly n m A =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) m,
        if (fun i ↦ ∑ r : Fin n, α (r, i)) = (fun i ↦ ∑ c : Fin n, α (i, c)) then
          MvPolynomial.C
            ((Nat.multinomial Finset.univ α : ℂ) *
              (((Nat.factorial (n - 1) *
                ∏ i : Fin n, Nat.factorial (∑ r : Fin n, α (r, i)) : ℕ) : ℂ) /
                (Nat.factorial (n - 1 + m) : ℂ))) *
            ∏ p : Fin n × Fin n,
              (∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (A i p.1 p.2)) ^ α p
        else 0 := by
  rfl

/-- Equality of `rayleighMvPoly n m A` and `rayleighExpansionMvPoly n m A` as multivariate
polynomials when `0 < n`, proved via `MvPolynomial.funext` and
`MeasureTheory.integral_complexSphere_rayleigh_pow_eq_sum`. -/
theorem rayleighMvPoly_eq_rayleighExpansionMvPoly {n : ℕ} (hn : 0 < n) (m : ℕ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    rayleighMvPoly n m A = rayleighExpansionMvPoly n m A := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [rayleighMvPoly_eval]
  have hlin : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (∑ i : Fin m, x i * ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m) =
      fun ξ ↦ ⟪ξ.val, WithLp.toLp 2 ((∑ i : Fin m, x i • A i) *ᵥ ξ.val)⟫_ℂ ^ m := by
    ext ξ
    congr 1
    simp only [inner_toLp_mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hlin, integral_complexSphere_rayleigh_pow_eq_sum hn (∑ i : Fin m, x i • A i) m,
    rayleighExpansionMvPoly_def, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs with hbal
  · simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sum, MvPolynomial.eval_X,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp

private lemma card_filter_eq_one_iff_bijective {m : ℕ} (f : Fin m → Fin m) :
    (∀ i : Fin m, (Finset.univ.filter fun j ↦ f j = i).card = 1) ↔ Function.Bijective f := by
  rw [Fintype.bijective_iff_surjective_and_card]
  simp only [and_true]
  constructor
  · intro h i
    have hpos : 0 < (Finset.univ.filter fun j ↦ f j = i).card := by rw [h i]; exact one_pos
    obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
    exact ⟨j, (Finset.mem_filter.1 hj).2⟩
  · intro hsurj i
    have hinj : Function.Injective f :=
      (Fintype.bijective_iff_injective_and_card f).1
        ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, rfl⟩) |>.1
    obtain ⟨j, rfl⟩ := hsurj i
    have hfilt : (Finset.univ.filter fun k ↦ f k = f j) = {j} := by
      ext k
      simp [hinj.eq_iff]
    rw [hfilt, Finset.card_singleton]

private lemma sum_bijective_eq_factorial {R : Type*} [CommRing R] {m : ℕ}
    (g : (Fin m → Fin m) → R) (hg : ∀ f : Fin m → Fin m, Function.Bijective f → g f = g id) :
    (∑ f : Fin m → Fin m, if Function.Bijective f then g f else 0) =
      (Nat.factorial m : R) * g id := by
  classical
  have hcongr : (∑ f : Fin m → Fin m, if Function.Bijective f then g f else 0) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin m ↦ Function.Bijective f), g id := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun f hf ↦ hg f (Finset.mem_filter.1 hf).2
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun f : Fin m → Fin m ↦ Function.Bijective f)).card =
      Nat.factorial m := by
    rw [← Fintype.card_subtype]
    trans Fintype.card (Equiv.Perm (Fin m))
    · refine Fintype.card_congr
        { toFun := fun f ↦ Equiv.ofBijective f.1 f.2
          invFun := fun e ↦ ⟨e, e.bijective⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun e ↦ by ext; rfl }
    · rw [Fintype.card_perm, Fintype.card_fin]
  rw [hcard]

/-- **Multivariate polynomial Rayleigh polarization (coefficient extraction).** For any
`A : Fin m → Matrix (Fin n) (Fin n) ℂ`,
`∫ ξ, (∏ i : Fin m, ⟨A_i ξ, ξ⟩) dσ(ξ)` equals `(Nat.factorial m : ℂ)⁻¹` times the coefficient
of `∏ i : Fin m, MvPolynomial.X i` in `rayleighMvPoly n m A`. -/
theorem integral_prod_rayleigh_eq_coeff_mvPolynomial (n m : ℕ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    ∫ ξ, (∏ i : Fin m, ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ∂(complexSphereMeasure n) =
      (Nat.factorial m : ℂ)⁻¹ *
        (rayleighMvPoly n m A).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
  let P₂ : MvPolynomial (Fin m) ℂ :=
    ∑ f : Fin m → Fin m,
      MvPolynomial.C
        (∫ ξ, (∏ j : Fin m, ⟪ξ.val, WithLp.toLp 2 (A (f j) *ᵥ ξ.val)⟫_ℂ)
          ∂(complexSphereMeasure n)) *
        ∏ j : Fin m, MvPolynomial.X (f j)
  have hint_f (f : Fin m → Fin m) :
      Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ∏ j : Fin m, ⟪ξ.val, WithLp.toLp 2 (A (f j) *ᵥ ξ.val)⟫_ℂ)
        (complexSphereMeasure n) :=
    integrable_complexSphereMeasure_of_continuous
      (continuous_prod_finset Finset.univ fun j _ ↦ (rayleighFn n (A (f j))).continuous)
  have hpoly_eq : rayleighMvPoly n m A = P₂ := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [rayleighMvPoly_eval]
    have hpow : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∑ i : Fin m, x i * ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ m =
          ∑ f : Fin m → Fin m,
            (∏ j : Fin m, x (f j)) *
              (∏ j : Fin m, ⟪ξ.val, WithLp.toLp 2 (A (f j) *ᵥ ξ.val)⟫_ℂ) := by
      intro ξ
      rw [Finset.sum_pow']
      simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
    simp_rw [hpow]
    rw [integral_finsetSum _ fun f _ ↦ (hint_f f).const_mul _]
    simp only [integral_const_mul, P₂, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
      MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun f _ ↦ mul_comm _ _
  let d₁ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ 1
  have hcoeff : (rayleighMvPoly n m A).coeff d₁ =
      (Nat.factorial m : ℂ) *
        ∫ ξ, (∏ i : Fin m, ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ)
          ∂(complexSphereMeasure n) := by
    rw [hpoly_eq]
    simp only [P₂, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    have hterm : ∀ f : Fin m → Fin m,
        (∫ ξ, (∏ j : Fin m, ⟪ξ.val, WithLp.toLp 2 (A (f j) *ᵥ ξ.val)⟫_ℂ)
            ∂(complexSphereMeasure n)) *
          (∏ j : Fin m, (MvPolynomial.X (f j) : MvPolynomial (Fin m) ℂ)).coeff d₁ =
          if Function.Bijective f then
            ∫ ξ, (∏ j : Fin m, ⟪ξ.val, WithLp.toLp 2 (A (f j) *ᵥ ξ.val)⟫_ℂ)
              ∂(complexSphereMeasure n)
          else 0 := by
      intro f
      have hX_prod : (∏ j : Fin m, (MvPolynomial.X (f j) : MvPolynomial (Fin m) ℂ)) =
          MvPolynomial.monomial (∑ j : Fin m, Finsupp.single (f j) 1) 1 :=
        (MvPolynomial.monomial_sum_one Finset.univ (fun j ↦ Finsupp.single (f j) 1)).symm
      rw [hX_prod, MvPolynomial.coeff_monomial]
      have hsupp_eq : (∑ j : Fin m, Finsupp.single (f j) 1 = d₁) ↔ Function.Bijective f := by
        rw [← card_filter_eq_one_iff_bijective, Finsupp.ext_iff]
        refine forall_congr' fun i ↦ ?_
        have hsum_card : ∀ s : Finset (Fin m),
            (∑ j ∈ s, Finsupp.single (f j) 1) i = (s.filter fun j ↦ f j = i).card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.filter_insert]
            by_cases hfa : f a = i
            · simp [hfa, Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_filter.1 h).1),
                add_comm]
            · simp [hfa]
        rw [hsum_card Finset.univ]
        change (Finset.univ.filter fun j ↦ f j = i).card = 1 ↔ _
        exact Iff.rfl
      simp only [hsupp_eq]
      split_ifs <;> simp
    simp_rw [hterm]
    refine sum_bijective_eq_factorial _ fun f hf ↦ ?_
    congr 1
    ext ξ
    exact Fintype.prod_bijective f hf _ _ fun _ ↦ rfl
  rw [hcoeff, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    one_mul]

/-- **Multivariate polynomial Rayleigh polarization (alternating subset sum).** For any
`A : Fin m → Matrix (Fin n) (Fin n) ℂ`,
`m! ∫ ∏ i, ⟨A_i ξ, ξ⟩ dσ(ξ) = ∑ S, (-1)^(m - |S|) ∫ ⟨(∑ i ∈ S, A_i) ξ, ξ⟩^m dσ(ξ)`. -/
theorem factorial_mul_integral_prod_rayleigh_eq_sum_subset (n m : ℕ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    (Nat.factorial m : ℂ) *
        ∫ ξ, (∏ i : Fin m, ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ∂(complexSphereMeasure n) =
      ∑ S : Finset (Fin m),
        (-1 : ℂ) ^ (m - S.card) *
          ∫ ξ, ⟪ξ.val, WithLp.toLp 2 ((∑ i ∈ S, A i) *ᵥ ξ.val)⟫_ℂ ^ m
            ∂(complexSphereMeasure n) := by
  have hpoly : (∑ S : Finset (Fin m),
      (-1 : MvPolynomial (Fin m) ℂ) ^ (m - S.card) * (∑ i ∈ S, MvPolynomial.X i) ^ m) =
      (Nat.factorial m : MvPolynomial (Fin m) ℂ) * ∏ i : Fin m, MvPolynomial.X i := by
    refine MvPolynomial.funext fun x ↦ ?_
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, map_prod,
      MvPolynomial.eval_X]
    have hexp : ∀ S : Finset (Fin m),
        (-1 : ℂ) ^ (m - S.card) * (∑ i ∈ S, x i) ^ m =
          ∑ f : Fin m → Fin m,
            (if Finset.univ.image f ⊆ S then (-1 : ℂ) ^ (m - S.card) else 0) *
              (∏ j : Fin m, x (f j)) := by
      intro S
      have hpi : (Fintype.piFinset fun _ : Fin m ↦ S) =
          Finset.univ.filter (fun f : Fin m → Fin m ↦ Finset.univ.image f ⊆ S) := by
        ext f
        simp [Finset.subset_iff]
      rw [Finset.sum_pow', hpi, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have hinner : ∀ f : Fin m → Fin m,
        (∑ S : Finset (Fin m),
          if Finset.univ.image f ⊆ S then (-1 : ℂ) ^ (m - S.card) else 0) =
          if Function.Bijective f then 1 else 0 := by
      intro f
      let I : Finset (Fin m) := Finset.univ.image f
      have hbij : (∑ S : Finset (Fin m),
          if I ⊆ S then (-1 : ℂ) ^ (m - S.card) else 0) =
          ∑ t ∈ (Iᶜ).powerset, (-1 : ℂ) ^ t.card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun S _ ↦ Sᶜ)
          (fun S hS ↦ Finset.mem_powerset.2
            (Finset.compl_subset_compl.2 (Finset.mem_filter.1 hS).2))
          (fun S₁ _ S₂ _ h ↦ compl_injective h)
          (fun t ht ↦ ⟨tᶜ, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha ↦
            Finset.mem_compl.2 fun hat ↦
              (Finset.mem_compl.1 (Finset.mem_powerset.1 ht hat)) ha⟩, compl_compl t⟩)
          (fun S _ ↦ by
            congr 1
            rw [Finset.card_compl, Fintype.card_fin])
      have hprod : (∑ t ∈ (Iᶜ).powerset, (-1 : ℂ) ^ t.card) =
          ∏ _i ∈ Iᶜ, (-1 + 1 : ℂ) := by
        have h := Finset.prod_add (fun _ : Fin m ↦ (-1 : ℂ)) (fun _ : Fin m ↦ (1 : ℂ)) (Iᶜ)
        simpa using h.symm
      rw [hbij, hprod]
      simp only [neg_add_cancel, Finset.prod_const, zero_pow_eq, Finset.card_eq_zero]
      have hiff : Iᶜ = ∅ ↔ Function.Bijective f := by
        rw [Finset.compl_eq_empty_iff, Fintype.bijective_iff_surjective_and_card,
          Finset.eq_univ_iff_forall]
        simp [I, Function.Surjective]
      simp only [hiff]
    simp_rw [hinner]
    have hite : (∑ f : Fin m → Fin m,
        (if Function.Bijective f then (1 : ℂ) else 0) * (∏ j : Fin m, x (f j))) =
        ∑ f : Fin m → Fin m, if Function.Bijective f then (∏ j : Fin m, x (f j)) else 0 := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> simp
    rw [hite]
    exact sum_bijective_eq_factorial _ fun f hf ↦
      Fintype.prod_bijective f hf (fun j ↦ x (f j)) (fun j ↦ x (id j)) fun _ ↦ rfl
  have hpointwise : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (Nat.factorial m : ℂ) * (∏ i : Fin m, ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) =
        ∑ S : Finset (Fin m),
          (-1 : ℂ) ^ (m - S.card) *
            ⟪ξ.val, WithLp.toLp 2 ((∑ i ∈ S, A i) *ᵥ ξ.val)⟫_ℂ ^ m := by
    intro ξ
    have hev := congrArg
      (MvPolynomial.eval fun i : Fin m ↦ ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) hpoly
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, map_prod,
      MvPolynomial.eval_X] at hev
    rw [← hev]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 2
    simp only [inner_toLp_mulVec, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hint_sub (S : Finset (Fin m)) :
      Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (-1 : ℂ) ^ (m - S.card) *
          ⟪ξ.val, WithLp.toLp 2 ((∑ i ∈ S, A i) *ᵥ ξ.val)⟫_ℂ ^ m)
        (complexSphereMeasure n) :=
    integrable_complexSphereMeasure_of_continuous
      (continuous_const.mul ((rayleighFn n (∑ i ∈ S, A i)).continuous.pow m))
  simp_rw [← integral_const_mul]
  rw [integral_congr_ae (ae_of_all _ hpointwise),
    integral_finsetSum _ fun S _ ↦ hint_sub S]

/-- **Polarized symmetric-power trace formula for spherical Rayleigh modulus moments.**
For `0 < n`, any `A : Matrix (Fin n) (Fin n) ℂ`, and `k : ℕ`,
`∫ |⟨Aξ, ξ⟩|^{2k} dσ(ξ)` equals `((2k)! * c_{n,2k})⁻¹` times the real part of the alternating
subset sum of `tr(∨^{2k} (∑ i ∈ S, A_i))`, where `A_i = A` for `i < k` and `A_i = Aᴴ` for
`k ≤ i`. -/
theorem integral_norm_inner_pow_eq_sum_subset {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∫ ξ, ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k) ∂(complexSphereMeasure n) =
      ((Nat.factorial (2 * k) * Nat.choose (n + 2 * k - 1) (2 * k) : ℕ) : ℝ)⁻¹ *
        RCLike.re (∑ S : Finset (Fin (2 * k)),
          (-1 : ℂ) ^ (2 * k - S.card) *
            LinearMap.trace ℂ (Sym[ℂ]^(2 * k) (EuclideanSpace ℂ (Fin n)))
              (SymmetricPower.map (ι := Fin (2 * k))
                (∑ i ∈ S, if i.val < k then A else Aᴴ).toEuclideanLin)) := by
  let F : Fin (2 * k) → Matrix (Fin n) (Fin n) ℂ := fun i ↦ if i.val < k then A else Aᴴ
  have hprod_eq : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ((‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k) : ℝ) : ℂ) =
        ∏ i : Fin (2 * k), ⟪ξ.val, WithLp.toLp 2 (F i *ᵥ ξ.val)⟫_ℂ := by
    intro ξ
    have h2k : 2 * k = k + k := two_mul k
    have hsplit : (∏ i : Fin (2 * k), ⟪ξ.val, WithLp.toLp 2 (F i *ᵥ ξ.val)⟫_ℂ) =
        (∏ i : Fin k, ⟪ξ.val, WithLp.toLp 2 (F ⟨i.val, by omega⟩ *ᵥ ξ.val)⟫_ℂ) *
        (∏ i : Fin k, ⟪ξ.val, WithLp.toLp 2 (F ⟨k + i.val, by omega⟩ *ᵥ ξ.val)⟫_ℂ) := by
      rw [← Equiv.prod_comp (Fin.castOrderIso h2k).symm.toEquiv]
      exact Fin.prod_univ_add
        (fun i : Fin (k + k) ↦
          ⟪ξ.val, WithLp.toLp 2 (F ((Fin.castOrderIso h2k).symm i) *ᵥ ξ.val)⟫_ℂ)
    have h1 : (∏ i : Fin k, ⟪ξ.val, WithLp.toLp 2 (F ⟨i.val, by omega⟩ *ᵥ ξ.val)⟫_ℂ) =
        ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ ^ k := by
      have hterm : ∀ i : Fin k, F ⟨i.val, by omega⟩ = A := fun i ↦ by simp [F, i.isLt]
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    have h2 : (∏ i : Fin k, ⟪ξ.val, WithLp.toLp 2 (F ⟨k + i.val, by omega⟩ *ᵥ ξ.val)⟫_ℂ) =
        (star ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ) ^ k := by
      have hterm : ∀ i : Fin k, F ⟨k + i.val, by omega⟩ = Aᴴ := fun i ↦ by
        have hnot : ¬ k + i.val < k := by omega
        simp [F, hnot]
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      change ⟪ξ.val, Aᴴ.toEuclideanLin ξ.val⟫_ℂ = star ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        Complex.star_def, inner_conj_symm]
    rw [hsplit, h1, h2, pow_mul, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]
    simp [mul_pow]
  have hpol := factorial_mul_integral_prod_rayleigh_eq_sum_subset n (2 * k) F
  have hint_lhs : ((Nat.factorial (2 * k) : ℝ) *
      ∫ ξ, ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k) ∂(complexSphereMeasure n) : ℂ) =
      (Nat.factorial (2 * k) : ℂ) *
        ∫ ξ, (∏ i : Fin (2 * k), ⟪ξ.val, WithLp.toLp 2 (F i *ᵥ ξ.val)⟫_ℂ)
          ∂(complexSphereMeasure n) := by
    rw [← integral_complex_ofReal]
    simp_rw [hprod_eq]
    push_cast
    rfl
  have hterm_rhs : ∀ S : Finset (Fin (2 * k)),
      (-1 : ℂ) ^ (2 * k - S.card) *
          ∫ ξ, ⟪ξ.val, WithLp.toLp 2 ((∑ i ∈ S, F i) *ᵥ ξ.val)⟫_ℂ ^ (2 * k)
            ∂(complexSphereMeasure n) =
        (Nat.choose (n + 2 * k - 1) (2 * k) : ℂ)⁻¹ *
          ((-1 : ℂ) ^ (2 * k - S.card) *
            LinearMap.trace ℂ (Sym[ℂ]^(2 * k) (EuclideanSpace ℂ (Fin n)))
              (SymmetricPower.map (ι := Fin (2 * k)) (∑ i ∈ S, F i).toEuclideanLin)) := by
    intro S
    have hray := integral_complexSphere_rayleigh_pow_eq_trace_symm hn (∑ i ∈ S, F i) (2 * k)
    change (-1 : ℂ) ^ (2 * k - S.card) *
        ∫ ξ, ⟪ξ.val, (∑ i ∈ S, F i).toEuclideanLin ξ.val⟫_ℂ ^ (2 * k)
          ∂(complexSphereMeasure n) = _
    rw [hray]
    ring
  have hmul_rhs : ((Nat.factorial (2 * k) : ℝ) *
      ∫ ξ, ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k) ∂(complexSphereMeasure n) : ℂ) =
      (Nat.choose (n + 2 * k - 1) (2 * k) : ℂ)⁻¹ *
        ∑ S : Finset (Fin (2 * k)),
          (-1 : ℂ) ^ (2 * k - S.card) *
            LinearMap.trace ℂ (Sym[ℂ]^(2 * k) (EuclideanSpace ℂ (Fin n)))
              (SymmetricPower.map (ι := Fin (2 * k)) (∑ i ∈ S, F i).toEuclideanLin) := by
    rw [hint_lhs, hpol]
    simp_rw [hterm_rhs, ← Finset.mul_sum]
  have hcomplex : ((∫ ξ, ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k)
      ∂(complexSphereMeasure n) : ℝ) : ℂ) =
      ((Nat.factorial (2 * k) * Nat.choose (n + 2 * k - 1) (2 * k) : ℕ) : ℂ)⁻¹ *
        ∑ S : Finset (Fin (2 * k)),
          (-1 : ℂ) ^ (2 * k - S.card) *
            LinearMap.trace ℂ (Sym[ℂ]^(2 * k) (EuclideanSpace ℂ (Fin n)))
              (SymmetricPower.map (ι := Fin (2 * k)) (∑ i ∈ S, F i).toEuclideanLin) := by
    have hfac_ne : (Nat.factorial (2 * k) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc ((∫ ξ, ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k)
            ∂(complexSphereMeasure n) : ℝ) : ℂ)
        = (Nat.factorial (2 * k) : ℂ)⁻¹ *
            (((Nat.factorial (2 * k) : ℝ) *
              ∫ ξ, ‖⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ‖ ^ (2 * k)
                ∂(complexSphereMeasure n) : ℂ)) := by
          push_cast
          rw [← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
      _ = ((Nat.factorial (2 * k) * Nat.choose (n + 2 * k - 1) (2 * k) : ℕ) : ℂ)⁻¹ *
            ∑ S : Finset (Fin (2 * k)),
              (-1 : ℂ) ^ (2 * k - S.card) *
                LinearMap.trace ℂ (Sym[ℂ]^(2 * k) (EuclideanSpace ℂ (Fin n)))
                  (SymmetricPower.map (ι := Fin (2 * k)) (∑ i ∈ S, F i).toEuclideanLin) := by
          rw [hmul_rhs]
          push_cast
          ring
  have hre_eq := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re] at hre_eq
  rw [hre_eq]
  simp [RCLike.re_to_complex, Complex.mul_re, F]

/-! ### General `k`-Matrix Rayleigh Polarization Method and Exact Value of `Φ'_{2k}` -/

/-- Multinomial integral expansion of `rayleighMvPoly n k A` evaluated at `x`:
`eval x (rayleighMvPoly n k A) = ∑_{|α| = k} multinomial(α) x^α ∫ ∏_i ⟨A_i ξ, ξ⟩^{α_i} dσ(ξ)`. -/
theorem rayleighMvPoly_eval_eq_sum_piAntidiag (n k : ℕ)
    (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (x : Fin k → ℂ) :
    MvPolynomial.eval x (rayleighMvPoly n k A) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) k,
        (Nat.multinomial Finset.univ α : ℂ) * (∏ i : Fin k, x i ^ α i) *
          ∫ ξ, (∏ i : Fin k, rayleighFn n (A i) ξ ^ α i) ∂(complexSphereMeasure n) := by
  rw [rayleighMvPoly_eval]
  have hpt : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (∑ i : Fin k, x i * ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ k) =
      fun ξ ↦ ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) k,
        ((Nat.multinomial Finset.univ α : ℂ) * ∏ i : Fin k, x i ^ α i) *
          ∏ i : Fin k, rayleighFn n (A i) ξ ^ α i := by
    ext ξ
    change (∑ i : Fin k, x i * rayleighFn n (A i) ξ) ^ k = _
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    ring
  have hint : ∀ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) k,
      Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ((Nat.multinomial Finset.univ α : ℂ) * ∏ i : Fin k, x i ^ α i) *
          ∏ i : Fin k, rayleighFn n (A i) ξ ^ α i)
        (complexSphereMeasure n) := by
    intro α _
    refine integrable_complexSphereMeasure_of_continuous (continuous_const.mul ?_)
    exact continuous_prod_finset Finset.univ fun i _ ↦ ((rayleighFn n (A i)).continuous.pow (α i))
  rw [hpt, integral_sum_finset _ _ hint]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul]

/-- Normalized symmetric-power trace identity for `rayleighMvPoly n k A`:
`eval x (rayleighMvPoly n k A) = c_{n,k}^{-1} tr(∨^k (∑ i, x_i A_i))` for `0 < n`. -/
theorem rayleighMvPoly_eval_eq_trace_symm {n : ℕ} (hn : 0 < n) (k : ℕ)
    (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (x : Fin k → ℂ) :
    MvPolynomial.eval x (rayleighMvPoly n k A) =
      (sphereNormConst n k : ℂ)⁻¹ *
        LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
          (SymmetricPower.map (ι := Fin k) (∑ i : Fin k, x i • A i).toEuclideanLin) := by
  rw [rayleighMvPoly_eval]
  have hlin : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (∑ i : Fin k, x i * ⟪ξ.val, WithLp.toLp 2 (A i *ᵥ ξ.val)⟫_ℂ) ^ k) =
      fun ξ ↦ ⟪ξ.val, (∑ i : Fin k, x i • A i).toEuclideanLin ξ.val⟫_ℂ ^ k := by
    ext ξ
    congr 1
    change (∑ i : Fin k, x i * rayleighFn n (A i) ξ) =
      rayleighFn n (∑ i : Fin k, x i • A i) ξ
    have hmap : ∀ s : Finset (Fin k),
        rayleighFn n (∑ i ∈ s, x i • A i) ξ = ∑ i ∈ s, x i * rayleighFn n (A i) ξ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, rayleighFn_add, ContinuousMap.add_apply,
          rayleighFn_smul, ContinuousMap.smul_apply, smul_eq_mul, ih, Finset.sum_insert ha]
    exact (hmap Finset.univ).symm
  rw [hlin, sphereNormConst_def]
  exact integral_complexSphere_rayleigh_pow_eq_trace_symm hn (∑ i : Fin k, x i • A i) k

/-- Multilinear `MvPolynomial` coefficient formula for the `k`-matrix Rayleigh product integral
`∫ (∏ i, ⟨A_i ξ, ξ⟩) dσ(ξ)`. -/
theorem integral_prod_rayleighFn_eq_coeff (n k : ℕ)
    (A : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    ∫ ξ, (∏ i : Fin k, rayleighFn n (A i) ξ) ∂(complexSphereMeasure n) =
      (Nat.factorial k : ℂ)⁻¹ *
        (rayleighMvPoly n k A).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) :=
  integral_prod_rayleigh_eq_coeff_mvPolynomial n k A

/-- Alternating subset-sum polarization identity for the `k`-matrix Rayleigh product integral. -/
theorem factorial_mul_integral_prod_rayleighFn_eq_sum_subset (n k : ℕ)
    (A : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    (Nat.factorial k : ℂ) *
        ∫ ξ, (∏ i : Fin k, rayleighFn n (A i) ξ) ∂(complexSphereMeasure n) =
      ∑ S : Finset (Fin k),
        (-1 : ℂ) ^ (k - S.card) *
          ∫ ξ, rayleighFn n (∑ i ∈ S, A i) ξ ^ k ∂(complexSphereMeasure n) :=
  factorial_mul_integral_prod_rayleigh_eq_sum_subset n k A

/-- Symmetric-power trace polarization formula for the `k`-matrix Rayleigh product integral when
`0 < n`. -/
theorem integral_prod_rayleighFn_eq_sum_subset_trace_symm {n : ℕ} (hn : 0 < n) (k : ℕ)
    (A : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    ∫ ξ, (∏ i : Fin k, rayleighFn n (A i) ξ) ∂(complexSphereMeasure n) =
      ((Nat.factorial k * sphereNormConst n k : ℕ) : ℂ)⁻¹ *
        ∑ S : Finset (Fin k),
          (-1 : ℂ) ^ (k - S.card) *
            LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
              (SymmetricPower.map (ι := Fin k) (∑ i ∈ S, A i).toEuclideanLin) := by
  have hpol := factorial_mul_integral_prod_rayleighFn_eq_sum_subset n k A
  have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hterm : ∀ S : Finset (Fin k),
      (-1 : ℂ) ^ (k - S.card) *
          ∫ ξ, rayleighFn n (∑ i ∈ S, A i) ξ ^ k ∂(complexSphereMeasure n) =
        (sphereNormConst n k : ℂ)⁻¹ *
          ((-1 : ℂ) ^ (k - S.card) *
            LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
              (SymmetricPower.map (ι := Fin k) (∑ i ∈ S, A i).toEuclideanLin)) := fun S ↦ by
    have hray := integral_complexSphere_rayleigh_pow_eq_trace_symm hn (∑ i ∈ S, A i) k
    rw [← sphereNormConst_def] at hray
    change (-1 : ℂ) ^ (k - S.card) *
        ∫ ξ, ⟪ξ.val, (∑ i ∈ S, A i).toEuclideanLin ξ.val⟫_ℂ ^ k ∂(complexSphereMeasure n) = _
    rw [hray]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hpol
  calc ∫ ξ, (∏ i : Fin k, rayleighFn n (A i) ξ) ∂(complexSphereMeasure n)
      = (Nat.factorial k : ℂ)⁻¹ * ((Nat.factorial k : ℂ) *
          ∫ ξ, (∏ i : Fin k, rayleighFn n (A i) ξ) ∂(complexSphereMeasure n)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
    _ = ((Nat.factorial k * sphereNormConst n k : ℕ) : ℂ)⁻¹ *
          ∑ S : Finset (Fin k),
            (-1 : ℂ) ^ (k - S.card) *
              LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
                (SymmetricPower.map (ι := Fin k) (∑ i ∈ S, A i).toEuclideanLin) := by
        rw [hpol, ← mul_assoc, Nat.cast_mul, mul_inv]

/-- Padding reduction for `k`-matrix Rayleigh product integrals: when `k ≤ k₀`, padding the
remaining `k₀ - k` matrices with the identity matrix `1` reduces the `k`-factor product integral
directly to the `k₀`-factor product integral. -/
theorem integral_prod_rayleighFn_le_eq_pad_one (n : ℕ) {k k₀ : ℕ} (hk : k ≤ k₀)
    (A : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    ∫ ξ, (∏ i : Fin k, rayleighFn n (A i) ξ) ∂(complexSphereMeasure n) =
      ∫ ξ, (∏ j : Fin k₀, rayleighFn n (if hj : j.val < k then A ⟨j.val, hj⟩ else 1) ξ)
        ∂(complexSphereMeasure n) := by
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hk_add : k₀ = k + (k₀ - k) := (Nat.add_sub_of_le hk).symm
  let F : Fin k₀ → ℂ := fun j ↦ rayleighFn n (if hj : j.val < k then A ⟨j.val, hj⟩ else 1) ξ
  change (∏ i : Fin k, rayleighFn n (A i) ξ) = ∏ j : Fin k₀, F j
  have hsplit : (∏ j : Fin k₀, F j) =
      (∏ i : Fin k, F ⟨i.val, by omega⟩) *
        (∏ r : Fin (k₀ - k), F ⟨k + r.val, by omega⟩) := by
    rw [← Equiv.prod_comp (Fin.castOrderIso hk_add).symm.toEquiv]
    exact Fin.prod_univ_add (fun j : Fin (k + (k₀ - k)) ↦ F ((Fin.castOrderIso hk_add).symm j))
  have hleft : (∏ i : Fin k, F ⟨i.val, by omega⟩) = ∏ i : Fin k, rayleighFn n (A i) ξ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [F, i.isLt]
  have hright : (∏ r : Fin (k₀ - k), F ⟨k + r.val, by omega⟩) = 1 := by
    refine Finset.prod_eq_one fun r _ ↦ ?_
    have hnot : ¬ k + r.val < k := by omega
    simp [F, hnot]
  rw [hsplit, hleft, hright, mul_one]

/-- Specialization of the `2k`-matrix Rayleigh product integral to `Φ'_{2k}(A)^{2k}` by setting
the first `k` matrices to `A` and the last `k` matrices to `Aᴴ`. -/
theorem phiPrime_even_pow_eq_integral_prod_rayleighFn (n : ℕ) {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ((phiPrime n ((2 * k : ℕ) : ℝ) A ^ (2 * k) : ℝ) : ℂ) =
      ∫ ξ, (∏ i : Fin (2 * k), rayleighFn n (if i.val < k then A else Aᴴ) ξ)
        ∂(complexSphereMeasure n) := by
  have h2k_pos : 0 < 2 * k := Nat.mul_pos (by decide) hk
  rw [phiPrime_pow_nat_eq n h2k_pos A, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  let F : Fin (2 * k) → ℂ := fun i ↦ rayleighFn n (if i.val < k then A else Aᴴ) ξ
  change ((‖rayleighFn n A ξ‖ ^ (2 * k) : ℝ) : ℂ) = ∏ i : Fin (2 * k), F i
  have h2k : 2 * k = k + k := two_mul k
  have hsplit : (∏ i : Fin (2 * k), F i) =
      (∏ i : Fin k, F ⟨i.val, by omega⟩) * (∏ i : Fin k, F ⟨k + i.val, by omega⟩) := by
    rw [← Equiv.prod_comp (Fin.castOrderIso h2k).symm.toEquiv]
    exact Fin.prod_univ_add (fun i : Fin (k + k) ↦ F ((Fin.castOrderIso h2k).symm i))
  have h1 : (∏ i : Fin k, F ⟨i.val, by omega⟩) = rayleighFn n A ξ ^ k := by
    have hterm : ∀ i : Fin k, F ⟨i.val, by omega⟩ = rayleighFn n A ξ := fun i ↦ by
      simp [F, i.isLt]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : (∏ i : Fin k, F ⟨k + i.val, by omega⟩) = star (rayleighFn n A ξ) ^ k := by
    have hterm : ∀ i : Fin k, F ⟨k + i.val, by omega⟩ = star (rayleighFn n A ξ) := fun i ↦ by
      have hnot : ¬ k + i.val < k := by omega
      simp only [F, hnot, ↓reduceIte, rayleighFn_conjTranspose]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsplit, h1, h2, ← mul_pow, mul_star_self_eq_ofReal_norm_sq, ← Complex.ofReal_pow,
    ← pow_mul]

/-- **Exact value of `Φ'_{2k}(A)^{2k}` for general complex matrices.** For `0 < n`, `0 < k`, and
any `A : Matrix (Fin n) (Fin n) ℂ`, `Φ'_{2k}(A)^{2k}` is given by the polarized symmetric-power
trace sum over subsets of `k` copies of `A` and `k` copies of `Aᴴ`. -/
theorem phiPrime_even_pow_eq_sum_subset_trace_symm {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n ((2 * k : ℕ) : ℝ) A ^ (2 * k) =
      ((Nat.factorial (2 * k) * sphereNormConst n (2 * k) : ℕ) : ℝ)⁻¹ *
        RCLike.re (∑ S : Finset (Fin (2 * k)),
          (-1 : ℂ) ^ (2 * k - S.card) *
            LinearMap.trace ℂ (Sym[ℂ]^(2 * k) (EuclideanSpace ℂ (Fin n)))
              (SymmetricPower.map (ι := Fin (2 * k))
                (∑ i ∈ S, if i.val < k then A else Aᴴ).toEuclideanLin)) := by
  have h2k_pos : 0 < 2 * k := Nat.mul_pos (by decide) hk
  rw [phiPrime_pow_nat_eq n h2k_pos A, sphereNormConst_def]
  exact integral_norm_inner_pow_eq_sum_subset hn A k

/-- **Exact value of `Φ'_{2k}(A)` for general complex matrices.** For `0 < n`, `0 < k`, and any
`A : Matrix (Fin n) (Fin n) ℂ`, `Φ'_{2k}(A)` is the `(2k)`-th root of the polarized
symmetric-power trace sum. -/
theorem phiPrime_even_eq_sum_subset_trace_symm {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n ((2 * k : ℕ) : ℝ) A =
      (((Nat.factorial (2 * k) * sphereNormConst n (2 * k) : ℕ) : ℝ)⁻¹ *
        RCLike.re (∑ S : Finset (Fin (2 * k)),
          (-1 : ℂ) ^ (2 * k - S.card) *
            LinearMap.trace ℂ (Sym[ℂ]^(2 * k) (EuclideanSpace ℂ (Fin n)))
              (SymmetricPower.map (ι := Fin (2 * k))
                (∑ i ∈ S, if i.val < k then A else Aᴴ).toEuclideanLin))) ^
        (1 / ((2 * k : ℕ) : ℝ)) := by
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hk)
  have h := congrArg (fun x : ℝ ↦ x ^ (1 / ((2 * k : ℕ) : ℝ)))
    (phiPrime_even_pow_eq_sum_subset_trace_symm hn hk A)
  rwa [← Real.rpow_natCast (phiPrime n ((2 * k : ℕ) : ℝ) A) (2 * k),
    ← Real.rpow_mul (phiPrime_nonneg n _ A), mul_one_div_cancel h2k_pos.ne', Real.rpow_one] at h

end Papers.arxiv_2106_03810

end

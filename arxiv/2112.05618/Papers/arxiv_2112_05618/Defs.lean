module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "A Schwartz-Zippel
   Type Estimate for Homogenous Finite Field Polynomials", arXiv:2112.05618v1,
   https://arxiv.org/abs/2112.05618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Multilinear Homogeneous Polynomials and Uniform Zero Probabilities

Core polynomial and probabilistic definitions for `arXiv:2112.05618v1`, modeling nonzero
multilinear homogeneous polynomials over commutative semirings and finite fields, their affine
zero sets, independent uniform input distributions via `PMF`, and the extremal zero probability
over fixed degree and variable count.

## Main declarations

* `Papers.arxiv_2112_05618.IsMultilinearHomogeneous`: predicate on `MvPolynomial σ R` asserting
  that a polynomial is nonzero, homogeneous of total degree `k`, and of individual degree at most
  `1` in every variable.
* `Papers.arxiv_2112_05618.subsetMonomial`, `Papers.arxiv_2112_05618.subsetPoly`: squarefree
  monomial `∏_{i ∈ I} X i` and subset-sum expansion `∑_{#I = k} δ_I ∏_{i ∈ I} X i`.
* `Papers.arxiv_2112_05618.isMultilinearHomogeneous_iff_exists_subsetPoly`: equivalence between
  `IsMultilinearHomogeneous` and the subset-monomial sum with not-all-zero coefficients.
* `Papers.arxiv_2112_05618.zeroSet`: affine zero locus `{y : σ → R | eval y Q = 0}`.
* `Papers.arxiv_2112_05618.iidPMF`, `Papers.arxiv_2112_05618.iidUniformPMF`,
  `Papers.arxiv_2112_05618.eventProb`, `Papers.arxiv_2112_05618.zeroProb`: finite product
  probability mass function for independent identically distributed coordinates and real-valued
  event and zero probabilities.
* `Papers.arxiv_2112_05618.maxZeroProb`: maximum zero probability over all nonzero multilinear
  homogeneous polynomials of degree `k` in `m` variables over a finite field.

## Source correspondence

* `ICMC_134_AAM_template.tex`, `\label{poly}`: `IsMultilinearHomogeneous`, `subsetMonomial`,
  `subsetPoly`, `isMultilinearHomogeneous_iff_exists_subsetPoly`.
* `ICMC_134_AAM_template.tex`, `\label{pk_def}`: `iidPMF`, `iidUniformPMF`, `zeroProb`,
  `maxZeroProb`, `exists_isMultilinearHomogeneous_zeroProb_eq_maxZeroProb`.
-/

public section

namespace Papers.arxiv_2112_05618

open scoped ENNReal

/-! ### Multilinear homogeneous polynomials -/

/-- A multivariate polynomial `Q : MvPolynomial σ R` is a nonzero multilinear homogeneous
polynomial of degree `k` if `Q ≠ 0`, `Q` is homogeneous of total degree `k`, and every variable
has individual degree at most `1` in `Q`. -/
def IsMultilinearHomogeneous {σ R : Type*} [CommSemiring R] (k : ℕ)
    (Q : MvPolynomial σ R) : Prop :=
  Q ≠ 0 ∧ Q.IsHomogeneous k ∧ ∀ i : σ, Q.degreeOf i ≤ 1

lemma isMultilinearHomogeneous_def {σ R : Type*} [CommSemiring R] (k : ℕ)
    (Q : MvPolynomial σ R) :
    IsMultilinearHomogeneous k Q =
      (Q ≠ 0 ∧ Q.IsHomogeneous k ∧ ∀ i : σ, Q.degreeOf i ≤ 1) := by rfl

@[simp]
lemma isMultilinearHomogeneous_iff {σ R : Type*} [CommSemiring R] {k : ℕ}
    {Q : MvPolynomial σ R} :
    IsMultilinearHomogeneous k Q ↔
      Q ≠ 0 ∧ Q.IsHomogeneous k ∧ ∀ i : σ, Q.degreeOf i ≤ 1 := by rfl

/-- Extract nonzeroness from `IsMultilinearHomogeneous`. -/
lemma IsMultilinearHomogeneous.ne_zero {σ R : Type*} [CommSemiring R] {k : ℕ}
    {Q : MvPolynomial σ R} (hQ : IsMultilinearHomogeneous k Q) : Q ≠ 0 :=
  hQ.1

/-- Extract homogeneity of degree `k` from `IsMultilinearHomogeneous`. -/
lemma IsMultilinearHomogeneous.isHomogeneous {σ R : Type*} [CommSemiring R] {k : ℕ}
    {Q : MvPolynomial σ R} (hQ : IsMultilinearHomogeneous k Q) : Q.IsHomogeneous k :=
  hQ.2.1

/-- Extract the per-variable degree bound `≤ 1` from `IsMultilinearHomogeneous`. -/
lemma IsMultilinearHomogeneous.degreeOf_le_one {σ R : Type*} [CommSemiring R] {k : ℕ}
    {Q : MvPolynomial σ R} (hQ : IsMultilinearHomogeneous k Q) (i : σ) : Q.degreeOf i ≤ 1 :=
  hQ.2.2 i

/-- Every nonzero multilinear homogeneous polynomial of degree `k` has total degree `k`. -/
lemma IsMultilinearHomogeneous.totalDegree_eq {σ R : Type*} [CommSemiring R] {k : ℕ}
    {Q : MvPolynomial σ R} (hQ : IsMultilinearHomogeneous k Q) : Q.totalDegree = k :=
  hQ.isHomogeneous.totalDegree hQ.ne_zero

/-- Equivalence-renaming of variables preserves `IsMultilinearHomogeneous`. -/
lemma IsMultilinearHomogeneous.rename_equiv {σ τ R : Type*} [CommSemiring R] {k : ℕ}
    {Q : MvPolynomial σ R} (e : σ ≃ τ) (hQ : IsMultilinearHomogeneous k Q) :
    IsMultilinearHomogeneous k (MvPolynomial.rename e Q) := by
  refine ⟨?_, hQ.isHomogeneous.rename_isHomogeneous, fun j ↦ ?_⟩
  · intro h0
    apply hQ.ne_zero
    have h1 := congrArg (MvPolynomial.rename e.symm) h0
    simpa [MvPolynomial.rename_rename] using h1
  · obtain ⟨i, rfl⟩ := e.surjective j
    rw [MvPolynomial.degreeOf_rename_of_injective e.injective]
    exact hQ.degreeOf_le_one i

/-- Squarefree monomial `∏_{i ∈ I} X i` associated to a finite subset `I` of variables. -/
noncomputable def subsetMonomial {σ : Type*} (R : Type*) [CommSemiring R] (I : Finset σ) :
    MvPolynomial σ R :=
  ∏ i ∈ I, MvPolynomial.X i

lemma subsetMonomial_def {σ : Type*} (R : Type*) [CommSemiring R] (I : Finset σ) :
    subsetMonomial R I = ∏ i ∈ I, MvPolynomial.X i := by rfl

@[simp]
lemma subsetMonomial_empty {σ : Type*} (R : Type*) [CommSemiring R] :
    subsetMonomial R (∅ : Finset σ) = 1 := by rfl

@[simp]
lemma eval_subsetMonomial {σ R : Type*} [CommSemiring R] (I : Finset σ) (y : σ → R) :
    MvPolynomial.eval y (subsetMonomial R I) = ∏ i ∈ I, y i := by
  simp [subsetMonomial_def]

/-- Subset-sum multilinear homogeneous polynomial `∑_{I : #I = k} δ_I ∏_{i ∈ I} X i`. -/
noncomputable def subsetPoly {σ R : Type*} [Fintype σ] [CommSemiring R] (k : ℕ)
    (δ : Finset σ → R) : MvPolynomial σ R :=
  ∑ I ∈ (Finset.univ : Finset σ).powersetCard k,
    MvPolynomial.C (δ I) * subsetMonomial R I

lemma subsetPoly_def {σ R : Type*} [Fintype σ] [CommSemiring R] (k : ℕ) (δ : Finset σ → R) :
    subsetPoly k δ =
      ∑ I ∈ (Finset.univ : Finset σ).powersetCard k,
        MvPolynomial.C (δ I) * subsetMonomial R I := by rfl

@[simp]
lemma eval_subsetPoly {σ R : Type*} [Fintype σ] [CommSemiring R] (k : ℕ)
    (δ : Finset σ → R) (y : σ → R) :
    MvPolynomial.eval y (subsetPoly k δ) =
      ∑ I ∈ (Finset.univ : Finset σ).powersetCard k, δ I * ∏ i ∈ I, y i := by
  simp [subsetPoly_def]

private noncomputable def indicatorFinsupp {σ : Type*} (I : Finset σ) : σ →₀ ℕ :=
  ∑ i ∈ I, Finsupp.single i 1

private lemma indicatorFinsupp_apply {σ : Type*} [DecidableEq σ] (I : Finset σ) (j : σ) :
    indicatorFinsupp I j = if j ∈ I then 1 else 0 := by
  classical
  simp [indicatorFinsupp, Finsupp.single_apply]

private lemma indicatorFinsupp_support {σ : Type*} (I : Finset σ) :
    (indicatorFinsupp I).support = I := by
  classical
  ext j
  simp [Finsupp.mem_support_iff, indicatorFinsupp_apply]

private lemma indicatorFinsupp_injective {σ : Type*} :
    Function.Injective (indicatorFinsupp (σ := σ)) := by
  intro I J h
  rw [← indicatorFinsupp_support I, ← indicatorFinsupp_support J, h]

private lemma indicatorFinsupp_degree {σ : Type*} (I : Finset σ) :
    (indicatorFinsupp I).degree = I.card := by
  classical
  rw [Finsupp.degree_apply, indicatorFinsupp_support]
  have hcongr : ∑ x ∈ I, indicatorFinsupp I x = ∑ _x ∈ I, 1 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [indicatorFinsupp_apply, hx]
  simpa using hcongr

private lemma subsetMonomial_eq_monomial {σ : Type*} (R : Type*) [CommSemiring R]
    (I : Finset σ) :
    subsetMonomial R I = MvPolynomial.monomial (indicatorFinsupp I) 1 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [subsetMonomial_def, indicatorFinsupp]
  | @insert a s ha ih =>
    rw [subsetMonomial_def, Finset.prod_insert ha, ← subsetMonomial_def, ih,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    congr 1
    simp [indicatorFinsupp, Finset.sum_insert ha]

/-- Every squarefree monomial on a `k`-subset over a nontrivial commutative semiring is a nonzero
multilinear homogeneous polynomial of degree `k`. -/
lemma isMultilinearHomogeneous_subsetMonomial {σ R : Type*} [CommSemiring R] [Nontrivial R]
    (I : Finset σ) :
    IsMultilinearHomogeneous I.card (subsetMonomial R I) := by
  classical
  rw [subsetMonomial_eq_monomial]
  refine ⟨?_, MvPolynomial.isHomogeneous_monomial 1 (indicatorFinsupp_degree I), fun i ↦ ?_⟩
  · simp
  · rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero, indicatorFinsupp_apply]
    split_ifs <;> omega

private lemma eq_indicatorFinsupp_support_of_le_one {σ : Type*} {d : σ →₀ ℕ}
    (hd : ∀ i : σ, d i ≤ 1) :
    d = indicatorFinsupp d.support := by
  classical
  ext i
  rw [indicatorFinsupp_apply]
  by_cases hi : i ∈ d.support
  · simp only [hi, ↓reduceIte]
    have hne : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hle := hd i
    omega
  · simp only [hi, ↓reduceIte]
    exact Finsupp.notMem_support_iff.mp hi

/-- Over a finite variable set, `IsMultilinearHomogeneous k Q` is equivalent to the subset-sum
representation `Q = ∑_{I : #I = k} δ_I ∏_{i ∈ I} X i` with coefficients `δ_I` not all zero. -/
theorem isMultilinearHomogeneous_iff_exists_subsetPoly {σ R : Type*} [Fintype σ]
    [CommSemiring R] {k : ℕ} {Q : MvPolynomial σ R} :
    IsMultilinearHomogeneous k Q ↔
      ∃ δ : Finset σ → R, (∃ I : Finset σ, I.card = k ∧ δ I ≠ 0) ∧ Q = subsetPoly k δ := by
  classical
  constructor
  · rintro ⟨hQ0, hQhom, hQdeg⟩
    refine ⟨fun I ↦ Q.coeff (indicatorFinsupp I), ?_, ?_⟩
    · obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hQ0
      have hd_le : ∀ i : σ, d i ≤ 1 := fun i ↦
        (MvPolynomial.monomial_le_degreeOf i hd).trans (hQdeg i)
      have hd_eq : d = indicatorFinsupp d.support := eq_indicatorFinsupp_support_of_le_one hd_le
      have hcard : d.support.card = k := by
        have hdeg : d.degree = k := by
          rw [Finsupp.degree_eq_weight_one]
          exact hQhom (MvPolynomial.mem_support_iff.mp hd)
        rwa [hd_eq, indicatorFinsupp_degree] at hdeg
      refine ⟨d.support, hcard, ?_⟩
      dsimp only
      rw [← hd_eq]
      exact MvPolynomial.mem_support_iff.mp hd
    · ext d
      rw [subsetPoly_def]
      simp_rw [subsetMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hd_mem : d ∈ Q.support
      · have hd_le : ∀ i : σ, d i ≤ 1 := fun i ↦
          (MvPolynomial.monomial_le_degreeOf i hd_mem).trans (hQdeg i)
        have hd_eq : d = indicatorFinsupp d.support := eq_indicatorFinsupp_support_of_le_one hd_le
        have hcard : d.support ∈ (Finset.univ : Finset σ).powersetCard k := by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hdeg : d.degree = k := by
            rw [Finsupp.degree_eq_weight_one]
            exact hQhom (MvPolynomial.mem_support_iff.mp hd_mem)
          rwa [hd_eq, indicatorFinsupp_degree] at hdeg
        rw [Finset.sum_eq_single d.support]
        · simp [← hd_eq]
        · intro J _ hJne
          refine ite_eq_right_iff.mpr fun hcontra ↦ False.elim (hJne ?_)
          exact indicatorFinsupp_injective (hcontra.trans hd_eq)
        · intro hnot
          exact (hnot hcard).elim
      · have hcoeff : Q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd_mem
        rw [hcoeff, eq_comm]
        refine Finset.sum_eq_zero fun J _ ↦ ?_
        split_ifs with hJd
        · subst hJd
          exact hcoeff
        · rfl
  · rintro ⟨δ, ⟨I₀, hI₀card, hδI₀⟩, rfl⟩
    have hcoeff_sub : ∀ J ∈ (Finset.univ : Finset σ).powersetCard k,
        (subsetPoly k δ).coeff (indicatorFinsupp J) = δ J := by
      intro J hJ
      rw [subsetPoly_def]
      simp_rw [subsetMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single J]
      · simp
      · intro I _ hIJ
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hIJ (indicatorFinsupp_injective h))
      · intro hnot
        exact (hnot hJ).elim
    have hI₀mem : I₀ ∈ (Finset.univ : Finset σ).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀card⟩
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · intro h0
      apply hδI₀
      simpa [h0] using (hcoeff_sub I₀ hI₀mem).symm
    · rw [subsetPoly_def]
      refine (MvPolynomial.homogeneousSubmodule σ R k).sum_mem fun I hI ↦ ?_
      rw [MvPolynomial.mem_homogeneousSubmodule, subsetMonomial_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one]
      exact MvPolynomial.isHomogeneous_monomial (δ I)
        ((indicatorFinsupp_degree I).trans (Finset.mem_powersetCard.mp hI).2)
    · rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      rw [subsetPoly_def] at hd
      simp_rw [subsetMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one] at hd
      obtain ⟨I, _, hdI⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
      have hd_eq : d = indicatorFinsupp I :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdI)
      rw [hd_eq, indicatorFinsupp_apply]
      split_ifs <;> omega

/-- The degree of any nonzero multilinear homogeneous polynomial is at most the number of
variables. -/
lemma IsMultilinearHomogeneous.le_card {σ R : Type*} [Fintype σ] [CommSemiring R] {k : ℕ}
    {Q : MvPolynomial σ R} (hQ : IsMultilinearHomogeneous k Q) :
    k ≤ Fintype.card σ := by
  obtain ⟨δ, ⟨I, rfl, _⟩, _⟩ := isMultilinearHomogeneous_iff_exists_subsetPoly.mp hQ
  exact I.card_le_univ

/-! ### Zero sets -/

/-- Affine zero locus `{y : σ → R | eval y Q = 0}` of a multivariate polynomial `Q`. -/
def zeroSet {σ R : Type*} [CommSemiring R] (Q : MvPolynomial σ R) : Set (σ → R) :=
  {y | MvPolynomial.eval y Q = 0}

lemma zeroSet_def {σ R : Type*} [CommSemiring R] (Q : MvPolynomial σ R) :
    zeroSet Q = {y | MvPolynomial.eval y Q = 0} := by rfl

@[simp]
lemma mem_zeroSet_iff {σ R : Type*} [CommSemiring R] {Q : MvPolynomial σ R} {y : σ → R} :
    y ∈ zeroSet Q ↔ MvPolynomial.eval y Q = 0 := by rfl

/-- Every homogeneous polynomial of positive degree vanishes at the origin `0`. -/
lemma zero_mem_zeroSet {σ R : Type*} [CommSemiring R] {k : ℕ} (hk : 1 ≤ k)
    {Q : MvPolynomial σ R} (hQ : Q.IsHomogeneous k) :
    (0 : σ → R) ∈ zeroSet Q := by
  rw [mem_zeroSet_iff, MvPolynomial.eval_zero]
  exact hQ.coeff_eq_zero (by simp; omega)

/-- A nonzero multilinear homogeneous polynomial of degree `0` has an empty zero set. -/
lemma zeroSet_eq_empty_of_deg_zero {σ R : Type*} [CommSemiring R]
    {Q : MvPolynomial σ R} (hQ : IsMultilinearHomogeneous 0 Q) :
    zeroSet Q = ∅ := by
  let c : R := Q.coeff 0
  have hC : Q = MvPolynomial.C c :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ.totalDegree_eq
  have hc0 : c ≠ 0 := by
    intro h0
    apply hQ.ne_zero
    rw [hC, h0, map_zero]
  ext y
  rw [mem_zeroSet_iff, hC, MvPolynomial.eval_C]
  simp [hc0]

/-- Variable renaming by an equivalence induces a bijection on `zeroSet`, preserving `Set.ncard`. -/
lemma ncard_zeroSet_rename_equiv {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    (Q : MvPolynomial σ R) :
    (zeroSet (MvPolynomial.rename e Q)).ncard = (zeroSet Q).ncard := by
  have himg : (Equiv.piCongrLeft' (fun _ ↦ R) e) '' zeroSet Q =
      zeroSet (MvPolynomial.rename e Q) := by
    ext z
    simp only [Set.mem_image, mem_zeroSet_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [MvPolynomial.eval_rename]
      have hcomp : (Equiv.piCongrLeft' (fun _ ↦ R) e y) ∘ e = y := by
        ext i
        simp [Function.comp_apply, Equiv.piCongrLeft'_apply]
      rw [hcomp]
      exact hy
    · intro hz
      refine ⟨z ∘ e, ?_, ?_⟩
      · rwa [MvPolynomial.eval_rename] at hz
      · ext j
        simp [Equiv.piCongrLeft'_apply]
  rw [← himg, Set.ncard_image_of_injective _ (Equiv.injective _)]

/-! ### Independent uniform coordinate distributions and extremal zero probability -/

/-- Product `PMF` of `ι` independent identically distributed copies of `p : PMF α`. -/
noncomputable def iidPMF (ι : Type*) [Fintype ι] {α : Type*} [Fintype α] (p : PMF α) :
    PMF (ι → α) := by
  classical
  exact PMF.ofFintype (fun ω ↦ ∏ i : ι, p (ω i)) (by
    rw [← Fintype.prod_sum]
    have h1 : ∑ a : α, p a = 1 := by simpa [tsum_fintype] using p.tsum_coe
    simp [h1])

@[simp]
lemma iidPMF_apply {ι α : Type*} [Fintype ι] [Fintype α] (p : PMF α) (ω : ι → α) :
    iidPMF ι p ω = ∏ i : ι, p (ω i) := by
  classical
  simp [iidPMF, PMF.ofFintype_apply]

/-- Independent uniform distribution on `ι → F` formed as the product of coordinatewise
`PMF.uniformFintype F` marginals. -/
noncomputable def iidUniformPMF (ι F : Type*) [Fintype ι] [Fintype F] [Nonempty F] :
    PMF (ι → F) :=
  iidPMF ι (PMF.uniformFintype F)

lemma iidUniformPMF_def (ι F : Type*) [Fintype ι] [Fintype F] [Nonempty F] :
    iidUniformPMF ι F = iidPMF ι (PMF.uniformFintype F) := by rfl

@[simp]
lemma iidUniformPMF_apply {ι F : Type*} [Fintype ι] [Fintype F] [Nonempty F] (ω : ι → F) :
    iidUniformPMF ι F ω = ((Fintype.card F : ℝ≥0∞)⁻¹) ^ Fintype.card ι := by
  simp [iidUniformPMF_def, PMF.uniformFintype_apply]

/-- Every configuration in `ι → F` lies in the support of `iidUniformPMF ι F`. -/
@[simp]
lemma support_iidUniformPMF (ι F : Type*) [Fintype ι] [Fintype F] [Nonempty F] :
    (iidUniformPMF ι F).support = Set.univ := by
  ext ω
  rw [PMF.mem_support_iff, iidUniformPMF_apply]
  simp only [Set.mem_univ, iff_true]
  refine pow_ne_zero _ ?_
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Each coordinate projection under `iidPMF ι p` has marginal distribution `p`. -/
lemma map_eval_iidPMF {ι α : Type*} [Fintype ι] [Fintype α] (p : PMF α) (i₀ : ι) :
    (iidPMF ι p).map (fun ω ↦ ω i₀) = p := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype]
  let e : (ι → α) ≃ α × ({j : ι // j ≠ i₀} → α) :=
    { toFun := fun ω ↦ (ω i₀, fun j ↦ ω j.1)
      invFun := fun pair j ↦ if h : j = i₀ then pair.1 else pair.2 ⟨j, h⟩
      left_inv := fun ω ↦ by
        ext j
        dsimp only
        split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨b, g⟩ ↦ by
        apply Prod.ext
        · simp
        · ext ⟨j, hj⟩
          simp [hj] }
  rw [← Equiv.sum_comp e.symm]
  simp only [iidPMF_apply]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : α,
      (∑ g : {j : ι // j ≠ i₀} → α,
        if a = e.symm (x, g) i₀ then ∏ j : ι, p (e.symm (x, g) j) else 0) =
        if a = x then p x else 0 := by
    intro x
    have he0 : ∀ g : {j : ι // j ≠ i₀} → α, e.symm (x, g) i₀ = x := fun g ↦ by simp [e]
    simp_rw [he0]
    split_ifs with hax
    · have hprod : ∀ g : {j : ι // j ≠ i₀} → α,
          (∏ j : ι, p (e.symm (x, g) j)) =
            p x * ∏ j : {j : ι // j ≠ i₀}, p (g j) := by
        intro g
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), he0]
        congr 1
        refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
          (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) ?_
        intro j hj
        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        simp [e, hne]
      have hp1 : ∑ b : α, p b = 1 := by simpa [tsum_fintype] using p.tsum_coe
      simp_rw [hprod, ← Finset.mul_sum, ← Fintype.prod_sum, hp1,
        Finset.prod_const_one, mul_one]
    · simp
  simp_rw [hterm]
  simp

/-- Real-valued probability `(μ.toOuterMeasure E).toReal` assigned to an event `E` by
`μ : PMF Ω`. -/
noncomputable def eventProb {Ω : Type*} (μ : PMF Ω) (E : Set Ω) : ℝ :=
  (μ.toOuterMeasure E).toReal

lemma eventProb_def {Ω : Type*} (μ : PMF Ω) (E : Set Ω) :
    eventProb μ E = (μ.toOuterMeasure E).toReal := by rfl

private lemma toOuterMeasure_ne_top {Ω : Type*} (μ : PMF Ω) (E : Set Ω) :
    μ.toOuterMeasure E ≠ ⊤ := by
  have hle : μ.toOuterMeasure E ≤ μ.toOuterMeasure Set.univ :=
    μ.toOuterMeasure.mono (Set.subset_univ E)
  have huniv : μ.toOuterMeasure Set.univ = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff μ Set.univ).mpr (Set.subset_univ _)
  rw [huniv] at hle
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

/-- Event probabilities lie in `[0, 1]`: nonnegativity. -/
lemma eventProb_nonneg {Ω : Type*} (μ : PMF Ω) (E : Set Ω) : 0 ≤ eventProb μ E :=
  ENNReal.toReal_nonneg

/-- Event probabilities lie in `[0, 1]`: upper bound `1`. -/
lemma eventProb_le_one {Ω : Type*} (μ : PMF Ω) (E : Set Ω) : eventProb μ E ≤ 1 := by
  rw [eventProb_def]
  have hle : μ.toOuterMeasure E ≤ 1 := by
    calc μ.toOuterMeasure E ≤ μ.toOuterMeasure Set.univ :=
          μ.toOuterMeasure.mono (Set.subset_univ E)
      _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff μ Set.univ).mpr (Set.subset_univ _)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

@[simp]
lemma eventProb_empty {Ω : Type*} (μ : PMF Ω) : eventProb μ ∅ = 0 := by
  simp [eventProb_def]

@[simp]
lemma eventProb_univ {Ω : Type*} (μ : PMF Ω) : eventProb μ Set.univ = 1 := by
  have huniv : μ.toOuterMeasure Set.univ = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff μ Set.univ).mpr (Set.subset_univ _)
  simp [eventProb_def, huniv]

/-- Monotonicity of `eventProb` with respect to set inclusion. -/
lemma eventProb_mono {Ω : Type*} (μ : PMF Ω) {E₁ E₂ : Set Ω} (h : E₁ ⊆ E₂) :
    eventProb μ E₁ ≤ eventProb μ E₂ :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top μ E₂) (μ.toOuterMeasure.mono h)

/-- Additivity of `eventProb` on disjoint events. -/
lemma eventProb_disjoint_union {Ω : Type*} (μ : PMF Ω) {E₁ E₂ : Set Ω}
    (hd : Disjoint E₁ E₂) :
    eventProb μ (E₁ ∪ E₂) = eventProb μ E₁ + eventProb μ E₂ := by
  have hsum : μ.toOuterMeasure (E₁ ∪ E₂) = μ.toOuterMeasure E₁ + μ.toOuterMeasure E₂ := by
    simp only [PMF.toOuterMeasure_apply,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    congr 1
    ext ω
    exact Set.indicator_union_of_notMem_inter
      (fun h ↦ Set.disjoint_left.mp hd h.1 h.2) μ
  rw [eventProb_def, eventProb_def, eventProb_def, hsum,
    ENNReal.toReal_add (toOuterMeasure_ne_top μ E₁) (toOuterMeasure_ne_top μ E₂)]

/-- Finite pairwise-disjoint additivity of `eventProb` over `Finset.biUnion`. -/
lemma eventProb_biUnion {Ω ι : Type*} (μ : PMF Ω) {s : Finset ι} {E : ι → Set Ω}
    (hd : (s : Set ι).PairwiseDisjoint E) :
    eventProb μ (⋃ i ∈ s, E i) = ∑ i ∈ s, eventProb μ (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hd_sub : (s : Set ι).PairwiseDisjoint E := hd.subset (Finset.subset_insert a s)
    have hdisj : Disjoint (E a) (⋃ i ∈ s, E i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun hEq ↦ ha (hEq ▸ hi))
    rw [Finset.set_biUnion_insert, eventProb_disjoint_union μ hdisj,
      Finset.sum_insert ha, ih hd_sub]

/-- Complement rule `ℙ(Eᶜ) = 1 - ℙ(E)`. -/
lemma eventProb_compl {Ω : Type*} (μ : PMF Ω) (E : Set Ω) :
    eventProb μ Eᶜ = 1 - eventProb μ E := by
  have hu : eventProb μ (E ∪ Eᶜ) = eventProb μ E + eventProb μ Eᶜ :=
    eventProb_disjoint_union μ disjoint_compl_right
  rw [Set.union_compl_self, eventProb_univ] at hu
  linarith

/-- Multiplication rule `ℙ(E ∣ B) * ℙ(B) = ℙ(E ∩ B)` for the conditional distribution
`μ.filter B hB`. -/
lemma eventProb_filter_mul {Ω : Type*} (μ : PMF Ω) {B : Set Ω}
    (hB : ∃ ω ∈ B, ω ∈ μ.support) (E : Set Ω) :
    eventProb (μ.filter B hB) E * eventProb μ B = eventProb μ (E ∩ B) := by
  have hBne : μ.toOuterMeasure B ≠ 0 := by
    obtain ⟨ω, hωB, hωsupp⟩ := hB
    rw [PMF.toOuterMeasure_apply]
    have hpos : 0 < B.indicator μ ω := by
      rw [Set.indicator_of_mem hωB]
      exact pos_iff_ne_zero.mpr ((PMF.mem_support_iff μ ω).mp hωsupp)
    exact ne_of_gt (lt_of_lt_of_le hpos (le_tsum _ ω))
  have hBtop : μ.toOuterMeasure B ≠ ⊤ := toOuterMeasure_ne_top μ B
  have houter : (μ.filter B hB).toOuterMeasure E * μ.toOuterMeasure B =
      μ.toOuterMeasure (E ∩ B) := by
    rw [PMF.toOuterMeasure_apply (μ.filter B hB) E, PMF.toOuterMeasure_apply μ (E ∩ B)]
    have hind : ∀ ω : Ω,
        E.indicator (μ.filter B hB) ω =
          (E ∩ B).indicator μ ω * (μ.toOuterMeasure B)⁻¹ := by
      intro ω
      by_cases hE : ω ∈ E
      · rw [Set.indicator_of_mem hE, PMF.filter_apply, ← PMF.toOuterMeasure_apply]
        by_cases hBm : ω ∈ B
        · have hEB : ω ∈ E ∩ B := ⟨hE, hBm⟩
          rw [Set.indicator_of_mem hBm, Set.indicator_of_mem hEB]
        · have hnot : ω ∉ E ∩ B := fun h ↦ hBm h.2
          rw [Set.indicator_of_notMem hBm, Set.indicator_of_notMem hnot, zero_mul]
      · have hnot : ω ∉ E ∩ B := fun h ↦ hE h.1
        rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem hnot, zero_mul]
    simp_rw [hind, ENNReal.tsum_mul_right]
    rw [mul_assoc, ENNReal.inv_mul_cancel hBne hBtop, mul_one]
  rw [eventProb_def, eventProb_def, eventProb_def,
    ← ENNReal.toReal_mul, houter]

/-- Under `n` independent trials `iidPMF (Fin n) μ`, the probability that all `n` outcomes lie in
`E` is `(eventProb μ E) ^ n`. -/
lemma eventProb_iidPMF_forall {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (n : ℕ) (E : Set Ω) :
    eventProb (iidPMF (Fin n) μ) {ω : Fin n → Ω | ∀ t : Fin n, ω t ∈ E} =
      (eventProb μ E) ^ n := by
  classical
  have houter :
      (iidPMF (Fin n) μ).toOuterMeasure {ω : Fin n → Ω | ∀ t : Fin n, ω t ∈ E} =
        (μ.toOuterMeasure E) ^ n := by
    rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
    have hind : ∀ ω : Fin n → Ω,
        ({ω' : Fin n → Ω | ∀ t : Fin n, ω' t ∈ E}).indicator (iidPMF (Fin n) μ) ω =
          ∏ t : Fin n, E.indicator μ (ω t) := by
      intro ω
      by_cases hω : ∀ t : Fin n, ω t ∈ E
      · have hmem : ω ∈ {ω' : Fin n → Ω | ∀ t : Fin n, ω' t ∈ E} := hω
        rw [Set.indicator_of_mem hmem, iidPMF_apply]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [Set.indicator_of_mem (hω t)]
      · have hnot : ω ∉ {ω' : Fin n → Ω | ∀ t : Fin n, ω' t ∈ E} := hω
        rw [Set.indicator_of_notMem hnot, eq_comm]
        push Not at hω
        obtain ⟨t₀, ht₀⟩ := hω
        exact Finset.prod_eq_zero (Finset.mem_univ t₀) (Set.indicator_of_notMem ht₀ _)
    simp_rw [hind, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [eventProb_def, eventProb_def, houter, ENNReal.toReal_pow]

/-- Under `iidUniformPMF ι F`, the probability of any event `E ⊆ (ι → F)` equals its normalized
cardinality `E.ncard / (card F) ^ (card ι)`. -/
lemma eventProb_iidUniformPMF_eq_ncard_div {ι F : Type*} [Fintype ι] [Fintype F] [Nonempty F]
    (E : Set (ι → F)) :
    eventProb (iidUniformPMF ι F) E =
      (E.ncard : ℝ) / (Fintype.card F : ℝ) ^ Fintype.card ι := by
  classical
  rw [eventProb_def, PMF.toOuterMeasure_apply_fintype]
  have hind : ∀ ω : ι → F,
      E.indicator (iidUniformPMF ι F) ω =
        if ω ∈ E.toFinset then ((Fintype.card F : ℝ≥0∞)⁻¹) ^ Fintype.card ι else 0 := by
    intro ω
    by_cases hω : ω ∈ E
    · have hmem : ω ∈ E.toFinset := Set.mem_toFinset.mpr hω
      simp [hω, hmem, iidUniformPMF_apply]
    · have hnot : ω ∉ E.toFinset := fun h ↦ hω (Set.mem_toFinset.mp h)
      simp [hω, hnot]
  have hsum : (∑ ω : ι → F, E.indicator (iidUniformPMF ι F) ω) =
      (E.toFinset.card : ℝ≥0∞) * (((Fintype.card F : ℝ≥0∞)⁻¹) ^ Fintype.card ι) := by
    simp_rw [hind]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_pow, div_eq_mul_inv]
  congr 1
  rw [← Set.ncard_coe_finset E.toFinset, Set.coe_toFinset]

/-- Probability `ℙ(Q(r_1, ..., r_m) = 0)` that a polynomial `Q` vanishes on independent uniformly
random inputs from a finite field `F`. -/
noncomputable def zeroProb {σ F : Type*} [Fintype σ] [Field F] [Fintype F]
    (Q : MvPolynomial σ F) : ℝ :=
  eventProb (iidUniformPMF σ F) (zeroSet Q)

lemma zeroProb_def {σ F : Type*} [Fintype σ] [Field F] [Fintype F] (Q : MvPolynomial σ F) :
    zeroProb Q = eventProb (iidUniformPMF σ F) (zeroSet Q) := by rfl

/-- The zero probability of `Q : MvPolynomial σ F` equals `#Z(Q) / q^(#σ)`. -/
lemma zeroProb_eq_ncard_div {σ F : Type*} [Fintype σ] [Field F] [Fintype F]
    (Q : MvPolynomial σ F) :
    zeroProb Q = ((zeroSet Q).ncard : ℝ) / (Fintype.card F : ℝ) ^ Fintype.card σ :=
  eventProb_iidUniformPMF_eq_ncard_div (zeroSet Q)

/-- Equivalence-renaming of variables preserves `zeroProb`. -/
lemma zeroProb_rename_equiv {σ τ F : Type*} [Fintype σ] [Fintype τ] [Field F] [Fintype F]
    (e : σ ≃ τ) (Q : MvPolynomial σ F) :
    zeroProb (MvPolynomial.rename e Q) = zeroProb Q := by
  rw [zeroProb_eq_ncard_div, zeroProb_eq_ncard_div, ncard_zeroSet_rename_equiv e Q,
    Fintype.card_congr e]

/-- Maximum zero probability `p_{k,m} := max_Q ℙ(Q(r_1, ..., r_m) = 0)` over all nonzero
multilinear homogeneous polynomials of degree `k` in `m` variables over `F`. -/
noncomputable def maxZeroProb (F : Type*) [Field F] [Fintype F] (k m : ℕ) : ℝ :=
  sSup (zeroProb '' {Q : MvPolynomial (Fin m) F | IsMultilinearHomogeneous k Q})

lemma maxZeroProb_def (F : Type*) [Field F] [Fintype F] (k m : ℕ) :
    maxZeroProb F k m =
      sSup (zeroProb '' {Q : MvPolynomial (Fin m) F | IsMultilinearHomogeneous k Q}) := by rfl

private lemma finite_isMultilinearHomogeneous (F : Type*) [Field F] [Finite F] (k m : ℕ) :
    {Q : MvPolynomial (Fin m) F | IsMultilinearHomogeneous k Q}.Finite := by
  refine (Set.finite_range (subsetPoly (σ := Fin m) (R := F) k)).subset ?_
  intro Q hQ
  obtain ⟨δ, _, rfl⟩ := isMultilinearHomogeneous_iff_exists_subsetPoly.mp hQ
  exact ⟨δ, rfl⟩

private lemma nonempty_isMultilinearHomogeneous (F : Type*) [Field F] {k m : ℕ}
    (hkm : k ≤ m) :
    {Q : MvPolynomial (Fin m) F | IsMultilinearHomogeneous k Q}.Nonempty := by
  have hcard : k ≤ (Finset.univ : Finset (Fin m)).card := by simpa using hkm
  obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨subsetMonomial F I, hIcard ▸ isMultilinearHomogeneous_subsetMonomial I⟩

/-- Every nonzero multilinear homogeneous polynomial of degree `k` in `m` variables has zero
probability at most `maxZeroProb F k m`. -/
lemma zeroProb_le_maxZeroProb {F : Type*} [Field F] [Fintype F] {k m : ℕ}
    {Q : MvPolynomial (Fin m) F} (hQ : IsMultilinearHomogeneous k Q) :
    zeroProb Q ≤ maxZeroProb F k m := by
  rw [maxZeroProb_def]
  exact le_csSup ((finite_isMultilinearHomogeneous F k m).image zeroProb).bddAbove ⟨Q, hQ, rfl⟩

/-- When `k ≤ m`, the supremum `maxZeroProb F k m` is attained by a nonzero multilinear
homogeneous polynomial of degree `k` in `m` variables. -/
theorem exists_isMultilinearHomogeneous_zeroProb_eq_maxZeroProb (F : Type*) [Field F] [Fintype F]
    {k m : ℕ} (hkm : k ≤ m) :
    ∃ Q : MvPolynomial (Fin m) F,
      IsMultilinearHomogeneous k Q ∧ zeroProb Q = maxZeroProb F k m := by
  have hfin : (zeroProb '' {Q : MvPolynomial (Fin m) F | IsMultilinearHomogeneous k Q}).Finite :=
    (finite_isMultilinearHomogeneous F k m).image zeroProb
  have hne : (zeroProb '' {Q : MvPolynomial (Fin m) F | IsMultilinearHomogeneous k Q}).Nonempty :=
    (nonempty_isMultilinearHomogeneous F hkm).image zeroProb
  obtain ⟨Q, hQ, hsup⟩ := hne.csSup_mem hfin
  exact ⟨Q, hQ, hsup⟩

/-- Characterization of upper bounds on `maxZeroProb F k m` when `k ≤ m`. -/
lemma maxZeroProb_le_iff {F : Type*} [Field F] [Fintype F] {k m : ℕ} (hkm : k ≤ m) {c : ℝ} :
    maxZeroProb F k m ≤ c ↔
      ∀ Q : MvPolynomial (Fin m) F, IsMultilinearHomogeneous k Q → zeroProb Q ≤ c := by
  constructor
  · intro hc Q hQ
    exact (zeroProb_le_maxZeroProb hQ).trans hc
  · intro hall
    obtain ⟨Q, hQ, hQeq⟩ := exists_isMultilinearHomogeneous_zeroProb_eq_maxZeroProb F hkm
    rw [← hQeq]
    exact hall Q hQ

end Papers.arxiv_2112_05618

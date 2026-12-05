module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Brustenga i Moncusí, Shreedevi K.
   Masuti, "The Waring rank of binary binomial forms", arXiv:2106.15658,
   https://arxiv.org/abs/2106.15658, DOI: https://doi.org/10.2140/pjm.2021.313.327. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15658.Apolarity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Dehomogenization, Complex Splitting, and Square-Free Apolar Forms

Foundational tools for binary forms leading to Sylvester's algorithm and real hyperbolic rank:
1. **Homogeneity and dehomogenization (`dehomogX1`)**: degree lemmas for homogeneous products,
   evaluation scaling, dehomogenization at `X 1 = 1`, rehomogenization, and irreducibility of
   nonzero binary linear forms.
2. **Complex splitting (`splitsIntoLinearFactors_complex`)**: every nonzero homogeneous binary form
   over `ℂ` factors into linear forms.
3. **Square-free apolar upper bound (`waringRank_le_of_splits_squarefree_mem_apolar`,
   `waringRank_le_of_squarefree_mem_apolar`)**: a square-free form of degree `m` in `apolarIdeal F`
   that splits over `K` bounds `MvPolynomial.waringRank F d ≤ m`.

## Main declarations

- `Papers.arxiv_2106_15658.dehomogX1`
- `Papers.arxiv_2106_15658.linearForm_irreducible`
- `Papers.arxiv_2106_15658.splitsIntoLinearFactors_complex`
- `Papers.arxiv_2106_15658.waringRank_le_of_splits_squarefree_mem_apolar`
- `Papers.arxiv_2106_15658.waringRank_le_of_squarefree_mem_apolar`
- `Papers.arxiv_2106_15658.perpVec`
- `Papers.arxiv_2106_15658.prod_perpVec_mem_projPointsIdeal`
- `Papers.arxiv_2106_15658.prod_perpVec_squarefree`
- `Papers.arxiv_2106_15658.totalDegree_eq_of_isHomogeneous`
- `Papers.arxiv_2106_15658.eq_C_of_isUnit_homogeneous`
- `Papers.arxiv_2106_15658.isHomogeneous_of_mul`

## Source correspondence

- Supporting infrastructure for Theorem 2.2 (`thr:sylvesters-algorithm`) and
  Theorem 3.2 (`thr:maximal-rank-forms`).
-/

public section

namespace Papers.arxiv_2106_15658

open MvPolynomial

/-! ### 1. Homogeneity, Dehomogenization, and Complex Splitting -/

section HomogenizationAndSplitting

/-- For a nonzero homogeneous polynomial of degree `d`, `totalDegree` equals `d`. -/
theorem totalDegree_eq_of_isHomogeneous {σ R : Type*} [CommSemiring R]
    {g : MvPolynomial σ R} {d : ℕ} (hg : g.IsHomogeneous d) (hg0 : g ≠ 0) :
    g.totalDegree = d := by
  refine le_antisymm (Finset.sup_le fun s hs ↦ ?_) ?_
  · have hdeg : s.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hs)
    exact hdeg.le
  · obtain ⟨s, hs⟩ := support_nonempty.mpr hg0
    have hdeg : s.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hs)
    rw [← hdeg]
    exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hs

/-- Any unit homogeneous polynomial over a field is a constant polynomial. -/
theorem eq_C_of_isUnit_homogeneous {σ K : Type*} [Field K]
    {g : MvPolynomial σ K} {d : ℕ} (hg : g.IsHomogeneous d) (hu : IsUnit g) :
    g = C (g.coeff 0) := by
  classical
  have hev0 : IsUnit (eval 0 g) := hu.map (eval 0)
  have h0_mem : (0 : σ →₀ ℕ) ∈ g.support := by
    rw [mem_support_iff]; intro hc
    have hev : eval (0 : σ → K) g = 0 := by
      rw [g.as_sum, map_sum]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs0 : s ≠ 0 := fun h ↦ mem_support_iff.mp hs (h ▸ hc)
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs0
      rw [eval_monomial, Finsupp.prod]
      exact mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi))
    exact not_isUnit_zero (hev ▸ hev0)
  have hd0 : d = 0 := by simpa using (hg (mem_support_iff.mp h0_mem)).symm
  ext s; rw [coeff_C]; split_ifs with hs
  · subst hs; simp
  · refine notMem_support_iff.mp fun hmem ↦ hs ?_
    have hdeg : s.degree = 0 := by
      rw [Finsupp.degree_eq_weight_one]; exact hd0 ▸ hg (mem_support_iff.mp hmem)
    rw [Finsupp.degree_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] at hdeg
    ext i; by_contra hi
    exact hi (hdeg i (Finsupp.mem_support_iff.mpr (Ne.symm hi))).symm

private lemma isHomogeneous_of_mul_extreme {σ K : Type*} [Field K]
    {a b : MvPolynomial σ K} {d : ℕ} (hab : (a * b).IsHomogeneous d)
    {s₁ t₁ : σ →₀ ℕ} (hs₁ : s₁ ∈ a.support) (ht₁ : t₁ ∈ b.support)
    (hcmp : (∀ x ∈ a.support, x.degree ≤ s₁.degree) ∧ (∀ y ∈ b.support, y.degree ≤ t₁.degree) ∨
      (∀ x ∈ a.support, s₁.degree ≤ x.degree) ∧ (∀ y ∈ b.support, t₁.degree ≤ y.degree)) :
    s₁.degree + t₁.degree = d := by
  classical
  let atp := homogeneousComponent s₁.degree a
  let btp := homogeneousComponent t₁.degree b
  have hatp0 : atp ≠ 0 := fun h0 ↦ mem_support_iff.mp hs₁ <| by
    have := congrArg (fun p : MvPolynomial σ K ↦ p.coeff s₁) h0
    simpa [atp, coeff_homogeneousComponent] using this
  have hbtp0 : btp ≠ 0 := fun h0 ↦ mem_support_iff.mp ht₁ <| by
    have := congrArg (fun p : MvPolynomial σ K ↦ p.coeff t₁) h0
    simpa [btp, coeff_homogeneousComponent] using this
  obtain ⟨u, hu⟩ := support_nonempty.mpr (mul_ne_zero hatp0 hbtp0)
  obtain ⟨s', hs', t', ht', rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
  have hs'_deg : s'.degree = s₁.degree := by
    by_contra hne; rw [mem_support_iff, coeff_homogeneousComponent, ite_eq_right hne] at hs'
    exact hs' rfl
  have ht'_deg : t'.degree = t₁.degree := by
    by_contra hne; rw [mem_support_iff, coeff_homogeneousComponent, ite_eq_right hne] at ht'
    exact ht' rfl
  have hcoeff_eq : (a * b).coeff (s' + t') = (atp * btp).coeff (s' + t') := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    by_cases hpa : a.coeff p.1 = 0
    · simp [atp, coeff_homogeneousComponent, hpa]
    · by_cases hpb : b.coeff p.2 = 0
      · simp [btp, coeff_homogeneousComponent, hpb]
      · have hsum : p.1.degree + p.2.degree = s₁.degree + t₁.degree := by
          have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
          simpa [map_add, hs'_deg, ht'_deg] using this
        have ⟨hp1, hp2⟩ : p.1.degree = s₁.degree ∧ p.2.degree = t₁.degree := by
          rcases hcmp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := h1 p.1 (mem_support_iff.mpr hpa)
            have := h2 p.2 (mem_support_iff.mpr hpb)
            omega
          · have := h1 p.1 (mem_support_iff.mpr hpa)
            have := h2 p.2 (mem_support_iff.mpr hpb)
            omega
        simp [atp, btp, coeff_homogeneousComponent, ite_eq_left hp1, ite_eq_left hp2]
  have hu_ab : s' + t' ∈ (a * b).support := by
    rw [mem_support_iff, hcoeff_eq]; exact mem_support_iff.mp hu
  have hdeg : (s' + t').degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hab (mem_support_iff.mp hu_ab)
  rwa [map_add, hs'_deg, ht'_deg] at hdeg

/-- Nonzero factors of a homogeneous polynomial over a field are homogeneous, and their degrees sum
to the degree of the product. -/
theorem isHomogeneous_of_mul {σ K : Type*} [Field K]
    {a b : MvPolynomial σ K} {d : ℕ} (hab : (a * b).IsHomogeneous d)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    a.IsHomogeneous a.totalDegree ∧ b.IsHomogeneous b.totalDegree ∧
      a.totalDegree + b.totalDegree = d := by
  classical
  obtain ⟨s₁, hs₁, hmax_a⟩ :=
    Finset.exists_max_image a.support Finsupp.degree (support_nonempty.mpr ha0)
  obtain ⟨t₁, ht₁, hmax_b⟩ :=
    Finset.exists_max_image b.support Finsupp.degree (support_nonempty.mpr hb0)
  obtain ⟨s₀, hs₀, hmin_a⟩ :=
    Finset.exists_min_image a.support Finsupp.degree (support_nonempty.mpr ha0)
  obtain ⟨t₀, ht₀, hmin_b⟩ :=
    Finset.exists_min_image b.support Finsupp.degree (support_nonempty.mpr hb0)
  have htop := isHomogeneous_of_mul_extreme hab hs₁ ht₁ (Or.inl ⟨hmax_a, hmax_b⟩)
  have hbot := isHomogeneous_of_mul_extreme hab hs₀ ht₀ (Or.inr ⟨hmin_a, hmin_b⟩)
  have hle_a := hmax_a s₀ hs₀
  have hle_b := hmax_b t₀ ht₀
  have ha_hom : a.IsHomogeneous s₁.degree := fun s hs ↦ by
    have h1 := hmax_a s (mem_support_iff.mpr hs)
    have h2 := hmin_a s (mem_support_iff.mpr hs)
    have hdeg_eq : (Finsupp.weight (1 : σ → ℕ)) s = s.degree :=
      (congrArg (fun f : (σ →₀ ℕ) →+ ℕ ↦ f s) Finsupp.degree_eq_weight_one).symm
    rw [hdeg_eq]; omega
  have hb_hom : b.IsHomogeneous t₁.degree := fun t ht ↦ by
    have h1 := hmax_b t (mem_support_iff.mpr ht)
    have h2 := hmin_b t (mem_support_iff.mpr ht)
    have hdeg_eq : (Finsupp.weight (1 : σ → ℕ)) t = t.degree :=
      (congrArg (fun f : (σ →₀ ℕ) →+ ℕ ↦ f t) Finsupp.degree_eq_weight_one).symm
    rw [hdeg_eq]; omega
  rw [totalDegree_eq_of_isHomogeneous ha_hom ha0, totalDegree_eq_of_isHomogeneous hb_hom hb0]
  exact ⟨ha_hom, hb_hom, htop⟩

/-- Evaluating a degree-`n` homogeneous polynomial at `c • u` scales the value by `c ^ n`. -/
theorem eval_smul_of_isHomogeneous {σ K : Type*} [CommSemiring K]
    {q : MvPolynomial σ K} {n : ℕ} (hq : q.IsHomogeneous n) (c : K) (u : σ → K) :
    eval (c • u) q = c ^ n * eval u q := by
  rw [q.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s.degree = n := by
    rw [Finsupp.degree_eq_weight_one]; exact hq (mem_support_iff.mp hs)
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  have hterm : ∏ i ∈ s.support, (c • u) i ^ s i =
      (∏ i ∈ s.support, c ^ s i) * ∏ i ∈ s.support, u i ^ s i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hterm, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hdeg]
  ring

/-- The degree-`n` homogeneous component of a degree-`m` homogeneous polynomial vanishes for
`m ≠ n`. -/
theorem homogeneousComponent_eq_zero_of_isHomogeneous_ne {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {m n : ℕ} (hp : p.IsHomogeneous m) (hne : m ≠ n) :
    homogeneousComponent n p = 0 := by
  ext s
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hs_deg
  · by_contra hcoeff
    have h1 : s.degree = m := by rw [Finsupp.degree_eq_weight_one]; exact hp hcoeff
    omega
  · rfl

/-- Coefficient of a finite sum of univariate polynomials. -/
theorem poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-- Evaluation of a finite sum of univariate polynomials. -/
theorem poly_eval_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Composition distributes over finite sums of univariate polynomials. -/
theorem poly_sum_comp {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (q : Polynomial R) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.add_comp, ih, Finset.sum_insert ha]

/-- Dehomogenization of a binary polynomial at `X 1 = 1` (`X 0 ↦ Polynomial.X`, `X 1 ↦ 1`). -/
noncomputable def dehomogX1 {K : Type*} [CommRing K] (g : MvPolynomial (Fin 2) K) :
    Polynomial K :=
  aeval ![Polynomial.X, 1] g

/-- Definitional expansion of `dehomogX1`. -/
theorem dehomogX1_def {K : Type*} [CommRing K] (g : MvPolynomial (Fin 2) K) :
    dehomogX1 g = aeval ![Polynomial.X, 1] g := by rfl

/-- `dehomogX1` preserves addition. -/
@[simp]
theorem dehomogX1_add {K : Type*} [CommRing K] (f g : MvPolynomial (Fin 2) K) :
    dehomogX1 (f + g) = dehomogX1 f + dehomogX1 g := by
  simp [dehomogX1_def]

/-- `dehomogX1` preserves multiplication. -/
@[simp]
theorem dehomogX1_mul {K : Type*} [CommRing K] (f g : MvPolynomial (Fin 2) K) :
    dehomogX1 (f * g) = dehomogX1 f * dehomogX1 g := by
  simp [dehomogX1_def]

/-- `dehomogX1` sends `C a` to `Polynomial.C a`. -/
@[simp]
theorem dehomogX1_C {K : Type*} [CommRing K] (a : K) :
    dehomogX1 (C a) = Polynomial.C a := by
  simp [dehomogX1_def]

/-- `dehomogX1` preserves powers. -/
@[simp]
theorem dehomogX1_pow {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) (n : ℕ) :
    dehomogX1 (f ^ n) = dehomogX1 f ^ n := by
  simp [dehomogX1_def]

/-- `dehomogX1` preserves finite sums. -/
theorem dehomogX1_sum {K ι : Type*} [CommRing K] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) K) :
    dehomogX1 (∑ i ∈ s, f i) = ∑ i ∈ s, dehomogX1 (f i) := by
  simp [dehomogX1_def]

/-- `dehomogX1` preserves finite products. -/
theorem dehomogX1_prod {K ι : Type*} [CommRing K] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) K) :
    dehomogX1 (∏ i ∈ s, f i) = ∏ i ∈ s, dehomogX1 (f i) := by
  simp [dehomogX1_def]

/-- `dehomogX1` maps `linearForm u` to `Polynomial.C (u 0) * Polynomial.X + Polynomial.C (u 1)`. -/
theorem dehomogX1_linearForm {K : Type*} [CommRing K] (u : Fin 2 → K) :
    dehomogX1 (linearForm u) = Polynomial.C (u 0) * Polynomial.X + Polynomial.C (u 1) := by
  simp [dehomogX1_def, linearForm_def, Fin.sum_univ_two]

/-- Dehomogenization of a degree-`m` binary form has `natDegree ≤ m`. -/
theorem dehomogX1_natDegree_le {K : Type*} [CommRing K] {g : MvPolynomial (Fin 2) K}
    {m : ℕ} (hg : g.IsHomogeneous m) :
    (dehomogX1 g).natDegree ≤ m := by
  classical
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [dehomogX1_def, g.as_sum, map_sum, poly_coeff_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hdeg : s.degree = m := by
    rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hs)
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    ← Polynomial.C_eq_algebraMap, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
  exact Finsupp.single_eq_of_ne (by omega)

/-- Rehomogenizing `dehomogX1 g` in degree `m` recovers a degree-`m` homogeneous binary form `g`. -/
theorem homogenize_dehomogX1 {K : Type*} [CommRing K] {g : MvPolynomial (Fin 2) K}
    {m : ℕ} (hg : g.IsHomogeneous m) :
    (dehomogX1 g).homogenize m = g :=
  Polynomial.homogenize_eq_of_isHomogeneous hg rfl

/-- Dehomogenization of a nonzero homogeneous binary form is nonzero. -/
theorem dehomogX1_ne_zero {K : Type*} [CommRing K] {g : MvPolynomial (Fin 2) K}
    {m : ℕ} (hg : g.IsHomogeneous m) (hg0 : g ≠ 0) :
    dehomogX1 g ≠ 0 := by
  intro h0; apply hg0; rw [← homogenize_dehomogX1 hg, h0, Polynomial.homogenize_zero]

/-- Homogenizing `X - C a` in degree `1` gives `linearForm ![1, -a]`. -/
theorem homogenize_X_sub_C {K : Type*} [CommRing K] (a : K) :
    (Polynomial.X - Polynomial.C a).homogenize 1 = linearForm ![1, -a] := by
  rw [Polynomial.homogenize_sub, Polynomial.homogenize_X one_ne_zero, Polynomial.homogenize_C,
    Nat.sub_self, pow_zero, mul_one, linearForm_def, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- Every nonzero binary linear form over a field is irreducible. -/
theorem linearForm_irreducible {K : Type*} [Field K] {v : Fin 2 → K} (hv : v ≠ 0) :
    Irreducible (linearForm v) := by
  have hlin0 : linearForm v ≠ 0 := mt linearForm_eq_zero_iff.mp hv
  have hlin1 : (linearForm v).IsHomogeneous 1 := isHomogeneous_linearForm v
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg := totalDegree_eq_zero_iff_eq_C.mpr (eq_C_of_isUnit_homogeneous hlin1 hu)
    rw [totalDegree_eq_of_isHomogeneous hlin1 hlin0] at hdeg; omega
  · have ha0 : a ≠ 0 := fun h ↦ hlin0 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h ↦ hlin0 (by simp [hab, h])
    obtain ⟨_, _, hdeg⟩ := isHomogeneous_of_mul (hab ▸ hlin1) ha0 hb0
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
    · left
      have hc : a = C (a.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp ha
      rw [hc]
      refine RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr fun hc0 ↦ ha0 ?_)
      rw [hc, hc0, map_zero]
    · right
      have hc : b = C (b.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hb
      rw [hc]
      refine RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr fun hc0 ↦ hb0 ?_)
      rw [hc, hc0, map_zero]

/-- Over `ℂ`, every nonzero homogeneous binary form of degree `m` splits into `m` nonzero linear
factors. -/
theorem splitsIntoLinearFactors_complex {g : MvPolynomial (Fin 2) ℂ} {m : ℕ}
    (hg : g.IsHomogeneous m) (hg0 : g ≠ 0) :
    splitsIntoLinearFactors g m := by
  rw [splitsIntoLinearFactors_iff]
  let p : Polynomial ℂ := dehomogX1 g
  have hp0 : p ≠ 0 := dehomogX1_ne_zero hg hg0
  have hdeg_le : p.natDegree ≤ m := dehomogX1_natDegree_le hg
  have hsplits : Polynomial.Splits p := IsAlgClosed.splits p
  have hex_fin : ∀ s : Multiset ℂ, ∃ r : Fin s.card → ℂ,
      (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        ∏ i : Fin s.card, (Polynomial.X - Polynomial.C (r i)) := by
    intro s; induction s using Multiset.induction_on with
    | empty =>
      refine ⟨Fin.elim0, ?_⟩
      change 1 = ∏ i : Fin 0, (Polynomial.X - Polynomial.C (Fin.elim0 i))
      rw [Fin.prod_univ_zero]
    | @cons a s ih =>
      obtain ⟨r, hr⟩ := ih
      let r' : Fin (a ::ₘ s).card → ℂ := fun i ↦
        Fin.cases a r (Fin.cast (Multiset.card_cons a s) i)
      refine ⟨r', ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, hr]
      have hprod : ∏ i : Fin (a ::ₘ s).card, (Polynomial.X - Polynomial.C (r' i)) =
          ∏ i : Fin (s.card + 1), (Polynomial.X - Polynomial.C (Fin.cases a r i)) :=
        Fintype.prod_equiv (finCongr (Multiset.card_cons a s)) _ _ (fun _ ↦ rfl)
      rw [hprod, Fin.prod_univ_succ]; simp
  obtain ⟨r, hprod_roots⟩ := hex_fin p.roots
  let k : ℕ := p.roots.card
  have hk_eq : k = p.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hp_eq : p = Polynomial.C p.leadingCoeff *
      ∏ i : Fin k, (Polynomial.X - Polynomial.C (r i)) := by
    rw [← hprod_roots]; exact hsplits.eq_prod_roots
  have hhom_prod : (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))).homogenize k =
      ∏ i : Fin k, linearForm ![1, -r i] := by
    have hdeg1 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (Polynomial.X - Polynomial.C (r i)).natDegree ≤ 1 := fun i _ ↦
      (Polynomial.natDegree_X_sub_C (r i)).le
    have hsum1 : ∑ _i : Fin k, (1 : ℕ) = k := by simp
    convert Polynomial.homogenize_finsetProd hdeg1 using 1
    · rw [hsum1]
    · exact Finset.prod_congr rfl fun i _ ↦ (homogenize_X_sub_C (r i)).symm
  have hprod_deg : (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))).natDegree ≤ k :=
    (Polynomial.natDegree_prod_le _ _).trans (by simp)
  have hk_le : k ≤ m := hk_eq ▸ hdeg_le
  have hg_eq : g = C p.leadingCoeff *
      ((∏ i : Fin k, linearForm ![1, -r i]) * linearForm (![0, 1] : Fin 2 → ℂ) ^ (m - k)) := by
    have hk_add : k + (m - k) = m := Nat.add_sub_of_le hk_le
    calc
      g = p.homogenize m := (homogenize_dehomogX1 hg).symm
      _ = (Polynomial.C p.leadingCoeff *
            ((∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))) * 1)).homogenize (k + (m - k)) := by
          rw [hk_add, mul_one, ← hp_eq]
      _ = C p.leadingCoeff *
            ((∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))).homogenize k *
              (1 : Polynomial ℂ).homogenize (m - k)) := by
          rw [Polynomial.homogenize_C_mul, Polynomial.homogenize_mul _ _ hprod_deg (by simp)]
      _ = C p.leadingCoeff *
            ((∏ i : Fin k, linearForm ![1, -r i]) *
              linearForm (![0, 1] : Fin 2 → ℂ) ^ (m - k)) := by
          rw [hhom_prod, Polynomial.homogenize_one]
          simp [linearForm_def, Fin.sum_univ_two]
  let e : Fin m ≃ Fin k ⊕ Fin (m - k) :=
    (finCongr (Nat.add_sub_of_le hk_le).symm).trans finSumFinEquiv.symm
  let v : Fin m → (Fin 2 → ℂ) := fun i ↦
    Sum.elim (fun j : Fin k ↦ ![1, -r j]) (fun _ : Fin (m - k) ↦ ![0, 1]) (e i)
  refine ⟨p.leadingCoeff, v, Polynomial.leadingCoeff_ne_zero.mpr hp0, fun i ↦ ?_, ?_⟩
  · cases h : e i with
    | inl j =>
      intro h0
      exact (one_ne_zero (α := ℂ)) (by simpa [v, h] using congrFun h0 (0 : Fin 2))
    | inr j =>
      intro h0
      exact (one_ne_zero (α := ℂ)) (by simpa [v, h] using congrFun h0 (1 : Fin 2))
  · rw [hg_eq]; congr 1
    have hreindex : ∏ i : Fin m, linearForm (v i) =
        ∏ x : Fin k ⊕ Fin (m - k),
          linearForm (Sum.elim (fun j : Fin k ↦ ![1, -r j])
            (fun _ : Fin (m - k) ↦ ![0, 1]) x) :=
      Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
    rw [hreindex, Fintype.prod_sum_type]; simp

end HomogenizationAndSplitting

/-! ### 2. Square-Free Apolar Forms and Waring Rank Upper Bound -/

section SquarefreeApolar

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Product of two relatively prime square-free elements in a UFD is square-free. -/
theorem squarefree_mul_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a b : R} (hcop : IsRelPrime a b)
    (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (a * b) := by
  intro d hd
  by_contra hnu
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff, mul_eq_zero] at hd
    rcases hd with ha0 | hb0
    · exact ha.ne_zero ha0
    · exact hb.ne_zero hb0
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd0
  have hp : Prime p := hp_irr.prime
  have hp2_dvd : p * p ∣ a * b := (mul_dvd_mul hp_dvd hp_dvd).trans hd
  rcases hp.dvd_mul.mp (dvd_trans (dvd_mul_right p p) hp2_dvd) with hpa | hpb
  · obtain ⟨a', rfl⟩ := hpa
    have h1 : p * p ∣ p * (a' * b) := by simpa [mul_assoc] using hp2_dvd
    have hp_ab : p ∣ a' * b := (mul_dvd_mul_iff_left hp.ne_zero).mp h1
    rcases hp.dvd_mul.mp hp_ab with hpa' | hpb
    · obtain ⟨a'', rfl⟩ := hpa'
      exact hp.not_isUnit (ha p ⟨a'', by ring⟩)
    · exact hp.not_isUnit (hcop (dvd_mul_right p a') hpb)
  · obtain ⟨b', rfl⟩ := hpb
    have h1 : p * p ∣ p * (a * b') := by
      have : a * (p * b') = p * (a * b') := by ring
      rwa [this] at hp2_dvd
    have hp_ab : p ∣ a * b' := (mul_dvd_mul_iff_left hp.ne_zero).mp h1
    rcases hp.dvd_mul.mp hp_ab with hpa | hpb'
    · exact hp.not_isUnit (hcop hpa (dvd_mul_right p b'))
    · obtain ⟨b'', rfl⟩ := hpb'
      exact hp.not_isUnit (hb p ⟨b'', by ring⟩)

/-- The orthogonal vector `![-v 1, v 0]` to a binary vector `v : Fin 2 → K`. -/
def perpVec {K : Type*} [CommRing K] (v : Fin 2 → K) : Fin 2 → K := ![-v 1, v 0]

/-- Definitional expansion of `perpVec`. -/
theorem perpVec_def {K : Type*} [CommRing K] (v : Fin 2 → K) :
    perpVec v = ![-v 1, v 0] := by rfl

/-- `perpVec v` is nonzero whenever `v` is nonzero. -/
theorem perpVec_ne_zero {K : Type*} [CommRing K] {v : Fin 2 → K} (hv : v ≠ 0) :
    perpVec v ≠ 0 := by
  intro h0; apply hv; ext i; fin_cases i
  · simpa [perpVec_def] using congrFun h0 1
  · simpa [perpVec_def] using congrFun h0 0

/-- `linearForm v` vanishes at `perpVec v`. -/
theorem eval_perpVec_linearForm {K : Type*} [CommRing K] (v : Fin 2 → K) :
    eval (perpVec v) (linearForm v) = 0 := by
  simp only [perpVec_def, linearForm_def, Fin.sum_univ_two, map_add, map_mul, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma linearForm_dvd_of_eval_perpVec_eq_zero_of_zero_ne {K : Type*} [Field K]
    {v : Fin 2 → K} (hv0 : v 0 ≠ 0) {q : MvPolynomial (Fin 2) K} {n : ℕ}
    (hq : q.IsHomogeneous n) (heval : eval (perpVec v) q = 0) :
    linearForm v ∣ q := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  let mk := Ideal.Quotient.mk (Ideal.span ({linearForm v} : Set (MvPolynomial (Fin 2) K)))
  have hmk_lin : mk (linearForm v) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let u : Fin 2 → K := ![-v 1 / v 0, 1]
  have hX0 : mk (X 0) = mk (C (u 0) * X 1) := by
    rw [← sub_eq_zero, ← map_sub]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨C (v 0)⁻¹, ?_⟩)
    simp only [u, Matrix.cons_val_zero, linearForm_def, Fin.sum_univ_two]
    have hC1 : C (v 0) * C (v 0)⁻¹ = (1 : MvPolynomial (Fin 2) K) := by
      rw [← map_mul, mul_inv_cancel₀ hv0, map_one]
    have hC2 : (C (-v 1 / v 0) : MvPolynomial (Fin 2) K) = -(C (v 1) * C (v 0)⁻¹) := by
      rw [div_eq_mul_inv, neg_mul, map_neg, map_mul]
    rw [hC2]
    calc
      (X 0 : MvPolynomial (Fin 2) K) - -(C (v 1) * C (v 0)⁻¹) * X 1
          = (C (v 0) * C (v 0)⁻¹) * X 0 + C (v 1) * C (v 0)⁻¹ * X 1 := by
            rw [hC1]; ring
      _ = (C (v 0) * X 0 + C (v 1) * X 1) * C (v 0)⁻¹ := by ring
  have hcong : ∀ p : MvPolynomial (Fin 2) K,
      mk p = mk (aeval (![C (u 0) * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) K) p) := by
    intro p; induction p using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X _ i ih => fin_cases i <;> simp [ih, hX0]
  have haeval_hom : aeval (![C (u 0) * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) K) q =
      C (eval u q) * X 1 ^ n := by
    conv_lhs => rw [q.as_sum, map_sum]
    conv_rhs => rw [q.as_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hdeg : s.degree = n := by
      rw [Finsupp.degree_eq_weight_one]; exact hq (mem_support_iff.mp hs)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
    rw [aeval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Fin.prod_univ_two]
    have hu1 : u 1 = 1 := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hu1, one_pow, mul_one,
      ← C_eq_algebraMap, mul_pow, ← map_pow]
    rw [map_mul, ← hdeg, pow_add]
    ring
  have hperp_eq : perpVec v = v 0 • u := by
    ext i; fin_cases i
    · change -v 1 = v 0 * (-v 1 / v 0)
      field_simp [hv0]
    · change v 0 = v 0 * 1
      ring
  have hev_u : eval u q = 0 := by
    rw [hperp_eq, eval_smul_of_isHomogeneous hq, mul_eq_zero, pow_eq_zero_iff'] at heval
    exact heval.resolve_left fun h ↦ hv0 h.1
  rw [hcong q, haeval_hom, hev_u, map_zero, zero_mul, map_zero]

private lemma linearForm_dvd_of_eval_perpVec_eq_zero {K : Type*} [Field K] {v : Fin 2 → K}
    (hv : v ≠ 0) {q : MvPolynomial (Fin 2) K} {n : ℕ} (hq : q.IsHomogeneous n)
    (heval : eval (perpVec v) q = 0) :
    linearForm v ∣ q := by
  by_cases hv0 : v 0 ≠ 0
  · exact linearForm_dvd_of_eval_perpVec_eq_zero_of_zero_ne hv0 hq heval
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := fun hv1' ↦ hv (by ext i; fin_cases i <;> simp [hv0, hv1'])
    let S : Matrix (Fin 2) (Fin 2) K := ![![0, 1], ![1, 0]]
    have hSS : S * S = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [S]
    let v' : Fin 2 → K := ![v 1, v 0]
    have hS_lin : coordChange S (linearForm v') = linearForm v := by
      rw [coordChange_linearForm]
      simp only [S, v', linearForm_def, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add, add_zero]
    have hev' : eval (perpVec v') (coordChange S q) = 0 := by
      have hcomm : ∀ p : MvPolynomial (Fin 2) K,
          eval (perpVec v') (coordChange S p) = eval (-perpVec v) p := by
        intro p; induction p using MvPolynomial.induction_on with
        | C a => simp
        | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
        | mul_X p i ih =>
          rw [map_mul, map_mul, map_mul, ih, coordChange_X]
          fin_cases i
          · simp [S, v', perpVec_def, hv0]
          · simp [S, v', perpVec_def, hv0]
      rw [hcomm, show -perpVec v = (-1 : K) • perpVec v from by simp,
        eval_smul_of_isHomogeneous hq, heval, mul_zero]
    have hdvd' := linearForm_dvd_of_eval_perpVec_eq_zero_of_zero_ne hv1
      (coordChange_isHomogeneous S hq) hev'
    have hdvd := map_dvd (coordChange S) hdvd'
    rwa [hS_lin, coordChange_mul, hSS, coordChange_one] at hdvd

private lemma linearForm_dvd_of_mem_projPointIdeal {K : Type*} [Field K] {v : Fin 2 → K}
    (hv : v ≠ 0) {q : MvPolynomial (Fin 2) K}
    (hq : q ∈ projPointIdeal (Projectivization.mk K (perpVec v) (perpVec_ne_zero hv))) :
    linearForm v ∣ q := by
  rw [← sum_homogeneousComponent q]
  refine Finset.dvd_sum fun n _ ↦ linearForm_dvd_of_eval_perpVec_eq_zero hv
    (homogeneousComponent_isHomogeneous n q) ?_
  exact (mem_projPointIdeal_iff_of_isHomogeneous (perpVec_ne_zero hv) rfl
    (homogeneousComponent_isHomogeneous n q)).mp
    (homogeneousComponent_mem_of_mem (projPointIdeal _).isHomogeneous hq n)

private lemma prod_dvd_of_pairwise_not_associated {R ι : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (s : Finset ι) (f : ι → R) (q : R)
    (hirr : ∀ i ∈ s, Irreducible (f i))
    (hassoc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ q) :
    (∏ i ∈ s, f i) ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod_dvd : (∏ i ∈ s, f i) ∣ q := ih
      (fun i hi ↦ hirr i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦ hassoc i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij)
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have ha_prime : Prime (f a) := (hirr a (Finset.mem_insert_self a s)).prime
    have hcop : IsRelPrime (f a) (∏ i ∈ s, f i) := by
      refine ha_prime.irreducible.isRelPrime_iff_not_dvd.mpr fun hdiv ↦ ?_
      obtain ⟨j, hj, hj_dvd⟩ := ha_prime.exists_mem_finset_dvd hdiv
      have hj_irr := hirr j (Finset.mem_insert_of_mem hj)
      have hj_ass : Associated (f a) (f j) :=
        ((hj_irr.dvd_iff.mp hj_dvd).resolve_left ha_prime.not_isUnit).symm
      exact hassoc a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun heq ↦ ha (heq ▸ hj)) hj_ass
    exact hcop.mul_dvd (hdvd a (Finset.mem_insert_self a s)) hprod_dvd

/-- The product of dual linear forms `linearForm (perpVec P.rep)` over a finite projective point
set `X` lies in `projPointsIdeal X`. -/
theorem prod_perpVec_mem_projPointsIdeal {K : Type*} [Field K]
    (X : Finset (Projectivization K (Fin 2 → K))) :
    (∏ P ∈ X, linearForm (perpVec P.rep)) ∈
      (projPointsIdeal (X : Set (Projectivization K (Fin 2 → K)))).toIdeal := by
  rw [HomogeneousIdeal.mem_iff, mem_projPointsIdeal_iff]
  intro P hP
  have hprod_hom : (∏ Q ∈ X, linearForm (perpVec Q.rep)).IsHomogeneous X.card := by
    simpa using IsHomogeneous.prod X (fun Q ↦ linearForm (perpVec Q.rep)) (fun _ ↦ 1)
      (fun Q _ ↦ isHomogeneous_linearForm (perpVec Q.rep))
  rw [mem_projPointIdeal_iff_of_isHomogeneous P.rep_ne_zero P.mk_rep hprod_hom, eval_prod]
  refine Finset.prod_eq_zero hP ?_
  have hperp : perpVec (perpVec P.rep) = (-1 : K) • P.rep := by
    ext i; fin_cases i <;> simp [perpVec_def]
  have h0 := eval_perpVec_linearForm (perpVec P.rep)
  rw [hperp, eval_smul_of_isHomogeneous (isHomogeneous_linearForm (perpVec P.rep)), pow_one,
    neg_one_mul, neg_eq_zero] at h0
  exact h0

/-- The product of dual linear forms `linearForm (perpVec P.rep)` over a finite projective point
set `X` is square-free. -/
theorem prod_perpVec_squarefree {K : Type*} [Field K]
    (X : Finset (Projectivization K (Fin 2 → K))) :
    Squarefree (∏ P ∈ X, linearForm (perpVec P.rep)) := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | @insert P S hP ih =>
    rw [Finset.prod_insert hP]
    have hP_prime : Prime (linearForm (perpVec P.rep)) :=
      (linearForm_irreducible (perpVec_ne_zero P.rep_ne_zero)).prime
    have hcop : IsRelPrime (linearForm (perpVec P.rep))
        (∏ Q ∈ S, linearForm (perpVec Q.rep)) := by
      refine hP_prime.irreducible.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ ?_
      obtain ⟨Q, hQS, hQ_dvd⟩ := hP_prime.exists_mem_finset_dvd hdvd
      have hQ_irr := linearForm_irreducible (perpVec_ne_zero Q.rep_ne_zero)
      have hass : Associated (linearForm (perpVec P.rep)) (linearForm (perpVec Q.rep)) :=
        ((hQ_irr.dvd_iff.mp hQ_dvd).resolve_left hP_prime.not_isUnit).symm
      obtain ⟨u, hu⟩ := hass
      have hu_deg0 : (u : MvPolynomial (Fin 2) K).totalDegree = 0 := by
        have hmul : (linearForm (perpVec P.rep) * (u : MvPolynomial (Fin 2) K)).IsHomogeneous 1 :=
          hu ▸ isHomogeneous_linearForm (perpVec Q.rep)
        obtain ⟨_, _, hsum⟩ := isHomogeneous_of_mul hmul hP_prime.ne_zero u.ne_zero
        rw [totalDegree_eq_of_isHomogeneous (isHomogeneous_linearForm _) hP_prime.ne_zero] at hsum
        omega
      have hc : (u : MvPolynomial (Fin 2) K) = C ((u : MvPolynomial (Fin 2) K).coeff 0) :=
        totalDegree_eq_zero_iff_eq_C.mp hu_deg0
      set c : K := (u : MvPolynomial (Fin 2) K).coeff 0
      have hPQ : P = Q := by
        rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
        have hlin : C c * linearForm (perpVec P.rep) = linearForm (perpVec Q.rep) := by
          have h1 : linearForm (perpVec P.rep) * C c = linearForm (perpVec Q.rep) := by
            simpa [Units.smul_def, hc] using hu
          rwa [mul_comm] at h1
        have h0 := congrArg (eval (![1, 0] : Fin 2 → K)) hlin
        have h1 := congrArg (eval (![0, 1] : Fin 2 → K)) hlin
        simp only [map_mul, eval_C, eval_linearForm, Fin.sum_univ_two, perpVec_def,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
        have hc0 : c ≠ 0 := fun hc0' ↦ u.ne_zero (by rw [hc, hc0', map_zero])
        refine ⟨c⁻¹, ?_⟩
        ext i; fin_cases i
        · change c⁻¹ * Q.rep 0 = P.rep 0
          rw [← h1]; field_simp [hc0]
        · change c⁻¹ * Q.rep 1 = P.rep 1
          have h0' : c * P.rep 1 = Q.rep 1 := by linear_combination -h0
          rw [← h0']; field_simp [hc0]
      exact hP (hPQ ▸ hQS)
    exact squarefree_mul_of_isRelPrime hcop hP_prime.squarefree ih

/-- If a square-free form `g ∈ apolarIdeal F` splits into `m` linear factors over a
characteristic-zero field `K`, then `MvPolynomial.waringRank F d ≤ m`. -/
theorem waringRank_le_of_splits_squarefree_mem_apolar {K : Type*} [Field K] [CharZero K]
    {F g : MvPolynomial (Fin 2) K} {d m : ℕ}
    (hF : F.IsHomogeneous d) (hg : g ∈ apolarIdeal F) (hsplit : splitsIntoLinearFactors g m)
    (hsq : Squarefree g) :
    MvPolynomial.waringRank F d ≤ m := by
  classical
  obtain ⟨c, v, hc0, hv, rfl⟩ := splitsIntoLinearFactors_iff.mp hsplit
  let P : Fin m → Projectivization K (Fin 2 → K) :=
    fun i ↦ Projectivization.mk K (perpVec (v i)) (perpVec_ne_zero (hv i))
  let X : Finset (Projectivization K (Fin 2 → K)) := Finset.univ.image P
  have hnot_ass : ∀ i j : Fin m, i ≠ j → ¬ Associated (linearForm (v i)) (linearForm (v j)) := by
    intro i j hij hass
    have hsq_dvd : linearForm (v i) * linearForm (v i) ∣
        C c * ∏ k : Fin m, linearForm (v k) := by
      have h1 : linearForm (v i) * linearForm (v j) ∣ ∏ k : Fin m, linearForm (v k) := by
        have hprod_eq : ∏ k ∈ ({i, j} : Finset (Fin m)), linearForm (v k) =
            linearForm (v i) * linearForm (v j) := Finset.prod_pair hij
        rw [← hprod_eq]
        exact Finset.prod_dvd_prod_of_subset {i, j} Finset.univ _ (Finset.subset_univ _)
      exact (mul_dvd_mul_left (linearForm (v i)) hass.dvd).trans (h1.trans (dvd_mul_left _ _))
    exact (linearForm_irreducible (hv i)).not_isUnit (hsq (linearForm (v i)) hsq_dvd)
  have hle_apolar : (projPointsIdeal (X : Set (Projectivization K (Fin 2 → K)))).toIdeal ≤
      apolarAnnihilator F := by
    intro q hq
    rw [HomogeneousIdeal.mem_iff, mem_projPointsIdeal_iff] at hq
    have hdvd_prod : (∏ i : Fin m, linearForm (v i)) ∣ q :=
      prod_dvd_of_pairwise_not_associated Finset.univ (fun i ↦ linearForm (v i)) q
        (fun i _ ↦ linearForm_irreducible (hv i))
        (fun i _ j _ hij ↦ hnot_ass i j hij)
        (fun i _ ↦ linearForm_dvd_of_mem_projPointIdeal (hv i)
          (hq (P i) (Finset.mem_image_of_mem P (Finset.mem_univ i))))
    have hdvd_g : (C c * ∏ i : Fin m, linearForm (v i)) ∣ q :=
      (RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc0)).mul_left_dvd.mpr hdvd_prod
    have hg' : C c * ∏ i : Fin m, linearForm (v i) ∈ apolarAnnihilator F := by
      rwa [← apolarIdeal_def]
    obtain ⟨r, rfl⟩ := hdvd_g
    exact (apolarAnnihilator F).mul_mem_right r hg'
  exact (waringRank_le_of_apolar hF hle_apolar).trans
    (Finset.card_image_le.trans_eq (Finset.card_fin m))

/-- If a nonzero square-free binary form `g` of degree `m` lies in `apolarIdeal F`, then
`MvPolynomial.waringRank F d ≤ m`. -/
theorem waringRank_le_of_squarefree_mem_apolar {F g : MvPolynomial (Fin 2) ℂ} {d m : ℕ}
    (hF : F.IsHomogeneous d) (hg : g ∈ apolarIdeal F) (hgm : g.IsHomogeneous m)
    (hg0 : g ≠ 0) (hsq : Squarefree g) :
    MvPolynomial.waringRank F d ≤ m :=
  waringRank_le_of_splits_squarefree_mem_apolar hF hg (splitsIntoLinearFactors_complex hgm hg0) hsq

end SquarefreeApolar

end Papers.arxiv_2106_15658

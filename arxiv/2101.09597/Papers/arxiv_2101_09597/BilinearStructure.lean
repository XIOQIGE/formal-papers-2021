module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Giorgis Petridis, "Almost
   orthogonal subsets of vector spaces over finite fields", arXiv:2101.09597,
   https://arxiv.org/abs/2101.09597, DOI: https://doi.org/10.1016/j.ejc.2022.103515. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09597.Defs
import Mathlib.Algebra.CharP.Reduced
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.ComputeDegree
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Normal Forms, Structural Decomposition, and Extremal Orthogonal Sets

This module establishes the structural and classification theory of symmetric non-degenerate
bilinear forms and orthogonal sets over finite fields from `arXiv:2101.09597` (Ali Mohammadi and
Giorgis Petridis, *Almost orthogonal subsets of vector spaces over finite fields*), proved under
standard Lean axioms:
* **Matrix congruence and equivalence**: `equivalent_iff_isMatrixCongruent` equates bilinear-form
  equivalence on $F^n$ with matrix congruence $A = M^T B M$.
* **Canonical normal forms over finite fields**: `equivalent_oddNormalForm` and
  `equivalent_evenNormalForm` classify non-degenerate symmetric bilinear forms in odd
  characteristic up to equivalence by $(n, \varepsilon(\mathcal{B}))$; over $\mathbb{F}_2$,
  `charTwo_equivalent_dotProductForm_of_odd`, `charTwo_equivalent_dotProduct_or_blockHyperbolic`,
  and `charTwo_isometryEquiv_dotProduct_or_blockHyperbolic_of_even` classify forms into
  `dotProductForm` and `Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)`.
* **Structural decomposition and extremal bounds**: `orthogonalSet_structure` decomposes any finite
  orthogonal set $S$ into an isotropic subspace $W$ and its non-self-orthogonal subset $T$ with
  $S \subseteq W \sqcup T$ and $2 \dim(W) + |T| \le \dim(V)$, yielding `maxOrthogonalDim_eq`,
  `maxOrthogonalDim_zmod_two`, `maxKLOrthogonalCard_two_two_eq`,
  `berlekamp_source_formula_counterexample`, and
  `maxKLOrthogonalCard_two_two_dotProductForm_zmod_two`.

## Source correspondence
* Section 1.2 (`main.tex` lines 97–133): ``, ``, and
  ``.
* Section 3.1 & 4 (`main.tex` lines 377–403, 590–595): ``, ``,
  ``, and the formula for $d_n$.

## Formalization notes
* `` (`main.tex` lines 394–403): Berlekamp (1969) allowed $\emptyset$ (corresponding
  to $\bm{0} \in \mathbb{F}_2^n$), whereas `` excludes $\bm{0}$, shifting
  the $n \ge 6$ values down by $1$; see `berlekamp_source_formula_counterexample` and
  `maxKLOrthogonalCard_two_two_dotProductForm_zmod_two`.
-/

public section

namespace Papers.arxiv_2101_09597

open LinearMap (BilinForm)
open scoped Matrix

/-! ### Matrix congruence and bilinear-form equivalence -/

/-- Two bilinear forms on $F^n$ are equivalent if and only if their standard matrices are
congruent (`main.tex` lines 97–101). -/
theorem equivalent_iff_isMatrixCongruent {F : Type*} [CommRing F] {n : ℕ}
    (B₁ B₂ : BilinForm F (Fin n → F)) :
    B₁.Equivalent B₂ ↔ IsMatrixCongruent (BilinForm.toMatrix' B₁) (BilinForm.toMatrix' B₂) := by
  rw [isMatrixCongruent_iff]
  constructor
  · rintro ⟨e⟩
    let M : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
    let N : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.symm.toLinearEquiv.toLinearMap
    have hMN : M * N = 1 := by
      have hmul : (e.toLinearEquiv.toLinearMap : Module.End F (Fin n → F)) *
          e.symm.toLinearEquiv.toLinearMap = 1 := by ext x; simp
      rw [← LinearMap.toMatrix'_mul, hmul, LinearMap.toMatrix'_one]
    have hNM : N * M = 1 := by
      have hmul : (e.symm.toLinearEquiv.toLinearMap : Module.End F (Fin n → F)) *
          e.toLinearEquiv.toLinearMap = 1 := by ext x; simp
      rw [← LinearMap.toMatrix'_mul, hmul, LinearMap.toMatrix'_one]
    refine ⟨M, (Matrix.isUnit_iff_isUnit_det M).mp ⟨⟨M, N, hMN, hNM⟩, rfl⟩, ?_⟩
    have hcomp : B₂.comp e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap = B₁ :=
      BilinForm.ext fun x y ↦ e.map_app y x
    rw [← hcomp, BilinForm.toMatrix'_comp]
  · rintro ⟨M, hM, heq⟩
    let _ : Invertible M := M.invertibleOfIsUnitDet hM
    refine ⟨⟨Matrix.toLinearEquiv' M inferInstance, fun x y ↦ ?_⟩⟩
    have hcomp : (Matrix.toBilin' (BilinForm.toMatrix' B₂)).comp
        (Matrix.toLin' M) (Matrix.toLin' M) = B₁ := by
      rw [Matrix.toBilin'_comp, ← heq, Matrix.toBilin'_toMatrix']
    simpa [Matrix.toBilin'_toMatrix'] using BilinForm.congr_fun hcomp x y

/-- Every bilinear form on an $m$-dimensional vector space $V$ over $F$ is isometric to a
bilinear form on $F^m$, preserving symmetry, non-degeneracy, and `subspaceEpsilon`. -/
theorem exists_isometryEquiv_pi_of_finrank_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {m : ℕ} (hm : Module.finrank F V = m) (B : BilinForm F V) :
    ∃ B' : BilinForm F (Fin m → F),
      B.Equivalent B' ∧ (B.IsSymm → B'.IsSymm) ∧ (B.Nondegenerate → B'.Nondegenerate) ∧
        ∀ γ : F, subspaceEpsilon γ B = epsilon γ B' := by
  let b : Module.Basis (Fin m) F V := (Module.finBasis F V).reindex (finCongr hm)
  let B' : BilinForm F (Fin m → F) := Matrix.toBilin' (BilinForm.toMatrix b B)
  have hmat : BilinForm.toMatrix b B = BilinForm.toMatrix (Pi.basisFun F (Fin m)) B' := by
    simp [B', BilinForm.toMatrix_basisFun]
  let e : B.IsometryEquiv B' := b.isometryEquivOfToMatrixEq (Pi.basisFun F (Fin m)) hmat
  refine ⟨B', ⟨e⟩, fun hsymm ↦ ⟨fun x y ↦ ?_⟩, fun hnd ↦ ?_, fun γ ↦ ?_⟩
  · rw [← e.symm.map_app, ← e.symm.map_app, hsymm.eq]
  · rwa [BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun F (Fin m)), ← hmat,
      ← BilinForm.nondegenerate_iff_det_ne_zero b]
  · simpa using subspaceEpsilon_eq_of_isometryEquiv e γ

/-! ### Non-degeneracy and $\varepsilon$-invariants of canonical normal forms -/

private lemma toMatrix_pi_basisFun_eq_toMatrix' {F : Type*} [CommRing F] {n : ℕ}
    (B : BilinForm F (Fin n → F)) :
    BilinForm.toMatrix (Pi.basisFun F (Fin n)) B = BilinForm.toMatrix' B := by
  ext i j; simp [BilinForm.toMatrix_apply, BilinForm.toMatrix'_apply]

private lemma toBilin'_diagonal_apply {F : Type*} [CommRing F] {n : ℕ} (d p q : Fin n → F) :
    Matrix.toBilin' (Matrix.diagonal d) p q = ∑ k : Fin n, d k * (p k * q k) := by
  rw [Matrix.toBilin'_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · rw [Matrix.diagonal_apply_eq]; ring
  · intro l _ hlk; simp [Matrix.diagonal_apply_ne' _ hlk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- `oddNormalForm n e` is non-degenerate whenever $e \neq 0$. -/
theorem nondegenerate_oddNormalForm {F : Type*} [Field F] (n : ℕ) {e : F} (he : e ≠ 0) :
    (oddNormalForm n e).Nondegenerate := by
  rw [BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun F (Fin n)),
    toMatrix_pi_basisFun_eq_toMatrix', toMatrix'_oddNormalForm, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  split_ifs <;> [exact he; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)]

/-- `evenNormalForm n e` is non-degenerate whenever $e \neq 0$. -/
theorem nondegenerate_evenNormalForm {F : Type*} [Field F] (n : ℕ) {e : F} (he : e ≠ 0) :
    (evenNormalForm n e).Nondegenerate := by
  rw [BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun F (Fin n)),
    toMatrix_pi_basisFun_eq_toMatrix', toMatrix'_evenNormalForm, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  split_ifs <;> [exact neg_ne_zero.mpr he; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)]

private lemma prod_neg_one_pow_range_two_mul {F : Type*} [CommRing F] :
    ∀ k : ℕ, (∏ i ∈ Finset.range (2 * k), (-1 : F) ^ i) = (-1 : F) ^ k
  | 0 => by simp
  | k + 1 => by
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have hev : (-1 : F) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
    have hod : (-1 : F) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    rw [h1, Finset.prod_range_succ, Finset.prod_range_succ, prod_neg_one_pow_range_two_mul k,
      hev, hod, pow_succ]; ring

private lemma det_oddNormalForm {F : Type*} [CommRing F] {n : ℕ} (hn : Odd n) (e : F) :
    (BilinForm.toMatrix' (oddNormalForm n e)).det = (-1 : F) ^ (n / 2) * e := by
  obtain ⟨k, rfl⟩ := hn
  rw [(by omega : (2 * k + 1) / 2 = k), toMatrix'_oddNormalForm, Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun i ↦ if i + 1 = 2 * k + 1 then e else (-1 : F) ^ i),
    Finset.prod_range_succ]
  have hlt : ∀ i ∈ Finset.range (2 * k),
      (if i + 1 = 2 * k + 1 then e else (-1 : F) ^ i) = (-1 : F) ^ i := fun i hi ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [Finset.mem_range] at hi; omega)
  rw [Finset.prod_congr rfl hlt, prod_neg_one_pow_range_two_mul]; simp

private lemma det_evenNormalForm {F : Type*} [CommRing F] {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    (e : F) : (BilinForm.toMatrix' (evenNormalForm n e)).det = (-1 : F) ^ (n / 2) * e := by
  obtain ⟨m, hm⟩ := hn
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hneq : n = 2 * k + 1 + 1 := by omega
  subst hneq
  rw [(by omega : (2 * k + 1 + 1) / 2 = k + 1), toMatrix'_evenNormalForm, Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun i ↦ if i + 1 = 2 * k + 1 + 1 then -e else (-1 : F) ^ i),
    Finset.prod_range_succ, Finset.prod_range_succ]
  have hlt : ∀ i ∈ Finset.range (2 * k),
      (if i + 1 = 2 * k + 1 + 1 then -e else (-1 : F) ^ i) = (-1 : F) ^ i := fun i hi ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [Finset.mem_range] at hi; omega)
  have hmid : (if 2 * k + 1 = 2 * k + 1 + 1 then -e else (-1 : F) ^ (2 * k)) = 1 := by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; exact Even.neg_one_pow ⟨k, by ring⟩
  rw [Finset.prod_congr rfl hlt, hmid, prod_neg_one_pow_range_two_mul]; simp [pow_succ]

/-- For odd $n$ and $e \in \{1, \gamma\}$, $\varepsilon(\text{oddNormalForm } n\ e) = e$. -/
theorem epsilon_oddNormalForm {F : Type*} [Field F] {n : ℕ} (hn : Odd n) {γ e : F}
    (hγ : ¬ IsSquare γ) (he : e = 1 ∨ e = γ) :
    epsilon γ (oddNormalForm n e) = e := by
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ (h0 ▸ IsSquare.zero)
  have hγ1 : γ ≠ 1 := fun h1 ↦ hγ (h1 ▸ IsSquare.one)
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> [exact one_ne_zero; exact hγ0]
  have hnd := nondegenerate_oddNormalForm n he0
  have hsign : (-1 : F) ^ (n / 2) * (BilinForm.toMatrix' (oddNormalForm n e)).det = e := by
    rw [det_oddNormalForm hn, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n / 2, rfl⟩, one_mul]
  rcases he with rfl | rfl
  · exact (epsilon_eq_one_iff hγ1 hnd).mpr (hsign.symm ▸ IsSquare.one)
  · exact (epsilon_eq_gamma_iff hγ1 hnd).mpr (hsign.symm ▸ hγ)

/-- For even $n \ge 2$ and $e \in \{1, \gamma\}$, $\varepsilon(\text{evenNormalForm } n\ e) = e$. -/
theorem epsilon_evenNormalForm {F : Type*} [Field F] {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    {γ e : F} (hγ : ¬ IsSquare γ) (he : e = 1 ∨ e = γ) :
    epsilon γ (evenNormalForm n e) = e := by
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ (h0 ▸ IsSquare.zero)
  have hγ1 : γ ≠ 1 := fun h1 ↦ hγ (h1 ▸ IsSquare.one)
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> [exact one_ne_zero; exact hγ0]
  have hnd := nondegenerate_evenNormalForm n he0
  have hsign : (-1 : F) ^ (n / 2) * (BilinForm.toMatrix' (evenNormalForm n e)).det = e := by
    rw [det_evenNormalForm hn hn2, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n / 2, rfl⟩, one_mul]
  rcases he with rfl | rfl
  · exact (epsilon_eq_one_iff hγ1 hnd).mpr (hsign.symm ▸ IsSquare.one)
  · exact (epsilon_eq_gamma_iff hγ1 hnd).mpr (hsign.symm ▸ hγ)

/-! ### Normal-form classification over finite fields (Section 1.2) -/

private lemma ringChar_ne_two_of_not_isSquare {F : Type*} [Field F] [Finite F] {γ : F}
    (hγ : ¬ IsSquare γ) : ringChar F ≠ 2 := by
  classical
  cases nonempty_fintype F
  exact fun hchar ↦ hγ (FiniteField.isSquare_of_char_two hchar γ)

private lemma three_le_card_of_not_isSquare {F : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) : 3 ≤ Fintype.card F := by
  have hodd := FiniteField.odd_card_of_char_ne_two (ringChar_ne_two_of_not_isSquare hγ)
  have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
  omega

private lemma exists_mul_sq_add_mul_sq_eq_of_char_ne_two {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (a' : F) :
    ∃ x y : F, a * x ^ 2 + c * y ^ 2 = a' := by
  classical
  cases nonempty_fintype F
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
  let f : Polynomial F := Polynomial.C a * Polynomial.X ^ 2
  let g : Polynomial F := Polynomial.C c * Polynomial.X ^ 2 - Polynomial.C a'
  have hf : f.degree = 2 := by dsimp [f]; compute_degree!
  have hg : g.degree = 2 := by dsimp [g]; compute_degree!
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  simp only [f, g, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X] at hxy
  exact ⟨x, y, by linear_combination hxy⟩

private lemma exists_one_or_gamma_mul_sq {F : Type*} [Field F] [Finite F] {γ : F}
    (hγ : ¬ IsSquare γ) {a : F} (ha : a ≠ 0) :
    ∃ e s : F, (e = 1 ∨ e = γ) ∧ s ≠ 0 ∧ a = e * s ^ 2 := by
  classical
  cases nonempty_fintype F
  have hchar := ringChar_ne_two_of_not_isSquare hγ
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ (h0 ▸ IsSquare.zero)
  by_cases hsa : IsSquare a
  · obtain ⟨s, rfl⟩ := hsa
    exact ⟨1, s, Or.inl rfl, fun h0 ↦ ha (by simp [h0]), by ring⟩
  · have ha_pow : a ^ (Fintype.card F / 2) = -1 :=
      (FiniteField.pow_dichotomy hchar ha).resolve_left fun h1 ↦
        hsa ((FiniteField.isSquare_iff hchar ha).mpr h1)
    have hγ_pow : γ ^ (Fintype.card F / 2) = -1 :=
      (FiniteField.pow_dichotomy hchar hγ0).resolve_left fun h1 ↦
        hγ ((FiniteField.isSquare_iff hchar hγ0).mpr h1)
    have hdiv0 : a / γ ≠ 0 := div_ne_zero ha hγ0
    have hsq_div : IsSquare (a / γ) := by
      rw [FiniteField.isSquare_iff hchar hdiv0, div_pow, ha_pow, hγ_pow, div_self]
      exact neg_ne_zero.mpr one_ne_zero
    obtain ⟨s, hs⟩ := hsq_div
    refine ⟨γ, s, Or.inr rfl, fun h0 ↦ hdiv0 (by simp [hs, h0]), ?_⟩
    rw [← div_mul_cancel₀ a hγ0, hs]; ring

private lemma diagonal_equivalent_mul_sq {F : Type*} [Field F] {n : ℕ} (d s : Fin n → F)
    (hs : ∀ i, s i ≠ 0) :
    (Matrix.toBilin' (Matrix.diagonal d)).Equivalent
      (Matrix.toBilin' (Matrix.diagonal fun i ↦ d i * s i ^ 2)) := by
  rw [equivalent_iff_isMatrixCongruent, isMatrixCongruent_iff]
  simp only [BilinForm.toMatrix'_toBilin']
  refine ⟨Matrix.diagonal fun i ↦ (s i)⁻¹, ?_, ?_⟩
  · rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hs i))
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      have hs0 := hs i; field_simp [hs0]
    · simp [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, hij]

private lemma diagonal_equivalent_update_pair {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (d : Fin n → F) {i j : Fin n} (hij : i ≠ j)
    (hdi : d i ≠ 0) (hdj : d j ≠ 0) {a' : F} (ha' : a' ≠ 0) :
    (Matrix.toBilin' (Matrix.diagonal d)).Equivalent
      (Matrix.toBilin' (Matrix.diagonal
        (Function.update (Function.update d i a') j (d i * d j * a')))) := by
  obtain ⟨x, y, hxy⟩ := exists_mul_sq_add_mul_sq_eq_of_char_ne_two hchar hdi hdj a'
  let d' := Function.update (Function.update d i a') j (d i * d j * a')
  let f : (Fin n → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun v k ↦
        if k = i then x * v i - d j * y * v j
        else if k = j then y * v i + d i * x * v j else v k
      map_add' := fun u v ↦ by ext k; dsimp; split_ifs <;> ring
      map_smul' := fun c v ↦ by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let gFun : (Fin n → F) → (Fin n → F) := fun v k ↦
    if k = i then a'⁻¹ * (d i * x * v i + d j * y * v j)
    else if k = j then a'⁻¹ * (-y * v i + x * v j) else v k
  have hlinv : Function.LeftInverse gFun f := fun v ↦ by
    ext k; dsimp [f, gFun]
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, hij.symm]
      calc a'⁻¹ * (d k * x * (x * v k - d j * y * v j) + d j * y * (y * v k + d k * x * v j))
          = a'⁻¹ * (d k * x ^ 2 + d j * y ^ 2) * v k := by ring
        _ = v k := by rw [hxy, inv_mul_cancel₀ ha', one_mul]
    · by_cases hkj : k = j
      · subst hkj; simp only [hij.symm, ↓reduceIte]
        calc a'⁻¹ * (-y * (x * v i - d k * y * v k) + x * (y * v i + d i * x * v k))
            = a'⁻¹ * (d i * x ^ 2 + d k * y ^ 2) * v k := by ring
          _ = v k := by rw [hxy, inv_mul_cancel₀ ha', one_mul]
      · simp [hki, hkj]
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    LinearEquiv.ofBijective f (Finite.injective_iff_bijective.mp hlinv.injective)
  refine BilinForm.Equivalent.symm ⟨⟨e, fun u v ↦ ?_⟩⟩
  change Matrix.toBilin' (Matrix.diagonal d) (f u) (f v) =
    Matrix.toBilin' (Matrix.diagonal d') u v
  rw [toBilin'_diagonal_apply d (f u) (f v), toBilin'_diagonal_apply d' u v]
  have hmem_i : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hmem_j : j ∈ (Finset.univ.erase i : Finset (Fin n)) :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hmem_i, ← Finset.add_sum_erase _ _ hmem_j,
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) _ hmem_i,
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hmem_j]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, d k * (f u k * f v k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, d' k * (u k * v k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp [f, d', (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
  rw [hrest, ← add_assoc, ← add_assoc]; congr 1
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, d', ↓reduceIte, hij.symm,
    Function.update_self, Function.update_of_ne hij]
  calc d i * ((x * u i - d j * y * u j) * (x * v i - d j * y * v j)) +
        d j * ((y * u i + d i * x * u j) * (y * v i + d i * x * v j))
      = (d i * x ^ 2 + d j * y ^ 2) * (u i * v i) +
        d i * d j * (d i * x ^ 2 + d j * y ^ 2) * (u j * v j) := by ring
    _ = a' * (u i * v i) + d i * d j * a' * (u j * v j) := by rw [hxy]

private lemma exists_diagonal_prefix_alternating_signs {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (d₀ : Fin n → F) (hd₀ : ∀ i, d₀ i ≠ 0) :
    ∀ k : ℕ, k < n →
      ∃ d : Fin n → F, (∀ i, d i ≠ 0) ∧
        (∀ i : Fin n, (i : ℕ) < k → d i = (-1 : F) ^ (i : ℕ)) ∧
        (Matrix.toBilin' (Matrix.diagonal d₀)).Equivalent (Matrix.toBilin' (Matrix.diagonal d))
  | 0, _ => ⟨d₀, hd₀, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), BilinForm.Equivalent.refl _⟩
  | k + 1, hk => by
    obtain ⟨d, hd, hpref, heq⟩ :=
      exists_diagonal_prefix_alternating_signs hchar d₀ hd₀ k (Nat.lt_of_succ_lt hk)
    let i : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    let j : Fin n := ⟨k + 1, hk⟩
    have hij : i ≠ j := fun h ↦ by have := congr_arg Fin.val h; dsimp [i, j] at this; omega
    have ha' : (-1 : F) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)
    let d' := Function.update (Function.update d i ((-1 : F) ^ k)) j (d i * d j * (-1 : F) ^ k)
    refine ⟨d', ?_, ?_, heq.trans (diagonal_equivalent_update_pair hchar d hij (hd i) (hd j) ha')⟩
    · intro r; dsimp [d']
      by_cases hrj : r = j
      · subst hrj; simp [mul_ne_zero (mul_ne_zero (hd i) (hd j)) ha']
      · rw [Function.update_of_ne hrj]
        by_cases hri : r = i
        · subst hri; simp [ha']
        · rw [Function.update_of_ne hri]; exact hd r
    · intro r hr; dsimp [d']
      have hrj : r ≠ j := fun h ↦ by subst h; dsimp [j] at hr; omega
      rw [Function.update_of_ne hrj]
      by_cases hri : r = i
      · subst hri; simp [i]
      · rw [Function.update_of_ne hri]
        exact hpref r (by have : (r : ℕ) ≠ k := fun hv ↦ hri (Fin.ext hv); omega)

private lemma exists_equivalent_last_entry {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (hn1 : 1 ≤ n) {B : BilinForm F (Fin n → F)}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) :
    ∃ c : F, c ≠ 0 ∧ B.Equivalent (Matrix.toBilin' (Matrix.diagonal fun i : Fin n ↦
      if (i : ℕ) + 1 = n then c else (-1 : F) ^ (i : ℕ))) := by
  classical
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hchar)
  have hAsymm : (BilinForm.toMatrix' B).IsSymm := by
    rw [← Matrix.isSymm_toBilin'_iff_isSymm, Matrix.toBilin'_toMatrix']; exact hBsymm
  obtain ⟨P, d₀, hP, hPeq⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hAsymm
  have heq₀ : B.Equivalent (Matrix.toBilin' (Matrix.diagonal d₀)) := by
    refine BilinForm.Equivalent.symm ?_
    rw [equivalent_iff_isMatrixCongruent, isMatrixCongruent_iff, BilinForm.toMatrix'_toBilin']
    exact ⟨P, (Matrix.isUnit_iff_isUnit_det P).mp hP, hPeq.symm⟩
  have hdetB : (BilinForm.toMatrix' B).det ≠ 0 := by
    rwa [BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun F (Fin n)),
      toMatrix_pi_basisFun_eq_toMatrix'] at hBnd
  have hdetP : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero
  have hdetD : (Matrix.diagonal d₀).det ≠ 0 := by
    rw [← hPeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hdetP hdetB) hdetP
  rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hdetD
  obtain ⟨d₁, hd₁, hpref, heq₁⟩ := exists_diagonal_prefix_alternating_signs hchar d₀
    (fun i ↦ hdetD i (Finset.mem_univ i)) (n - 1) (by omega)
  let last : Fin n := ⟨n - 1, by omega⟩
  have hd₁_eq : d₁ = fun i : Fin n ↦ if (i : ℕ) + 1 = n then d₁ last else (-1 : F) ^ (i : ℕ) := by
    ext i
    by_cases hilast : (i : ℕ) + 1 = n
    · have hi_eq : i = last := by ext; dsimp [last]; omega
      simp only [hilast, ↓reduceIte]; rw [hi_eq]
    · simp [hilast, hpref i (by omega)]
  exact ⟨d₁ last, hd₁ last, heq₀.trans (hd₁_eq ▸ heq₁)⟩

/-- Over a finite field of odd characteristic with non-square $\gamma$, every non-degenerate
symmetric bilinear form in odd dimension $n$ is equivalent to `oddNormalForm n (epsilon γ B)`
(``, `main.tex` lines 111–116). -/
theorem equivalent_oddNormalForm {F : Type*} [Field F] [Finite F] {γ : F} (hγ : ¬ IsSquare γ)
    {n : ℕ} (hn : Odd n) {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) : B.Equivalent (oddNormalForm n (epsilon γ B)) := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  obtain ⟨c, hc0, heq₁⟩ :=
    exists_equivalent_last_entry (ringChar_ne_two_of_not_isSquare hγ) hn1 hBsymm hBnd
  obtain ⟨e, s, he, hs0, hc⟩ := exists_one_or_gamma_mul_sq hγ hc0
  let scale : Fin n → F := fun i ↦ if (i : ℕ) + 1 = n then s⁻¹ else 1
  have heq₂ := diagonal_equivalent_mul_sq
    (fun i : Fin n ↦ if (i : ℕ) + 1 = n then c else (-1 : F) ^ (i : ℕ)) scale
    (fun i ↦ by dsimp [scale]; split_ifs <;> [exact inv_ne_zero hs0; exact one_ne_zero])
  have hdiag : (fun i : Fin n ↦
      (if (i : ℕ) + 1 = n then c else (-1 : F) ^ (i : ℕ)) * scale i ^ 2) =
      fun i : Fin n ↦ if (i : ℕ) + 1 = n then e else (-1 : F) ^ (i : ℕ) := by
    ext i; dsimp [scale]
    by_cases hilast : (i : ℕ) + 1 = n
    · simp only [hilast, ↓reduceIte, hc]; field_simp [hs0]
    · simp [hilast]
  rw [hdiag, ← oddNormalForm_def n e] at heq₂
  have htot := heq₁.trans heq₂
  rwa [epsilon_eq_of_equivalent htot γ, epsilon_oddNormalForm hn hγ he]

/-- Over a finite field of odd characteristic with non-square $\gamma$, every non-degenerate
symmetric bilinear form in even dimension $n$ is equivalent to `evenNormalForm n (epsilon γ B)`
(``, `main.tex` lines 116–121). -/
theorem equivalent_evenNormalForm {F : Type*} [Field F] [Finite F] {γ : F} (hγ : ¬ IsSquare γ)
    {n : ℕ} (hn : Even n) {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) : B.Equivalent (evenNormalForm n (epsilon γ B)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨⟨LinearEquiv.refl F (Fin 0 → F), fun x y ↦ ?_⟩⟩
    change evenNormalForm 0 (epsilon γ B) x y = B x y
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  · have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
    obtain ⟨c, hc0, heq₁⟩ :=
      exists_equivalent_last_entry (ringChar_ne_two_of_not_isSquare hγ) (by omega) hBsymm hBnd
    obtain ⟨e, s, he, hs0, hnc⟩ := exists_one_or_gamma_mul_sq hγ (neg_ne_zero.mpr hc0)
    let scale : Fin n → F := fun i ↦ if (i : ℕ) + 1 = n then s⁻¹ else 1
    have heq₂ := diagonal_equivalent_mul_sq
      (fun i : Fin n ↦ if (i : ℕ) + 1 = n then c else (-1 : F) ^ (i : ℕ)) scale
      (fun i ↦ by dsimp [scale]; split_ifs <;> [exact inv_ne_zero hs0; exact one_ne_zero])
    have hdiag : (fun i : Fin n ↦
        (if (i : ℕ) + 1 = n then c else (-1 : F) ^ (i : ℕ)) * scale i ^ 2) =
        fun i : Fin n ↦ if (i : ℕ) + 1 = n then -e else (-1 : F) ^ (i : ℕ) := by
      ext i; dsimp [scale]
      by_cases hilast : (i : ℕ) + 1 = n
      · simp only [hilast, ↓reduceIte, (by linear_combination -hnc : c = -e * s ^ 2)]
        field_simp [hs0]
      · simp [hilast]
    rw [hdiag, ← evenNormalForm_def n e] at heq₂
    have htot := heq₁.trans heq₂
    rwa [epsilon_eq_of_equivalent htot γ, epsilon_evenNormalForm hn hn2 hγ he]

/-- Over $\mathbb{F}_2$, if a non-degenerate bilinear form on a finite-dimensional vector space $V$
satisfies $B(v, v) = 0$ for all $v$, then $\dim V$ is even and $B$ is isometric to
`Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) (Module.finrank (ZMod 2) V / 2))`. -/
theorem charTwo_even_and_isometryEquiv_blockHyperbolic {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {B : BilinForm (ZMod 2) V}
    (hBnd : B.Nondegenerate) (halt : ∀ v : V, B v v = 0) :
    Even (Module.finrank (ZMod 2) V) ∧
      Nonempty (B.IsometryEquiv
        (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) (Module.finrank (ZMod 2) V / 2)))) := by
  have hBsymm : B.IsSymm := ⟨fun x y ↦ CharTwo.add_eq_zero.mp <| by
    simpa only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero, add_comm] using
      halt (x + y)⟩
  rcases hBsymm.exists_basis_toMatrix_eq_one_or_blockHyperbolic hBnd isSquare_of_charTwo' with
    ⟨hnalt, -⟩ | ⟨-, hev, hbasis⟩
  · exact absurd halt hnalt
  · have ⟨k, hk⟩ := hev
    have hdim : Module.finrank (ZMod 2) V = 2 * (Module.finrank (ZMod 2) V / 2) := by omega
    obtain ⟨b, hb⟩ := hbasis (Module.finrank (ZMod 2) V / 2) hdim
    have hmat : BilinForm.toMatrix b B =
        BilinForm.toMatrix (Pi.basisFun (ZMod 2) (Fin (2 * (Module.finrank (ZMod 2) V / 2))))
          (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) (Module.finrank (ZMod 2) V / 2))) := by
      rw [hb, toMatrix_pi_basisFun_eq_toMatrix', BilinForm.toMatrix'_toBilin']
    exact ⟨hev, ⟨b.isometryEquivOfToMatrixEq (Pi.basisFun (ZMod 2) _) hmat⟩⟩

/-- Over $\mathbb{F}_2$, an alternating non-degenerate bilinear form on $\mathbb{F}_2^{2m}$ is
equivalent to `Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)`. -/
theorem charTwo_equivalent_blockHyperbolic_of_isAlt {m : ℕ}
    {B : BilinForm (ZMod 2) (Fin (2 * m) → ZMod 2)} (hBnd : B.Nondegenerate)
    (halt : ∀ v, B v v = 0) :
    B.Equivalent (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) := by
  have h := (charTwo_even_and_isometryEquiv_blockHyperbolic hBnd halt).2
  rwa [Module.finrank_fin_fun, Nat.mul_div_right m (by omega)] at h

/-- Over $\mathbb{F}_2$, if a non-degenerate symmetric bilinear form satisfies $B(v, v) \neq 0$
for some $v$, then $B$ is equivalent to `dotProductForm (ZMod 2) n`. -/
theorem charTwo_equivalent_dotProductForm_of_exists_self_ne_zero {n : ℕ}
    {B : BilinForm (ZMod 2) (Fin n → ZMod 2)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (hex : ∃ v, B v v ≠ 0) : B.Equivalent (dotProductForm (ZMod 2) n) := by
  rcases hBsymm.exists_basis_toMatrix_eq_one_or_blockHyperbolic hBnd isSquare_of_charTwo' with
    ⟨-, b, hb⟩ | ⟨halt, -⟩
  · let b' : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2) :=
      b.reindex (finCongr (Module.finrank_fin_fun (ZMod 2)))
    have hb' : BilinForm.toMatrix b' B =
        BilinForm.toMatrix (Pi.basisFun (ZMod 2) (Fin n)) (dotProductForm (ZMod 2) n) := by
      rw [toMatrix_pi_basisFun_eq_toMatrix', toMatrix'_dotProductForm]; ext i j
      have h := congr_fun (congr_fun hb ((finCongr (Module.finrank_fin_fun (ZMod 2))).symm i))
        ((finCongr (Module.finrank_fin_fun (ZMod 2))).symm j)
      simpa [b', BilinForm.toMatrix_apply, Matrix.one_apply] using h
    exact ⟨b'.isometryEquivOfToMatrixEq (Pi.basisFun (ZMod 2) (Fin n)) hb'⟩
  · obtain ⟨v, hv⟩ := hex
    exact absurd (halt v) hv

/-- Over $\mathbb{F}_2$, in odd dimension $n$, every non-degenerate symmetric bilinear form is
equivalent to `dotProductForm (ZMod 2) n` (`main.tex` lines 129–130). -/
theorem charTwo_equivalent_dotProductForm_of_odd {n : ℕ} (hn : Odd n)
    {B : BilinForm (ZMod 2) (Fin n → ZMod 2)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) :
    B.Equivalent (dotProductForm (ZMod 2) n) := by
  by_cases hex : ∃ v, B v v ≠ 0
  · exact charTwo_equivalent_dotProductForm_of_exists_self_ne_zero hBsymm hBnd hex
  · push Not at hex
    have hev := (charTwo_even_and_isometryEquiv_blockHyperbolic hBnd hex).1
    rw [Module.finrank_fin_fun] at hev
    exact absurd hev (Nat.not_even_iff_odd.mpr hn)

/-- For $n \ge 1$, `dotProductForm (ZMod 2) n` and
`Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)` are not isometric. -/
theorem not_isometryEquiv_dotProduct_blockHyperbolic_zmod_two {n m : ℕ} (hn : 1 ≤ n) :
    ¬ Nonempty ((dotProductForm (ZMod 2) n).IsometryEquiv
      (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m))) := by
  rintro ⟨e⟩
  let v : Fin n → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  have hv1 : dotProductForm (ZMod 2) n v v = 1 := by
    rw [dotProductForm_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [v]
    · intro i _ hi; simp [v, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv0 : dotProductForm (ZMod 2) n v v = 0 := by
    rw [← e.map_app]
    exact Matrix.isAlt_toBilin'_blockHyperbolic CharTwo.two_eq_zero m (e v)
  exact one_ne_zero (hv1.symm.trans hv0)

/-- Over $\mathbb{F}_2$, in even dimension $n \ge 2$, every non-degenerate symmetric bilinear
form is isometric to exclusively one of `dotProductForm (ZMod 2) n` or
`Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) (n / 2))` (``,
`main.tex` lines 129–132). -/
theorem charTwo_isometryEquiv_dotProduct_or_blockHyperbolic_of_even {n : ℕ} (_hn : Even n)
    {B : BilinForm (ZMod 2) (Fin n → ZMod 2)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) :
    (B.Equivalent (dotProductForm (ZMod 2) n) ∨
        Nonempty (B.IsometryEquiv
          (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) (n / 2))))) ∧
      (2 ≤ n → ¬ (B.Equivalent (dotProductForm (ZMod 2) n) ∧
        Nonempty (B.IsometryEquiv
          (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) (n / 2)))))) ∧
      (dotProductForm (ZMod 2) n).Nondegenerate ∧
      (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) (n / 2))).Nondegenerate := by
  refine ⟨?_, fun _ ⟨⟨h1⟩, ⟨h2⟩⟩ ↦
    not_isometryEquiv_dotProduct_blockHyperbolic_zmod_two (by omega) ⟨h1.symm.trans h2⟩,
    nondegenerate_dotProductForm (ZMod 2) n,
    Matrix.nondegenerate_toBilin'_blockHyperbolic (ZMod 2) (n / 2)⟩
  by_cases hex : ∃ v, B v v ≠ 0
  · exact Or.inl (charTwo_equivalent_dotProductForm_of_exists_self_ne_zero hBsymm hBnd hex)
  · push Not at hex
    have h := (charTwo_even_and_isometryEquiv_blockHyperbolic hBnd hex).2
    exact Or.inr (by rw [Module.finrank_fin_fun] at h; exact h)

/-- Equivalence specialization on $\mathbb{F}_2^{2m}$ of
`charTwo_isometryEquiv_dotProduct_or_blockHyperbolic_of_even`. -/
theorem charTwo_equivalent_dotProduct_or_blockHyperbolic (m : ℕ)
    {B : BilinForm (ZMod 2) (Fin (2 * m) → ZMod 2)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) :
    (B.Equivalent (dotProductForm (ZMod 2) (2 * m)) ∨
        B.Equivalent (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m))) ∧
      (1 ≤ m → ¬ (B.Equivalent (dotProductForm (ZMod 2) (2 * m)) ∧
        B.Equivalent (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)))) ∧
      (dotProductForm (ZMod 2) (2 * m)).Nondegenerate ∧
      (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)).Nondegenerate := by
  have h := charTwo_isometryEquiv_dotProduct_or_blockHyperbolic_of_even (n := 2 * m)
    ⟨m, by omega⟩ hBsymm hBnd
  rw [Nat.mul_div_right m (by omega)] at h
  exact ⟨h.1, fun hm ↦ h.2.1 (by omega), h.2.2⟩

/-! ### Structural decomposition of orthogonal sets (``) -/

private lemma apply_eq_zero_of_mem_span {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} {R : Set V} (hRR : ∀ x ∈ R, ∀ y ∈ R, B x y = 0)
    {x y : V} (hx : x ∈ Submodule.span F R) (hy : y ∈ Submodule.span F R) :
    B x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem r hr =>
    induction hy using Submodule.span_induction with
    | mem r' hr' => exact hRR r hr r' hr'
    | zero => simp
    | add u v _ _ ihu ihv => simp [ihu, ihv]
    | smul c u _ ihu => simp [ihu]
  | zero => simp
  | add u v _ _ ihu ihv => simp [ihu, ihv]
  | smul c u _ ihu => simp [ihu]

/-- Constructive form of the orthogonal-set structural decomposition over any field $F$ and
finite-dimensional vector space $V$: the span $W$ of the self-orthogonal elements of $S$ is
totally isotropic, disjoint from $T = \{x \in S : B(x, x) \neq 0\}$, orthogonal to $T$, and
satisfies $2 \dim(W) + |T| \le \dim(V)$ (``, `main.tex` lines 377–380). -/
theorem orthogonalSet_span_structure {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : BilinForm F V} (hBnd : B.Nondegenerate)
    {S : Finset V} (hS : IsOrthogonalSet B (S : Set V)) :
    let W := Submodule.span F {x : V | x ∈ S ∧ B x x = 0}
    let T := nonSelfOrthSubset B S
    IsOrthogonalSubspace B W ∧ (∀ x ∈ W, ∀ y ∈ W, B x y = 0) ∧ (∀ t ∈ T, ∀ w ∈ W, B t w = 0) ∧
      LinearIndependent F (Subtype.val : ↥T → V) ∧ (S : Set V) ⊆ (W : Set V) ∪ (T : Set V) ∧
      Disjoint (W : Set V) (T : Set V) ∧ 2 * Module.finrank F W + T.card ≤ Module.finrank F V := by
  classical
  dsimp only
  obtain ⟨_, hSpair⟩ := isOrthogonalSet_iff.mp hS
  set W : Submodule F V := Submodule.span F {x : V | x ∈ S ∧ B x x = 0}
  set T : Finset V := nonSelfOrthSubset B S
  have hWW : ∀ x ∈ W, ∀ y ∈ W, B x y = 0 := fun x hx y hy ↦
    apply_eq_zero_of_mem_span
      (fun a ha b hb ↦ by by_cases h : a = b <;> [exact h ▸ ha.2; exact hSpair ha.1 hb.1 h]) hx hy
  have hTW : ∀ t ∈ T, ∀ w ∈ W, B t w = 0 := fun t ht w hw ↦ by
    have ht' := mem_nonSelfOrthSubset_iff.mp ht
    induction hw using Submodule.span_induction with
    | mem r hr => exact hSpair ht'.1 hr.1 fun h ↦ ht'.2 (h ▸ hr.2)
    | zero => simp
    | add u v _ _ ihu ihv => simp [ihu, ihv]
    | smul c u _ ihu => simp [ihu]
  have hli : LinearIndependent F (Subtype.val : ↥T → V) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hBi : B i.1 (∑ j : ↥T, g j • j.1) = 0 := by rw [hg, map_zero]
    rw [map_sum, Finset.sum_eq_single i] at hBi
    · simp only [map_smul, smul_eq_mul, mul_eq_zero] at hBi
      exact hBi.resolve_right (mem_nonSelfOrthSubset_iff.mp i.2).2
    · intro j _ hji
      simp [hSpair (mem_nonSelfOrthSubset_iff.mp i.2).1 (mem_nonSelfOrthSubset_iff.mp j.2).1
        (Subtype.coe_ne_coe.mpr hji.symm)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsub : (S : Set V) ⊆ (W : Set V) ∪ (T : Set V) := fun s hs ↦ by
    by_cases hs0 : B s s = 0
    · exact Or.inl (Submodule.subset_span ⟨hs, hs0⟩)
    · exact Or.inr (mem_nonSelfOrthSubset_iff.mpr ⟨hs, hs0⟩)
  have hdisj : Disjoint (W : Set V) (T : Set V) :=
    Set.disjoint_left.mpr fun x hxW hxT ↦ (mem_nonSelfOrthSubset_iff.mp hxT).2 (hWW x hxW x hxW)
  have hdimT : Module.finrank F (Submodule.span F (T : Set V)) = T.card := by
    have h := finrank_span_eq_card hli
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem, Fintype.card_coe] at h
  have hinf : W ⊓ Submodule.span F (T : Set V) = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hwW, hwT⟩
    obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.mp hwT
    suffices ∀ t ∈ T, f t = 0 by
      rw [Submodule.mem_bot]; exact Finset.sum_eq_zero fun t ht ↦ by simp [this t ht]
    intro t₀ ht₀
    have h0 : B t₀ (∑ t ∈ T, f t • t) = 0 := hTW t₀ ht₀ _ hwW
    rw [map_sum, Finset.sum_eq_single t₀] at h0
    · simp only [map_smul, smul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_right (mem_nonSelfOrthSubset_iff.mp ht₀).2
    · intro t ht htt₀
      simp [hSpair (mem_nonSelfOrthSubset_iff.mp ht₀).1
        (mem_nonSelfOrthSubset_iff.mp ht).1 htt₀.symm]
    · intro h; exact absurd ht₀ h
  have hsup_dim : Module.finrank F ↥(W ⊔ Submodule.span F (T : Set V)) =
      Module.finrank F W + T.card := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span F (T : Set V))
    rwa [hinf, finrank_bot, add_zero, hdimT] at h
  have hW_orth : W ≤ B.orthogonal (W ⊔ Submodule.span F (T : Set V)) := by
    intro w hw u hu
    have hTz : ∀ z ∈ Submodule.span F (T : Set V), B z w = 0 := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem t ht => exact hTW t ht w hw
      | zero => simp
      | add x y _ _ ihx ihy => simp [ihx, ihy]
      | smul c x _ ihx => simp [ihx]
    rcases Submodule.mem_sup.mp hu with ⟨w', hw', z, hz, rfl⟩
    simp [hWW w' hw' w hw, hTz z hz]
  have hle1 := Submodule.finrank_mono hW_orth
  rw [BilinForm.finrank_orthogonal hBnd, hsup_dim] at hle1
  have hle2 : Module.finrank F W + T.card ≤ Module.finrank F V := hsup_dim ▸ Submodule.finrank_le _
  exact ⟨isOrthogonalSubspace_iff.mpr fun x hx y hy _ ↦ hWW x hx.1 y hy.1,
    hWW, hTW, hli, hsub, hdisj, by omega⟩

/-- Structural decomposition of an orthogonal set (``, `main.tex`
lines 377–380) on any finite-dimensional vector space $V$ over a field $F$. -/
theorem orthogonalSet_structure {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : BilinForm F V} (hBnd : B.Nondegenerate)
    {S : Finset V} (hS : IsOrthogonalSet B (S : Set V)) :
    ∃ W : Submodule F V, IsOrthogonalSubspace B W ∧ (∀ x ∈ W, B x x = 0) ∧
      (S : Set V) ⊆ (W : Set V) ∪ (nonSelfOrthSubset B S : Set V) ∧
      Disjoint (W : Set V) (nonSelfOrthSubset B S : Set V) ∧
      2 * Module.finrank F W + (nonSelfOrthSubset B S).card ≤ Module.finrank F V := by
  obtain ⟨hW, hWW, -, -, hsub, hdisj, hdim⟩ := orthogonalSet_span_structure hBnd hS
  exact ⟨_, hW, fun x hx ↦ hWW x hx x hx, hsub, hdisj, hdim⟩

/-- Coordinate specialization of `` to $F^n$. -/
theorem orthogonalSet_structure_pi {F : Type*} [Field F] {n : ℕ} {B : BilinForm F (Fin n → F)}
    (hBnd : B.Nondegenerate) {S : Finset (Fin n → F)}
    (hS : IsOrthogonalSet B (S : Set (Fin n → F))) :
    ∃ W : Submodule F (Fin n → F), IsOrthogonalSubspace B W ∧ (∀ x ∈ W, B x x = 0) ∧
      (S : Set (Fin n → F)) ⊆ (W : Set (Fin n → F)) ∪ (nonSelfOrthSubset B S : Set (Fin n → F)) ∧
      Disjoint (W : Set (Fin n → F)) (nonSelfOrthSubset B S : Set (Fin n → F)) ∧
      2 * Module.finrank F W + (nonSelfOrthSubset B S).card ≤ n := by
  obtain ⟨W, hW, h0, hsub, hdisj, hdim⟩ := orthogonalSet_structure hBnd hS
  rw [Module.finrank_fin_fun] at hdim
  exact ⟨W, hW, h0, hsub, hdisj, hdim⟩

/-! ### Exact formula for $d_n = \text{maxOrthogonalDim}$ (`main.tex` lines 590–595) -/

private lemma maxOrthogonalDim_le_of_forall {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} {m : ℕ}
    (h : ∀ U : Submodule F V, IsOrthogonalSubspace B U → Module.finrank F U ≤ m) :
    maxOrthogonalDim B ≤ m := by
  rw [maxOrthogonalDim_def]
  exact csSup_le ⟨0, ⟨⊥, by simp [isOrthogonalSubspace_iff], finrank_bot F V⟩⟩
    fun _ ⟨U, hU, hb⟩ ↦ hb ▸ h U hU

private def swapPrefix (k : ℕ) : ∀ m : ℕ, m ≤ k → Equiv.Perm (Fin k ⊕ Fin k)
  | 0, _ => 1
  | m + 1, hm =>
    swapPrefix k m (Nat.le_of_succ_le hm) * Equiv.swap (Sum.inl ⟨m, hm⟩) (Sum.inr ⟨m, hm⟩)

private lemma swapPrefix_sign (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k), Equiv.Perm.sign (swapPrefix k m hm) = (-1 : ℤˣ) ^ m
  | 0, _ => by simp [swapPrefix]
  | m + 1, hm => by
    rw [swapPrefix, map_mul, swapPrefix_sign k m (Nat.le_of_succ_le hm),
      Equiv.Perm.sign_swap (by simp), pow_succ]

private lemma swapPrefix_apply (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k) (x : Fin k ⊕ Fin k),
      swapPrefix k m hm x = match x with
        | Sum.inl j => if (j : ℕ) < m then Sum.inr j else Sum.inl j
        | Sum.inr j => if (j : ℕ) < m then Sum.inl j else Sum.inr j
  | 0, _, x => by cases x <;> simp [swapPrefix]
  | m + 1, hm, x => by
    rw [swapPrefix, Equiv.Perm.mul_apply]
    rcases x with j | j <;> by_cases hjm : (j : ℕ) = m
    · obtain rfl : j = ⟨m, hm⟩ := Fin.ext hjm
      simp [Equiv.swap_apply_left, swapPrefix_apply k m (Nat.le_of_succ_le hm)]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hjm (congr_arg Fin.val (Sum.inl.inj h)))
        (by simp), swapPrefix_apply k m (Nat.le_of_succ_le hm)]
      have hiff : ((j : ℕ) < m) ↔ ((j : ℕ) < m + 1) := ⟨by omega, by omega⟩
      by_cases hlt : (j : ℕ) < m <;> simp [hlt, hiff.mp, mt hiff.mpr]
    · obtain rfl : j = ⟨m, hm⟩ := Fin.ext hjm
      simp [Equiv.swap_apply_right, swapPrefix_apply k m (Nat.le_of_succ_le hm)]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp)
        (fun h ↦ hjm (congr_arg Fin.val (Sum.inr.inj h))),
        swapPrefix_apply k m (Nat.le_of_succ_le hm)]
      have hiff : ((j : ℕ) < m) ↔ ((j : ℕ) < m + 1) := ⟨by omega, by omega⟩
      by_cases hlt : (j : ℕ) < m <;> simp [hlt, hiff.mp, mt hiff.mpr]

private lemma sign_sumComm_fin (k : ℕ) :
    Equiv.Perm.sign (Equiv.sumComm (Fin k) (Fin k)) = (-1 : ℤˣ) ^ k := by
  have heq : swapPrefix k k le_rfl = Equiv.sumComm (Fin k) (Fin k) := by
    ext x; rcases x with j | j <;> simp [swapPrefix_apply, j.isLt]
  rw [← heq, swapPrefix_sign]

private lemma isSquare_signed_det_of_half_isotropic {F : Type*} [Field F] {n : ℕ} (hn : Even n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) {U : Submodule F (Fin n → F)}
    (hU : U ≤ B.orthogonal U) (hdimU : Module.finrank F U = n / 2) :
    IsSquare ((-1 : F) ^ (n / 2) * (BilinForm.toMatrix' B).det) := by
  classical
  let k := n / 2
  have hnk : n = k + k := by obtain ⟨m, rfl⟩ := hn; dsimp [k]; omega
  obtain ⟨U', hcompl⟩ := Submodule.exists_isCompl U
  have hdimU' : Module.finrank F U' = k := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U U'
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot,
      Module.finrank_fin_fun, hdimU, add_zero] at hsup; omega
  let b₁ : Module.Basis (Fin k) F U := (Module.finBasis F U).reindex (finCongr hdimU)
  let b₂ : Module.Basis (Fin k) F U' := (Module.finBasis F U').reindex (finCongr hdimU')
  let b : Module.Basis (Fin k ⊕ Fin k) F (Fin n → F) :=
    (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl U U' hcompl)
  let C : Matrix (Fin k) (Fin k) F := Matrix.of fun i j ↦ B (b (Sum.inl i)) (b (Sum.inr j))
  let D : Matrix (Fin k) (Fin k) F := Matrix.of fun i j ↦ B (b (Sum.inr i)) (b (Sum.inr j))
  have hb_mat : BilinForm.toMatrix b B = Matrix.fromBlocks 0 C Cᵀ D := by
    ext x y; rcases x with i | i <;> rcases y with j | j
    · simp only [BilinForm.toMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
      exact hU (by simp [b]) _ (by simp [b])
    · simp [BilinForm.toMatrix_apply, C]
    · simp [BilinForm.toMatrix_apply, C, hBsymm.eq]
    · simp [BilinForm.toMatrix_apply, D]
  have hdet_blocks : (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) F) C Cᵀ D).det =
      (-1 : F) ^ k * C.det ^ 2 := by
    let σ : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
    have hsub : (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) F) C Cᵀ D).submatrix id σ =
        Matrix.fromBlocks C 0 D Cᵀ := by
      ext x y; rcases x with i | i <;> rcases y with j | j <;> rfl
    have hperm := Matrix.det_permute' σ (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) F) C Cᵀ D)
    rw [hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, sign_sumComm_fin,
      show ((↑((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : F) = (-1 : F) ^ k by
        rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
          Int.cast_one]] at hperm
    calc (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) F) C Cᵀ D).det
        = (-1 : F) ^ k * ((-1 : F) ^ k *
            (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) F) C Cᵀ D).det) := by
          rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul]
      _ = (-1 : F) ^ k * C.det ^ 2 := by rw [← hperm]; ring
  let e_idx : Fin k ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hnk.symm)
  let b' : Module.Basis (Fin n) F (Fin n → F) := b.reindex e_idx
  have hdet_rel := BilinForm.det_toMatrix_eq_det_sq_mul_det (Pi.basisFun F (Fin n)) b' B
  rw [BilinForm.det_toMatrix_reindex b e_idx B, toMatrix_pi_basisFun_eq_toMatrix',
    hb_mat, hdet_blocks] at hdet_rel
  have hu : ((Pi.basisFun F (Fin n)).toMatrix b').det ≠ 0 :=
    ((Pi.basisFun F (Fin n)).isUnit_det b').ne_zero
  refine ⟨C.det / ((Pi.basisFun F (Fin n)).toMatrix b').det, ?_⟩
  have hmul : (-1 : F) ^ k * (BilinForm.toMatrix' B).det *
      ((Pi.basisFun F (Fin n)).toMatrix b').det ^ 2 = C.det ^ 2 := by
    calc (-1 : F) ^ k * (BilinForm.toMatrix' B).det *
          ((Pi.basisFun F (Fin n)).toMatrix b').det ^ 2
        = (-1 : F) ^ k * (((Pi.basisFun F (Fin n)).toMatrix b').det ^ 2 *
            (BilinForm.toMatrix' B).det) := by ring
      _ = (-1 : F) ^ k * ((-1 : F) ^ k * C.det ^ 2) := by rw [← hdet_rel]
      _ = C.det ^ 2 := by rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul]
  field_simp [hu]; linear_combination hmul

private lemma isotropic_of_isOrthogonalSubspace_of_char_ne_two {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (hchar : ringChar F ≠ 2) {B : BilinForm F V}
    {U : Submodule F V} (hU : IsOrthogonalSubspace B U) : U ≤ B.orthogonal U := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  rw [isOrthogonalSubspace_iff] at hU; intro y hy x hx
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  rcases eq_or_ne y 0 with rfl | hy0; · simp
  rcases eq_or_ne x y with rfl | hxy
  · have h2x_nex : x ≠ (2 : F) • x := fun heq ↦ hx0 <| by
      have hsub : ((2 : F) - 1) • x = 0 := by rw [sub_smul, one_smul, ← heq, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
    have horth := hU ⟨hx, hx0⟩ ⟨U.smul_mem 2 hx, smul_ne_zero h2 hx0⟩ h2x_nex
    simp only [map_smul, smul_eq_mul, mul_eq_zero] at horth
    exact horth.resolve_left h2
  · exact hU ⟨hx, hx0⟩ ⟨hy, hy0⟩ hxy

private lemma isotropic_of_isOrthogonalSubspace_of_two_le_finrank {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {B : BilinForm F V}
    {U : Submodule F V} (hU : IsOrthogonalSubspace B U) (hdim : 2 ≤ Module.finrank F U) :
    U ≤ B.orthogonal U := by
  classical
  rw [isOrthogonalSubspace_iff] at hU; intro y hy x hx
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  rcases eq_or_ne y 0 with rfl | hy0; · simp
  rcases eq_or_ne x y with rfl | hxy
  · have hex_z : ∃ z ∈ U, z ∉ Submodule.span F ({x} : Set V) := by
      by_contra h_all; push Not at h_all
      have hle1 := Submodule.finrank_mono h_all
      have hle2 : Module.finrank F (Submodule.span F ({x} : Set V)) ≤ 1 := by
        simpa using finrank_span_le_card ({x} : Set V)
      omega
    obtain ⟨z, hz, hz_not_mem⟩ := hex_z
    have hz0 : z ≠ 0 := fun h0 ↦ hz_not_mem (by simp [h0])
    have hzx : z ≠ x := fun hzx ↦ hz_not_mem (Submodule.subset_span (by simp [hzx]))
    have hxz_ne0 : x + z ≠ 0 := fun hsum ↦ hz_not_mem <|
      Submodule.mem_span_singleton.mpr ⟨-1, by
        calc (-1 : F) • x = -x := by simp
          _ = x + z - x := by rw [hsum, zero_sub]
          _ = z := by abel⟩
    have hx_ne_sum : x ≠ x + z := fun h ↦ hz0 <| by
      have hz' : z = (x + z) - x := by abel
      rw [← h, sub_self] at hz'; exact hz'
    have h1 : B x z = 0 := hU ⟨hx, hx0⟩ ⟨hz, hz0⟩ hzx.symm
    have h2 : B x (x + z) = 0 := hU ⟨hx, hx0⟩ ⟨U.add_mem hx hz, hxz_ne0⟩ hx_ne_sum
    rwa [map_add, h1, add_zero] at h2
  · exact hU ⟨hx, hx0⟩ ⟨hy, hy0⟩ hxy

private lemma exists_diagonal_isotropic_and_orthogonalSet {F : Type*} [Field F] {n m : ℕ}
    (hm : 2 * m ≤ n) (d : Fin n → F)
    (hpair : ∀ j : Fin m, d ⟨2 * (j : ℕ), by omega⟩ + d ⟨2 * (j : ℕ) + 1, by omega⟩ = 0) :
    let B := Matrix.toBilin' (Matrix.diagonal d)
    ∃ W : Submodule F (Fin n → F),
      IsOrthogonalSubspace B W ∧ Module.finrank F W = m ∧
      (∀ w ∈ W, ∀ r : Fin n, 2 * m ≤ (r : ℕ) → w r = 0) ∧
      (∀ x ∈ W, ∀ y ∈ W, B x y = 0) := by
  classical
  dsimp only
  let B := Matrix.toBilin' (Matrix.diagonal d)
  let i₀ : Fin m → Fin n := fun j ↦ ⟨2 * (j : ℕ), by omega⟩
  let i₁ : Fin m → Fin n := fun j ↦ ⟨2 * (j : ℕ) + 1, by omega⟩
  let u : Fin m → (Fin n → F) := fun j ↦ Pi.single (i₀ j) 1 + Pi.single (i₁ j) 1
  let W : Submodule F (Fin n → F) := Submodule.span F (Set.range u)
  have hu_supp : ∀ (j : Fin m) (r : Fin n), 2 * m ≤ (r : ℕ) → u j r = 0 := fun j r hr ↦ by
    have hr0 : r ≠ i₀ j := fun h ↦ by have := congr_arg Fin.val h; dsimp [i₀] at this; omega
    have hr1 : r ≠ i₁ j := fun h ↦ by have := congr_arg Fin.val h; dsimp [i₁] at this; omega
    simp [u, Pi.single_eq_of_ne hr0, Pi.single_eq_of_ne hr1]
  have hW_supp : ∀ w ∈ W, ∀ r : Fin n, 2 * m ≤ (r : ℕ) → w r = 0 := fun w hw r hr ↦ by
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hu_supp j r hr
    | zero => simp
    | add x y _ _ ihx ihy => simp [ihx, ihy]
    | smul c x _ ihx => simp [ihx]
  have hli : LinearIndependent F u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval := congr_fun hc (i₀ j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single j] at hval
    · have hne : i₀ j ≠ i₁ j := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; omega
      simpa [u, Pi.single_eq_of_ne hne] using hval
    · intro j' _ hj'j
      have h0 : i₀ j ≠ i₀ j' := fun h ↦ hj'j (Fin.ext (by
        have := congr_arg Fin.val h; dsimp [i₀] at this; omega)).symm
      have h1 : i₀ j ≠ i₁ j' := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; omega
      simp [u, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have huu : ∀ j₁ j₂ : Fin m, B (u j₁) (u j₂) = 0 := fun j₁ j₂ ↦ by
    rw [toBilin'_diagonal_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      have hne : i₀ j₁ ≠ i₁ j₁ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; omega
      have hmem0 : i₀ j₁ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      have hmem1 : i₁ j₁ ∈ (Finset.univ.erase (i₀ j₁) : Finset (Fin n)) :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem1]
      have hrest : ∑ k ∈ (Finset.univ.erase (i₀ j₁)).erase (i₁ j₁),
          d k * (u j₁ k * u j₁ k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [u, Pi.single_eq_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
            Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1]
      rw [hrest, add_zero]
      simp only [u, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
        Pi.single_eq_of_ne hne.symm]
      calc d (i₀ j₁) * ((1 + 0) * (1 + 0)) + d (i₁ j₁) * ((0 + 1) * (0 + 1))
          = d (i₀ j₁) + d (i₁ j₁) := by ring
        _ = 0 := hpair j₁
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = i₀ j₁ ∨ k = i₁ j₁
      · have hk0 : k ≠ i₀ j₂ := by
          rcases hk with rfl | rfl <;> intro h <;>
            (have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; apply hj; ext; omega)
        have hk1 : k ≠ i₁ j₂ := by
          rcases hk with rfl | rfl <;> intro h <;>
            (have := congr_arg Fin.val h; dsimp [i₀, i₁] at this; apply hj; ext; omega)
        simp [u, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
      · push Not at hk; simp [u, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]
  have hWW : ∀ x ∈ W, ∀ y ∈ W, B x y = 0 := fun x hx y hy ↦
    apply_eq_zero_of_mem_span (by rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩; exact huu j₁ j₂) hx hy
  exact ⟨W, isOrthogonalSubspace_iff.mpr fun x hx y hy _ ↦ hWW x hx.1 y hy.1,
    by simpa using finrank_span_eq_card hli, hW_supp, hWW⟩

private lemma card_filter_mem_erase_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (W : Submodule F (Fin n → F)) [DecidablePred (· ∈ W)] :
    ((Finset.univ.filter (· ∈ W)).erase (0 : Fin n → F)).card =
      Fintype.card F ^ Module.finrank F W - 1 := by
  have hfilter : (Finset.univ.filter (· ∈ W)).card = Fintype.card W :=
    (Fintype.card_subtype (· ∈ W)).symm
  have h0mem : (0 : Fin n → F) ∈ Finset.univ.filter (· ∈ W) := by simp [W.zero_mem]
  rw [Finset.card_erase_of_mem h0mem, hfilter, Module.card_eq_pow_finrank (K := F)]

private lemma card_orthogonalSet_diagonal_lower {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    (hm : 2 * m ≤ n) (d : Fin n → F)
    (hpair : ∀ j : Fin m, d ⟨2 * (j : ℕ), by omega⟩ + d ⟨2 * (j : ℕ) + 1, by omega⟩ = 0) :
    (Fintype.card F ^ m - 1) + (n - 2 * m) ≤
      maxKLOrthogonalCard (Matrix.toBilin' (Matrix.diagonal d)) 2 2 := by
  classical
  let B := Matrix.toBilin' (Matrix.diagonal d)
  obtain ⟨W, -, hdimW, hW_supp, hWW⟩ := exists_diagonal_isotropic_and_orthogonalSet hm d hpair
  let Wnz : Finset (Fin n → F) := (Finset.univ.filter (· ∈ W)).erase 0
  let TailIdx : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ 2 * m ≤ (r : ℕ)
  let Tail : Finset (Fin n → F) := TailIdx.image fun r ↦ Pi.single r (1 : F)
  let S : Finset (Fin n → F) := Wnz ∪ Tail
  have hdisj : Disjoint Wnz Tail := by
    rw [Finset.disjoint_left]
    intro v hvW hvT
    simp only [Wnz, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hvW
    simp only [Tail, TailIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hvT
    obtain ⟨r, hr, rfl⟩ := hvT
    have h0 := hW_supp _ hvW.2 r hr
    simp at h0
  have hTail_card : Tail.card = n - 2 * m := by
    have hinj : Function.Injective (fun r : Fin n ↦ Pi.single r (1 : F)) := fun r₁ r₂ h ↦ by
      by_contra hne; have := congr_fun h r₁; simp [Pi.single_eq_of_ne hne] at this
    rw [Finset.card_image_of_injective _ hinj]
    have hbij : TailIdx.card = (Finset.Ico (2 * m) n).card :=
      Finset.card_bij (fun r _ ↦ (r : ℕ))
        (fun r hr ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          by simp [TailIdx, (Finset.mem_Ico.mp hk).1], rfl⟩)
    rw [hbij, Nat.card_Ico]
  have hS_orth : IsOrthogonalSet B (S : Set (Fin n → F)) := by
    rw [isOrthogonalSet_iff]
    refine ⟨fun v hv ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · simp only [S, Finset.coe_union, Set.mem_union, SetLike.mem_coe] at hv
      rcases hv with hvW | hvT
      · exact (Finset.mem_erase.mp hvW).1
      · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hvT
        intro h0; have := congr_fun h0 r; simp at this
    · simp only [S, Finset.coe_union, Set.mem_union, SetLike.mem_coe] at hx hy
      rcases hx with hxW | hxT <;> rcases hy with hyW | hyT
      · exact hWW x (Finset.mem_filter.mp (Finset.mem_erase.mp hxW).2).2
          y (Finset.mem_filter.mp (Finset.mem_erase.mp hyW).2).2
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hyT
        have hxr := hW_supp x (Finset.mem_filter.mp (Finset.mem_erase.mp hxW).2).2
          r (Finset.mem_filter.mp hr).2
        rw [toBilin'_diagonal_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rcases eq_or_ne k r with rfl | hkr
        · simp [hxr]
        · simp [Pi.single_eq_of_ne hkr]
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxT
        have hyr := hW_supp y (Finset.mem_filter.mp (Finset.mem_erase.mp hyW).2).2
          r (Finset.mem_filter.mp hr).2
        rw [toBilin'_diagonal_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rcases eq_or_ne k r with rfl | hkr
        · simp [hyr]
        · simp [Pi.single_eq_of_ne hkr]
      · obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp hxT
        obtain ⟨r₂, -, rfl⟩ := Finset.mem_image.mp hyT
        have hrr : r₁ ≠ r₂ := fun h ↦ hxy (by rw [h])
        rw [toBilin'_diagonal_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rcases eq_or_ne k r₁ with rfl | hk1
        · simp [Pi.single_eq_of_ne hrr]
        · simp [Pi.single_eq_of_ne hk1]
  have hScard : S.card = (Fintype.card F ^ m - 1) + (n - 2 * m) := by
    dsimp only [S]; rw [Finset.card_union_of_disjoint hdisj]
    dsimp only [Wnz]; rw [card_filter_mem_erase_zero, hdimW, hTail_card]
  rw [← hScard]
  exact card_le_maxKLOrthogonalCard (isKLOrthogonal_two_two_iff.mpr hS_orth)

private lemma normalForm_prefix_pair_sum {F : Type*} [CommRing F] {n m : ℕ}
    (hm : 2 * m < n) (c : F) (j : Fin m) :
    (if 2 * (j : ℕ) + 1 = n then c else (-1 : F) ^ (2 * (j : ℕ))) +
      (if 2 * (j : ℕ) + 1 + 1 = n then c else (-1 : F) ^ (2 * (j : ℕ) + 1)) = 0 := by
  have hj : (j : ℕ) < m := j.isLt
  have hne0 : 2 * (j : ℕ) + 1 ≠ n := by omega
  have hne1 : 2 * (j : ℕ) + 1 + 1 ≠ n := by omega
  have hev : (-1 : F) ^ (2 * (j : ℕ)) = 1 := Even.neg_one_pow ⟨j, by ring⟩
  have hod : (-1 : F) ^ (2 * (j : ℕ) + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
  simp only [hne0, hne1, ↓reduceIte, hev, hod]; ring

private lemma evenNormalForm_one_pair_sum {F : Type*} [CommRing F] {n : ℕ} (hn : Even n)
    (j : Fin (n / 2)) :
    (if 2 * (j : ℕ) + 1 = n then -(1 : F) else (-1 : F) ^ (2 * (j : ℕ))) +
      (if 2 * (j : ℕ) + 1 + 1 = n then -(1 : F) else (-1 : F) ^ (2 * (j : ℕ) + 1)) = 0 := by
  have hev0 : (-1 : F) ^ (2 * (j : ℕ)) = 1 := Even.neg_one_pow ⟨j, by ring⟩
  have hod1 : (-1 : F) ^ (2 * (j : ℕ) + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
  have hne0 : 2 * (j : ℕ) + 1 ≠ n := by obtain ⟨k, rfl⟩ := hn; omega
  simp only [hne0, ↓reduceIte, hev0, hod1]; split_ifs <;> ring

/-- Exact formula for $d_n = \text{maxOrthogonalDim } B$ over a finite field of odd characteristic
(`main.tex` lines 590–595). -/
theorem maxOrthogonalDim_eq {F : Type*} [Field F] [Finite F] {γ : F}
    (hγ : ¬ IsSquare γ) {n : ℕ} (hn : 2 ≤ n) {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) :
    maxOrthogonalDim B = by classical
      exact if Odd n then (n - 1) / 2
        else if epsilon γ B = 1 then n / 2
        else n / 2 - 1 := by
  have hchar := ringChar_ne_two_of_not_isSquare hγ
  have hγ1 : γ ≠ 1 := fun h1 ↦ hγ (h1 ▸ IsSquare.one)
  apply le_antisymm
  · refine maxOrthogonalDim_le_of_forall fun U hU ↦ ?_
    have hUiso := isotropic_of_isOrthogonalSubspace_of_char_ne_two hchar hU
    have h2le : 2 * Module.finrank F U ≤ n := by
      simpa [Module.finrank_fin_fun] using B.two_mul_finrank_le_finrank_of_le_orthogonal hBnd hUiso
    rcases Nat.even_or_odd n with hev | hod
    · simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte]
      by_cases heps : epsilon γ B = 1
      · simp only [heps, ↓reduceIte]; omega
      · simp only [heps, ↓reduceIte]; by_contra hgt
        exact heps ((epsilon_eq_one_iff hγ1 hBnd).mpr
          (isSquare_signed_det_of_half_isotropic hev hBsymm hUiso (by omega)))
    · simp only [hod, ↓reduceIte]; obtain ⟨k, rfl⟩ := hod; omega
  · rcases Nat.even_or_odd n with hev | hod
    · simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte]
      obtain ⟨e⟩ := equivalent_evenNormalForm hγ hev hBsymm hBnd
      rw [maxOrthogonalDim_eq_of_isometryEquiv e]
      rcases epsilon_eq_one_or_gamma γ hBnd with heps | heps
      · simp only [heps, ↓reduceIte]
        obtain ⟨W, hW, hdimW, -, -⟩ := exists_diagonal_isotropic_and_orthogonalSet
          (m := n / 2) (by omega)
          (fun i : Fin n ↦ if (i : ℕ) + 1 = n then -(1 : F) else (-1 : F) ^ (i : ℕ))
          (evenNormalForm_one_pair_sum hev)
        rw [← evenNormalForm_def] at hW; exact hdimW ▸ finrank_le_maxOrthogonalDim hW
      · simp only [heps, hγ1, ↓reduceIte]
        obtain ⟨W, hW, hdimW, -, -⟩ := exists_diagonal_isotropic_and_orthogonalSet
          (m := n / 2 - 1) (by omega)
          (fun i : Fin n ↦ if (i : ℕ) + 1 = n then -γ else (-1 : F) ^ (i : ℕ))
          (normalForm_prefix_pair_sum (by omega) (-γ))
        rw [← evenNormalForm_def] at hW; exact hdimW ▸ finrank_le_maxOrthogonalDim hW
    · simp only [hod, ↓reduceIte]
      obtain ⟨e⟩ := equivalent_oddNormalForm hγ hod hBsymm hBnd
      rw [maxOrthogonalDim_eq_of_isometryEquiv e]
      obtain ⟨W, hW, hdimW, -, -⟩ := exists_diagonal_isotropic_and_orthogonalSet
        (m := (n - 1) / 2) (by omega)
        (fun i : Fin n ↦ if (i : ℕ) + 1 = n then epsilon γ B else (-1 : F) ^ (i : ℕ))
        (normalForm_prefix_pair_sum (by obtain ⟨k, rfl⟩ := hod; omega) (epsilon γ B))
      rw [← oddNormalForm_def] at hW; exact hdimW ▸ finrank_le_maxOrthogonalDim hW

/-- Odd-dimension branch of `maxOrthogonalDim_eq` without `[DecidableEq F]`. -/
theorem maxOrthogonalDim_of_odd {F : Type*} [Field F] [Finite F] {γ : F} (hγ : ¬ IsSquare γ)
    {n : ℕ} (hn : 2 ≤ n) (hod : Odd n) {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) : maxOrthogonalDim B = (n - 1) / 2 := by
  classical simp [maxOrthogonalDim_eq hγ hn hBsymm hBnd, hod]

/-- Even-dimension $\varepsilon = 1$ branch of `maxOrthogonalDim_eq` without `[DecidableEq F]`. -/
theorem maxOrthogonalDim_of_even_of_epsilon_eq_one {F : Type*} [Field F] [Finite F] {γ : F}
    (hγ : ¬ IsSquare γ) {n : ℕ} (hn : 2 ≤ n) (hev : Even n) {B : BilinForm F (Fin n → F)}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) (heps : epsilon γ B = 1) :
    maxOrthogonalDim B = n / 2 := by
  classical simp [maxOrthogonalDim_eq hγ hn hBsymm hBnd, Nat.not_odd_iff_even.mpr hev, heps]

/-- Even-dimension $\varepsilon = \gamma$ branch of `maxOrthogonalDim_eq` without
`[DecidableEq F]`. -/
theorem maxOrthogonalDim_of_even_of_epsilon_eq_gamma {F : Type*} [Field F] [Finite F] {γ : F}
    (hγ : ¬ IsSquare γ) {n : ℕ} (hn : 2 ≤ n) (hev : Even n) {B : BilinForm F (Fin n → F)}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) (heps : epsilon γ B = γ) :
    maxOrthogonalDim B = n / 2 - 1 := by
  classical
  have hγ1 : γ ≠ 1 := fun h1 ↦ hγ (h1 ▸ IsSquare.one)
  simp [maxOrthogonalDim_eq hγ hn hBsymm hBnd, Nat.not_odd_iff_even.mpr hev, heps, hγ1]

/-- Over $\mathbb{F}_2$, for $n \ge 2$, the maximum orthogonal subspace dimension for the dot
product is $\lfloor n / 2 \rfloor$. -/
theorem maxOrthogonalDim_dotProductForm_zmod_two {n : ℕ} (hn : 2 ≤ n) :
    maxOrthogonalDim (dotProductForm (ZMod 2) n) = n / 2 := by
  apply le_antisymm
  · refine maxOrthogonalDim_le_of_forall fun U hU ↦ ?_
    by_cases hdim2 : 2 ≤ Module.finrank (ZMod 2) U
    · have hUiso := isotropic_of_isOrthogonalSubspace_of_two_le_finrank hU hdim2
      have h2le : 2 * Module.finrank (ZMod 2) U ≤ n := by
        simpa [Module.finrank_fin_fun] using
          (dotProductForm (ZMod 2) n).two_mul_finrank_le_finrank_of_le_orthogonal
            (nondegenerate_dotProductForm (ZMod 2) n) hUiso
      omega
    · omega
  · obtain ⟨W, hW, hdimW, -, -⟩ := exists_diagonal_isotropic_and_orthogonalSet (m := n / 2)
      (by omega) (fun _ : Fin n ↦ (1 : ZMod 2)) (fun _ ↦ CharTwo.add_self_eq_zero 1)
    have hmat : Matrix.diagonal (fun _ : Fin n ↦ (1 : ZMod 2)) = 1 := Matrix.diagonal_one
    rw [hmat, ← dotProductForm_def] at hW; exact hdimW ▸ finrank_le_maxOrthogonalDim hW

private lemma exists_blockHyperbolic_isotropic_zmod_two (m : ℕ) :
    ∃ W : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      IsOrthogonalSubspace (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) W ∧
      Module.finrank (ZMod 2) W = m := by
  let v : Fin m → (Fin (2 * m) → ZMod 2) := fun j ↦ Pi.single ⟨2 * (j : ℕ), by omega⟩ 1
  let W := Submodule.span (ZMod 2) (Set.range v)
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hval := congr_fun hc ⟨2 * (j : ℕ), by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single j] at hval
    · simpa [v] using hval
    · intro j' _ hj'j
      have hne : (⟨2 * (j : ℕ), by omega⟩ : Fin (2 * m)) ≠ ⟨2 * (j' : ℕ), by omega⟩ :=
        fun h ↦ hj'j (Fin.ext (by have := congr_arg Fin.val h; simp at this; omega)).symm
      simp [v, Pi.single_eq_of_ne hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hvv : ∀ j₁ j₂ : Fin m,
      (Matrix.blockHyperbolic (ZMod 2) m).toBilin' (v j₁) (v j₂) = 0 := fun j₁ j₂ ↦ by
    rw [Matrix.toBilin'_blockHyperbolic_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h1 : (v j₁) ⟨2 * k.1 + 1, by omega⟩ = 0 := by
      dsimp only [v]
      rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
    have h2 : (v j₂) ⟨2 * k.1 + 1, by omega⟩ = 0 := by
      dsimp only [v]
      rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
    simp [h1, h2]
  have hWW : ∀ x ∈ W, ∀ y ∈ W,
      (Matrix.blockHyperbolic (ZMod 2) m).toBilin' x y = 0 := fun x hx y hy ↦
    apply_eq_zero_of_mem_span (by rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩; exact hvv j₁ j₂) hx hy
  exact ⟨W, isOrthogonalSubspace_iff.mpr fun x hx y hy _ ↦ hWW x hx.1 y hy.1,
    by simpa using finrank_span_eq_card hli⟩

/-- Over $\mathbb{F}_2$, the maximum orthogonal subspace dimension for
`Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)` is $m$. -/
theorem maxOrthogonalDim_blockHyperbolic_zmod_two (m : ℕ) :
    maxOrthogonalDim (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) = m := by
  apply le_antisymm
  · refine maxOrthogonalDim_le_of_forall fun U hU ↦ ?_
    rw [isOrthogonalSubspace_iff] at hU
    have hUiso : U ≤ (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)).orthogonal U :=
      fun y hy x hx ↦ by
      rcases eq_or_ne x 0 with rfl | hx0; · simp
      rcases eq_or_ne y 0 with rfl | hy0; · simp
      rcases eq_or_ne x y with rfl | hxy
      · exact Matrix.isAlt_toBilin'_blockHyperbolic CharTwo.two_eq_zero m x
      · exact hU ⟨hx, hx0⟩ ⟨hy, hy0⟩ hxy
    have h2le : 2 * Module.finrank (ZMod 2) U ≤ 2 * m := by
      simpa [Module.finrank_fin_fun] using
        (Matrix.blockHyperbolic (ZMod 2) m).toBilin'.two_mul_finrank_le_finrank_of_le_orthogonal
          (Matrix.nondegenerate_toBilin'_blockHyperbolic (ZMod 2) m) hUiso
    omega
  · obtain ⟨W, hW, hdimW⟩ := exists_blockHyperbolic_isotropic_zmod_two m
    calc
      m = Module.finrank (ZMod 2) W := hdimW.symm
      _ ≤ maxOrthogonalDim (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) :=
        finrank_le_maxOrthogonalDim hW

/-- Over $\mathbb{F}_2$, for $n \ge 2$, every non-degenerate symmetric bilinear form has maximum
orthogonal subspace dimension $\lfloor n / 2 \rfloor$. -/
theorem maxOrthogonalDim_zmod_two {n : ℕ} (hn : 2 ≤ n)
    {B : BilinForm (ZMod 2) (Fin n → ZMod 2)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) :
    maxOrthogonalDim B = n / 2 := by
  rcases Nat.even_or_odd n with hev | hod
  · rcases (charTwo_isometryEquiv_dotProduct_or_blockHyperbolic_of_even hev hBsymm hBnd).1 with
        h | h
    · obtain ⟨e⟩ := h
      rw [maxOrthogonalDim_eq_of_isometryEquiv e, maxOrthogonalDim_dotProductForm_zmod_two hn]
    · obtain ⟨e⟩ := h
      rw [maxOrthogonalDim_eq_of_isometryEquiv e, maxOrthogonalDim_blockHyperbolic_zmod_two (n / 2)]
  · obtain ⟨e⟩ := charTwo_equivalent_dotProductForm_of_odd hod hBsymm hBnd
    rw [maxOrthogonalDim_eq_of_isometryEquiv e, maxOrthogonalDim_dotProductForm_zmod_two hn]

/-! ### Extremal $(2, 2)$-orthogonal sets (`` and ``) -/

private lemma card_le_pow_finrank_add_card_of_subset {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S T : Finset (Fin n → F)} (hne0 : ∀ s ∈ S, s ≠ 0) {W : Submodule F (Fin n → F)}
    (hsub : (S : Set (Fin n → F)) ⊆ (W : Set (Fin n → F)) ∪ (T : Set (Fin n → F))) :
    S.card ≤ (Fintype.card F ^ Module.finrank F W - 1) + T.card := by
  classical
  let Wnz : Finset (Fin n → F) := (Finset.univ.filter (· ∈ W)).erase 0
  have hSsub : S ⊆ Wnz ∪ T := fun s hs ↦ by
    rcases hsub hs with hsW | hsT
    · exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hne0 s hs, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsW⟩⟩)
    · exact Finset.mem_union_right _ hsT
  calc S.card ≤ (Wnz ∪ T).card := Finset.card_le_card hSsub
    _ ≤ Wnz.card + T.card := Finset.card_union_le Wnz T
    _ = (Fintype.card F ^ Module.finrank F W - 1) + T.card := by
        dsimp only [Wnz]; rw [card_filter_mem_erase_zero]

private lemma pow_sub_one_add_codim_mono_odd_q {q n : ℕ} (hq : 3 ≤ q) :
    ∀ {d d_max : ℕ}, d ≤ d_max → 2 * d_max ≤ n →
      (q ^ d - 1) + (n - 2 * d) ≤ (q ^ d_max - 1) + (n - 2 * d_max) := by
  intro d d_max hle h2max
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have h1 : 1 ≤ q ^ (d + k) := Nat.one_le_pow (d + k) q (by omega)
    have h2 : 3 * q ^ (d + k) ≤ q * q ^ (d + k) := Nat.mul_le_mul_right (q ^ (d + k)) hq
    have h3 : q ^ (d + (k + 1)) = q * q ^ (d + k) := by rw [← add_assoc, pow_succ']
    omega

/-- Exact size $\mathcal{S}_{2,2}(q, n, \mathcal{B})$ of the largest orthogonal subset of
$\mathbb{F}_q^n \setminus \{\bm{0}\}$ for odd $q \ge 3$ and $n \ge 2$ (``,
`main.tex` lines 383–390). -/
theorem maxKLOrthogonalCard_two_two_eq {F : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) {n : ℕ} (hn : 2 ≤ n) {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) :
    maxKLOrthogonalCard B 2 2 = by classical
      exact if Odd n then Fintype.card F ^ ((n - 1) / 2)
        else if epsilon γ B = 1 then Fintype.card F ^ (n / 2) - 1
        else Fintype.card F ^ (n / 2 - 1) + 1 := by
  have hq3 : 3 ≤ Fintype.card F := three_le_card_of_not_isSquare hγ
  have hγ1 : γ ≠ 1 := fun h1 ↦ hγ (h1 ▸ IsSquare.one)
  apply le_antisymm
  · rw [maxKLOrthogonalCard_le_iff (by omega)]
    intro S hSkl
    have hS := isKLOrthogonal_two_two_iff.mp hSkl
    obtain ⟨hne0, -⟩ := isOrthogonalSet_iff.mp hS
    obtain ⟨W, hW, -, hsub, -, h2dim⟩ := orthogonalSet_structure_pi hBnd hS
    have hScard := card_le_pow_finrank_add_card_of_subset hne0 hsub
    have hd_le : Module.finrank F W ≤ maxOrthogonalDim B := finrank_le_maxOrthogonalDim hW
    rw [maxOrthogonalDim_eq hγ hn hBsymm hBnd] at hd_le
    rcases Nat.even_or_odd n with hev | hod
    · simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte] at hd_le ⊢
      by_cases heps : epsilon γ B = 1
      · simp only [heps, ↓reduceIte] at hd_le ⊢
        have hmono := pow_sub_one_add_codim_mono_odd_q (n := n) hq3 hd_le (by omega)
        have hrem : n - 2 * (n / 2) = 0 := by obtain ⟨k, rfl⟩ := hev; omega
        omega
      · simp only [heps, ↓reduceIte] at hd_le ⊢
        have hmono := pow_sub_one_add_codim_mono_odd_q (n := n) hq3 hd_le (by omega)
        have hrem : n - 2 * (n / 2 - 1) = 2 := by obtain ⟨k, rfl⟩ := hev; omega
        have hqpos : 1 ≤ Fintype.card F ^ (n / 2 - 1) := Nat.one_le_pow _ _ (by omega)
        omega
    · simp only [hod, ↓reduceIte] at hd_le ⊢
      have hmono := pow_sub_one_add_codim_mono_odd_q (n := n) hq3 hd_le (by omega)
      have hrem : n - 2 * ((n - 1) / 2) = 1 := by obtain ⟨k, rfl⟩ := hod; omega
      have hqpos : 1 ≤ Fintype.card F ^ ((n - 1) / 2) := Nat.one_le_pow _ _ (by omega)
      omega
  · rcases Nat.even_or_odd n with hev | hod
    · simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte]
      obtain ⟨e⟩ := equivalent_evenNormalForm hγ hev hBsymm hBnd
      rw [maxKLOrthogonalCard_eq_of_isometryEquiv e 2 2]
      rcases epsilon_eq_one_or_gamma γ hBnd with heps | heps
      · simp only [heps, ↓reduceIte]
        have hlb := card_orthogonalSet_diagonal_lower (m := n / 2) (by omega)
          (fun i : Fin n ↦ if (i : ℕ) + 1 = n then -(1 : F) else (-1 : F) ^ (i : ℕ))
          (evenNormalForm_one_pair_sum hev)
        rw [← evenNormalForm_def] at hlb
        have hrem : n - 2 * (n / 2) = 0 := by obtain ⟨k, rfl⟩ := hev; omega
        omega
      · simp only [heps, hγ1, ↓reduceIte]
        have hlb := card_orthogonalSet_diagonal_lower (m := n / 2 - 1) (by omega)
          (fun i : Fin n ↦ if (i : ℕ) + 1 = n then -γ else (-1 : F) ^ (i : ℕ))
          (normalForm_prefix_pair_sum (by omega) (-γ))
        rw [← evenNormalForm_def] at hlb
        have hrem : n - 2 * (n / 2 - 1) = 2 := by obtain ⟨k, rfl⟩ := hev; omega
        have hqpos : 1 ≤ Fintype.card F ^ (n / 2 - 1) := Nat.one_le_pow _ _ (by omega)
        omega
    · simp only [hod, ↓reduceIte]
      obtain ⟨e⟩ := equivalent_oddNormalForm hγ hod hBsymm hBnd
      rw [maxKLOrthogonalCard_eq_of_isometryEquiv e 2 2]
      have hlb := card_orthogonalSet_diagonal_lower (m := (n - 1) / 2) (by omega)
        (fun i : Fin n ↦ if (i : ℕ) + 1 = n then epsilon γ B else (-1 : F) ^ (i : ℕ))
        (normalForm_prefix_pair_sum (by obtain ⟨k, rfl⟩ := hod; omega) (epsilon γ B))
      rw [← oddNormalForm_def] at hlb
      have hrem : n - 2 * ((n - 1) / 2) = 1 := by obtain ⟨k, rfl⟩ := hod; omega
      have hqpos : 1 ≤ Fintype.card F ^ ((n - 1) / 2) := Nat.one_le_pow _ _ (by omega)
      omega

/-- Odd-dimension branch of `maxKLOrthogonalCard_two_two_eq` without `[DecidableEq F]`. -/
theorem maxKLOrthogonalCard_two_two_of_odd {F : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) {n : ℕ} (hn : 2 ≤ n) (hod : Odd n) {B : BilinForm F (Fin n → F)}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) :
    maxKLOrthogonalCard B 2 2 = Fintype.card F ^ ((n - 1) / 2) := by
  classical simp [maxKLOrthogonalCard_two_two_eq hγ hn hBsymm hBnd, hod]

/-- Even-dimension $\varepsilon = 1$ branch of `maxKLOrthogonalCard_two_two_eq` without
`[DecidableEq F]`. -/
theorem maxKLOrthogonalCard_two_two_of_even_of_epsilon_eq_one {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) {n : ℕ} (hn : 2 ≤ n) (hev : Even n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (heps : epsilon γ B = 1) :
    maxKLOrthogonalCard B 2 2 = Fintype.card F ^ (n / 2) - 1 := by
  classical
  simp [maxKLOrthogonalCard_two_two_eq hγ hn hBsymm hBnd, Nat.not_odd_iff_even.mpr hev, heps]

/-- Even-dimension $\varepsilon = \gamma$ branch of `maxKLOrthogonalCard_two_two_eq` without
`[DecidableEq F]`. -/
theorem maxKLOrthogonalCard_two_two_of_even_of_epsilon_eq_gamma {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) {n : ℕ} (hn : 2 ≤ n) (hev : Even n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (heps : epsilon γ B = γ) :
    maxKLOrthogonalCard B 2 2 = Fintype.card F ^ (n / 2 - 1) + 1 := by
  classical
  have hγ1 : γ ≠ 1 := fun h1 ↦ hγ (h1 ▸ IsSquare.one)
  simp [maxKLOrthogonalCard_two_two_eq hγ hn hBsymm hBnd, Nat.not_odd_iff_even.mpr hev, heps, hγ1]

private lemma two_pow_sub_one_add_codim_mono {n : ℕ} :
    ∀ {d d_max : ℕ}, 1 ≤ d → d ≤ d_max → 2 * d_max ≤ n →
      (2 ^ d - 1) + (n - 2 * d) ≤ (2 ^ d_max - 1) + (n - 2 * d_max) := by
  intro d d_max hd1 hle h2max
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, d + k = m + 1 := ⟨d + k - 1, by omega⟩
    have h2ge : 2 ≤ 2 ^ (d + k) := by
      rw [hm, pow_succ']; have := Nat.one_le_pow m 2 (by omega); omega
    have h3 : 2 ^ (d + (k + 1)) = 2 * 2 ^ (d + k) := by rw [← add_assoc, pow_succ']
    omega

/-- Repaired exact formula for $\mathcal{S}_{2,2}(2, n, \cdot)$ on $\mathbb{F}_2^n \setminus
\{\bm{0}\}$ for all $n \ge 1$ (``, `main.tex` lines 394–403). -/
theorem maxKLOrthogonalCard_two_two_dotProductForm_zmod_two {n : ℕ} (hn : 1 ≤ n) :
    maxKLOrthogonalCard (dotProductForm (ZMod 2) n) 2 2 =
      if n ≤ 5 then n else if Odd n then 2 ^ ((n - 1) / 2) else 2 ^ (n / 2) - 1 := by
  have hmat1 : Matrix.diagonal (fun _ : Fin n ↦ (1 : ZMod 2)) = 1 := Matrix.diagonal_one
  apply le_antisymm
  · rw [maxKLOrthogonalCard_le_iff (by omega)]
    intro S hSkl
    have hS := isKLOrthogonal_two_two_iff.mp hSkl
    obtain ⟨hne0, -⟩ := isOrthogonalSet_iff.mp hS
    obtain ⟨W, -, -, hsub, -, h2dim⟩ :=
      orthogonalSet_structure_pi (nondegenerate_dotProductForm (ZMod 2) n) hS
    have hScard := card_le_pow_finrank_add_card_of_subset hne0 hsub
    rw [ZMod.card 2] at hScard
    let d := Module.finrank (ZMod 2) W
    change S.card ≤ (2 ^ d - 1) + (nonSelfOrthSubset (dotProductForm (ZMod 2) n) S).card at hScard
    change 2 * d + (nonSelfOrthSubset (dotProductForm (ZMod 2) n) S).card ≤ n at h2dim
    by_cases hn5 : n ≤ 5
    · simp only [hn5, ↓reduceIte]
      have hd2 : d ≤ 2 := by omega
      rcases d with _ | _ | _ | d' <;> simp_all <;> omega
    · simp only [hn5, ↓reduceIte]
      have hbound : (2 ^ d - 1) + (n - 2 * d) ≤ (2 ^ (n / 2) - 1) + (n - 2 * (n / 2)) := by
        rcases eq_or_ne d 0 with hd0 | hd0
        · rw [hd0]
          have hm := two_pow_sub_one_add_codim_mono (n := n) (d := 3) (d_max := n / 2)
            (by omega) (by omega) (by omega)
          norm_num at hm ⊢; omega
        · exact two_pow_sub_one_add_codim_mono (n := n) (by omega) (by omega) (by omega)
      rcases Nat.even_or_odd n with hev | hod
      · simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte]
        have hrem : n - 2 * (n / 2) = 0 := by obtain ⟨k, rfl⟩ := hev; omega
        omega
      · simp only [hod, ↓reduceIte]
        have hdiv : n / 2 = (n - 1) / 2 := by obtain ⟨k, rfl⟩ := hod; omega
        have hrem : n - 2 * ((n - 1) / 2) = 1 := by obtain ⟨k, rfl⟩ := hod; omega
        rw [hdiv] at hbound
        have h2pos : 1 ≤ 2 ^ ((n - 1) / 2) := Nat.one_le_pow _ 2 (by omega)
        omega
  · by_cases hn5 : n ≤ 5
    · simp only [hn5, ↓reduceIte]
      have hlb := card_orthogonalSet_diagonal_lower (m := 0) (by omega)
        (fun _ : Fin n ↦ (1 : ZMod 2)) (fun j ↦ Fin.elim0 j)
      rw [hmat1, ← dotProductForm_def, ZMod.card 2] at hlb; simpa using hlb
    · simp only [hn5, ↓reduceIte]
      have hlb := card_orthogonalSet_diagonal_lower (m := n / 2) (by omega)
        (fun _ : Fin n ↦ (1 : ZMod 2)) (fun _ ↦ CharTwo.add_self_eq_zero 1)
      rw [hmat1, ← dotProductForm_def, ZMod.card 2] at hlb
      rcases Nat.even_or_odd n with hev | hod
      · simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte]
        have hrem : n - 2 * (n / 2) = 0 := by obtain ⟨k, rfl⟩ := hev; omega
        omega
      · simp only [hod, ↓reduceIte]
        have hdiv : n / 2 = (n - 1) / 2 := by obtain ⟨k, rfl⟩ := hod; omega
        have hrem : n - 2 * ((n - 1) / 2) = 1 := by obtain ⟨k, rfl⟩ := hod; omega
        rw [hdiv] at hlb
        have h2pos : 1 ≤ 2 ^ ((n - 1) / 2) := Nat.one_le_pow _ 2 (by omega)
        omega

/-- Disproof of the unshifted $n = 6, 7$ formulas printed in `` (`main.tex`
lines 394–403): excluding $\bm{0} \in \mathbb{F}_2^n$ per `` gives
$\mathcal{S}_{2,2}(2, 6, \cdot) = 7 \neq 2^{6/2}$ and $\mathcal{S}_{2,2}(2, 7, \cdot) = 8 \neq
1 + 2^{(7-1)/2}$. -/
theorem berlekamp_source_formula_counterexample :
    maxKLOrthogonalCard (dotProductForm (ZMod 2) 6) 2 2 ≠ 2 ^ (6 / 2) ∧
      maxKLOrthogonalCard (dotProductForm (ZMod 2) 7) 2 2 ≠ 1 + 2 ^ ((7 - 1) / 2) := by
  have h6 := maxKLOrthogonalCard_two_two_dotProductForm_zmod_two (n := 6) (by omega)
  have h7 := maxKLOrthogonalCard_two_two_dotProductForm_zmod_two (n := 7) (by omega)
  have h6notodd : ¬ Odd 6 := by decide
  have h7odd : Odd 7 := by decide
  simp only [h6notodd, h7odd, ↓reduceIte] at h6 h7; norm_num at h6 h7 ⊢; omega

/-- Over $\mathbb{F}_2$, the maximum $(2, 2)$-orthogonal set size with respect to
`Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)` is $2^m - 1$. -/
theorem maxKLOrthogonalCard_two_two_blockHyperbolic_zmod_two (m : ℕ) :
    maxKLOrthogonalCard (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) 2 2 =
      2 ^ m - 1 := by
  classical
  apply le_antisymm
  · rw [maxKLOrthogonalCard_le_iff (by omega)]
    intro S hSkl
    have hS := isKLOrthogonal_two_two_iff.mp hSkl
    obtain ⟨hne0, -⟩ := isOrthogonalSet_iff.mp hS
    obtain ⟨W, -, -, hsub, -, h2dim⟩ :=
      orthogonalSet_structure_pi (Matrix.nondegenerate_toBilin'_blockHyperbolic (ZMod 2) m) hS
    have hTempty :
        nonSelfOrthSubset (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) S = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        (mem_nonSelfOrthSubset_iff.mp hx).2
          (Matrix.isAlt_toBilin'_blockHyperbolic CharTwo.two_eq_zero m x)
    have hScard := card_le_pow_finrank_add_card_of_subset hne0 hsub
    rw [hTempty, Finset.card_empty, add_zero, ZMod.card 2] at hScard
    have hpow := Nat.pow_le_pow_right (n := 2) (by omega)
      (show Module.finrank (ZMod 2) W ≤ m by omega)
    omega
  · obtain ⟨W, hW, hdimW⟩ := exists_blockHyperbolic_isotropic_zmod_two m
    let Wnz : Finset (Fin (2 * m) → ZMod 2) := (Finset.univ.filter (· ∈ W)).erase 0
    have hW_card : Wnz.card = 2 ^ m - 1 := by
      dsimp only [Wnz]; rw [card_filter_mem_erase_zero, ZMod.card 2, hdimW]
    have hcoe : (Wnz : Set (Fin (2 * m) → ZMod 2)) = (W : Set (Fin (2 * m) → ZMod 2)) \ {0} := by
      ext x
      simp only [Wnz, Finset.coe_erase, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
      tauto
    have horth : IsOrthogonalSet (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m))
        (Wnz : Set (Fin (2 * m) → ZMod 2)) := by
      rw [hcoe, ← isOrthogonalSubspace_def]; exact hW
    rw [← hW_card]
    exact card_le_maxKLOrthogonalCard (isKLOrthogonal_two_two_iff.mpr horth)

end Papers.arxiv_2101_09597

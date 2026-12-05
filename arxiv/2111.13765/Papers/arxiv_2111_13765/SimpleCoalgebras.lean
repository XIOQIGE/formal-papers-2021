module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyar Kozybaev, Ualbai Umirbaev, Viktor
   Zhelyabin, "Some examples of nonassociative coalgebras and supercoalgebras",
   arXiv:2111.13765, https://arxiv.org/abs/2111.13765, DOI:
   https://doi.org/10.1016/j.laa.2022.02.031. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Papers.arxiv_2111_13765.NovikovAndLie
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Infinite-Dimensional Coalgebras Without Proper Subcoalgebras

Section 4 ("Infinite dimensional coalgebras without proper subcoalgebras") of Kozybaev, Umirbaev,
and Zhelyabin (`arXiv:2111.13765`) under standard Lean axioms:
1. Simple differential algebra `(F[X], m, ∂)` (`polynomial_simple_diffAlgebra`), Example 4
   (`Ex4Space`, `ex4X`, `ex4Comul`, `ex4Coderiv`, `ex4_diffCoalgebra`), and `ex4GradedDualEquiv`.
2. Proposition 4 (``): `prop4_ex4_isSimpleDiffCoalgebra`, `ex4_not_isLocallyFiniteDiff`.
3. Novikov–Witt algebra `L₁`, Example 5, and Theorem 3 (``): `NovikovWittAlgebra`,
   `ex5Comul`, `ex5_isNovikovCoalgebra`, `thm3_ex5_isSimpleCoalgebra`, `ex5_not_isLocallyFinite`.
4. Witt algebra `W₁`, Example 6, and Theorem 4 (``): `ex6Comul`, `ex6Comul_x_uncollected`,
   `ex6Comul_x`, `ex6_isLieCoalgebra`, `thm4_ex6_isSimpleCoalgebra`, `thm4_ex6_simpleLieCoalgebra`,
   `ex6_not_isLocallyFinite`.

## Main declarations
- `Papers.arxiv_2111_13765.polynomial_simple_diffAlgebra`, `Papers.arxiv_2111_13765.Ex4Space`,
  `Papers.arxiv_2111_13765.ex4X`, `Papers.arxiv_2111_13765.ex4Comul`,
  `Papers.arxiv_2111_13765.ex4Coderiv`, `Papers.arxiv_2111_13765.ex4_diffCoalgebra`.
- `Papers.arxiv_2111_13765.PolyGrade`, `Papers.arxiv_2111_13765.ex4GradedDualEquiv`,
  `Papers.arxiv_2111_13765.ex4GradedDualEquiv_comul`,
  `Papers.arxiv_2111_13765.ex4GradedDualEquiv_coderiv`,
  `Papers.arxiv_2111_13765.prop4_ex4_isSimpleDiffCoalgebra`,
  `Papers.arxiv_2111_13765.ex4_not_isLocallyFiniteDiff`.
- `Papers.arxiv_2111_13765.NovikovWittAlgebra`, `Papers.arxiv_2111_13765.ex5Comul`,
  `Papers.arxiv_2111_13765.WittGrade`, `Papers.arxiv_2111_13765.wittGradedDualEquiv`,
  `Papers.arxiv_2111_13765.wittGradedDualEquiv_ex5Comul`,
  `Papers.arxiv_2111_13765.thm3_ex5_isSimpleCoalgebra`,
  `Papers.arxiv_2111_13765.thm3_ex5_simpleNovikovCoalgebra`,
  `Papers.arxiv_2111_13765.ex5_not_isLocallyFinite`.
- `Papers.arxiv_2111_13765.ex6Comul`, `Papers.arxiv_2111_13765.wittGradedDualEquiv_ex6Comul`,
  `Papers.arxiv_2111_13765.thm4_ex6_isSimpleCoalgebra`,
  `Papers.arxiv_2111_13765.thm4_ex6_simpleLieCoalgebra`,
  `Papers.arxiv_2111_13765.ex6_not_isLocallyFinite`.

## Source correspondence
- `main.tex` (`arXiv:2111.13765`), Section 4 (lines 524–645):
  Example 4 (528–560), `` (562–577), Example 5 (579–600), `` (601–618),
  Example 6 (622–633), `` (634–643).

## Formalization Notes
None. -/

public section
namespace Papers.arxiv_2111_13765
open TensorProduct DirectSum

/-! ### 1. Differential simplicity of `F[X]` and the differential coalgebra of Example 4 -/

section PolynomialAndExample4
/-- Over `[Field F] [CharZero F]`, `(F[X], *, derivative)` has no proper differential ideals. -/
theorem polynomial_simple_diffAlgebra (F : Type*) [Field F] [CharZero F] (I : Ideal (Polynomial F))
    (hI : ∀ p ∈ I, Polynomial.derivative p ∈ I) : I = ⊥ ∨ I = ⊤ := by
  rw [or_iff_not_imp_left]; intro hne
  obtain ⟨p₀, hp₀I, hp₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  suffices hdeg : ∀ (n : ℕ) (p : Polynomial F), p ∈ I → p ≠ 0 → p.natDegree = n → I = ⊤ from
    hdeg p₀.natDegree p₀ hp₀I hp₀0 rfl
  intro n; refine Nat.strong_induction_on n fun n ih p hpI hp0 hpn ↦ ?_
  by_cases hd : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hpI hp0
    have hc : p.coeff 0 ≠ 0 := fun hc0 ↦ hp0 (by simp [hc0])
    exact Ideal.eq_top_of_isUnit_mem I hpI (hc.isUnit.map Polynomial.C)
  · let m := p.natDegree - 1
    have hm : m + 1 = p.natDegree := Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)
    have hcoeff : (Polynomial.derivative p).coeff m ≠ 0 := by
      rw [Polynomial.coeff_derivative, hm, ← Polynomial.leadingCoeff]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) (Nat.cast_add_one_ne_zero m)
    exact ih (Polynomial.derivative p).natDegree (hpn ▸ Polynomial.natDegree_derivative_lt hd)
      (Polynomial.derivative p) (hI p hpI) (fun h0 ↦ hcoeff (by simp [h0])) rfl
/-- Underlying `R`-module `ℕ →₀ R` with countable standard basis `x_0, x_1, ...`. -/
abbrev Ex4Space (R : Type*) [Semiring R] := ℕ →₀ R
/-- Basis functional `x_n` (`Finsupp.single n 1`) of `Ex4Space R = ℕ →₀ R`. -/
noncomputable def ex4X (R : Type*) [Semiring R] (n : ℕ) : Ex4Space R := Finsupp.single n 1
theorem ex4X_def (R : Type*) [Semiring R] (n : ℕ) : ex4X R n = Finsupp.single n 1 := by rfl
@[simp, grind =] theorem ex4X_apply_same (R : Type*) [Semiring R] (n : ℕ) : ex4X R n n = 1 := by
  simp [ex4X_def]
/-- Coordinate evaluation `(ex4X R n) m` equals `1` if `n = m` and `0` otherwise. -/
theorem ex4X_apply (R : Type*) [Semiring R] (n m : ℕ) : ex4X R n m = if n = m then 1 else 0 := by
  exact Finsupp.single_apply
/-- Every standard basis vector `ex4X R n` is nonzero over a nontrivial semiring `R`. -/
theorem ex4X_ne_zero (R : Type*) [Semiring R] [Nontrivial R] (n : ℕ) : ex4X R n ≠ 0 := by
  simp [ex4X_def]
/-- The standard basis vectors `ex4X R : ℕ → Ex4Space R` are `R`-linearly independent. -/
theorem linearIndependent_ex4X (R : Type*) [Semiring R] : LinearIndependent R (ex4X R) := by
  have h : ex4X R = ⇑(Finsupp.basisSingleOne (R := R) (ι := ℕ)) := funext fun _ ↦ by simp [ex4X_def]
  rw [h]; exact (Finsupp.basisSingleOne (R := R) (ι := ℕ)).linearIndependent
/-- `Ex4Space F = ℕ →₀ F` is infinite-dimensional over every field `F`. -/
theorem ex4Space_not_moduleFinite (F : Type*) [Field F] : ¬ Module.Finite F (Ex4Space F) := by
  intro _; have _ : Finite ℕ := (linearIndependent_ex4X F).finite; exact not_finite ℕ
private lemma ex4_hom_ext {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {φ ψ : Ex4Space R →ₗ[R] M} (h : ∀ n : ℕ, φ (ex4X R n) = ψ (ex4X R n)) : φ = ψ :=
  Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring (h n)
private lemma ex4_eq_top_of_step {R : Type*} [Semiring R] {B : Submodule R (Ex4Space R)}
    (h0 : ex4X R 0 ∈ B) (hs : ∀ m : ℕ, ex4X R m ∈ B → ex4X R (m + 1) ∈ B) : B = ⊤ := by
  have hall : ∀ n : ℕ, ex4X R n ∈ B := Nat.rec h0 hs
  rw [eq_top_iff, ← (Finsupp.basisSingleOne (R := R) (ι := ℕ)).span_eq, Submodule.span_le]
  rintro _ ⟨n, rfl⟩; simpa [ex4X_def] using hall n
private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι) (g : ι → α →₀ M)
    (a : α) : (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
private lemma ex4_eq_sum_range_max {R : Type*} [Semiring R] {f : Ex4Space R} (hf : f ≠ 0) :
    ∃ n : ℕ, f n ≠ 0 ∧ f = ∑ k ∈ Finset.range (n + 1), f k • ex4X R k := by
  classical
  let n := f.support.max' (Finsupp.support_nonempty_iff.mpr hf)
  refine ⟨n, Finsupp.mem_support_iff.mp (Finset.max'_mem _ _), Finsupp.ext fun m ↦ ?_⟩
  have hterm : ∀ k ∈ Finset.range (n + 1), (f k • ex4X R k) m = if k = m then f m else 0 :=
    fun k _ ↦ by rw [Finsupp.smul_apply, ex4X_apply, smul_eq_mul]; by_cases h : k = m <;> simp [h]
  rw [finsupp_sum_apply, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; split_ifs with hm; · rfl
  by_contra hfm; exact hm (Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Finset.le_max' f.support m (Finsupp.mem_support_iff.mpr hfm))))
private lemma linearIndependent_ex4X_fin (F : Type*) [Field F] (M : ℕ) :
    LinearIndependent F (fun i : Fin M ↦ ex4X F i.val) :=
  (linearIndependent_ex4X F).comp Fin.val Fin.val_injective
private lemma linearIndependent_ex4X_succ_fin (F : Type*) [Field F] (M : ℕ) :
    LinearIndependent F (fun j : Fin M ↦ ex4X F (j.val + 1)) :=
  (linearIndependent_ex4X F).comp (fun j : Fin M ↦ j.val + 1) fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
private lemma sum_range_succ_right_shift {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M]
    (n : ℕ) (g : ℕ → ℕ → M) : (∑ i ∈ Finset.range (n + 1), ((n - i + 1 : ℕ) : R) • g i (n - i + 1))
      = ∑ k ∈ Finset.range (n + 2), ((n + 1 - k : ℕ) : R) • g k (n + 1 - k) := by
  rw [Finset.sum_range_succ (n := n + 1)]; simp only [Nat.sub_self, Nat.cast_zero, zero_smul,
    add_zero]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have _ := Finset.mem_range.mp hk; rw [show n + 1 - k = n - k + 1 by omega]
private lemma sum_range_succ_left_shift {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M]
    (n : ℕ) (g : ℕ → ℕ → M) : (∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : R) • g (i + 1) (n - i)) =
      ∑ k ∈ Finset.range (n + 2), (k : R) • g k (n + 1 - k) := by
  rw [Finset.sum_range_succ' (n := n + 1)]; simp only [Nat.cast_zero, zero_smul, add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
private lemma sum_range_tmul_swap_left {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (N M : ℕ) (b : ℕ → ℕ) (hb : ∀ k < N, b k ≤ M) (v : ℕ → V)
    (w : ℕ → ℕ → W) : (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (b k), v i ⊗ₜ[R] w k i) =
      ∑ i : Fin M, v i.val ⊗ₜ[R] (∑ k ∈ Finset.range N, if i.val < b k then w k i.val else 0) := by
  have hexp : ∀ k ∈ Finset.range N, (∑ i ∈ Finset.range (b k), v i ⊗ₜ[R] w k i) =
      ∑ i ∈ Finset.range M, v i ⊗ₜ[R] (if i < b k then w k i else 0) := fun k hk ↦ by
    have h1 : (∑ i ∈ Finset.range (b k), v i ⊗ₜ[R] w k i) = ∑ i ∈ Finset.range (b k),
        v i ⊗ₜ[R] (if i < b k then w k i else 0) := Finset.sum_congr rfl fun i hi ↦ by
      rw [ite_eq_left_iff.mpr fun hlt ↦ (hlt (Finset.mem_range.mp hi)).elim]
    rw [h1]; exact Finset.sum_subset (Finset.range_mono (hb k (Finset.mem_range.mp hk)))
      fun i _ hi ↦ by
        rw [ite_eq_right_iff.mpr fun hlt ↦ (hi (Finset.mem_range.mpr hlt)).elim, tmul_zero]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ (tmul_sum (v i.val) _ _).symm
private lemma sum_range_tmul_swap_right {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (N M : ℕ) (b : ℕ → ℕ) (hb : ∀ k < N, b k ≤ M) (u : ℕ → ℕ → V)
    (v : ℕ → W) : (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (b k), u k j ⊗ₜ[R] v j) =
      ∑ j : Fin M, (∑ k ∈ Finset.range N, if j.val < b k then u k j.val else 0) ⊗ₜ[R] v j.val := by
  apply (TensorProduct.comm R V W).injective; simp only [map_sum, TensorProduct.comm_tmul]
  exact sum_range_tmul_swap_left N M b hb v u
private lemma sum_range_ite_last {M : Type*} [AddCommMonoid M] (n d : ℕ) (g : ℕ → M) :
    (∑ k ∈ Finset.range (n + 1), if n + d < k + (d + 1) then g k else 0) = g n := by
  have hcond : ∀ k ∈ Finset.range (n + 1), (if n + d < k + (d + 1) then g k else 0) =
      if k = n then g n else 0 := fun k hk ↦ by
    have _ := Finset.mem_range.mp hk; by_cases hkn : k = n; · subst hkn; simp
    simp [hkn, show ¬ n + d < k + (d + 1) by omega]
  rw [Finset.sum_congr rfl hcond, Finset.sum_ite_eq']; simp
private lemma sum_range_ite_last_zero {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    (∑ k ∈ Finset.range (n + 1), if n < k + 1 then g k else 0) = g n :=
  by simpa only [Nat.add_zero] using sum_range_ite_last n 0 g
private lemma nat_sub_cast_eq_int_two_mul (R : Type*) [Ring R] {n i : ℕ} (hi : i ≤ n + 1) :
    ((n + 1 - i : ℕ) : R) - (i : R) = (((n + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : R) := by
  have hz : ((n + 1 - i : ℕ) : ℤ) - (i : ℤ) = (n + 1 : ℤ) - 2 * (i : ℤ) := by omega
  exact (by push_cast; rfl : ((n + 1 - i : ℕ) : R) - (i : R) =
    ((((n + 1 - i : ℕ) : ℤ) - (i : ℤ) : ℤ) : R)).trans (congrArg Int.cast hz)
private lemma tensor_sum_sub {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (s : Finset ι) (f g : ι → M ⊗[R] N) :
    ∑ i ∈ s, (f i - g i) = (∑ i ∈ s, f i) - ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sub_self]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]; abel
private lemma tensor_sub_smul {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (a b : R) (t : M ⊗[R] N) : a • t - b • t = (a - b) • t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [smul_tmul', smul_tmul', smul_tmul', ← sub_tmul, sub_smul]
  | add _ _ hu hv => rw [smul_add, smul_add, smul_add, ← hu, ← hv]; abel
/-- Comultiplication `Δ(x_n) = ∑_{i=0}^n x_i ⊗ x_{n-i}` on `Ex4Space R`. -/
noncomputable def ex4Comul (R : Type*) [CommRing R] : Ex4Space R →ₗ[R] Ex4Space R ⊗[R] Ex4Space R :=
  Finsupp.linearCombination R fun n ↦ ∑ i ∈ Finset.range (n + 1), ex4X R i ⊗ₜ[R] ex4X R (n - i)
theorem ex4Comul_def (R : Type*) [CommRing R] : ex4Comul R = Finsupp.linearCombination R fun n ↦
    ∑ i ∈ Finset.range (n + 1), ex4X R i ⊗ₜ[R] ex4X R (n - i) := by rfl
@[simp, grind =] theorem ex4Comul_x (R : Type*) [CommRing R] (n : ℕ) : ex4Comul R (ex4X R n) =
    ∑ i ∈ Finset.range (n + 1), ex4X R i ⊗ₜ[R] ex4X R (n - i) := by simp [ex4Comul_def, ex4X_def]
/-- Coderivation `d(x_n) = (n + 1) • x_{n+1}` on `Ex4Space R`. -/
noncomputable def ex4Coderiv (R : Type*) [CommRing R] : Ex4Space R →ₗ[R] Ex4Space R :=
  Finsupp.linearCombination R fun n ↦ ((n + 1 : ℕ) : R) • ex4X R (n + 1)
theorem ex4Coderiv_def (R : Type*) [CommRing R] :
    ex4Coderiv R = Finsupp.linearCombination R fun n ↦ ((n + 1 : ℕ) : R) • ex4X R (n + 1) := by rfl
@[simp, grind =] theorem ex4Coderiv_x (R : Type*) [CommRing R] (n : ℕ) : ex4Coderiv R (ex4X R n) =
    ((n + 1 : ℕ) : R) • ex4X R (n + 1) := by simp [ex4Coderiv_def, ex4X_def]
/-- `(Ex4Space R, ex4Comul R, ex4Coderiv R)` is a coassociative, cocommutative differential
coalgebra. -/
theorem ex4_diffCoalgebra (R : Type*) [CommRing R] : IsCoassociative (ex4Comul R) ∧
    IsCocommutative (ex4Comul R) ∧ IsCoderivation (ex4Comul R) (ex4Coderiv R) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isCoassociative_iff]
    have heq : (ex4Comul R).rTensor (Ex4Space R) ∘ₗ ex4Comul R =
        (TensorProduct.assoc R _ _ _).symm.toLinearMap ∘ₗ (ex4Comul R).lTensor (Ex4Space R) ∘ₗ
          ex4Comul R := ex4_hom_ext fun n ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ex4Comul_x, map_sum,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, sum_tmul, tmul_sum,
        TensorProduct.assoc_symm_tmul]
      rw [(Finset.sum_sigma (Finset.range (n + 1)) (fun k ↦ Finset.range (k + 1))
          (fun p ↦ (ex4X R p.2 ⊗ₜ[R] ex4X R (p.1 - p.2)) ⊗ₜ[R] ex4X R (n - p.1))).symm,
        (Finset.sum_sigma (Finset.range (n + 1)) (fun i ↦ Finset.range (n - i + 1))
          (fun q ↦ (ex4X R q.1 ⊗ₜ[R] ex4X R q.2) ⊗ₜ[R] ex4X R (n - q.1 - q.2))).symm]
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨_, _⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
      · rintro ⟨_, _⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
      · rintro ⟨_, _⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp; ext <;> simp; omega
      · rintro ⟨_, _⟩ _; ext <;> simp
      · rintro ⟨k, i⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp; dsimp only
        rw [show n - k = n - i - (k - i) by omega]
    exact fun c ↦ congr($heq c)
  · rw [isCocommutative_def]; refine ex4_hom_ext fun n ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ex4Comul_x, map_sum,
      TensorProduct.comm_tmul]
    conv_rhs => rw [← Finset.sum_range_reflect (fun i ↦ ex4X R i ⊗ₜ[R] ex4X R (n - i)) (n + 1)]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  · rw [isCoderivation_def]; refine ex4_hom_ext fun n ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, ex4Coderiv_x, map_smul, ex4Comul_x,
      map_sum, TensorProduct.map_tmul, LinearMap.id_apply, smul_tmul, tmul_smul, Finset.smul_sum,
      Finset.sum_add_distrib]
    rw [sum_range_succ_left_shift n (fun a b ↦ ex4X R a ⊗ₜ[R] ex4X R b),
      sum_range_succ_right_shift n (fun a b ↦ ex4X R a ⊗ₜ[R] ex4X R b), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← add_smul, ← Nat.cast_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
end PolynomialAndExample4

/-! ### 2. Graded-dual identification with `(F[X], m, ∂)` and Proposition 4 -/

section GradedDualAndProp4
private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (x y : α) :
    (if P then x else y) = x := ite_eq_left_iff.mpr fun h' ↦ (h' h).elim
private def submoduleBilinear {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]
    (M₁ M₂ M₃ : Submodule F A) (B : A →ₗ[F] A →ₗ[F] A) (hB : ∀ x ∈ M₁, ∀ y ∈ M₂, B x y ∈ M₃) :
    M₁ →ₗ[F] M₂ →ₗ[F] M₃ where
  toFun u := { toFun := fun v ↦ ⟨B u.1 v.1, hB u.1 u.2 v.1 v.2⟩
               map_add' := fun _ _ ↦ Subtype.ext (map_add (B u.1) _ _)
               map_smul' := fun _ _ ↦ Subtype.ext (map_smul (B u.1) _ _) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (LinearMap.map_add₂ B _ _ _)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (LinearMap.map_smul₂ B _ _ _)
/-- Homogeneous degree-`i` subspace of `Polynomial F`: `F · X^i` for `i ≥ 0` and `⊥` for `i < 0`. -/
noncomputable def PolyGrade (F : Type*) [CommRing F] (i : ℤ) : Submodule F (Polynomial F) :=
  if 0 ≤ i then LinearMap.range (Polynomial.monomial i.toNat : F →ₗ[F] Polynomial F) else ⊥
theorem polyGrade_def (F : Type*) [CommRing F] (i : ℤ) :
    PolyGrade F i = if 0 ≤ i then
      LinearMap.range (Polynomial.monomial i.toNat : F →ₗ[F] Polynomial F) else ⊥ := by rfl
@[simp, grind =] theorem polyGrade_of_nonneg (F : Type*) [CommRing F] {i : ℤ} (hi : 0 ≤ i) :
    PolyGrade F i = LinearMap.range (Polynomial.monomial i.toNat : F →ₗ[F] Polynomial F) := by
  simp [PolyGrade, hi]
@[simp, grind =] theorem polyGrade_of_neg (F : Type*) [CommRing F] {i : ℤ} (hi : i < 0) :
    PolyGrade F i = ⊥ := by simp [PolyGrade, not_le.mpr hi]
/-- Degree `n : ℕ` polynomial subspace `PolyGrade F (n : ℤ)` is the span of `X^n`. -/
@[grind =] theorem polyGrade_natCast (F : Type*) [CommRing F] (n : ℕ) :
    PolyGrade F (n : ℤ) = LinearMap.range (Polynomial.monomial n : F →ₗ[F] Polynomial F) := by
  simp [PolyGrade]
/-- Negative homogeneous components `PolyGrade F i` (`i < 0`) are subsingletons. -/
theorem polyGradeLow (F : Type*) [CommRing F] : ∀ i < (0 : ℤ), Subsingleton (PolyGrade F i) :=
  fun i hi ↦ ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| by rw [polyGrade_of_neg F hi] at hx hy; simp_all⟩
/-- Nonnegative homogeneous components `PolyGrade F i` (`i ≥ 0`) are finite over `F`. -/
theorem polyGradeFin (F : Type*) [CommRing F] : ∀ i ≥ (0 : ℤ), Module.Finite F (PolyGrade F i) :=
  fun _ hi ↦ polyGrade_of_nonneg F hi ▸ Module.Finite.range (_ : F →ₗ[F] Polynomial F)
/-- Basis element `X ^ n` inside `PolyGrade F (n : ℤ)`. -/
noncomputable def polyMonomial (F : Type*) [CommRing F] (n : ℕ) : PolyGrade F (n : ℤ) :=
  ⟨Polynomial.X ^ n, by rw [polyGrade_natCast]; exact ⟨1, Polynomial.monomial_one_right_eq_X_pow n⟩⟩
@[simp, grind =] theorem polyMonomial_val (F : Type*) [CommRing F] (n : ℕ) :
    (polyMonomial F n).1 = Polynomial.X ^ n := by rfl
private noncomputable def polyMonomialInt (F : Type*) [CommRing F] {i : ℤ} (hi : 0 ≤ i) :
    PolyGrade F i := ⟨Polynomial.X ^ i.toNat, by
  rw [polyGrade_of_nonneg F hi]; exact ⟨1, Polynomial.monomial_one_right_eq_X_pow i.toNat⟩⟩
private lemma polyGrade_eq_coeff_smul {F : Type*} [CommRing F] {i : ℤ} (hi : 0 ≤ i)
    (u : PolyGrade F i) : u = (u.1.coeff i.toNat) • polyMonomialInt F hi := by
  rcases u with ⟨p, hp⟩; rw [polyGrade_of_nonneg F hi] at hp; obtain ⟨c, rfl⟩ := hp; ext1
  simp [polyMonomialInt, ← Polynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def]
private lemma polyShift_val {F : Type*} [CommRing F] {a b : ℤ} (hab : a = b) (w : PolyGrade F a) :
    (gradedShiftMap F (A := fun i ↦ PolyGrade F i) hab w).1 = w.1 := by
  cases hab; rw [gradedShiftMap_rfl]
private lemma coeff_hmul_eq {F : Type*} [CommRing F] {A B C : Submodule F (Polynomial F)}
    (m : A →ₗ[F] B →ₗ[F] C) {a b n : ℕ} {u : A} {v : B} {ua : A} {vb : B} {κ : F}
    (hu : u = (u.1.coeff a) • ua) (hv : v = (v.1.coeff b) • vb)
    (hm : (m ua vb).1 = κ • Polynomial.X ^ n) :
    (m u v).1.coeff n = κ * (u.1.coeff a * v.1.coeff b) := by
  conv_lhs => rw [hu, hv]
  simp only [map_smul, LinearMap.smul_apply, SetLike.val_smul, hm,
    AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]; ring
/-- Homogeneous polynomial multiplication on `PolyGrade F`. -/
noncomputable def polyGradedMul (F : Type*) [CommRing F] (i j : ℤ) :
    PolyGrade F i →ₗ[F] PolyGrade F j →ₗ[F] PolyGrade F (i + j) :=
  submoduleBilinear (PolyGrade F i) (PolyGrade F j) (PolyGrade F (i + j))
    (LinearMap.mul F (Polynomial F)) fun p hp q hq ↦ by
      by_cases hi : 0 ≤ i
      · by_cases hj : 0 ≤ j
        · rw [polyGrade_of_nonneg F hi] at hp; rcases hp with ⟨a, rfl⟩
          rw [polyGrade_of_nonneg F hj] at hq; rcases hq with ⟨b, rfl⟩
          rw [polyGrade_of_nonneg F (add_nonneg hi hj)]; exact ⟨a * b, by
            rw [LinearMap.mul_apply', Polynomial.monomial_mul_monomial, Int.toNat_add hi hj]⟩
        · rw [polyGrade_of_neg F (lt_of_not_ge hj), Submodule.mem_bot] at hq; subst hq; simp
      · rw [polyGrade_of_neg F (lt_of_not_ge hi), Submodule.mem_bot] at hp; subst hp; simp
@[simp, grind =] theorem polyGradedMul_val (F : Type*) [CommRing F] (i j : ℤ)
    (u : PolyGrade F i) (v : PolyGrade F j) : (polyGradedMul F i j u v).1 = u.1 * v.1 := by rfl
/-- Homogeneous degree-`(-1)` polynomial derivative on `PolyGrade F`. -/
noncomputable def polyGradedDeriv (F : Type*) [CommRing F] (i : ℤ) :
    PolyGrade F i →ₗ[F] PolyGrade F (i + (-1)) where
  toFun u := ⟨Polynomial.derivative u.1, by
    rcases u with ⟨p, hp⟩; by_cases hi1 : 1 ≤ i
    · rw [polyGrade_of_nonneg F (by omega : 0 ≤ i)] at hp; rcases hp with ⟨a, rfl⟩
      rw [polyGrade_of_nonneg F (by omega : 0 ≤ i + (-1))]; exact ⟨a * (i.toNat : F), by
        rw [Polynomial.derivative_monomial, show (i + (-1)).toNat = i.toNat - 1 by omega]⟩
    · by_cases hi0 : i = 0
      · subst hi0; rw [polyGrade_of_nonneg F (le_refl 0)] at hp; rcases hp with ⟨a, rfl⟩
        simp [Polynomial.monomial_zero_left]
      · rw [polyGrade_of_neg F (by omega : i < 0), Submodule.mem_bot] at hp; subst hp; simp⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (Polynomial.derivative_smul _ _)
@[simp, grind =] theorem polyGradedDeriv_val (F : Type*) [CommRing F] (i : ℤ)
    (u : PolyGrade F i) : (polyGradedDeriv F i u).1 = Polynomial.derivative u.1 := by rfl
/-- Coordinate functional on `PolyGrade F (n : ℤ)` extracting the `X ^ n` coefficient. -/
noncomputable def polyGradeDualBasis (F : Type*) [CommRing F] (n : ℕ) :
    Module.Dual F (PolyGrade F (n : ℤ)) := (Polynomial.lcoeff F n).comp (PolyGrade F _).subtype
@[simp, grind =] theorem polyGradeDualBasis_apply (F : Type*) [CommRing F] (n : ℕ)
    (u : PolyGrade F (n : ℤ)) : polyGradeDualBasis F n u = u.1.coeff n := by rfl
private lemma gradedDualEval_zero {R : Type*} [CommSemiring R] {A : ℤ → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] (i : ℤ) : gradedDualEval R A i 0 = 0 :=
  DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun _ ↦ by
    by_cases hki : k = i; · subst hki; simp
    simp [gradedDualEval_lof_ne hki]
private lemma polyDual_intertwine_of_coeff {F : Type*} [Field F] (d : ℕ) (m : ℤ)
    (hm_eq : m = -(d : ℤ)) (idx : ℕ → ℤ) (hidx : ∀ n, idx n = (n : ℤ) - d)
    (A : ℤ → Submodule F (Polynomial F)) (hlow : ∀ p < m, Subsingleton (A p))
    (hfin : ∀ p ≥ m, Module.Finite F (A p)) (e : Ex4Space F →ₗ[F] GradedDualSpace F (fun p ↦ A p))
    (hlof : ∀ n : ℕ, ∃ φ : Module.Dual F (A (idx n)), e (ex4X F n) =
      DirectSum.lof F ℤ (fun p ↦ Module.Dual F (A p)) (idx n) φ ∧ ∀ w, φ w = w.1.coeff n)
    (hmon : ∀ {p : ℤ}, m ≤ p → ∃ mp : A p, mp.1 = Polynomial.X ^ (p + d).toNat ∧
      ∀ u : A p, u = (u.1.coeff (p + d).toNat) • mp)
    (Δ : Ex4Space F →ₗ[F] Ex4Space F ⊗[F] Ex4Space F) (hmul : ∀ p q : ℤ, A p →ₗ[F] A q →ₗ[F]
      A (p + q)) (κ : ℕ → ℕ → F) (hΔ : ∀ n : ℕ, Δ (ex4X F n) =
      ∑ i ∈ Finset.range (n + d + 1), κ n i • (ex4X F i ⊗ₜ[F] ex4X F (n + d - i)))
    (hm : ∀ (n i : ℕ), i ≤ n + d → ∀ (p q : ℤ), p = idx i → q = idx (n + d - i) →
      ∀ (mp : A p) (mq : A q), mp.1 = Polynomial.X ^ i → mq.1 = Polynomial.X ^ (n + d - i) →
      (hmul p q mp mq).1 = κ n i • Polynomial.X ^ n) (c : Ex4Space F) :
    TensorProduct.map e e (Δ c) = gradedDualComul hmul m hlow hfin (e c) := by
  have heval : ∀ (n : ℕ) (p : ℤ) (u : A p), gradedDualEval F (fun k ↦ A k) p u (e (ex4X F n)) =
      if p = idx n then u.1.coeff n else 0 := fun n p u ↦ by
    obtain ⟨φ, hφ, hφw⟩ := hlof n; rw [hφ]; by_cases hpn : p = idx n; · subst hpn; simp [hφw]
    simp [hpn, gradedDualEval_lof_ne (Ne.symm hpn)]
  have heq : TensorProduct.map e e ∘ₗ Δ = gradedDualComul hmul m hlow hfin ∘ₗ e :=
    ex4_hom_ext fun n ↦ by
      apply gradedDual_tensor2_eq_of_forall_eval m hlow hfin; intro p q u v
      simp only [LinearMap.comp_apply, hΔ n, map_sum, map_smul, TensorProduct.map_tmul, rho2_tmul,
        heval, smul_eq_mul]; obtain ⟨φ, hφ, hφw⟩ := hlof n; rw [hφ]
      by_cases hp : p < m
      · have := hlow p hp; rw [Subsingleton.elim u 0]; simp [gradedDualEval_zero]
      by_cases hq : q < m
      · have := hlow q hq; rw [Subsingleton.elim v 0]; simp [gradedDualEval_zero]
      obtain ⟨mp, hmp, hu_eq⟩ := hmon (le_of_not_gt hp)
      obtain ⟨mq, hmq, hv_eq⟩ := hmon (le_of_not_gt hq)
      by_cases hpq : p + q = idx n
      · rw [rho2_gradedDualComul_lof_of_add_eq hmul m hlow hfin hpq]
        let a := (p + d).toNat; let b := (q + d).toNat; have hn := hidx n
        have ha_mem : a ∈ Finset.range (n + d + 1) := Finset.mem_range.mpr (by omega)
        have hterm : ∀ k ∈ Finset.range (n + d + 1), κ n k *
            ((if p = idx k then u.1.coeff k else 0) *
              (if q = idx (n + d - k) then v.1.coeff (n + d - k) else 0)) =
            if k = a then κ n a * (u.1.coeff a * v.1.coeff b) else 0 := fun k _ ↦ by
          have hk := hidx k; by_cases hka : k = a
          · subst hka; have hb := hidx b
            rw [show n + d - a = b by omega, ite_true_eq (show p = idx a by omega),
              ite_true_eq (show q = idx b by omega), ite_true_eq rfl]
          · simp [hka, show p ≠ idx k by omega]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ a, ite_true_eq ha_mem]
        have hgen : ∀ (r : ℤ) (hr : p + q = r) (ψ : Module.Dual F (A r)), (∀ w, ψ w = w.1.coeff n)
            → ψ (hr ▸ hmul p q u v) = (hmul p q u v).1.coeff n := by rintro _ rfl ψ hψ; exact hψ _
        have _ := hidx a; have _ := hidx (n + d - a)
        rw [hgen (idx n) hpq φ hφw, coeff_hmul_eq (hmul p q) (hu_eq u) (hv_eq v)
          (hm n a (by omega) p q (by omega) (by omega) mp mq hmp
            (by rwa [show n + d - a = b by omega]))]
      · rw [rho2_gradedDualComul_lof_of_add_ne hmul m hlow hfin hpq]
        refine Finset.sum_eq_zero fun k hk ↦ ?_; have _ := Finset.mem_range.mp hk
        have _ := hidx n; have _ := hidx k; have _ := hidx (n + d - k)
        by_cases hkp : p = idx k
        · simp [hkp, show q ≠ idx (n + d - k) by omega]
        · simp [hkp]
  exact congr($heq c)
/-- `F`-linear equivalence `Ex4Space F ≃ₗ[F] GradedDualSpace F (PolyGrade F)`. -/
noncomputable def ex4GradedDualEquiv (F : Type*) [CommRing F] :
    Ex4Space F ≃ₗ[F] GradedDualSpace F (fun i ↦ PolyGrade F i) := by
  classical
  refine LinearEquiv.ofLinearMap (Finsupp.linearCombination F fun n : ℕ ↦
      DirectSum.lof F ℤ (fun i ↦ Module.Dual F (PolyGrade F i)) (n : ℤ) (polyGradeDualBasis F n))
    (DirectSum.toModule F ℤ (Ex4Space F) fun i : ℤ ↦
      if hi : 0 ≤ i then LinearMap.toSpanSingleton F (Ex4Space F) (ex4X F i.toNat) ∘ₗ
        Module.Dual.eval F (PolyGrade F i) (polyMonomialInt F hi) else 0)
    (DirectSum.linearMap_ext F fun i ↦ LinearMap.ext fun φ ↦ ?_) (ex4_hom_ext fun n ↦ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof]; split_ifs with hi
    · rcases i with k | k
      · simp only [LinearMap.comp_apply, Module.Dual.eval_apply, LinearMap.toSpanSingleton_apply,
          map_smul, ex4X_def, Finsupp.linearCombination_single, one_smul]
        change φ (polyMonomialInt F hi) • DirectSum.lof F ℤ
            (fun d ↦ Module.Dual F (PolyGrade F d)) (k : ℤ) (polyGradeDualBasis F k) =
          DirectSum.lof F ℤ (fun d ↦ Module.Dual F (PolyGrade F d)) (k : ℤ) φ
        rw [← map_smul]; congr 1; ext u; conv_rhs => rw [polyGrade_eq_coeff_smul hi u]
        simp [mul_comm]
      · omega
    · have := polyGradeLow F i (lt_of_not_ge hi)
      have hφ : φ = 0 := LinearMap.ext fun u ↦ by rw [Subsingleton.elim u 0]; simp
      simp [hφ]
  · simp [ex4X_def, polyMonomialInt]
@[simp, grind =] theorem ex4GradedDualEquiv_x (F : Type*) [CommRing F] (n : ℕ) :
    ex4GradedDualEquiv F (ex4X F n) = DirectSum.lof F ℤ (fun i ↦ Module.Dual F (PolyGrade F i))
      (n : ℤ) (polyGradeDualBasis F n) := by simp [ex4GradedDualEquiv, ex4X_def]
/-- Pairing of homogeneous evaluation at `X^j` with `ex4GradedDualEquiv F (ex4X F i)`. -/
@[grind =] theorem ex4GradedDualEquiv_eval_monomial (F : Type*) [CommRing F] (i j : ℕ) :
    gradedDualEval F (fun k ↦ PolyGrade F k) (j : ℤ) (polyMonomial F j)
      (ex4GradedDualEquiv F (ex4X F i)) = if i = j then 1 else 0 := by
  rw [ex4GradedDualEquiv_x]; by_cases hij : i = j; · subst hij; simp
  simp [hij, gradedDualEval_lof_ne (Nat.cast_injective.ne hij)]
/-- `ex4GradedDualEquiv F` intertwines `ex4Comul F` with `gradedDualComul (polyGradedMul F)`. -/
theorem ex4GradedDualEquiv_comul (F : Type*) [Field F] (c : Ex4Space F) :
    TensorProduct.map (ex4GradedDualEquiv F).toLinearMap (ex4GradedDualEquiv F).toLinearMap
      (ex4Comul F c) = gradedDualComul (polyGradedMul F) 0 (polyGradeLow F) (polyGradeFin F)
        (ex4GradedDualEquiv F c) :=
  polyDual_intertwine_of_coeff 0 0 (by simp) Nat.cast (by simp) (PolyGrade F) (polyGradeLow F)
    (polyGradeFin F) (ex4GradedDualEquiv F).toLinearMap
    (fun n ↦ ⟨polyGradeDualBasis F n, ex4GradedDualEquiv_x F n, fun _ ↦ rfl⟩)
    (fun {p} hp ↦ ⟨polyMonomialInt F hp, by simp [polyMonomialInt],
      fun u ↦ by simpa using polyGrade_eq_coeff_smul hp u⟩)
    (ex4Comul F) (polyGradedMul F) (fun _ _ ↦ 1) (by simp) (fun n i hi _ _ _ _ mp mq hmp hmq ↦ by
      rw [polyGradedMul_val, hmp, hmq, ← pow_add, Nat.add_sub_of_le hi, one_smul]; rfl) c
/-- `ex4GradedDualEquiv F` intertwines `ex4Coderiv F` with
`gradedDualCoderiv (polyGradedDeriv F)`. -/
theorem ex4GradedDualEquiv_coderiv (F : Type*) [CommRing F] (c : Ex4Space F) :
    ex4GradedDualEquiv F (ex4Coderiv F c) =
      gradedDualCoderiv (polyGradedDeriv F) (ex4GradedDualEquiv F c) := by
  have heq : (ex4GradedDualEquiv F).toLinearMap ∘ₗ ex4Coderiv F =
      gradedDualCoderiv (polyGradedDeriv F) ∘ₗ (ex4GradedDualEquiv F).toLinearMap :=
    ex4_hom_ext fun n ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ex4Coderiv_x, map_smul,
        ex4GradedDualEquiv_x, gradedDualCoderiv_lof]
      have hcast : ∀ (m : ℤ) (hm : m = ((n + 1 : ℕ) : ℤ)) (heq' : m + (-1) = (n : ℤ)),
          DirectSum.lof F ℤ (fun k ↦ Module.Dual F (PolyGrade F k)) m
            (polyGradeDualBasis F n ∘ₗ gradedShiftMap F (A := fun k ↦ PolyGrade F k) heq' ∘ₗ
              polyGradedDeriv F m) = ((n + 1 : ℕ) : F) • DirectSum.lof F ℤ
            (fun k ↦ Module.Dual F (PolyGrade F k)) ((n + 1 : ℕ) : ℤ)
            (polyGradeDualBasis F (n + 1)) := by
        rintro _ rfl heq'; rw [← map_smul]; congr 1; ext u
        simp only [LinearMap.comp_apply, polyGradeDualBasis_apply, polyShift_val heq',
          polyGradedDeriv_val, Polynomial.coeff_derivative, LinearMap.smul_apply, smul_eq_mul,
          Nat.cast_add, Nat.cast_one, mul_comm]
      exact (hcast ((n : ℤ) - (-1)) (by omega) (sub_add_cancel (n : ℤ) (-1))).symm
  exact congr($heq c)
private lemma ex4_zero_mem_of_left_top {F : Type*} [Field F]
    {Δ : Ex4Space F →ₗ[F] Ex4Space F ⊗[F] Ex4Space F} {B : Submodule F (Ex4Space F)}
    (hB : IsSubcoalgebra Δ B) (hne : B ≠ ⊥) (d : ℕ) (κ : ℕ → ℕ → F) (hΔ : ∀ k : ℕ, Δ (ex4X F k) =
      ∑ i ∈ Finset.range (k + (d + 1)), κ k i • (ex4X F i ⊗ₜ[F] ex4X F (k + d - i)))
    (hκ : ∀ n : ℕ, κ n (n + d) ≠ 0) : ex4X F 0 ∈ B := by
  obtain ⟨f, hfB, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨n, hfn, hf_eq⟩ := ex4_eq_sum_range_max hf0
  have hmem := (isSubcoalgebra_iff Δ B).mp hB f hfB
  have hexp : Δ f = ∑ i : Fin (n + d + 1), ex4X F i.val ⊗ₜ[F] (∑ k ∈ Finset.range (n + 1),
      if i.val < k + (d + 1) then (f k * κ k i.val) • ex4X F (k + d - i.val) else 0) := by
    conv_lhs => rw [hf_eq]; simp only [map_sum, map_smul, hΔ, Finset.smul_sum, ← mul_smul,
      ← tmul_smul]
    exact sum_range_tmul_swap_left (R := F) (n + 1) (n + d + 1) (fun k ↦ k + (d + 1))
      (fun _ hk ↦ by omega) (ex4X F) (fun k i ↦ (f k * κ k i) • ex4X F (k + d - i))
  rw [hexp] at hmem
  have htop := lemma2_right_mem (linearIndependent_ex4X_fin F (n + d + 1)) hmem
    ⟨n + d, Nat.lt_succ_self (n + d)⟩; rw [Fin.val_mk, sum_range_ite_last n d
    (fun k ↦ (f k * κ k (n + d)) • ex4X F (k + d - (n + d))), Nat.sub_self] at htop
  exact (Submodule.smul_mem_iff B (mul_ne_zero hfn (hκ n))).mp htop
private lemma ex4_isSimple_of {F : Type*} [Field F]
    {Δ : Ex4Space F →ₗ[F] Ex4Space F ⊗[F] Ex4Space F}
    (h : ∀ B : Submodule F (Ex4Space F), IsSubcoalgebra Δ B → B ≠ ⊥ → B = ⊤) :
    IsSimpleCoalgebra Δ := by
  rw [isSimpleCoalgebra_iff]; refine ⟨⟨⟨0, ex4X F 0, (ex4X_ne_zero F 0).symm⟩⟩, fun B hB ↦ ?_⟩
  rw [or_iff_not_imp_left]; exact h B hB
/-- Over `[Field F] [CharZero F]`, `(Ex4Space F, ex4Comul F, ex4Coderiv F)` is a simple
differential coalgebra. -/
theorem prop4_ex4_isSimpleDiffCoalgebra (F : Type*) [Field F] [CharZero F] :
    IsSimpleDiffCoalgebra (ex4Comul F) (ex4Coderiv F) := by
  rw [isSimpleDiffCoalgebra_iff]; refine ⟨⟨⟨0, ex4X F 0, (ex4X_ne_zero F 0).symm⟩⟩, fun B hB ↦ ?_⟩
  rw [or_iff_not_imp_left]; intro hne; obtain ⟨hBsub, hBd⟩ := (isDiffSubcoalgebra_iff _ _ B).mp hB
  refine ex4_eq_top_of_step
    (ex4_zero_mem_of_left_top hBsub hne 0 (fun _ _ ↦ 1) (by simp) (fun _ ↦ one_ne_zero)) fun m hm ↦
      by have hdm := hBd (ex4X F m) hm; rw [ex4Coderiv_x] at hdm; exact
        (Submodule.smul_mem_iff B (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))).mp hdm
private lemma not_finite_of_eq_top {F : Type*} [Field F] {B : Submodule F (Ex4Space F)}
    (hfin : Module.Finite F B) (htop : B = ⊤) : False := by
  rw [htop] at hfin; exact ex4Space_not_moduleFinite F (Module.Finite.equiv Submodule.topEquiv)
/-- Over `[Field F] [CharZero F]`, `(Ex4Space F, ex4Comul F, ex4Coderiv F)` is not locally
finite as a differential coalgebra. -/
theorem ex4_not_isLocallyFiniteDiff (F : Type*) [Field F] [CharZero F] :
    ¬ IsLocallyFiniteDiff (ex4Comul F) (ex4Coderiv F) := fun hlf ↦
  not_finite_of_eq_top ((isLocallyFiniteDiff_iff _ _).mp hlf {ex4X F 0} (Set.finite_singleton _))
    ((((isSimpleDiffCoalgebra_iff _ _).mp (prop4_ex4_isSimpleDiffCoalgebra F)).2 _
      (isDiffSubcoalgebra_diffSubcoalgebraGenerated _ _ _)).resolve_left fun hb ↦ ex4X_ne_zero F 0
        (by simpa [hb] using
          subset_diffSubcoalgebraGenerated (ex4Comul F) (ex4Coderiv F) {ex4X F 0} rfl))
end GradedDualAndProp4

/-! ### 3. Novikov–Witt algebra `L_1`, Example 5, and Theorem 3 -/

section NovikovWittAndTheorem3
/-- The Novikov–Witt algebra `L_1 = (R[X], ∘)` with Gel'fand–Dorfman product `f ∘ g = f * ∂(g)`. -/
abbrev NovikovWittAlgebra (R : Type*) [CommRing R] :=
  GelfandDorfman (Polynomial.derivative' (R := R)) 0
/-- Product `X^i ∘ X^{j+1} = (j + 1) X^{i+j}` in `NovikovWittAlgebra R`. -/
theorem novikovWitt_mul_X_pow_succ (R : Type*) [CommRing R] (i j : ℕ) :
    GelfandDorfman.ofGelfandDorfman (D := Polynomial.derivative' (R := R)) (c := 0)
      (Polynomial.X ^ i) * GelfandDorfman.ofGelfandDorfman (Polynomial.X ^ (j + 1)) =
      ((j + 1 : ℕ) : R) • GelfandDorfman.ofGelfandDorfman (Polynomial.X ^ (i + j)) := by
  rw [Nat.cast_smul_eq_nsmul]; apply GelfandDorfman.toGelfandDorfman.injective
  simp only [GelfandDorfman.toGelfandDorfman_mul, map_nsmul,
    GelfandDorfman.toGelfandDorfman_ofGelfandDorfman, Polynomial.derivative'_apply,
    Polynomial.derivative_X_pow_succ, zero_mul, add_zero, Polynomial.C_add, Polynomial.C_1,
    Polynomial.C_eq_natCast, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; rw [pow_add]; ring
@[simp, grind =] theorem novikovWitt_mul_one (R : Type*) [CommRing R] (p : Polynomial R) :
    GelfandDorfman.ofGelfandDorfman (D := Polynomial.derivative' (R := R)) (c := 0) p *
      GelfandDorfman.ofGelfandDorfman 1 = 0 := GelfandDorfman.toGelfandDorfman.injective (by simp)
/-- Product `X^i ∘ X^{n+1-i} = (n + 1 - i) X^n` in `NovikovWittAlgebra R` for `i ≤ n + 1`. -/
theorem novikovWitt_mul_X_pow_of_add_eq_succ (R : Type*) [CommRing R] {n i : ℕ} (hi : i ≤ n + 1) :
    GelfandDorfman.ofGelfandDorfman (D := Polynomial.derivative' (R := R)) (c := 0)
      (Polynomial.X ^ i) * GelfandDorfman.ofGelfandDorfman (Polynomial.X ^ (n + 1 - i)) =
      ((n + 1 - i : ℕ) : R) • GelfandDorfman.ofGelfandDorfman (Polynomial.X ^ n) := by
  by_cases htop : i = n + 1; · subst htop; simp
  rw [show n + 1 - i = (n - i) + 1 by omega, novikovWitt_mul_X_pow_succ,
    Nat.add_sub_of_le (by omega)]
/-- Novikov comultiplication `Δ_N = (id ⊗ d) ∘ Δ` on `Ex4Space R`. -/
noncomputable def ex5Comul (R : Type*) [CommRing R] : Ex4Space R →ₗ[R] Ex4Space R ⊗[R] Ex4Space R :=
  novikovComul (ex4Comul R) (ex4Coderiv R)
theorem ex5Comul_def (R : Type*) [CommRing R] :
    ex5Comul R = novikovComul (ex4Comul R) (ex4Coderiv R) := by rfl
@[simp, grind =] theorem ex5Comul_x (R : Type*) [CommRing R] (n : ℕ) : ex5Comul R (ex4X R n) =
    ∑ i ∈ Finset.range (n + 1), ((n - i + 1 : ℕ) : R) • (ex4X R i ⊗ₜ[R] ex4X R (n - i + 1)) := by
  rw [ex5Comul_def, novikovComul_apply, ex4Comul_x, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.lTensor_tmul, ex4Coderiv_x, tmul_smul]
/-- `(Ex4Space R, ex5Comul R)` is a Novikov coalgebra. -/
theorem ex5_isNovikovCoalgebra (R : Type*) [CommRing R] : IsNovikovCoalgebra (ex5Comul R) := by
  obtain ⟨ha, hc, hd⟩ := ex4_diffCoalgebra R; exact (prop2_novikovCoalgebra ha hc hd).1
/-- Shifted Witt `ℤ`-grading `WittGrade F p = PolyGrade F (p + 1)` (`p ≥ -1`). -/
noncomputable abbrev WittGrade (F : Type*) [CommRing F] (p : ℤ) : Submodule F (Polynomial F) :=
  PolyGrade F (p + 1)
/-- Homogeneous components `WittGrade F p` with `p < -1` are subsingletons. -/
theorem wittGradeLow (F : Type*) [CommRing F] : ∀ p < (-1 : ℤ), Subsingleton (WittGrade F p) :=
  fun p hp ↦ polyGradeLow F (p + 1) (by omega)
/-- Homogeneous components `WittGrade F p` with `p ≥ -1` are finite over `F`. -/
theorem wittGradeFin (F : Type*) [CommRing F] : ∀ p ≥ (-1 : ℤ), Module.Finite F (WittGrade F p) :=
  fun p hp ↦ polyGradeFin F (p + 1) (by omega)
private noncomputable def novikovWittBilin (F : Type*) [CommRing F] :
    Polynomial F →ₗ[F] Polynomial F →ₗ[F] Polynomial F :=
  LinearMap.compl₂ (LinearMap.mul F (Polynomial F)) Polynomial.derivative
/-- Homogeneous degree-`0` Novikov–Witt product `(f, g) ↦ f * ∂(g)` on `WittGrade F`. -/
noncomputable def novikovWittGradedMul (F : Type*) [CommRing F] (p q : ℤ) :
    WittGrade F p →ₗ[F] WittGrade F q →ₗ[F] WittGrade F (p + q) :=
  submoduleBilinear (WittGrade F p) (WittGrade F q) (WittGrade F (p + q)) (novikovWittBilin F)
    fun x hx y hy ↦ by
      have hm := (polyGradedMul F (p + 1) (q + 1 + (-1)) ⟨x, hx⟩
        (polyGradedDeriv F (q + 1) ⟨y, hy⟩)).2
      simpa only [polyGradedMul_val, polyGradedDeriv_val, novikovWittBilin, LinearMap.compl₂_apply,
        LinearMap.mul_apply', show (p + 1) + (q + 1 + (-1)) = p + q + 1 by omega] using hm
@[simp, grind =] theorem novikovWittGradedMul_val (F : Type*) [CommRing F] (p q : ℤ)
    (u : WittGrade F p) (v : WittGrade F q) :
    (novikovWittGradedMul F p q u v).1 = u.1 * Polynomial.derivative v.1 := by rfl
private lemma lof_dualMap_shift {F : Type*} [CommSemiring F] {A : ℤ → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module F (A i)] (s : ℤ → ℤ) {p q : ℤ} (hpq : p = q)
    (hs : s p = s q) (φ : Module.Dual F (A (s q))) :
    DirectSum.lof F ℤ (fun d ↦ Module.Dual F (A (s d))) p ((gradedShiftMap F hs).dualMap φ) =
      DirectSum.lof F ℤ (fun d ↦ Module.Dual F (A (s d))) q φ := by
  cases hpq; rw [Subsingleton.elim hs rfl]; congr 1; ext x
  exact congrArg φ (gradedShiftMap_rfl F x)
/-- Shifted graded-dual equivalence `Ex4Space F ≃ₗ[F] GradedDualSpace F (WittGrade F)`. -/
noncomputable def wittGradedDualEquiv (F : Type*) [CommRing F] :
    Ex4Space F ≃ₗ[F] GradedDualSpace F (fun p ↦ WittGrade F p) :=
  (ex4GradedDualEquiv F).trans (LinearEquiv.ofLinearMap
    (DirectSum.toModule F ℤ _ fun i ↦ DirectSum.lof F ℤ (fun p ↦ Module.Dual F (WittGrade F p))
      (i - 1) ∘ₗ (gradedShiftMap F (A := fun k ↦ PolyGrade F k) (sub_add_cancel i 1)).dualMap)
    (DirectSum.toModule F ℤ _ fun p ↦ DirectSum.lof F ℤ (fun i ↦ Module.Dual F (PolyGrade F i))
      (p + 1))
    (DirectSum.linearMap_ext F fun p ↦ LinearMap.ext fun φ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof]
      exact lof_dualMap_shift (A := fun k ↦ PolyGrade F k) (· + 1) (add_sub_cancel_right p 1)
        (sub_add_cancel (p + 1) 1) φ)
    (DirectSum.linearMap_ext F fun i ↦ LinearMap.ext fun φ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof]
      exact lof_dualMap_shift (A := fun k ↦ PolyGrade F k) id (sub_add_cancel i 1)
        (sub_add_cancel i 1) φ) :
    GradedDualSpace F (fun i ↦ PolyGrade F i) ≃ₗ[F] GradedDualSpace F (fun p ↦ WittGrade F p))
@[simp, grind =] theorem wittGradedDualEquiv_x (F : Type*) [CommRing F] (n : ℕ) :
    wittGradedDualEquiv F (ex4X F n) = DirectSum.lof F ℤ (fun p ↦ Module.Dual F (WittGrade F p))
      ((n : ℤ) - 1) ((gradedShiftMap F (A := fun k ↦ PolyGrade F k)
        (sub_add_cancel (n : ℤ) 1)).dualMap (polyGradeDualBasis F n)) := by
  simp only [wittGradedDualEquiv, LinearEquiv.trans_apply, ex4GradedDualEquiv_x]
  change (DirectSum.toModule F ℤ _ _) _ = _; rw [DirectSum.toModule_lof]; rfl
private lemma wittGradedDualEquiv_intertwine {F : Type*} [Field F]
    (Δ : Ex4Space F →ₗ[F] Ex4Space F ⊗[F] Ex4Space F) (hmul : ∀ p q : ℤ, WittGrade F p →ₗ[F]
      WittGrade F q →ₗ[F] WittGrade F (p + q)) (κ : ℕ → ℕ → F) (hΔ : ∀ n : ℕ, Δ (ex4X F n) =
      ∑ i ∈ Finset.range (n + 2), κ n i • (ex4X F i ⊗ₜ[F] ex4X F (n + 1 - i)))
    (hm : ∀ (n i : ℕ), i ≤ n + 1 → ∀ (p q : ℤ) (mp : WittGrade F p) (mq : WittGrade F q),
      mp.1 = Polynomial.X ^ i → mq.1 = Polynomial.X ^ (n + 1 - i) →
      (hmul p q mp mq).1 = κ n i • Polynomial.X ^ n) (c : Ex4Space F) :
    TensorProduct.map (wittGradedDualEquiv F).toLinearMap (wittGradedDualEquiv F).toLinearMap
      (Δ c) = gradedDualComul hmul (-1) (wittGradeLow F) (wittGradeFin F)
        (wittGradedDualEquiv F c) :=
  polyDual_intertwine_of_coeff 1 (-1) (by simp) (fun n ↦ (n : ℤ) - 1) (by simp) (WittGrade F)
    (wittGradeLow F) (wittGradeFin F) (wittGradedDualEquiv F).toLinearMap
    (fun n ↦ ⟨_, wittGradedDualEquiv_x F n, fun w ↦ by simp [polyShift_val]⟩)
    (fun {p} hp ↦ ⟨polyMonomialInt F (by omega), rfl, fun u ↦ polyGrade_eq_coeff_smul _ u⟩)
    Δ hmul κ hΔ (fun n i hi p q _ _ mp mq hmp hmq ↦ hm n i hi p q mp mq hmp hmq) c
/-- `ex4GradedDualEquiv F` intertwines `ex5Comul F` with `novikovComul` on `PolyGrade F`. -/
theorem ex4GradedDualEquiv_ex5Comul (F : Type*) [Field F] (c : Ex4Space F) :
    TensorProduct.map (ex4GradedDualEquiv F).toLinearMap (ex4GradedDualEquiv F).toLinearMap
      (ex5Comul F c) = novikovComul (gradedDualComul (polyGradedMul F) 0 (polyGradeLow F)
        (polyGradeFin F)) (gradedDualCoderiv (polyGradedDeriv F)) (ex4GradedDualEquiv F c) := by
  rw [ex5Comul_def, novikovComul_apply, novikovComul_apply, ← ex4GradedDualEquiv_comul]
  have hmap : TensorProduct.map (ex4GradedDualEquiv F).toLinearMap
        (ex4GradedDualEquiv F).toLinearMap ∘ₗ (ex4Coderiv F).lTensor (Ex4Space F) =
      (gradedDualCoderiv (polyGradedDeriv F)).lTensor _ ∘ₗ
        TensorProduct.map (ex4GradedDualEquiv F).toLinearMap (ex4GradedDualEquiv F).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ by simp [ex4GradedDualEquiv_coderiv]
  exact congr($hmap (ex4Comul F c))
/-- `wittGradedDualEquiv F` intertwines `ex5Comul F` with `gradedDualComul` on `WittGrade F`. -/
theorem wittGradedDualEquiv_ex5Comul (F : Type*) [Field F] (c : Ex4Space F) :
    TensorProduct.map (wittGradedDualEquiv F).toLinearMap (wittGradedDualEquiv F).toLinearMap
      (ex5Comul F c) = gradedDualComul (novikovWittGradedMul F) (-1) (wittGradeLow F)
        (wittGradeFin F) (wittGradedDualEquiv F c) := by
  refine wittGradedDualEquiv_intertwine (ex5Comul F) (novikovWittGradedMul F)
    (fun n i ↦ ((n + 1 - i : ℕ) : F)) (fun n ↦ (ex5Comul_x F n).trans
      (sum_range_succ_right_shift n fun a b ↦ ex4X F a ⊗ₜ[F] ex4X F b))
    (fun n i hi _ _ mp mq hmp hmq ↦ ?_) c
  have hgd := congrArg GelfandDorfman.toGelfandDorfman (novikovWitt_mul_X_pow_of_add_eq_succ F hi)
  simp only [GelfandDorfman.toGelfandDorfman_mul, Polynomial.derivative'_apply, zero_mul, add_zero,
    map_smul, GelfandDorfman.toGelfandDorfman_ofGelfandDorfman] at hgd
  simpa only [novikovWittGradedMul_val, hmp, hmq] using hgd
private lemma ex4_step_right_zero {F : Type*} [Field F] [CharZero F]
    {Δ : Ex4Space F →ₗ[F] Ex4Space F ⊗[F] Ex4Space F} {B : Submodule F (Ex4Space F)}
    (hB : IsSubcoalgebra Δ B) (M m : ℕ) (κ : ℕ → F) (hκ0 : κ 0 = ((m + 1 : ℕ) : F))
    (hΔm : Δ (ex4X F m) = ∑ i ∈ Finset.range (M + 1), κ i • (ex4X F i ⊗ₜ[F] ex4X F (m + 1 - i)))
    (hmB : ex4X F m ∈ B) : ex4X F (m + 1) ∈ B := by
  have hm := (isSubcoalgebra_iff Δ B).mp hB (ex4X F m) hmB
  have hm_eq : Δ (ex4X F m) = ∑ i : Fin (M + 1),
      ex4X F i.val ⊗ₜ[F] (κ i.val • ex4X F (m + 1 - i.val)) := by
    rw [hΔm, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ (tmul_smul _ _ _).symm
  rw [hm_eq] at hm
  have h0 := lemma2_right_mem (linearIndependent_ex4X_fin F (M + 1)) hm ⟨0, Nat.zero_lt_succ M⟩
  rw [Fin.val_mk, Nat.sub_zero, hκ0] at h0
  exact (Submodule.smul_mem_iff B (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))).mp h0
/-- Over `[Field F] [CharZero F]`, `(Ex4Space F, ex5Comul F)` is a simple coalgebra. -/
theorem thm3_ex5_isSimpleCoalgebra (F : Type*) [Field F] [CharZero F] :
    IsSimpleCoalgebra (ex5Comul F) := ex4_isSimple_of fun B hB hne ↦ by
  obtain ⟨f, hfB, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨n, hfn, hf_eq⟩ := ex4_eq_sum_range_max hf0
  have hrefl : ∀ k : ℕ, ex5Comul F (ex4X F k) = ∑ j ∈ Finset.range (k + 1),
      ((j + 1 : ℕ) : F) • (ex4X F (k - j) ⊗ₜ[F] ex4X F (j + 1)) := fun k ↦ by
    rw [ex5Comul_x, ← Finset.sum_range_reflect
      (fun i ↦ ((k - i + 1 : ℕ) : F) • (ex4X F i ⊗ₜ[F] ex4X F (k - i + 1))) (k + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; have _ := Finset.mem_range.mp hj
    rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) + 1 = j + 1 by omega]
  have hmem := (isSubcoalgebra_iff (ex5Comul F) B).mp hB f hfB
  have hexp : ex5Comul F f = ∑ j : Fin (n + 1), (∑ k ∈ Finset.range (n + 1),
      if j.val < k + 1 then (f k * ((j.val + 1 : ℕ) : F)) • ex4X F (k - j.val) else 0) ⊗ₜ[F]
      ex4X F (j.val + 1) := by
    conv_lhs => rw [hf_eq]; simp only [map_sum, map_smul, hrefl, Finset.smul_sum, ← mul_smul]
    exact sum_range_tmul_swap_right (R := F) (n + 1) (n + 1) (fun k ↦ k + 1) (fun _ hk ↦ hk)
      (fun k j ↦ (f k * ((j + 1 : ℕ) : F)) • ex4X F (k - j)) (fun j ↦ ex4X F (j + 1))
  rw [hexp] at hmem
  have htop := lemma2_left_mem (linearIndependent_ex4X_succ_fin F (n + 1)) hmem
    ⟨n, Nat.lt_succ_self n⟩; rw [Fin.val_mk, sum_range_ite_last_zero n
    (fun k ↦ (f k * ((n + 1 : ℕ) : F)) • ex4X F (k - n)), Nat.sub_self] at htop
  refine ex4_eq_top_of_step ((Submodule.smul_mem_iff B
      (mul_ne_zero hfn (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))).mp htop)
    fun m hm ↦ ex4_step_right_zero hB m m (fun i ↦ ((m - i + 1 : ℕ) : F)) (by simp) ?_ hm
  rw [ex5Comul_x]; exact Finset.sum_congr rfl fun i hi ↦ by
    have _ := Finset.mem_range.mp hi; rw [show m + 1 - i = m - i + 1 by omega]
/-- Over `[Field F] [CharZero F]`, `(Ex4Space F, ex5Comul F)` is a simple Novikov coalgebra. -/
theorem thm3_ex5_simpleNovikovCoalgebra (F : Type*) [Field F] [CharZero F] :
    IsNovikovCoalgebra (ex5Comul F) ∧ IsSimpleCoalgebra (ex5Comul F) :=
  ⟨ex5_isNovikovCoalgebra F, thm3_ex5_isSimpleCoalgebra F⟩
private lemma not_isLocallyFinite_of_simple_infinite {F : Type*} [Field F]
    {Δ : Ex4Space F →ₗ[F] Ex4Space F ⊗[F] Ex4Space F} (hS : IsSimpleCoalgebra Δ) :
    ¬ IsLocallyFinite Δ := fun hlf ↦
  not_finite_of_eq_top ((isLocallyFinite_iff Δ).mp hlf {ex4X F 0} (Set.finite_singleton _))
    ((((isSimpleCoalgebra_iff Δ).mp hS).2 _ (isSubcoalgebra_subcoalgebraGenerated Δ _)).resolve_left
      fun hb ↦ ex4X_ne_zero F 0 (by simpa [hb] using subset_subcoalgebraGenerated Δ {ex4X F 0} rfl))
/-- Over `[Field F] [CharZero F]`, `(Ex4Space F, ex5Comul F)` is not locally finite. -/
theorem ex5_not_isLocallyFinite (F : Type*) [Field F] [CharZero F] :
    ¬ IsLocallyFinite (ex5Comul F) :=
  not_isLocallyFinite_of_simple_infinite (thm3_ex5_isSimpleCoalgebra F)
end NovikovWittAndTheorem3

/-! ### 4. Witt algebra `W_1`, Example 6, and Theorem 4 -/

section WittAndTheorem4
/-- Bracket `[X^i, X^{n+1-i}] = (n + 1 - 2i) X^n` in `NovikovWittAlgebra R` for `i ≤ n + 1`. -/
theorem witt_lie_X_pow_of_add_eq_succ (R : Type*) [CommRing R] {n i : ℕ} (hi : i ≤ n + 1) :
    ⁅GelfandDorfman.ofGelfandDorfman (D := Polynomial.derivative' (R := R)) (c := 0)
      (Polynomial.X ^ i), GelfandDorfman.ofGelfandDorfman
      (D := Polynomial.derivative' (R := R)) (c := 0) (Polynomial.X ^ (n + 1 - i))⁆ =
      (((n + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : R) •
        GelfandDorfman.ofGelfandDorfman (Polynomial.X ^ n) := by
  let u : NovikovWittAlgebra R := GelfandDorfman.ofGelfandDorfman (Polynomial.X ^ i)
  let v : NovikovWittAlgebra R := GelfandDorfman.ofGelfandDorfman (Polynomial.X ^ (n + 1 - i))
  change u * v - v * u = _
  have hvu : v * u = (i : R) • GelfandDorfman.ofGelfandDorfman (Polynomial.X ^ n) := by
    simpa only [u, v, Nat.sub_sub_self hi] using
      novikovWitt_mul_X_pow_of_add_eq_succ R (n := n) (i := n + 1 - i) (Nat.sub_le _ _)
  rw [novikovWitt_mul_X_pow_of_add_eq_succ R hi, hvu, ← sub_smul, nat_sub_cast_eq_int_two_mul R hi]
/-- Lie comultiplication `Δ_L = Δ_N^{(-)} = (1 - τ) ∘ Δ_N` on `Ex4Space R`. -/
noncomputable def ex6Comul (R : Type*) [CommRing R] : Ex4Space R →ₗ[R] Ex4Space R ⊗[R] Ex4Space R :=
  lieComul (ex4Comul R) (ex4Coderiv R)
theorem ex6Comul_def (R : Type*) [CommRing R] :
    ex6Comul R = lieComul (ex4Comul R) (ex4Coderiv R) := by rfl
/-- Uncollected expansion of `ex6Comul R (ex4X R n)`. -/
theorem ex6Comul_x_uncollected (R : Type*) [CommRing R] (n : ℕ) : ex6Comul R (ex4X R n) =
    ∑ i ∈ Finset.range (n + 1), (((n - i + 1 : ℕ) : R) • (ex4X R i ⊗ₜ[R] ex4X R (n - i + 1)) -
      ((i + 1 : ℕ) : R) • (ex4X R (i + 1) ⊗ₜ[R] ex4X R (n - i))) := by
  rw [ex6Comul_def, lieComul_def, commutatorComul_apply, ← ex5Comul_def, ex5Comul_x, map_sum,
    tensor_sum_sub]; congr 1; conv_rhs => rw [← Finset.sum_range_reflect
    (fun j ↦ ((j + 1 : ℕ) : R) • (ex4X R (j + 1) ⊗ₜ[R] ex4X R (n - j))) (n + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; have _ := Finset.mem_range.mp hi
  rw [map_smul, TensorProduct.comm_tmul, show n + 1 - 1 - i = n - i by omega,
    show n - (n - i) = i by omega]
@[simp, grind =] theorem ex6Comul_x (R : Type*) [CommRing R] (n : ℕ) : ex6Comul R (ex4X R n) =
    ∑ i ∈ Finset.range (n + 2),
      (((n + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : R) • (ex4X R i ⊗ₜ[R] ex4X R (n + 1 - i)) := by
  rw [ex6Comul_x_uncollected, tensor_sum_sub,
    sum_range_succ_right_shift n (fun a b ↦ ex4X R a ⊗ₜ[R] ex4X R b),
    sum_range_succ_left_shift n (fun a b ↦ ex4X R a ⊗ₜ[R] ex4X R b), ← tensor_sum_sub]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [tensor_sub_smul, nat_sub_cast_eq_int_two_mul R (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
/-- `(Ex4Space R, ex6Comul R)` is a Lie coalgebra. -/
theorem ex6_isLieCoalgebra (R : Type*) [CommRing R] : IsLieCoalgebra (ex6Comul R) := by
  obtain ⟨ha, hc, hd⟩ := ex4_diffCoalgebra R; exact (prop2_lieCoalgebra ha hc hd).1
/-- Homogeneous Witt commutator Lie bracket `(f, g) ↦ f ∂(g) - g ∂(f)` on `WittGrade F`. -/
noncomputable def wittGradedLie (F : Type*) [CommRing F] (p q : ℤ) :
    WittGrade F p →ₗ[F] WittGrade F q →ₗ[F] WittGrade F (p + q) :=
  submoduleBilinear (WittGrade F p) (WittGrade F q) (WittGrade F (p + q))
    (novikovWittBilin F - (novikovWittBilin F).flip) fun x hx y hy ↦ by
      refine Submodule.sub_mem _ (novikovWittGradedMul F p q ⟨x, hx⟩ ⟨y, hy⟩).2 ?_
      rw [add_comm p q]; exact (novikovWittGradedMul F q p ⟨y, hy⟩ ⟨x, hx⟩).2
@[simp, grind =] theorem wittGradedLie_val (F : Type*) [CommRing F] (p q : ℤ)
    (u : WittGrade F p) (v : WittGrade F q) : (wittGradedLie F p q u v).1 =
      u.1 * Polynomial.derivative v.1 - v.1 * Polynomial.derivative u.1 := by rfl
private lemma rho2_tensorMap_apply {F M N : Type*} [CommSemiring F] [AddCommMonoid M]
    [Module F M] [AddCommMonoid N] [Module F N] (α β : Module.Dual F N) (e : M →ₗ[F] N)
    (t : M ⊗[F] M) : rho2 F N (α ⊗ₜ[F] β) (TensorProduct.map e e t) =
      rho2 F M (e.dualMap α ⊗ₜ[F] e.dualMap β) t := by
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => simp [rho2_tmul]
  | add _ _ h₁ h₂ => simp [h₁, h₂]
private lemma linearMap_commutatorComul {F C : Type*} [CommRing F] [AddCommGroup C] [Module F C]
    (Δ : C →ₗ[F] C ⊗[F] C) (φ ψ : (C ⊗[F] C) →ₗ[F] F)
    (hφψ : ∀ u v : C, φ (v ⊗ₜ[F] u) = ψ (u ⊗ₜ[F] v)) (x : C) :
    φ (commutatorComul Δ x) = φ (Δ x) - ψ (Δ x) := by
  rw [commutatorComul_apply, map_sub]; congr 1; generalize Δ x = t
  induction t using TensorProduct.inductionOn with
  | tmul u v => exact hφψ u v
  | add _ _ h₁ h₂ => simp [h₁, h₂]
private lemma rho2_commutatorComul_gradedDual {F : Type*} [CommRing F] {A : ℤ → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module F (A i)]
    (Δ : GradedDualSpace F A →ₗ[F] GradedDualSpace F A ⊗[F] GradedDualSpace F A)
    (α β : Module.Dual F (GradedDualSpace F A)) (x : GradedDualSpace F A) :
    rho2 F (GradedDualSpace F A) (α ⊗ₜ[F] β) (commutatorComul Δ x) =
      rho2 F (GradedDualSpace F A) (α ⊗ₜ[F] β) (Δ x) -
        rho2 F (GradedDualSpace F A) (β ⊗ₜ[F] α) (Δ x) :=
  linearMap_commutatorComul Δ (rho2 F (GradedDualSpace F A) (α ⊗ₜ[F] β))
    (rho2 F (GradedDualSpace F A) (β ⊗ₜ[F] α)) (fun _ _ ↦ by simp [rho2_tmul, mul_comm]) x
/-- `ex4GradedDualEquiv F` intertwines `ex6Comul F` with `lieComul` on `PolyGrade F`. -/
theorem ex4GradedDualEquiv_ex6Comul (F : Type*) [Field F] (c : Ex4Space F) :
    TensorProduct.map (ex4GradedDualEquiv F).toLinearMap (ex4GradedDualEquiv F).toLinearMap
      (ex6Comul F c) = lieComul (gradedDualComul (polyGradedMul F) 0 (polyGradeLow F)
        (polyGradeFin F)) (gradedDualCoderiv (polyGradedDeriv F)) (ex4GradedDualEquiv F c) := by
  apply gradedDual_tensor2_eq_of_forall_eval 0 (polyGradeLow F) (polyGradeFin F); intro i j u v
  let α := gradedDualEval F (fun k ↦ PolyGrade F k) i u
  let β := gradedDualEval F (fun k ↦ PolyGrade F k) j v
  change rho2 F _ (α ⊗ₜ[F] β) (TensorProduct.map (ex4GradedDualEquiv F).toLinearMap _ _) =
    rho2 F _ (α ⊗ₜ[F] β) (lieComul _ _ _)
  rw [rho2_tensorMap_apply, ex6Comul_def, lieComul_def, lieComul_def, ← ex5Comul_def,
    rho2_commutatorComul_gradedDual (A := fun k ↦ PolyGrade F k), rho2_def, ← dualMul_apply,
    dualMul_commutatorComul, LinearMap.sub_apply, dualMul_apply, dualMul_apply, ← rho2_def,
    ← rho2_tensorMap_apply, ← rho2_tensorMap_apply, ex4GradedDualEquiv_ex5Comul]
/-- `wittGradedDualEquiv F` intertwines `ex6Comul F` with `gradedDualComul` on `WittGrade F`. -/
theorem wittGradedDualEquiv_ex6Comul (F : Type*) [Field F] (c : Ex4Space F) :
    TensorProduct.map (wittGradedDualEquiv F).toLinearMap (wittGradedDualEquiv F).toLinearMap
      (ex6Comul F c) = gradedDualComul (wittGradedLie F) (-1) (wittGradeLow F) (wittGradeFin F)
        (wittGradedDualEquiv F c) := by
  refine wittGradedDualEquiv_intertwine (ex6Comul F) (wittGradedLie F)
    (fun n i ↦ (((n + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : F)) (ex6Comul_x F)
    (fun n i hi _ _ mp mq hmp hmq ↦ ?_) c
  have hgd := congrArg GelfandDorfman.toGelfandDorfman (witt_lie_X_pow_of_add_eq_succ F hi)
  simp only [GelfandDorfman.toGelfandDorfman_lie, Polynomial.derivative'_apply, map_smul,
    GelfandDorfman.toGelfandDorfman_ofGelfandDorfman] at hgd
  simpa only [wittGradedLie_val, hmp, hmq] using hgd
/-- Over `[Field F] [CharZero F]`, `(Ex4Space F, ex6Comul F)` is a simple coalgebra. -/
theorem thm4_ex6_isSimpleCoalgebra (F : Type*) [Field F] [CharZero F] :
    IsSimpleCoalgebra (ex6Comul F) := ex4_isSimple_of fun B hB hne ↦ by
  refine ex4_eq_top_of_step (ex4_zero_mem_of_left_top hB hne 1
      (fun k i ↦ (((k + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : F)) (ex6Comul_x F) fun n ↦ ?_)
    fun m hm ↦ ex4_step_right_zero hB (m + 1) m
      (fun i ↦ (((m + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : F)) (by push_cast; ring) (ex6Comul_x F m) hm
  rw [show (((n + 1 : ℤ) - 2 * (((n + 1 : ℕ) : ℤ)) : ℤ) : F) = -((n + 1 : ℕ) : F) by
    push_cast; ring]; exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
/-- Over `[Field F] [CharZero F]`, `(Ex4Space F, ex6Comul F)` is a simple Lie coalgebra. -/
theorem thm4_ex6_simpleLieCoalgebra (F : Type*) [Field F] [CharZero F] :
    IsLieCoalgebra (ex6Comul F) ∧ IsSimpleCoalgebra (ex6Comul F) :=
  ⟨ex6_isLieCoalgebra F, thm4_ex6_isSimpleCoalgebra F⟩
/-- Over `[Field F] [CharZero F]`, `(Ex4Space F, ex6Comul F)` is not locally finite. -/
theorem ex6_not_isLocallyFinite (F : Type*) [Field F] [CharZero F] :
    ¬ IsLocallyFinite (ex6Comul F) :=
  not_isLocallyFinite_of_simple_infinite (thm4_ex6_isSimpleCoalgebra F)
end WittAndTheorem4
end Papers.arxiv_2111_13765

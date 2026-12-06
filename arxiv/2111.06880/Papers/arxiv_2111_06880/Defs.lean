module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Muller, Elina Robeva, Konstantin
   Usevich, "Robust Eigenvectors of Symmetric Tensors", arXiv:2111.06880 (v3),
   https://arxiv.org/abs/2111.06880, DOI: https://doi.org/10.1137/21M1462052. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Symmetric Tensor Decompositions, Contractions, and Tensor Eigenpairs

Foundational tensor algebra, polarization, contraction calculus, and eigenpair API for Section 2
(*Background*) of Tommi Muller, Elina Robeva, and Konstantin Usevich, *Robust Eigenvectors of
Symmetric Tensors*, `arXiv:2111.06880v3`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_06880.symmRankOne`: symmetric rank-one tensor power $\mathbf{v}^{\otimes d}$,
  symmetry, scaling, homogeneous form, vector contraction, and matrix contraction formulas.
* `Papers.arxiv_2111_06880.symmDecompTensor`, `Papers.arxiv_2111_06880.IsSymmetricDecomp`,
  `Papers.arxiv_2111_06880.symmRank`,
  `Papers.arxiv_2111_06880.exists_isSymmetricDecomp_of_isSymmetric`: unit-norm symmetric
  decompositions over `RCLike` fields, symmetric rank, and polarization existence for $d \ge 1$.
* `Papers.arxiv_2111_06880.modeFreeVecContract`,
  `Papers.arxiv_2111_06880.modeFreeVecContract_eq_vecContract_of_isSymmetric`: mode-$m_0$
  contraction and mode-invariance for symmetric tensors.
* `Papers.arxiv_2111_06880.euclidVecContract`,
  `Papers.arxiv_2111_06880.euclidVecContractFDeriv`,
  `Papers.arxiv_2111_06880.hasFDerivAt_euclidVecContract_of_isSymmetric`: Euclidean contractions,
  Fréchet derivative, and symmetric-decomposition contraction formulas.
* `Papers.arxiv_2111_06880.IsEigenpair`, `Papers.arxiv_2111_06880.IsEigenvector`,
  `Papers.arxiv_2111_06880.IsEuclidEigenpair`, `Papers.arxiv_2111_06880.IsEuclidEigenvector`:
  tensor eigenpairs, Z-eigenpair equivalence on the unit sphere, and eigenvalue uniqueness.

## Source correspondence

* `main_revision1.tex`, Section 2:
  - Definition 2.1 and Eq. (2.1) (`main_revision1.tex:196–210`) -> `symmRankOne`,
    `symmDecompTensor`, `IsSymmetricDecomp`, `symmRank`, `exists_isSymmetricDecomp_of_isSymmetric`,
    `exists_symmRank_isSymmetricDecomp_of_isSymmetric`, `symmRank_eq_zero_iff_of_isSymmetric`
  - Mode-free contraction and eigenvectors (`main_revision1.tex:213–220`) -> `modeFreeVecContract`,
    `modeFreeVecContract_eq_vecContract_of_isSymmetric`, `IsEigenpair`, `IsEigenvector`,
    `IsEuclidEigenpair`, `IsEuclidEigenvector`, `isEuclidEigenpair_iff_isZEigenpair_of_norm_eq_one`
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2111_06880

open CubicTensor Matrix

/-! ### Private combinatorial and linearity helpers -/

private def permIdxEquiv {d n : ℕ} (π : Equiv.Perm (Fin d)) :
    (Fin d → Fin n) ≃ (Fin d → Fin n) :=
  ⟨(· ∘ π), (· ∘ π.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
private lemma swap_mem_erase {d : ℕ} {s : Finset (Fin d)} {a b l : Fin d}
    (hb : b ∈ s) (hl : l ∈ s.erase b) : Equiv.swap a b l ∈ s.erase a := by
  rcases Finset.mem_erase.mp hl with ⟨hlb, hls⟩
  refine Finset.mem_erase.mpr ⟨fun e ↦ hlb ((Equiv.swap a b).injective
    (e.trans (Equiv.swap_apply_right a b).symm)), ?_⟩
  by_cases hla : l = a
  · subst hla; simpa using hb
  · rw [Equiv.swap_apply_of_ne_of_ne hla hlb]; exact hls
private lemma prod_erase_swap {d : ℕ} {R : Type*} [CommMonoid R]
    (s : Finset (Fin d)) (a b : Fin d) (ha : a ∈ s) (hb : b ∈ s) (f : Fin d → R) :
    ∏ l ∈ s.erase b, f (Equiv.swap a b l) = ∏ l ∈ s.erase a, f l :=
  Finset.prod_bij (fun l _ ↦ Equiv.swap a b l) (fun _ hl ↦ swap_mem_erase hb hl)
    (fun _ _ _ _ h ↦ (Equiv.swap a b).injective h)
    (fun l hl ↦ ⟨Equiv.swap a b l,
      by simpa [Equiv.swap_comm] using swap_mem_erase (a := b) (b := a) ha hl,
      Equiv.swap_apply_self a b l⟩) (fun _ _ ↦ rfl)
private lemma sum_ite_prod_compl {d n : ℕ} {R : Type*} [CommSemiring R]
    (s : Finset (Fin d)) (g : Fin d → Fin n) (f : Fin n → R) :
    (∑ idx : Fin d → Fin n, if ∀ k ∈ s, idx k = g k then ∏ k ∈ sᶜ, f (idx k) else 0) =
      (∑ j : Fin n, f j) ^ sᶜ.card := by
  let h : Fin d → Fin n → R := fun k l ↦ if k ∈ s then (if l = g k then 1 else 0) else f l
  have hlhs : ∏ k : Fin d, ∑ l : Fin n, h k l = (∑ j : Fin n, f j) ^ sᶜ.card := by
    rw [← Finset.prod_mul_prod_compl s, Finset.prod_eq_one fun k hk ↦ by simp [h, hk], one_mul,
      ← Finset.prod_const]
    exact Finset.prod_congr rfl fun k hk ↦ by simp [h, Finset.mem_compl.mp hk]
  rw [← hlhs, show (∏ k : Fin d, ∑ l : Fin n, h k l) = ∑ idx : Fin d → Fin n, ∏ k, h k (idx k) by
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum h]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_; split_ifs with hc
  · symm; rw [← Finset.prod_mul_prod_compl s,
      Finset.prod_eq_one fun k hk ↦ by simp [h, hk, hc k hk], one_mul]
    exact Finset.prod_congr rfl fun k hk ↦ by simp [h, Finset.mem_compl.mp hk]
  · push Not at hc; rcases hc with ⟨k, hks, hk⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h, hks, hk])).symm
private lemma isSymmetric_sum {ι R : Type*} [AddCommMonoid R] {d n : ℕ}
    (s : Finset ι) (f : ι → CubicTensor d n R) (hf : ∀ i ∈ s, (f i).IsSymmetric) :
    (∑ i ∈ s, f i).IsSymmetric := fun π idx ↦ by
  simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun i hi ↦ hf i hi π idx
private lemma homogForm_sum {ι R : Type*} [CommSemiring R] {d n : ℕ}
    (s : Finset ι) (f : ι → CubicTensor d n R) (x : Fin n → R) :
    (∑ i ∈ s, f i).homogForm x = ∑ i ∈ s, (f i).homogForm x := by
  classical induction s using Finset.induction <;> simp [*]
private lemma matContract_sum {ι R : Type*} [CommSemiring R] {d n : ℕ}
    (s : Finset ι) (f : ι → CubicTensor d n R) (x : Fin n → R) :
    (∑ i ∈ s, f i).matContract x = ∑ i ∈ s, (f i).matContract x := by
  classical induction s using Finset.induction <;> simp [*]
/-! ### Section 1: Symmetric rank-one tensor powers -/
section SymmRankOne
variable {R : Type*} [CommSemiring R] {d n : ℕ}

/-- The symmetric rank-one order-`d` tensor power `v^{\otimes d}` (`∏ k, v (idx k)`). -/
@[expose] def symmRankOne (d : ℕ) {n : ℕ} (v : Fin n → R) : CubicTensor d n R :=
  fun idx ↦ ∏ k : Fin d, v (idx k)
/-- Definitional unfolding of `symmRankOne`. -/
theorem symmRankOne_def (d : ℕ) (v : Fin n → R) :
    symmRankOne d v = fun idx ↦ ∏ k : Fin d, v (idx k) := rfl
/-- Entrywise evaluation of `symmRankOne d v` at a multi-index `idx`. -/
@[simp, grind =] theorem symmRankOne_apply (d : ℕ) (v : Fin n → R) (idx : Fin d → Fin n) :
    symmRankOne d v idx = ∏ k : Fin d, v (idx k) := rfl
/-- Every rank-one tensor power `symmRankOne d v` is symmetric. -/
theorem isSymmetric_symmRankOne (d : ℕ) (v : Fin n → R) : (symmRankOne d v).IsSymmetric := by
  rw [isSymmetric_iff]; intro π idx; simp only [symmRankOne_apply, Function.comp_apply]
  exact Equiv.prod_comp π (fun k ↦ v (idx k))
/-- Homogeneous scaling of `symmRankOne`: `(c • v)^{\otimes d} = c ^ d • v^{\otimes d}`. -/
theorem symmRankOne_smul (d : ℕ) (c : R) (v : Fin n → R) :
    symmRankOne d (c • v) = (c ^ d) • symmRankOne d v := by
  funext idx; simp [symmRankOne_apply, Finset.prod_mul_distrib, smul_eq_mul]
/-- For `1 ≤ d`, the `d`-fold tensor power of the zero vector is zero. -/
theorem symmRankOne_zero (hd : 1 ≤ d) : symmRankOne d (0 : Fin n → R) = 0 := by
  simpa [zero_pow (by omega : d ≠ 0)] using symmRankOne_smul d (0 : R) (0 : Fin n → R)
/-- Evaluating the homogeneous form of `v^{\otimes d}` at `x` yields `(v ⬝ᵥ x) ^ d`. -/
theorem homogForm_symmRankOne (d : ℕ) (v x : Fin n → R) :
    (symmRankOne d v).homogForm x = (v ⬝ᵥ x) ^ d := by
  rw [homogForm_def]; simp_rw [symmRankOne_apply, ← Finset.prod_mul_distrib]
  simpa [Fintype.piFinset_univ, dotProduct] using
    (Fintype.prod_sum (fun (_ : Fin d) (j : Fin n) ↦ v j * x j)).symm
/-- Contracting `v^{\otimes d}` (`1 ≤ d`) along `d - 1` modes against `x` yields
`(v ⬝ᵥ x) ^ (d - 1) • v`. -/
theorem vecContract_symmRankOne (hd : 1 ≤ d) (v x : Fin n → R) :
    (symmRankOne d v).vecContract x = (v ⬝ᵥ x) ^ (d - 1) • v := by
  funext i; rw [vecContract_apply_of_pos hd]; let z₀ : Fin d := ⟨0, hd⟩
  have hterm (idx : Fin d → Fin n) :
      (if idx z₀ = i then symmRankOne d v idx * ∏ k ∈ Finset.univ.erase z₀, x (idx k) else 0) =
        v i * if ∀ k ∈ ({z₀} : Finset (Fin d)), idx k = i then
          ∏ k ∈ ({z₀} : Finset (Fin d))ᶜ, (v (idx k) * x (idx k)) else 0 := by
    by_cases hi : idx z₀ = i
    · have hcompl : ({z₀} : Finset (Fin d))ᶜ = Finset.univ.erase z₀ := by ext k; simp
      simp only [Finset.mem_singleton, forall_eq, hi, ↓reduceIte, hcompl, symmRankOne_apply]
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ v (idx k)) (Finset.mem_univ z₀), hi,
        mul_assoc, Finset.prod_mul_distrib]
    · simp [hi]
  rw [Finset.sum_congr rfl fun idx _ ↦ hterm idx, ← Finset.mul_sum,
    sum_ite_prod_compl ({z₀} : Finset (Fin d)) (fun _ ↦ i) (fun j ↦ v j * x j),
    show ({z₀} : Finset (Fin d))ᶜ.card = d - 1 by
      rw [show ({z₀} : Finset (Fin d))ᶜ = Finset.univ.erase z₀ by ext k; simp,
        Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, Fintype.card_fin]]
  simp [dotProduct, mul_comm]
/-- Contracting `v^{\otimes d}` (`2 ≤ d`) along `d - 2` modes against `x` yields
`(v ⬝ᵥ x) ^ (d - 2) • Matrix.vecMulVec v v`. -/
theorem matContract_symmRankOne (hd : 2 ≤ d) (v x : Fin n → R) :
    (symmRankOne d v).matContract x = (v ⬝ᵥ x) ^ (d - 2) • Matrix.vecMulVec v v := by
  let z₀ : Fin d := ⟨0, Nat.zero_lt_two.trans_le hd⟩; let z₁ : Fin d := ⟨1, hd⟩
  have h10 : z₁ ≠ z₀ := Fin.ne_of_val_ne Nat.one_ne_zero
  let s : Finset (Fin d) := {z₀, z₁}
  have hscompl : sᶜ = (Finset.univ.erase z₀).erase z₁ := by ext k; simp [s, z₀, z₁, and_comm]
  ext i j; rw [matContract_apply_of_two_le hd]
  let g : Fin d → Fin n := fun k ↦ if k = z₀ then i else j
  have hterm (idx : Fin d → Fin n) :
      (if idx z₀ = i ∧ idx z₁ = j then
        symmRankOne d v idx * ∏ k ∈ (Finset.univ.erase z₀).erase z₁, x (idx k) else 0) =
      (v i * v j) * if ∀ k ∈ s, idx k = g k then ∏ k ∈ sᶜ, (v (idx k) * x (idx k)) else 0 := by
    have hcond : (∀ k ∈ s, idx k = g k) ↔ (idx z₀ = i ∧ idx z₁ = j) := by simp [s, g, h10]
    split_ifs with hij hcg hcg
    · rw [hscompl, symmRankOne_apply,
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ v (idx k)) (Finset.mem_univ z₀),
        ← Finset.mul_prod_erase (Finset.univ.erase z₀) (fun k ↦ v (idx k))
          (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ z₁⟩),
        hij.1, hij.2, Finset.prod_mul_distrib]; ring
    · exact absurd (hcond.mpr hij) hcg
    · exact absurd (hcond.mp hcg) hij
    · rw [mul_zero]
  have hcard : sᶜ.card = d - 2 := by
    rw [hscompl, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ z₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, Fintype.card_fin]; omega
  rw [Finset.sum_congr rfl fun idx _ ↦ hterm idx, ← Finset.mul_sum,
    sum_ite_prod_compl s g (fun l ↦ v l * x l), hcard]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, dotProduct]; ring

end SymmRankOne
/-! ### Section 2: Symmetric decompositions, polarization, and symmetric rank -/
section PolarSignRing
variable {𝕜 : Type*} [CommRing 𝕜]
private def polarSign (b : Bool) : 𝕜 := if b then 1 else -1
private def stdBasisVec {n : ℕ} (m : Fin n) : Fin n → 𝕜 := fun l ↦ if l = m then 1 else 0
private lemma polarSign_not (b : Bool) : (polarSign (!b) : 𝕜) = -polarSign b := by
  cases b <;> simp [polarSign]
private lemma polarSign_mul_self (b : Bool) : (polarSign b : 𝕜) * polarSign b = 1 := by
  cases b <;> simp [polarSign]
private lemma prod_polarSign_update_not {d : ℕ} (s : Fin d → Bool) (m₀ : Fin d) :
    (∏ m : Fin d, (polarSign (Function.update s m₀ (!s m₀) m) : 𝕜)) =
      -∏ m : Fin d, polarSign (s m) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀),
    ← Finset.mul_prod_erase Finset.univ (fun m ↦ (polarSign (s m) : 𝕜)) (Finset.mem_univ m₀)]
  have hrest : (∏ m ∈ Finset.univ.erase m₀, (polarSign (Function.update s m₀ (!s m₀) m) : 𝕜)) =
      ∏ m ∈ Finset.univ.erase m₀, polarSign (s m) :=
    Finset.prod_congr rfl fun m hm ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
  rw [Function.update_self, polarSign_not, hrest, neg_mul]
end PolarSignRing
section PolarizationHelpers
variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
private lemma sum_polarSign_prod {d : ℕ} (f : Fin d → Fin d) :
    (∑ s : Fin d → Bool,
      (∏ m : Fin d, (polarSign (s m) : 𝕜)) * ∏ k : Fin d, polarSign (s (f k))) =
      if Function.Surjective f then (2 : 𝕜) ^ d else 0 := by
  split_ifs with hsurj
  · let π : Equiv.Perm (Fin d) :=
      Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    have hterm (s : Fin d → Bool) :
        (∏ m : Fin d, (polarSign (s m) : 𝕜)) * (∏ k : Fin d, polarSign (s (f k))) = 1 := by
      rw [show (∏ k : Fin d, (polarSign (s (f k)) : 𝕜)) = ∏ m : Fin d, polarSign (s m) from
        Equiv.prod_comp π (fun m ↦ (polarSign (s m) : 𝕜)), ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun m _ ↦ polarSign_mul_self (s m)
    simp_rw [hterm]; simp [Finset.sum_const, Fintype.card_bool]
  · have ⟨m₀, hm₀⟩ : ∃ m₀ : Fin d, ∀ k : Fin d, f k ≠ m₀ := by
      simpa [Function.Surjective, eq_comm] using hsurj
    let τ : (Fin d → Bool) ≃ (Fin d → Bool) :=
      ⟨fun s ↦ Function.update s m₀ (!s m₀), fun s ↦ Function.update s m₀ (!s m₀),
        fun s ↦ by funext m; by_cases hm : m = m₀ <;> simp [hm],
        fun s ↦ by funext m; by_cases hm : m = m₀ <;> simp [hm]⟩
    let g : (Fin d → Bool) → 𝕜 := fun s ↦
      (∏ m : Fin d, (polarSign (s m) : 𝕜)) * ∏ k : Fin d, polarSign (s (f k))
    have hgτ (s : Fin d → Bool) : g (τ s) = -g s := by
      have hfk : (∏ k : Fin d, (polarSign ((τ s) (f k)) : 𝕜)) = ∏ k : Fin d, polarSign (s (f k)) :=
        Finset.prod_congr rfl fun k _ ↦ by simp [τ, Function.update_of_ne (hm₀ k)]
      dsimp only [g]
      rw [show (∏ m : Fin d, (polarSign ((τ s) m) : 𝕜)) = -∏ m : Fin d, polarSign (s m) from
        prod_polarSign_update_not s m₀, hfk, neg_mul]
    have hsum_eq : ∑ s : Fin d → Bool, g s = -∑ s : Fin d → Bool, g s := by
      conv_lhs => rw [← Equiv.sum_comp τ g]
      simp_rw [hgτ, Finset.sum_neg_distrib]
    have htwo : (2 : 𝕜) * ∑ s : Fin d → Bool, g s = 0 := by
      rw [two_mul]; nth_rw 1 [hsum_eq]; exact neg_add_cancel _
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

private lemma polar_identity {d n : ℕ} (w : Fin d → Fin n → 𝕜) (jdx : Fin d → Fin n) :
    (∑ s : Fin d → Bool, (∏ m : Fin d, (polarSign (s m) : 𝕜)) *
      symmRankOne d (∑ m : Fin d, (polarSign (s m) : 𝕜) • w m) jdx) =
      (2 : 𝕜) ^ d * ∑ π : Equiv.Perm (Fin d), ∏ k : Fin d, w (π k) (jdx k) := by
  have hexpand (s : Fin d → Bool) :
      symmRankOne d (∑ m : Fin d, (polarSign (s m) : 𝕜) • w m) jdx =
        ∑ f : Fin d → Fin d, (∏ k : Fin d, (polarSign (s (f k)) : 𝕜)) *
          ∏ k : Fin d, w (f k) (jdx k) := by
    rw [symmRankOne_apply, show (∏ k : Fin d, (∑ m : Fin d, (polarSign (s m) : 𝕜) • w m) (jdx k)) =
        ∏ k : Fin d, ∑ m : Fin d, (polarSign (s m) : 𝕜) * w m (jdx k) from
      Finset.prod_congr rfl fun k _ ↦ by simp [Finset.sum_apply, smul_eq_mul],
      show (∏ k : Fin d, ∑ m : Fin d, (polarSign (s m) : 𝕜) * w m (jdx k)) =
        ∑ f : Fin d → Fin d, ∏ k : Fin d, ((polarSign (s (f k)) : 𝕜) * w (f k) (jdx k)) by
      simpa [Fintype.piFinset_univ] using
        Fintype.prod_sum (fun (k m : Fin d) ↦ (polarSign (s m) : 𝕜) * w m (jdx k))]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.prod_mul_distrib
  simp_rw [hexpand, Finset.mul_sum]; rw [Finset.sum_comm]
  have hfactor (f : Fin d → Fin d) :
      (∑ s : Fin d → Bool, (∏ m : Fin d, (polarSign (s m) : 𝕜)) *
        ((∏ k : Fin d, polarSign (s (f k))) * ∏ k : Fin d, w (f k) (jdx k))) =
      (if Function.Surjective f then (2 : 𝕜) ^ d else 0) * ∏ k : Fin d, w (f k) (jdx k) := by
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul, sum_polarSign_prod f]
  simp_rw [hfactor, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]; congr 1; symm
  refine Finset.sum_bij' (fun (π : Equiv.Perm (Fin d)) _ ↦ (π : Fin d → Fin d))
    (fun f hf ↦ Equiv.ofBijective f
      ⟨Finite.injective_iff_surjective.mpr (Finset.mem_filter.mp hf).2,
        (Finset.mem_filter.mp hf).2⟩)
    (fun π _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.surjective⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by ext k; rfl) (fun _ _ ↦ by funext k; rfl)
    (fun _ _ ↦ rfl)

private lemma eq_sum_perm_single_of_isSymmetric {d n : ℕ} {T : CubicTensor d n 𝕜}
    (hT : T.IsSymmetric) (jdx : Fin d → Fin n) :
    T jdx = ((d.factorial : 𝕜)⁻¹) * ∑ idx : Fin d → Fin n,
      T idx * ∑ π : Equiv.Perm (Fin d), ∏ k : Fin d, (stdBasisVec (idx (π k)) (jdx k) : 𝕜) := by
  have hinner (π : Equiv.Perm (Fin d)) :
      (∑ idx : Fin d → Fin n, T idx * ∏ k : Fin d, (stdBasisVec (idx (π k)) (jdx k) : 𝕜)) =
        T jdx := by
    rw [Finset.sum_eq_single (jdx ∘ π.symm)]
    · rw [Finset.prod_eq_one fun k _ ↦ by simp [stdBasisVec], mul_one,
        (isSymmetric_iff T).mp hT π.symm jdx]
    · intro idx _ hne
      have ⟨k, hk⟩ : ∃ k : Fin d, jdx k ≠ idx (π k) := by
        by_contra hall; push Not at hall
        exact hne (funext fun m ↦ by simpa using (hall (π.symm m)).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [stdBasisVec, hk]), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hsum : (∑ idx : Fin d → Fin n,
      T idx * ∑ π : Equiv.Perm (Fin d), ∏ k : Fin d, (stdBasisVec (idx (π k)) (jdx k) : 𝕜)) =
      (d.factorial : 𝕜) * T jdx := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_congr rfl fun π _ ↦ hinner π]
    simp [Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
  rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]

private lemma exists_sum_symmRankOne_of_isSymmetric {d n : ℕ} {T : CubicTensor d n 𝕜}
    (hT : T.IsSymmetric) :
    ∃ (N : ℕ) (c : Fin N → 𝕜) (u : Fin N → Fin n → 𝕜),
      T = ∑ a : Fin N, c a • symmRankOne d (u a) := by
  classical
  let ι := (Fin d → Fin n) × (Fin d → Bool)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let c₀ : ι → 𝕜 := fun p ↦
    ((d.factorial : 𝕜)⁻¹ * ((2 : 𝕜) ^ d)⁻¹) * T p.1 * ∏ m : Fin d, polarSign (p.2 m)
  let u₀ : ι → Fin n → 𝕜 := fun p ↦ ∑ m : Fin d, (polarSign (p.2 m) : 𝕜) • stdBasisVec (p.1 m)
  refine ⟨Fintype.card ι, fun a ↦ c₀ (e a), fun a ↦ u₀ (e a), ?_⟩
  funext jdx; rw [Finset.sum_apply]
  have hreidx : (∑ a : Fin (Fintype.card ι), (c₀ (e a) • symmRankOne d (u₀ (e a))) jdx) =
      ∑ p : ι, c₀ p * symmRankOne d (u₀ p) jdx := by
    simpa [Pi.smul_apply, smul_eq_mul] using
      Equiv.sum_comp e (fun p : ι ↦ c₀ p * symmRankOne d (u₀ p) jdx)
  rw [hreidx, Fintype.sum_prod_type, eq_sum_perm_single_of_isSymmetric hT jdx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hpol := polar_identity (fun m : Fin d ↦ (stdBasisVec (idx m) : Fin n → 𝕜)) jdx
  have h2ne : (2 : 𝕜) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  have hscale : ((d.factorial : 𝕜)⁻¹) * (T idx *
      ∑ π : Equiv.Perm (Fin d), ∏ k : Fin d, (stdBasisVec (idx (π k)) (jdx k) : 𝕜)) =
      ((d.factorial : 𝕜)⁻¹ * ((2 : 𝕜) ^ d)⁻¹ * T idx) *
        ((2 : 𝕜) ^ d * ∑ π : Equiv.Perm (Fin d),
          ∏ k : Fin d, (stdBasisVec (idx (π k)) (jdx k) : 𝕜)) := by field_simp [h2ne]
  rw [hscale, ← hpol, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by dsimp [c₀]; ring

end PolarizationHelpers

section SymmDecomp
variable {𝕜 : Type*} [RCLike 𝕜] {d n r : ℕ}

/-- The symmetric tensor `∑ i : Fin r, lam i • (v i)^{\otimes d}` generated by `lam` and `v`. -/
@[expose] noncomputable def symmDecompTensor (d : ℕ) {n r : ℕ} (lam : Fin r → 𝕜)
    (v : Fin r → EuclideanSpace 𝕜 (Fin n)) : CubicTensor d n 𝕜 :=
  ∑ i : Fin r, lam i • symmRankOne d (v i).ofLp
/-- Definitional unfolding of `symmDecompTensor`. -/
theorem symmDecompTensor_def (d : ℕ) (lam : Fin r → 𝕜) (v : Fin r → EuclideanSpace 𝕜 (Fin n)) :
    symmDecompTensor d lam v = ∑ i : Fin r, lam i • symmRankOne d (v i).ofLp := rfl
/-- Entrywise evaluation of `symmDecompTensor d lam v` at a multi-index `idx`. -/
@[simp, grind =] theorem symmDecompTensor_apply (d : ℕ) (lam : Fin r → 𝕜)
    (v : Fin r → EuclideanSpace 𝕜 (Fin n)) (idx : Fin d → Fin n) :
    symmDecompTensor d lam v idx = ∑ i : Fin r, lam i * ∏ k : Fin d, v i (idx k) := by
  simp [symmDecompTensor_def, Finset.sum_apply, smul_eq_mul]
/-- Every tensor `symmDecompTensor d lam v` is symmetric. -/
theorem isSymmetric_symmDecompTensor (d : ℕ) (lam : Fin r → 𝕜)
    (v : Fin r → EuclideanSpace 𝕜 (Fin n)) : (symmDecompTensor d lam v).IsSymmetric :=
  isSymmetric_sum Finset.univ _ fun i _ ↦ isSymmetric_smul (lam i) (isSymmetric_symmRankOne d _)
/-- Negating the weight vector `lam` negates `symmDecompTensor d lam v`. -/
@[simp] theorem symmDecompTensor_neg_lam (d : ℕ) (lam : Fin r → 𝕜)
    (v : Fin r → EuclideanSpace 𝕜 (Fin n)) :
    symmDecompTensor d (-lam) v = -symmDecompTensor d lam v := by
  funext idx; simp [symmDecompTensor_apply, Finset.sum_neg_distrib]
/-- Scaling the weight vector `lam` by `c` scales `symmDecompTensor d lam v` by `c`. -/
@[simp] theorem symmDecompTensor_smul_lam (d : ℕ) (c : 𝕜) (lam : Fin r → 𝕜)
    (v : Fin r → EuclideanSpace 𝕜 (Fin n)) :
    symmDecompTensor d (c • lam) v = c • symmDecompTensor d lam v := by
  funext idx; simp [symmDecompTensor_apply, Finset.mul_sum, mul_assoc]
/-- `IsSymmetricDecomp T lam v` holds when `T = ∑ i, lam i • (v i)^{\otimes d}` and `‖v i‖ = 1`. -/
@[expose] def IsSymmetricDecomp (T : CubicTensor d n 𝕜) (lam : Fin r → 𝕜)
    (v : Fin r → EuclideanSpace 𝕜 (Fin n)) : Prop :=
  (∀ i : Fin r, ‖v i‖ = 1) ∧ T = symmDecompTensor d lam v
/-- Definitional unfolding of `IsSymmetricDecomp`. -/
theorem isSymmetricDecomp_def (T : CubicTensor d n 𝕜) (lam : Fin r → 𝕜)
    (v : Fin r → EuclideanSpace 𝕜 (Fin n)) :
    IsSymmetricDecomp T lam v = ((∀ i : Fin r, ‖v i‖ = 1) ∧ T = symmDecompTensor d lam v) := rfl
/-- Characterization of `IsSymmetricDecomp T lam v` by unit-norm generators and decomposition. -/
@[simp, grind =] theorem isSymmetricDecomp_iff (T : CubicTensor d n 𝕜) (lam : Fin r → 𝕜)
    (v : Fin r → EuclideanSpace 𝕜 (Fin n)) :
    IsSymmetricDecomp T lam v ↔ (∀ i : Fin r, ‖v i‖ = 1) ∧ T = symmDecompTensor d lam v := Iff.rfl
/-- Every generator in a symmetric decomposition has unit Euclidean norm. -/
theorem IsSymmetricDecomp.norm_eq_one {T : CubicTensor d n 𝕜} {lam : Fin r → 𝕜}
    {v : Fin r → EuclideanSpace 𝕜 (Fin n)} (h : IsSymmetricDecomp T lam v) (i : Fin r) :
    ‖v i‖ = 1 := h.1 i
/-- Expansion equation `T = symmDecompTensor d lam v` of a symmetric decomposition. -/
theorem IsSymmetricDecomp.eq_symmDecompTensor {T : CubicTensor d n 𝕜} {lam : Fin r → 𝕜}
    {v : Fin r → EuclideanSpace 𝕜 (Fin n)} (h : IsSymmetricDecomp T lam v) :
    T = symmDecompTensor d lam v := h.2
/-- Any tensor admitting a symmetric decomposition is symmetric. -/
theorem IsSymmetricDecomp.isSymmetric {T : CubicTensor d n 𝕜} {lam : Fin r → 𝕜}
    {v : Fin r → EuclideanSpace 𝕜 (Fin n)} (h : IsSymmetricDecomp T lam v) : T.IsSymmetric :=
  h.2 ▸ isSymmetric_symmDecompTensor d lam v
/-- Negating `T` and `lam` preserves `IsSymmetricDecomp`. -/
theorem IsSymmetricDecomp.neg {T : CubicTensor d n 𝕜} {lam : Fin r → 𝕜}
    {v : Fin r → EuclideanSpace 𝕜 (Fin n)} (h : IsSymmetricDecomp T lam v) :
    IsSymmetricDecomp (-T) (-lam) v := ⟨h.1, by rw [symmDecompTensor_neg_lam, h.2]⟩
/-- The symmetric rank of `T`: the least `r : ℕ` admitting an `r`-term `IsSymmetricDecomp`. -/
@[expose] noncomputable def symmRank (T : CubicTensor d n 𝕜) : ℕ :=
  sInf {r : ℕ | ∃ (lam : Fin r → 𝕜) (v : Fin r → EuclideanSpace 𝕜 (Fin n)),
    IsSymmetricDecomp T lam v}
/-- Definitional unfolding of `symmRank`. -/
theorem symmRank_def (T : CubicTensor d n 𝕜) :
    symmRank T = sInf {r : ℕ | ∃ (lam : Fin r → 𝕜) (v : Fin r → EuclideanSpace 𝕜 (Fin n)),
      IsSymmetricDecomp T lam v} := rfl
/-- Any `r`-term symmetric decomposition of `T` bounds `symmRank T` above by `r`. -/
theorem IsSymmetricDecomp.symmRank_le {T : CubicTensor d n 𝕜} {lam : Fin r → 𝕜}
    {v : Fin r → EuclideanSpace 𝕜 (Fin n)} (h : IsSymmetricDecomp T lam v) : symmRank T ≤ r :=
  Nat.sInf_le ⟨lam, v, h⟩
/-- Polarization theorem: every symmetric tensor `T : CubicTensor d n 𝕜` of order `1 ≤ d` over an
`RCLike` scalar field admits a finite unit-norm symmetric decomposition. -/
theorem exists_isSymmetricDecomp_of_isSymmetric (hd : 1 ≤ d) {T : CubicTensor d n 𝕜}
    (hT : T.IsSymmetric) :
    ∃ (r : ℕ) (lam : Fin r → 𝕜) (v : Fin r → EuclideanSpace 𝕜 (Fin n)),
      IsSymmetricDecomp T lam v := by
  classical
  obtain ⟨N, c, u, hTu⟩ := exists_sum_symmRankOne_of_isSymmetric hT
  let s : Finset (Fin N) := Finset.univ.filter fun a ↦ u a ≠ 0
  let e : Fin s.card ≃ {a // a ∈ s} := s.equivFin.symm
  let w : {a // a ∈ s} → EuclideanSpace 𝕜 (Fin n) := fun a ↦ WithLp.toLp 2 (u a.1)
  let lam : Fin s.card → 𝕜 := fun i ↦ c (e i).1 * (‖w (e i)‖ : 𝕜) ^ d
  let v : Fin s.card → EuclideanSpace 𝕜 (Fin n) := fun i ↦ ((‖w (e i)‖ : 𝕜)⁻¹) • w (e i)
  have hw_ne (a : {a // a ∈ s}) : w a ≠ 0 := fun hw0 ↦
    (Finset.mem_filter.mp a.2).2 (by simpa [w] using congrArg WithLp.ofLp hw0)
  refine ⟨s.card, lam, v, fun i ↦ ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne (e i)))]
  · rw [hTu, symmDecompTensor_def]
    have hterm (i : Fin s.card) :
        lam i • symmRankOne d (v i).ofLp = c (e i).1 • symmRankOne d (u (e i).1) := by
      have hn : (‖w (e i)‖ : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne (e i)))
      change lam i • symmRankOne d (((‖w (e i)‖ : 𝕜)⁻¹) • u (e i).1) = _
      rw [symmRankOne_smul, smul_smul]; congr 1; dsimp [lam]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, mul_one]
    simp_rw [hterm]
    rw [(Equiv.sum_comp e (fun a : {a // a ∈ s} ↦ c a.1 • symmRankOne d (u a.1))).trans
      (Finset.sum_attach s fun a ↦ c a • symmRankOne d (u a))]; symm
    refine Finset.sum_subset (Finset.subset_univ s) fun a _ has ↦ ?_
    rw [show u a = 0 by simpa [s] using has, symmRankOne_zero hd, smul_zero]
/-- Every symmetric tensor `T` of order `1 ≤ d` admits a minimal symmetric decomposition of length
`symmRank T`. -/
theorem exists_symmRank_isSymmetricDecomp_of_isSymmetric (hd : 1 ≤ d) {T : CubicTensor d n 𝕜}
    (hT : T.IsSymmetric) :
    ∃ (lam : Fin (symmRank T) → 𝕜) (v : Fin (symmRank T) → EuclideanSpace 𝕜 (Fin n)),
      IsSymmetricDecomp T lam v :=
  Nat.sInf_mem (s := {r : ℕ | ∃ (lam : Fin r → 𝕜) (v : Fin r → EuclideanSpace 𝕜 (Fin n)),
    IsSymmetricDecomp T lam v}) (exists_isSymmetricDecomp_of_isSymmetric hd hT)
/-- The zero tensor has symmetric rank `0`. -/
@[simp] theorem symmRank_zero : symmRank (0 : CubicTensor d n 𝕜) = 0 :=
  Nat.eq_zero_of_le_zero (IsSymmetricDecomp.symmRank_le (r := 0) (lam := Fin.elim0)
    (v := Fin.elim0) ⟨fun i ↦ i.elim0, by funext idx; simp⟩)
/-- For a symmetric tensor `T` of order `1 ≤ d`, `symmRank T = 0` if and only if `T = 0`. -/
theorem symmRank_eq_zero_iff_of_isSymmetric (hd : 1 ≤ d) {T : CubicTensor d n 𝕜}
    (hT : T.IsSymmetric) : symmRank T = 0 ↔ T = 0 := by
  refine ⟨fun hr0 ↦ ?_, fun h0 ↦ h0 ▸ symmRank_zero⟩
  obtain ⟨lam, v, _, hTeq⟩ := exists_symmRank_isSymmetricDecomp_of_isSymmetric hd hT
  funext idx; rw [hTeq, symmDecompTensor_apply]
  exact Finset.sum_eq_zero fun i _ ↦ False.elim (Nat.not_lt_zero i.1 (hr0 ▸ i.2))

end SymmDecomp

/-! ### Section 3: Mode-free contraction and mode-invariance -/

section ModeFreeContract
variable {R : Type*} [CommSemiring R] {d n : ℕ}

/-- Contraction of an order-`d` tensor `T` against `x : Fin n → R` along all modes except `m₀`. -/
@[expose]
def modeFreeVecContract (T : CubicTensor d n R) (m₀ : Fin d) (x : Fin n → R) : Fin n → R :=
  fun i ↦ ∑ idx : Fin d → Fin n,
    if idx m₀ = i then T idx * ∏ k ∈ Finset.univ.erase m₀, x (idx k) else 0
/-- Definitional unfolding of `modeFreeVecContract`. -/
theorem modeFreeVecContract_def (T : CubicTensor d n R) (m₀ : Fin d) (x : Fin n → R) :
    modeFreeVecContract T m₀ x = fun i ↦ ∑ idx : Fin d → Fin n,
      if idx m₀ = i then T idx * ∏ k ∈ Finset.univ.erase m₀, x (idx k) else 0 := rfl
/-- Coordinatewise evaluation of `modeFreeVecContract T m₀ x`. -/
@[simp, grind =] theorem modeFreeVecContract_apply (T : CubicTensor d n R) (m₀ : Fin d)
    (x : Fin n → R) (i : Fin n) :
    modeFreeVecContract T m₀ x i = ∑ idx : Fin d → Fin n,
      if idx m₀ = i then T idx * ∏ k ∈ Finset.univ.erase m₀, x (idx k) else 0 := rfl
/-- Leaving mode `0` uncontracted recovers `T.vecContract x` when `0 < d`. -/
theorem modeFreeVecContract_zero_mode (hd : 0 < d) (T : CubicTensor d n R) (x : Fin n → R) :
    modeFreeVecContract T ⟨0, hd⟩ x = T.vecContract x := by
  funext i; rw [modeFreeVecContract_apply, vecContract_apply_of_pos hd]
/-- For a symmetric tensor `T`, contracting along all modes except `m₀` agrees with `T.vecContract`
for every mode `m₀ : Fin d`. -/
theorem modeFreeVecContract_eq_vecContract_of_isSymmetric {T : CubicTensor d n R}
    (hT : T.IsSymmetric) (m₀ : Fin d) (x : Fin n → R) :
    modeFreeVecContract T m₀ x = T.vecContract x := by
  let z₀ : Fin d := ⟨0, m₀.pos⟩; let π : Equiv.Perm (Fin d) := Equiv.swap z₀ m₀
  rw [← modeFreeVecContract_zero_mode m₀.pos T x]; funext i
  rw [modeFreeVecContract_apply, modeFreeVecContract_apply, ← Equiv.sum_comp (permIdxEquiv π)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hcond : permIdxEquiv π idx m₀ = i ↔ idx z₀ = i := by simp [permIdxEquiv, π]
  split_ifs with h1 h2 h3
  · rw [show T (permIdxEquiv π idx) = T idx from (isSymmetric_iff T).mp hT π idx]; congr 1
    exact prod_erase_swap Finset.univ z₀ m₀ (Finset.mem_univ z₀) (Finset.mem_univ m₀) (x ∘ idx)
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h3) h1
  · rfl

end ModeFreeContract

/-! ### Section 4: Real Euclidean contractions and Fréchet calculus -/

section EuclidContract
variable {d n r : ℕ}

private lemma dotProduct_ofLp_eq_inner (x y : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℝ := by simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma dotProduct_ofLp_self (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq]

/-- The `(d - 1)`-fold vector contraction `T · x^{d-1}` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def euclidVecContract (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (T.vecContract x.ofLp)
/-- Definitional unfolding of `euclidVecContract`. -/
theorem euclidVecContract_def (T : CubicTensor d n ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract T x = WithLp.toLp 2 (T.vecContract x.ofLp) := rfl
/-- Underlying `Fin n → ℝ` vector of `euclidVecContract T x`. -/
@[simp] theorem ofLp_euclidVecContract (T : CubicTensor d n ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (euclidVecContract T x).ofLp = T.vecContract x.ofLp := rfl
/-- Coordinatewise evaluation of `euclidVecContract T x`. -/
@[simp, grind =] theorem euclidVecContract_apply (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclidVecContract T x i = T.vecContract x.ofLp i := rfl
/-- Contracting the zero tensor on `EuclideanSpace ℝ (Fin n)` yields `0`. -/
@[simp] theorem euclidVecContract_zero_left (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract (0 : CubicTensor d n ℝ) x = 0 := by apply WithLp.ofLp_injective 2; simp
/-- `euclidVecContract` is additive in the tensor argument. -/
@[simp] theorem euclidVecContract_add (T S : CubicTensor d n ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract (T + S) x = euclidVecContract T x + euclidVecContract S x := by
  apply WithLp.ofLp_injective 2; simp
/-- `euclidVecContract` commutes with tensor negation. -/
@[simp] theorem euclidVecContract_neg (T : CubicTensor d n ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract (-T) x = -euclidVecContract T x := by apply WithLp.ofLp_injective 2; simp
/-- `euclidVecContract` commutes with tensor subtraction. -/
@[simp] theorem euclidVecContract_sub (T S : CubicTensor d n ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract (T - S) x = euclidVecContract T x - euclidVecContract S x := by
  apply WithLp.ofLp_injective 2; simp
/-- `euclidVecContract` commutes with scalar multiplication on the tensor argument. -/
@[simp] theorem euclidVecContract_smul_left (c : ℝ) (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract (c • T) x = c • euclidVecContract T x := by
  apply WithLp.ofLp_injective 2; simp
private lemma euclidVecContract_sum {ι : Type*} (s : Finset ι) (f : ι → CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract (∑ i ∈ s, f i) x = ∑ i ∈ s, euclidVecContract (f i) x := by
  classical induction s using Finset.induction <;> simp [*]
/-- Homogeneous scaling `euclidVecContract T (c • x) = c ^ (d - 1) • euclidVecContract T x`. -/
theorem euclidVecContract_smul (T : CubicTensor d n ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract T (c • x) = c ^ (d - 1) • euclidVecContract T x := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_euclidVecContract, WithLp.ofLp_smul, WithLp.ofLp_smul, vecContract_smul,
    ofLp_euclidVecContract]
/-- For odd order `d`, `euclidVecContract T (-x) = euclidVecContract T x`. -/
theorem euclidVecContract_neg_right_of_odd (hodd : Odd d) (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : euclidVecContract T (-x) = euclidVecContract T x := by
  obtain ⟨k, rfl⟩ := hodd; have heven : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
  rw [show -x = (-1 : ℝ) • x by simp, euclidVecContract_smul, heven.neg_one_pow, one_smul]
/-- For even order `d`, `euclidVecContract T (-x) = -euclidVecContract T x`. -/
theorem euclidVecContract_neg_right_of_even (heven : Even d) (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : euclidVecContract T (-x) = -euclidVecContract T x := by
  by_cases hd : 1 ≤ d
  · obtain ⟨k, rfl⟩ := heven; have hodd : Odd (k + k - 1) := ⟨k - 1, by omega⟩
    rw [show -x = (-1 : ℝ) • x by simp, euclidVecContract_smul, hodd.neg_one_pow, neg_one_smul]
  · have hd0 : d = 0 := by omega
    subst hd0; ext i; simp [euclidVecContract_apply]
/-- For `2 ≤ d`, `euclidVecContract T 0 = 0`. -/
theorem euclidVecContract_zero (hd : 2 ≤ d) (T : CubicTensor d n ℝ) :
    euclidVecContract T 0 = 0 := by apply WithLp.ofLp_injective 2; simp [vecContract_zero hd]
/-- Inner product identity `⟪x, euclidVecContract T x⟫_ℝ = T.homogForm x.ofLp` for `1 ≤ d`. -/
theorem inner_euclidVecContract_self (hd : 1 ≤ d) (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ⟪x, euclidVecContract T x⟫_ℝ = T.homogForm x.ofLp := by
  rw [← dotProduct_ofLp_eq_inner, ofLp_euclidVecContract, dotProduct_vecContract hd]
/-- Contraction chain `euclidVecContract T x = WithLp.toLp 2 (T.matContract x.ofLp *ᵥ x.ofLp)`. -/
theorem euclidVecContract_eq_toLp_matContract_mulVec (hd : 2 ≤ d) (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract T x = WithLp.toLp 2 (T.matContract x.ofLp *ᵥ x.ofLp) := by
  rw [euclidVecContract_def, mulVec_matContract hd]
/-- `euclidVecContract T` is `ContDiff ℝ ⊤` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_euclidVecContract (T : CubicTensor d n ℝ) :
    ContDiff ℝ ⊤ (euclidVecContract T) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp
    ((contDiff_vecContract T).comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff)
/-- `euclidVecContract T` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop] theorem continuous_euclidVecContract (T : CubicTensor d n ℝ) :
    Continuous (euclidVecContract T) := (contDiff_euclidVecContract T).continuous
/-- Bundled CLM `v ↦ ((d : ℝ) - 1) • WithLp.toLp 2 (T.matContract x.ofLp *ᵥ v.ofLp)`, the Fréchet
derivative of `euclidVecContract T` at `x` when `T` is symmetric of order `2 ≤ d`. -/
@[expose] noncomputable def euclidVecContractFDeriv (T : CubicTensor d n ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (T.vecContractFDeriv x.ofLp)).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
/-- Definitional unfolding of `euclidVecContractFDeriv`. -/
theorem euclidVecContractFDeriv_def (T : CubicTensor d n ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContractFDeriv T x =
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
        (T.vecContractFDeriv x.ofLp)).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap := rfl
/-- Evaluation formula for `euclidVecContractFDeriv T x` on a tangent vector `v`. -/
@[simp, grind =] theorem euclidVecContractFDeriv_apply (T : CubicTensor d n ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    euclidVecContractFDeriv T x v =
      ((d : ℝ) - 1) • WithLp.toLp 2 (T.matContract x.ofLp *ᵥ v.ofLp) := by
  apply WithLp.ofLp_injective 2
  change T.vecContractFDeriv x.ofLp v.ofLp =
    (((d : ℝ) - 1) • WithLp.toLp 2 (T.matContract x.ofLp *ᵥ v.ofLp)).ofLp
  rw [vecContractFDeriv_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp]
/-- Exact Fréchet derivative of `euclidVecContract T` at `x` for symmetric `T` of order `2 ≤ d`. -/
theorem hasFDerivAt_euclidVecContract_of_isSymmetric (hd : 2 ≤ d) {T : CubicTensor d n ℝ}
    (hT : T.IsSymmetric) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (euclidVecContract T) (euclidVecContractFDeriv T x) x :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x
    ((hT.hasFDerivAt_vecContract hd x.ofLp).comp x
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.hasFDerivAt)
/-- Euclidean vector contraction of `symmDecompTensor d lam v` (`1 ≤ d`). -/
theorem euclidVecContract_symmDecompTensor (hd : 1 ≤ d) (lam : Fin r → ℝ)
    (v : Fin r → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract (symmDecompTensor d lam v) x =
      ∑ i : Fin r, (lam i * ⟪v i, x⟫_ℝ ^ (d - 1)) • v i := by
  rw [symmDecompTensor_def, euclidVecContract_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [euclidVecContract_smul_left, euclidVecContract_def, vecContract_symmRankOne hd,
    dotProduct_ofLp_eq_inner]
  apply WithLp.ofLp_injective 2; simp [mul_smul]
/-- Matrix contraction of `symmDecompTensor d lam v` (`2 ≤ d`). -/
theorem matContract_symmDecompTensor (hd : 2 ≤ d) (lam : Fin r → ℝ)
    (v : Fin r → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (symmDecompTensor d lam v).matContract x.ofLp =
      ∑ i : Fin r, (lam i * ⟪v i, x⟫_ℝ ^ (d - 2)) • Matrix.vecMulVec (v i).ofLp (v i).ofLp := by
  rw [symmDecompTensor_def, matContract_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matContract_smul_left, matContract_symmRankOne hd, dotProduct_ofLp_eq_inner, smul_smul]
/-- Homogeneous form of `symmDecompTensor d lam v`. -/
theorem homogForm_symmDecompTensor (lam : Fin r → ℝ)
    (v : Fin r → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (symmDecompTensor d lam v).homogForm x.ofLp = ∑ i : Fin r, lam i * ⟪v i, x⟫_ℝ ^ d := by
  rw [symmDecompTensor_def, homogForm_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [homogForm_smul_left, homogForm_symmRankOne, dotProduct_ofLp_eq_inner]

end EuclidContract

/-! ### Section 5: Tensor eigenpairs and eigenvectors -/

section Eigenvectors

section CommSemiringEig
variable {𝕜 : Type*} [CommSemiring 𝕜] {d n : ℕ}

/-- `(mu, v)` is an eigenpair of `T` if `v ≠ 0` and `T.vecContract v = mu • v`. -/
@[expose] def IsEigenpair (T : CubicTensor d n 𝕜) (mu : 𝕜) (v : Fin n → 𝕜) : Prop :=
  v ≠ 0 ∧ T.vecContract v = mu • v
/-- Definitional unfolding of `IsEigenpair`. -/
theorem isEigenpair_def (T : CubicTensor d n 𝕜) (mu : 𝕜) (v : Fin n → 𝕜) :
    IsEigenpair T mu v = (v ≠ 0 ∧ T.vecContract v = mu • v) := rfl
/-- Characterization of `IsEigenpair T mu v` by nonzeroness and the contraction equation. -/
@[simp, grind =] theorem isEigenpair_iff (T : CubicTensor d n 𝕜) (mu : 𝕜) (v : Fin n → 𝕜) :
    IsEigenpair T mu v ↔ v ≠ 0 ∧ T.vecContract v = mu • v := Iff.rfl
/-- An eigenvector in `IsEigenpair` is nonzero. -/
theorem IsEigenpair.ne_zero {T : CubicTensor d n 𝕜} {mu : 𝕜} {v : Fin n → 𝕜}
    (h : IsEigenpair T mu v) : v ≠ 0 := h.1
/-- Eigenvalue equation `T.vecContract v = mu • v` of an eigenpair. -/
theorem IsEigenpair.vecContract_eq {T : CubicTensor d n 𝕜} {mu : 𝕜} {v : Fin n → 𝕜}
    (h : IsEigenpair T mu v) : T.vecContract v = mu • v := h.2
/-- Uniqueness of the eigenvalue associated with a given eigenvector `v`. -/
theorem IsEigenpair.eq_of_isEigenpair [IsCancelMulZero 𝕜] {T : CubicTensor d n 𝕜}
    {mu₁ mu₂ : 𝕜} {v : Fin n → 𝕜} (h₁ : IsEigenpair T mu₁ v) (h₂ : IsEigenpair T mu₂ v) :
    mu₁ = mu₂ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h₁.1
  exact mul_right_cancel₀ hi (congrFun (h₁.2.symm.trans h₂.2) i)
/-- `v : Fin n → 𝕜` is an eigenvector of `T` if there exists `mu : 𝕜` with `IsEigenpair T mu v`. -/
@[expose]
def IsEigenvector (T : CubicTensor d n 𝕜) (v : Fin n → 𝕜) : Prop := ∃ mu : 𝕜, IsEigenpair T mu v
/-- Definitional unfolding of `IsEigenvector`. -/
theorem isEigenvector_def (T : CubicTensor d n 𝕜) (v : Fin n → 𝕜) :
    IsEigenvector T v = ∃ mu : 𝕜, IsEigenpair T mu v := rfl
/-- Characterization of `IsEigenvector T v` by existence of an associated eigenvalue. -/
@[simp, grind =] theorem isEigenvector_iff (T : CubicTensor d n 𝕜) (v : Fin n → 𝕜) :
    IsEigenvector T v ↔ ∃ mu : 𝕜, IsEigenpair T mu v := Iff.rfl
/-- Every eigenpair `(mu, v)` witnesses `IsEigenvector T v`. -/
theorem IsEigenpair.isEigenvector {T : CubicTensor d n 𝕜} {mu : 𝕜} {v : Fin n → 𝕜}
    (h : IsEigenpair T mu v) : IsEigenvector T v := ⟨mu, h⟩
/-- Every eigenvector is nonzero. -/
theorem IsEigenvector.ne_zero {T : CubicTensor d n 𝕜} {v : Fin n → 𝕜} (h : IsEigenvector T v) :
    v ≠ 0 := by obtain ⟨_, hmu⟩ := h; exact hmu.ne_zero

end CommSemiringEig

section EuclidEig
variable {d n : ℕ}

/-- `(mu, v)` is a Euclidean eigenpair of `T` if `v ≠ 0` and `euclidVecContract T v = mu • v`. -/
@[expose]
def IsEuclidEigenpair (T : CubicTensor d n ℝ) (mu : ℝ) (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  v ≠ 0 ∧ euclidVecContract T v = mu • v
/-- Definitional unfolding of `IsEuclidEigenpair`. -/
theorem isEuclidEigenpair_def (T : CubicTensor d n ℝ) (mu : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    IsEuclidEigenpair T mu v = (v ≠ 0 ∧ euclidVecContract T v = mu • v) := rfl
/-- Characterization of `IsEuclidEigenpair T mu v` by nonzeroness and Euclidean contraction. -/
@[simp, grind =] theorem isEuclidEigenpair_iff (T : CubicTensor d n ℝ) (mu : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsEuclidEigenpair T mu v ↔ v ≠ 0 ∧ euclidVecContract T v = mu • v := Iff.rfl
/-- `v` is a Euclidean eigenvector of `T` if `IsEuclidEigenpair T mu v` holds for some `mu`. -/
@[expose] def IsEuclidEigenvector (T : CubicTensor d n ℝ) (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ mu : ℝ, IsEuclidEigenpair T mu v
/-- Definitional unfolding of `IsEuclidEigenvector`. -/
theorem isEuclidEigenvector_def (T : CubicTensor d n ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    IsEuclidEigenvector T v = ∃ mu : ℝ, IsEuclidEigenpair T mu v := rfl
/-- Characterization of `IsEuclidEigenvector T v` by existence of a real eigenvalue. -/
@[simp, grind =] theorem isEuclidEigenvector_iff (T : CubicTensor d n ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsEuclidEigenvector T v ↔ ∃ mu : ℝ, IsEuclidEigenpair T mu v := Iff.rfl
/-- The vector in a Euclidean eigenpair is nonzero. -/
theorem IsEuclidEigenpair.ne_zero {T : CubicTensor d n ℝ} {mu : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (h : IsEuclidEigenpair T mu v) : v ≠ 0 := h.1
/-- Contraction equation `euclidVecContract T v = mu • v` of a Euclidean eigenpair. -/
theorem IsEuclidEigenpair.euclidVecContract_eq {T : CubicTensor d n ℝ} {mu : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsEuclidEigenpair T mu v) :
    euclidVecContract T v = mu • v := h.2
/-- Every Euclidean eigenpair witnesses `IsEuclidEigenvector T v`. -/
theorem IsEuclidEigenpair.isEuclidEigenvector {T : CubicTensor d n ℝ} {mu : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsEuclidEigenpair T mu v) :
    IsEuclidEigenvector T v := ⟨mu, h⟩
/-- Every Euclidean eigenvector is nonzero. -/
theorem IsEuclidEigenvector.ne_zero {T : CubicTensor d n ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (h : IsEuclidEigenvector T v) : v ≠ 0 := by obtain ⟨_, hmu⟩ := h; exact hmu.ne_zero
/-- `IsEuclidEigenpair T mu v` is equivalent to `IsEigenpair T mu v.ofLp` on `Fin n → ℝ`. -/
theorem isEuclidEigenpair_iff_isEigenpair (T : CubicTensor d n ℝ) (mu : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : IsEuclidEigenpair T mu v ↔ IsEigenpair T mu v.ofLp := by
  rw [isEuclidEigenpair_iff, isEigenpair_iff, WithLp.ext_iff, ofLp_euclidVecContract,
    WithLp.ofLp_smul]
  exact and_congr_left' (not_congr (@WithLp.ofLp_eq_zero 2 (Fin n → ℝ) _ v).symm)
/-- For unit `‖v‖ = 1`, `IsEuclidEigenpair T mu v` is equivalent to `T.IsZEigenpair mu v.ofLp`. -/
theorem isEuclidEigenpair_iff_isZEigenpair_of_norm_eq_one (T : CubicTensor d n ℝ) (mu : ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    IsEuclidEigenpair T mu v ↔ T.IsZEigenpair mu v.ofLp := by
  have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
    have hv0 : v = 0 := WithLp.ofLp_injective 2 h0
    exact one_ne_zero (hv.symm.trans (by rw [hv0, norm_zero]))
  have hdot : v.ofLp ⬝ᵥ v.ofLp = 1 := by rw [dotProduct_ofLp_self, hv, one_pow]
  rw [isEuclidEigenpair_iff_isEigenpair, isEigenpair_iff, isZEigenpair_iff]
  exact ⟨fun h ↦ ⟨hdot, h.2⟩, fun h ↦ ⟨hv_ne, h.2⟩⟩
/-- Uniqueness of the eigenvalue `mu` for a given Euclidean eigenvector `v`. -/
theorem IsEuclidEigenpair.eq_of_isEuclidEigenpair {T : CubicTensor d n ℝ} {mu₁ mu₂ : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h₁ : IsEuclidEigenpair T mu₁ v)
    (h₂ : IsEuclidEigenpair T mu₂ v) : mu₁ = mu₂ :=
  ((isEuclidEigenpair_iff_isEigenpair T mu₁ v).mp h₁).eq_of_isEigenpair
    ((isEuclidEigenpair_iff_isEigenpair T mu₂ v).mp h₂)
/-- If `(mu, v)` is a Euclidean eigenpair with `mu ≠ 0`, then `euclidVecContract T v ≠ 0`. -/
theorem IsEuclidEigenpair.euclidVecContract_ne_zero {T : CubicTensor d n ℝ} {mu : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsEuclidEigenpair T mu v) (hmu : mu ≠ 0) :
    euclidVecContract T v ≠ 0 := by
  rw [h.euclidVecContract_eq]; exact smul_ne_zero hmu h.ne_zero
/-- For `1 ≤ d` and a unit-norm Euclidean eigenpair `(mu, v)`, `T.homogForm v.ofLp = mu`. -/
theorem IsEuclidEigenpair.homogForm_eq_of_norm_eq_one (hd : 1 ≤ d) {T : CubicTensor d n ℝ}
    {mu : ℝ} {v : EuclideanSpace ℝ (Fin n)} (h : IsEuclidEigenpair T mu v) (hv : ‖v‖ = 1) :
    T.homogForm v.ofLp = mu := by
  rw [← inner_euclidVecContract_self hd, h.euclidVecContract_eq, inner_smul_right,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
/-- Negating the tensor negates the eigenvalue of any Euclidean eigenpair. -/
theorem IsEuclidEigenpair.neg_tensor {T : CubicTensor d n ℝ} {mu : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsEuclidEigenpair T mu v) :
    IsEuclidEigenpair (-T) (-mu) v :=
  ⟨h.1, by rw [euclidVecContract_neg, h.2, neg_smul]⟩
/-- For odd order `d`, negating a Euclidean eigenvector negates its eigenvalue. -/
theorem IsEuclidEigenpair.neg_vec_of_odd (hodd : Odd d) {T : CubicTensor d n ℝ} {mu : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsEuclidEigenpair T mu v) :
    IsEuclidEigenpair T (-mu) (-v) :=
  ⟨neg_ne_zero.mpr h.1, by rw [euclidVecContract_neg_right_of_odd hodd, h.2, neg_smul_neg]⟩
/-- For even order `d`, negating a Euclidean eigenvector preserves its eigenvalue. -/
theorem IsEuclidEigenpair.neg_vec_of_even (heven : Even d) {T : CubicTensor d n ℝ} {mu : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (h : IsEuclidEigenpair T mu v) :
    IsEuclidEigenpair T mu (-v) :=
  ⟨neg_ne_zero.mpr h.1, by rw [euclidVecContract_neg_right_of_even heven, h.2, smul_neg]⟩

end EuclidEig

end Eigenvectors

end Papers.arxiv_2111_06880

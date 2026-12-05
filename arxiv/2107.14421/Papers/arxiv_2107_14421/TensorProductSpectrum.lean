module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14421.Defs
public import Papers.arxiv_2107_14421.Preliminaries
public import Papers.arxiv_2107_14421.LexiProductExample
public import Papers.arxiv_2107_14421.TensorProductExample
public import PaperLib.Combinatorics.SimpleGraph.PerfectMatchingHamiltonian.Prism
import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
import PaperLib.Combinatorics.SimpleGraph.Spectrum
import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tensor-Product $2 \pi^2$ Asymptotic Gap Family: Spectrum & Asymptotics

This module completes Section 6.1 of Yueheng Zhang's "On the principal eigenvector of a graph"
(`arXiv:2107.14421`) by computing the characteristic polynomial, second-largest adjacency
eigenvalue, algebraic connectivity, and $2 \pi^2$ asymptotic spectral-gap families for
`tensorPrismLex r m := C_r ⊗ ((Prism_3) ∘ K̄_m)` under standard Lean axioms:

1. **Characteristic polynomials**: `charpoly_adjMatrix_prismGraph_three`,
   `charpoly_adjMatrix_prismLex`, and `charpoly_adjMatrix_tensorPrismLex`.
2. **Second eigenvalue and algebraic connectivity**: `secondAdjEigenvalue_tensorPrismLex` and
   `algebraicConnectivity_tensorPrismLex` for `8 ≤ r` and `1 ≤ m`.
3. **Asymptotic $2 \pi^2$ spectral-gap families**:
   `exists_tensorPrismLex_sqrt_family` ($t = 1 / 2$),
   `exists_tensorPrismLex_family_of_t` ($0 < t < 1$),
   `exists_connected_regular_sqrt_two_pi_sq`, and `exists_connected_regular_two_pi_sq_of_t`.
-/

public section

namespace Papers.arxiv_2107_14421

open PaperLib
open scoped Matrix Kronecker Polynomial

/-! ### 1. Characteristic Polynomials of `prismGraph 3`, `prismLex m`, and `tensorPrismLex r m` -/

section CharacteristicPolynomials

private lemma adjMatrix_tensorProd_eq {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (R : Type*) [Semiring R] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.tensorProd H).adjMatrix R = (G.adjMatrix R) ⊗ₖ (H.adjMatrix R) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  by_cases hG : G.Adj u₁ u₂ <;> by_cases hH : H.Adj v₁ v₂ <;>
    simp [SimpleGraph.adjMatrix_apply, hG, hH]

private lemma splits_multiset_prod_X_sub_C (M : Multiset ℝ) :
    (M.map fun a ↦ Polynomial.X - Polynomial.C a).prod.Splits := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]; exact (Polynomial.Splits.X_sub_C a).mul ih

private lemma prod_map_product_replicate_zero (s : Multiset ℝ) (k : ℕ) :
    ((s ×ˢ Multiset.replicate k (0 : ℝ)).map
        fun pq : ℝ × ℝ ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2)).prod =
      Polynomial.X ^ (k * Multiset.card s) := by
  have hrep :
      ((s ×ˢ Multiset.replicate k (0 : ℝ)).map
          fun pq : ℝ × ℝ ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2)) =
        Multiset.replicate (k * Multiset.card s) Polynomial.X := by
    refine Multiset.eq_replicate.mpr ⟨by simp [Multiset.card_product, mul_comm], fun q hq ↦ ?_⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Multiset.mem_map.mp hq
    have hb : b = 0 := Multiset.eq_of_mem_replicate (Multiset.mem_product.mp hab).2
    rw [hb, mul_zero, Polynomial.C_0, sub_zero]
  rw [hrep, Multiset.prod_replicate]

private lemma prod_prod_X_sub_C_mul_comm (s t : Multiset ℝ) :
    (s.map fun a ↦ (t.map fun b ↦ Polynomial.X - Polynomial.C (a * b)).prod).prod =
      (t.map fun b ↦ (s.map fun a ↦ Polynomial.X - Polynomial.C (a * b)).prod).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.prod_map_mul, mul_comm]

private lemma charpoly_adjMatrix_cycleGraph_three :
    ((SimpleGraph.cycleGraph 3).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X + Polynomial.C 1) ^ 2 := by
  rw [charpoly_adjMatrix_cycleGraph (by decide : 3 ≤ 3), Fin.prod_univ_three]
  have h0 : Real.cos (2 * Real.pi * ((0 : Fin 3) : ℝ) / ((3 : ℕ) : ℝ)) = 1 := by simp
  have h1 : Real.cos (2 * Real.pi * ((1 : Fin 3) : ℝ) / ((3 : ℕ) : ℝ)) = -(1 / 2) := by
    rw [show 2 * Real.pi * ((1 : Fin 3) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
      simp; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h2 : Real.cos (2 * Real.pi * ((2 : Fin 3) : ℝ) / ((3 : ℕ) : ℝ)) = -(1 / 2) := by
    have hval : ((2 : Fin 3) : ℝ) = 2 := Nat.cast_ofNat
    rw [hval, show 2 * Real.pi * 2 / ((3 : ℕ) : ℝ) =
      2 * Real.pi - (Real.pi - Real.pi / 3) by simp; ring,
      Real.cos_two_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [h0, h1, h2]
  simp only [mul_one, mul_neg, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), map_neg, map_one]
  ring

private lemma charpoly_adjMatrix_top_bool :
    ((⊤ : SimpleGraph Bool).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) := by
  let e : Bool ≃ Fin 2 :=
    { toFun := fun b ↦ if b then 1 else 0
      invFun := fun i ↦ i == 1
      left_inv := by decide
      right_inv := by decide }
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j ↦ if i = j then 0 else 1)
  have hre : Matrix.reindex e e ((⊤ : SimpleGraph Bool).adjMatrix ℝ) = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, A]
  have htr : A.trace = 0 := by rw [Matrix.trace_fin_two]; simp [A]
  have hdet : A.det = -1 := by rw [Matrix.det_fin_two]; simp [A]
  rw [← Matrix.charpoly_reindex e, hre, Matrix.charpoly_fin_two, htr, hdet]
  simp only [Polynomial.C_0, zero_mul, sub_zero, map_neg, map_one]; ring

/-- The characteristic polynomial of `(SimpleGraph.prismGraph 3).adjMatrix ℝ` is
`(X - C 3) * (X - C 1) * X ^ 2 * (X + C 2) ^ 2`. -/
theorem charpoly_adjMatrix_prismGraph_three :
    ((SimpleGraph.prismGraph 3).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 1) *
        Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C 2) ^ 2 := by
  have hadj : (SimpleGraph.prismGraph 3).adjMatrix ℝ =
      ((SimpleGraph.cycleGraph 3).adjMatrix ℝ).kroneckerSum
        ((⊤ : SimpleGraph Bool).adjMatrix ℝ) := by
    rw [show (SimpleGraph.prismGraph 3).adjMatrix ℝ =
        (SimpleGraph.cycleGraph 3 □ (⊤ : SimpleGraph Bool)).adjMatrix ℝ by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [SimpleGraph.adjMatrix_apply],
      SimpleGraph.adjMatrix_boxProd]
  let MC : Multiset ℝ := (2 : ℝ) ::ₘ (-1 : ℝ) ::ₘ (-1 : ℝ) ::ₘ 0
  let MK : Multiset ℝ := (1 : ℝ) ::ₘ (-1 : ℝ) ::ₘ 0
  have hC : ((SimpleGraph.cycleGraph 3).adjMatrix ℝ).charpoly =
      (MC.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [charpoly_adjMatrix_cycleGraph_three]
    simp only [MC, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
      Multiset.prod_zero, mul_one, map_neg, map_one, sub_eq_add_neg]; ring
  have hK : ((⊤ : SimpleGraph Bool).adjMatrix ℝ).charpoly =
      (MK.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [charpoly_adjMatrix_top_bool]
    simp only [MK, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
      Multiset.prod_zero, mul_one, map_neg, map_one, sub_eq_add_neg]; ring
  rw [hadj, Matrix.charpoly_kroneckerSum_of_splits
      (hC ▸ splits_multiset_prod_X_sub_C MC) (hK ▸ splits_multiset_prod_X_sub_C MK),
    hC, hK, Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C]
  simp only [MC, MK, Multiset.cons_product, Multiset.zero_product, Multiset.add_zero,
    Multiset.map_add, Multiset.prod_add, Multiset.map_cons, Multiset.map_zero,
    Multiset.prod_cons, Multiset.prod_zero]
  norm_num; ring

/-- The characteristic polynomial of `(prismLex m).adjMatrix ℝ` for `1 ≤ m` is
`(X - C (3 * m)) * (X - C m) * (X + C (2 * m)) ^ 2 * X ^ (6 * m - 4)`. -/
theorem charpoly_adjMatrix_prismLex {m : ℕ} (hm : 1 ≤ m) :
    ((prismLex m).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (3 * (m : ℝ))) * (Polynomial.X - Polynomial.C (m : ℝ)) *
        (Polynomial.X + Polynomial.C (2 * (m : ℝ))) ^ 2 * Polynomial.X ^ (6 * m - 4) := by
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hadj : (prismLex m).adjMatrix ℝ = (SimpleGraph.prismGraph 3).adjMatrix ℝ ⊗ₖ J := by
    rw [show (prismLex m).adjMatrix ℝ =
        ((SimpleGraph.prismGraph 3).lexProd (⊥ : SimpleGraph (Fin m))).adjMatrix ℝ by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [SimpleGraph.adjMatrix_apply],
      adjMatrix_lexProd (R := ℝ) (SimpleGraph.prismGraph 3) (⊥ : SimpleGraph (Fin m)),
      show (⊥ : SimpleGraph (Fin m)).adjMatrix ℝ = 0 by
        ext i j; simp [SimpleGraph.adjMatrix_apply],
      Matrix.kronecker_zero, add_zero]
  let MP : Multiset ℝ :=
    (3 : ℝ) ::ₘ (1 : ℝ) ::ₘ (0 : ℝ) ::ₘ (0 : ℝ) ::ₘ (-2 : ℝ) ::ₘ (-2 : ℝ) ::ₘ 0
  let MJ : Multiset ℝ := (m : ℝ) ::ₘ Multiset.replicate (m - 1) (0 : ℝ)
  have hP : ((SimpleGraph.prismGraph 3).adjMatrix ℝ).charpoly =
      (MP.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [charpoly_adjMatrix_prismGraph_three]
    simp only [MP, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
      Multiset.prod_zero, mul_one, Polynomial.C_0, map_neg, map_ofNat, sub_eq_add_neg]; ring
  have hJ : J.charpoly = (MJ.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [charpoly_allOnesMatrix hm]
    simp only [MJ, Multiset.map_cons, Multiset.map_replicate, Multiset.prod_cons,
      Multiset.prod_replicate, Polynomial.C_0, sub_zero]
  rw [hadj, Matrix.charpoly_kronecker_of_splits
      (hP ▸ splits_multiset_prod_X_sub_C MP) (hJ ▸ splits_multiset_prod_X_sub_C MJ),
    hP, hJ, Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C,
    Multiset.product_cons, Multiset.map_add, Multiset.prod_add, prod_map_product_replicate_zero]
  have hfirst :
      ((MP.map fun a : ℝ ↦ (a, (m : ℝ))).map
          fun pq : ℝ × ℝ ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2)).prod =
        (Polynomial.X - Polynomial.C (3 * (m : ℝ))) * (Polynomial.X - Polynomial.C (m : ℝ)) *
          (Polynomial.X + Polynomial.C (2 * (m : ℝ))) ^ 2 * Polynomial.X ^ 2 := by
    simp only [MP, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero]
    norm_num; ring
  rw [hfirst, show Multiset.card MP = 6 by decide, mul_assoc, ← pow_add,
    show 2 + (m - 1) * 6 = 6 * m - 4 by omega]

/-- Characteristic polynomial of `(tensorPrismLex r m).adjMatrix ℝ` for `3 ≤ r` and `1 ≤ m`. -/
theorem charpoly_adjMatrix_tensorPrismLex {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) :
    ((tensorPrismLex r m).adjMatrix ℝ).charpoly =
      (∏ j : Fin r,
        ((Polynomial.X -
            Polynomial.C (6 * (m : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ)))) *
          (Polynomial.X -
            Polynomial.C (2 * (m : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ)))) *
          (Polynomial.X +
            Polynomial.C (4 * (m : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ)))) ^ 2)) *
        Polynomial.X ^ ((6 * m - 4) * r) := by
  have hadj : (tensorPrismLex r m).adjMatrix ℝ =
      (SimpleGraph.cycleGraph r).adjMatrix ℝ ⊗ₖ (prismLex m).adjMatrix ℝ := by
    rw [show (tensorPrismLex r m).adjMatrix ℝ =
        ((SimpleGraph.cycleGraph r).tensorProd (prismLex m)).adjMatrix ℝ by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [SimpleGraph.adjMatrix_apply],
      adjMatrix_tensorProd_eq]
  let f : Fin r → ℝ := fun j ↦ 2 * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ))
  let MC : Multiset ℝ := Finset.univ.val.map f
  let P0 : Multiset ℝ :=
    (3 * (m : ℝ)) ::ₘ (m : ℝ) ::ₘ (-2 * (m : ℝ)) ::ₘ (-2 * (m : ℝ)) ::ₘ 0
  let MP : Multiset ℝ := P0 + Multiset.replicate (6 * m - 4) (0 : ℝ)
  have hC : ((SimpleGraph.cycleGraph r).adjMatrix ℝ).charpoly =
      (MC.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [charpoly_adjMatrix_cycleGraph hr, Multiset.map_map]; rfl
  have hP : ((prismLex m).adjMatrix ℝ).charpoly =
      (MP.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [charpoly_adjMatrix_prismLex hm]
    simp only [MP, P0, Multiset.map_add, Multiset.prod_add, Multiset.map_cons, Multiset.map_zero,
      Multiset.prod_cons, Multiset.prod_zero, Multiset.map_replicate, Multiset.prod_replicate,
      Polynomial.C_0, mul_one, map_mul, map_neg, map_ofNat, sub_eq_add_neg]; ring
  rw [hadj, Matrix.charpoly_kronecker_of_splits
      (hC ▸ splits_multiset_prod_X_sub_C MC) (hP ▸ splits_multiset_prod_X_sub_C MP),
    hC, hP, Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C,
    Multiset.product_add, Multiset.map_add, Multiset.prod_add, prod_map_product_replicate_zero,
    show Multiset.card MC = r by simp [MC]]
  congr 1
  have hsingle : ∀ c : ℝ,
      (MC.map fun a ↦ Polynomial.X - Polynomial.C (a * c)).prod =
        ∏ j : Fin r, (Polynomial.X - Polynomial.C (c * f j)) := fun c ↦ by
    have hmc : (MC.map fun a ↦ Polynomial.X - Polynomial.C (a * c)) =
        Finset.univ.val.map (fun j ↦ Polynomial.X - Polynomial.C (c * f j)) := by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun j _ ↦ by dsimp; rw [mul_comm]
    rw [hmc]; rfl
  rw [Multiset.prod_map_product_eq_prod_prod, prod_prod_X_sub_C_mul_comm]
  change (P0.map fun b ↦ (MC.map fun a ↦ Polynomial.X - Polynomial.C (a * b)).prod).prod = _
  simp only [P0, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
    mul_one, hsingle]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp [f]; simp only [map_mul, map_neg, map_ofNat]; ring

end CharacteristicPolynomials

/-! ### 2. Second Adjacency Eigenvalue and Algebraic Connectivity -/

section SecondEigenvalueAndGap

private lemma cos_two_pi_div_ge_cos_pi_div_four {r : ℕ} (hr : 8 ≤ r) :
    Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr8 : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  refine Real.strictAntiOn_cos.antitoneOn ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_
  · rw [div_le_iff₀ hr_pos]; nlinarith [Real.pi_pos]
  · linarith [Real.pi_pos]
  · rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 4)]; nlinarith [Real.pi_pos]

private lemma cos_two_pi_mul_le_cos_two_pi_div_tensor {r : ℕ} (hr : 8 ≤ r) (j : Fin r)
    (hj : j.val ≠ 0) :
    Real.cos (2 * Real.pi * (j.val : ℝ) / (r : ℝ)) ≤ Real.cos (2 * Real.pi / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hfirst : ∀ q : ℕ, 1 ≤ q → 2 * q ≤ r →
      Real.cos (2 * Real.pi * (q : ℝ) / (r : ℝ)) ≤ Real.cos (2 * Real.pi / (r : ℝ)) := by
    intro q hq1 hq2
    refine Real.strictAntiOn_cos.antitoneOn ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_
    · rw [div_le_iff₀ hr_pos]
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      nlinarith [Real.pi_pos]
    · rw [div_le_iff₀ hr_pos]
      have h2q : (2 : ℝ) * (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hq2
      nlinarith [Real.pi_pos]
    · rw [div_le_div_iff_of_pos_right hr_pos]
      have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      nlinarith [Real.pi_pos]
  by_cases hhalf : 2 * j.val ≤ r
  · exact hfirst j.val (Nat.pos_of_ne_zero hj) hhalf
  · have hq_cast : ((r - j.val : ℕ) : ℝ) = (r : ℝ) - (j.val : ℝ) := Nat.cast_sub j.isLt.le
    rw [show 2 * Real.pi * (j.val : ℝ) / (r : ℝ) =
        2 * Real.pi - 2 * Real.pi * ((r - j.val : ℕ) : ℝ) / (r : ℝ) by
      rw [hq_cast]; field_simp [hr_pos.ne']; ring, Real.cos_two_pi_sub]
    exact hfirst (r - j.val) (by omega) (by omega)

/-- For `8 ≤ r` and `1 ≤ m`, the second-largest adjacency eigenvalue of `tensorPrismLex r m` is
`6 * m * cos (2π / r)`. -/
theorem secondAdjEigenvalue_tensorPrismLex {r m : ℕ} (hr : 8 ≤ r) (hm : 1 ≤ m) :
    (tensorPrismLex r m).adjEigenvalues ⟨1, by simp; nlinarith⟩ =
      6 * (m : ℝ) * Real.cos (2 * Real.pi / (r : ℝ)) := by
  let G := tensorPrismLex r m
  have hcard : Fintype.card (Fin r × ((Fin 3 × Bool) × Fin m)) = r * (6 * m) :=
    card_tensorPrismLex r m
  have : NeZero (Fintype.card (Fin r × ((Fin 3 × Bool) × Fin m))) := ⟨by rw [hcard]; nlinarith⟩
  let i0 : Fin (Fintype.card (Fin r × ((Fin 3 × Bool) × Fin m))) := ⟨0, by rw [hcard]; nlinarith⟩
  let i1 : Fin (Fintype.card (Fin r × ((Fin 3 × Bool) × Fin m))) := ⟨1, by rw [hcard]; nlinarith⟩
  let μ : ℝ := 6 * (m : ℝ) * Real.cos (2 * Real.pi / (r : ℝ))
  let f6 : Fin r → ℝ := fun j ↦ 6 * (m : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ))
  let f2 : Fin r → ℝ := fun j ↦ 2 * (m : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ))
  let fm4 : Fin r → ℝ := fun j ↦ -4 * (m : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ))
  let rootsM : Multiset ℝ :=
    (Finset.univ.val.map f6) + (Finset.univ.val.map f2) +
      (Finset.univ.val.map fm4) + (Finset.univ.val.map fm4) +
      Multiset.replicate ((6 * m - 4) * r) (0 : ℝ)
  have hG_roots : Multiset.map G.adjEigenvalues Finset.univ.val = rootsM := by
    have hpoly : (G.adjMatrix ℝ).charpoly =
        (rootsM.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [charpoly_adjMatrix_tensorPrismLex (by omega) hm]
      simp only [rootsM, Multiset.map_add, Multiset.prod_add, Multiset.map_map,
        Multiset.map_replicate, Multiset.prod_replicate, Polynomial.C_0, sub_zero,
        Function.comp_def]
      change _ = (∏ j : Fin r, (Polynomial.X - Polynomial.C (f6 j))) *
          (∏ j : Fin r, (Polynomial.X - Polynomial.C (f2 j))) *
          (∏ j : Fin r, (Polynomial.X - Polynomial.C (fm4 j))) *
          (∏ j : Fin r, (Polynomial.X - Polynomial.C (fm4 j))) *
          Polynomial.X ^ ((6 * m - 4) * r)
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ ?_)
      dsimp [f6, f2, fm4]; simp only [map_mul, map_neg, map_ofNat]; ring
    rw [← G.roots_charpoly_adjMatrix_real, hpoly, Polynomial.roots_multiset_prod_X_sub_C]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h23 : (2 : ℝ) / 3 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) / 3 * 2 = 4 / 3 by ring, Real.lt_sqrt (by norm_num)]; norm_num
  have hcos_lb : (2 : ℝ) / 3 < Real.cos (2 * Real.pi / (r : ℝ)) :=
    h23.trans_le (cos_two_pi_div_ge_cos_pi_div_four hr)
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have h4m_lt_μ : 4 * (m : ℝ) < μ := by dsimp [μ]; nlinarith
  have h2m_lt_μ : 2 * (m : ℝ) < μ := by linarith
  have hf2 : ∀ j, f2 j ≤ 2 * (m : ℝ) := fun j ↦ by
    dsimp [f2]; nlinarith [Real.cos_le_one (2 * Real.pi * (j : ℝ) / (r : ℝ))]
  have hfm4 : ∀ j, fm4 j ≤ 4 * (m : ℝ) := fun j ↦ by
    dsimp [fm4]; nlinarith [Real.neg_one_le_cos (2 * Real.pi * (j : ℝ) / (r : ℝ))]
  have h_all_le_6m : ∀ x ∈ rootsM, x ≤ 6 * (m : ℝ) := by
    intro x hx; simp only [rootsM, Multiset.mem_add] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
      nlinarith [Real.cos_le_one (2 * Real.pi * (j : ℝ) / (r : ℝ))]
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx; linarith [hf2 j]
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx; linarith [hfm4 j]
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx; linarith [hfm4 j]
    · rw [Multiset.eq_of_mem_replicate hx]; positivity
  let r0 : Fin r := ⟨0, by omega⟩
  have hf6_0 : f6 r0 = 6 * (m : ℝ) := by simp [f6, r0]
  have h0_eq : G.adjEigenvalues i0 = 6 * (m : ℝ) := by
    refine le_antisymm (h_all_le_6m _ (hG_roots ▸ Multiset.mem_map_of_mem _
      (Finset.mem_val.mpr (Finset.mem_univ _)))) ?_
    have hmem : (6 * (m : ℝ)) ∈ rootsM := by
      simp only [rootsM, Multiset.mem_add]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Multiset.mem_map.mpr
        ⟨r0, Finset.mem_val.mpr (Finset.mem_univ _), hf6_0⟩))))
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp (hG_roots ▸ hmem)
    exact hk ▸ G.adjEigenvalues_antitone (Fin.zero_le k)
  have hU_erase : ∀ {α : Type} [Fintype α] [DecidableEq α] (x : α),
      (Finset.univ : Finset α).val = x ::ₘ (Finset.univ.erase x).val := fun x ↦ by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase x Finset.univ),
      Finset.insert_erase (Finset.mem_univ x)]
  let restM : Multiset ℝ :=
    ((Finset.univ.erase r0).val.map f6) + (Finset.univ.val.map f2) +
      (Finset.univ.val.map fm4) + (Finset.univ.val.map fm4) +
      Multiset.replicate ((6 * m - 4) * r) (0 : ℝ)
  have hrest_eq : (Finset.univ.erase i0).val.map G.adjEigenvalues = restM := by
    have hsplit := hG_roots
    rw [hU_erase i0, Multiset.map_cons, h0_eq] at hsplit
    have hmap6 : Finset.univ.val.map f6 = (6 * (m : ℝ)) ::ₘ (Finset.univ.erase r0).val.map f6 := by
      rw [hU_erase r0, Multiset.map_cons, hf6_0]
    rw [show rootsM = (6 * (m : ℝ)) ::ₘ restM by
      simp only [rootsM, restM, hmap6, Multiset.cons_add]] at hsplit
    exact add_left_cancel (by simpa only [← Multiset.singleton_add] using hsplit)
  have h_rest_le_μ : ∀ x ∈ restM, x ≤ μ := by
    intro x hx; simp only [restM, Multiset.mem_add] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
      have hj0 : j.val ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1 (Fin.ext (by simp [r0, h]))
      exact mul_le_mul_of_nonneg_left
        (cos_two_pi_mul_le_cos_two_pi_div_tensor hr j hj0) (by positivity)
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx; exact (hf2 j).trans h2m_lt_μ.le
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx; exact (hfm4 j).trans h4m_lt_μ.le
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx; exact (hfm4 j).trans h4m_lt_μ.le
    · rw [Multiset.eq_of_mem_replicate hx]; exact hμ_pos.le
  have hi1_mem : i1 ∈ (Finset.univ.erase i0).val := Finset.mem_val.mpr
    (Finset.mem_erase.mpr ⟨fun h ↦ by simpa [i1, i0] using congrArg Fin.val h, Finset.mem_univ _⟩)
  have hr1_mem : (⟨1, by omega⟩ : Fin r) ∈ (Finset.univ.erase r0).val := Finset.mem_val.mpr
    (Finset.mem_erase.mpr ⟨fun h ↦ by simpa [r0] using congrArg Fin.val h, Finset.mem_univ _⟩)
  refine le_antisymm (h_rest_le_μ _ (hrest_eq ▸ Multiset.mem_map_of_mem _ hi1_mem)) ?_
  have hμ_mem : μ ∈ (Finset.univ.erase i0).val.map G.adjEigenvalues := by
    rw [hrest_eq]; simp only [restM, Multiset.mem_add]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Multiset.mem_map.mpr
      ⟨⟨1, by omega⟩, hr1_mem, by simp [f6, μ]⟩))))
  obtain ⟨k, hk_mem, hk_eq⟩ := Multiset.mem_map.mp hμ_mem
  have hk_ne : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_val.mp hk_mem)).1
  exact hk_eq.symm.trans_le (G.adjEigenvalues_antitone (by
    change 1 ≤ k.val; have hk0 : k.val ≠ 0 := fun h ↦ hk_ne (Fin.ext h); omega))

/-- For `8 ≤ r` and `1 ≤ m`, the algebraic connectivity of `tensorPrismLex r m` equals
`6 * m * (1 - cos (2π / r))`. -/
theorem algebraicConnectivity_tensorPrismLex {r m : ℕ} (hr : 8 ≤ r) (hm : 1 ≤ m) :
    (tensorPrismLex r m).algebraicConnectivity =
      6 * (m : ℝ) * (1 - Real.cos (2 * Real.pi / (r : ℝ))) := by
  have : Nontrivial (Fin r × ((Fin 3 × Bool) × Fin m)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_tensorPrismLex]; nlinarith)
  rw [IsRegularOfDegree.algebraicConnectivity_eq_sub_secondAdjEigenvalue
    (isRegularOfDegree_tensorPrismLex (by omega : 3 ≤ r) hm),
    secondAdjEigenvalue_tensorPrismLex hr hm]
  push_cast; ring

end SecondEigenvalueAndGap

/-! ### 3. Tensor-Product $2 \pi^2$ Asymptotic Spectral-Gap Families -/

section AsymptoticFamilies

private lemma rpow_one_add_le_self_tensor {a u : ℝ} (ha : 0 ≤ a) (hu1 : u ≤ 1) :
    (1 + a) ^ u ≤ 1 + a := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + a) hu1

private lemma inv_rpow_le_two_mul_of_rpow_le_tensor {R N α : ℝ} (e u : ℝ) (hR : 0 < R)
    (hN : 0 < N) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hrel : (1 + α) * u = e)
    (hN_le : N ≤ 2 * R ^ (1 + α)) :
    R ^ (-e) ≤ 2 * N ^ (-u) := by
  have hpow := Real.rpow_le_rpow hN.le hN_le hu0
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le, hrel] at hpow
  have h2u : (2 : ℝ) ^ u ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hu1
  have hmul : N ^ u ≤ 2 * R ^ e :=
    hpow.trans (mul_le_mul_of_nonneg_right h2u (Real.rpow_nonneg hR.le _))
  rw [Real.rpow_neg hR.le, Real.rpow_neg hN.le, inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos hN _)]
  linarith

private lemma tensorPrismLex_algConn_sub_taylor {r m : ℕ} (hr : 8 ≤ r) (hm : 1 ≤ m)
    (target : ℝ) :
    |(tensorPrismLex r m).algebraicConnectivity - 2 * Real.pi ^ 2 * target| ≤
      2 * Real.pi ^ 2 * |6 * (m : ℝ) / (r : ℝ) ^ 2 - target| +
        2 / 3 * Real.pi ^ 4 * (6 * (m : ℝ) / (r : ℝ) ^ 2) * (r : ℝ) ^ (-2 : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have htay := two_mul_one_sub_cos_taylor (by omega : 1 ≤ r)
  let δ : ℝ := 2 * (1 - Real.cos (2 * Real.pi / (r : ℝ))) - 4 * Real.pi ^ 2 / (r : ℝ) ^ 2
  have hδ : |δ| ≤ 2 ^ 5 * Real.pi ^ 4 / (24 * (r : ℝ) ^ 4) := by
    dsimp [δ]; rw [abs_sub_comm]; exact abs_le.mpr ⟨by linarith [htay.1], htay.2.le⟩
  rw [algebraicConnectivity_tensorPrismLex hr hm,
    show 6 * (m : ℝ) * (1 - Real.cos (2 * Real.pi / (r : ℝ))) - 2 * Real.pi ^ 2 * target =
      2 * Real.pi ^ 2 * (6 * (m : ℝ) / (r : ℝ) ^ 2 - target) + (3 * (m : ℝ)) * δ by
        dsimp [δ]; field_simp [hr_pos.ne']; ring]
  have htri := abs_add_le (2 * Real.pi ^ 2 * (6 * (m : ℝ) / (r : ℝ) ^ 2 - target))
    ((3 * (m : ℝ)) * δ)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi ^ 2),
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * (m : ℝ))] at htri
  have hR_neg2 : 1 / (r : ℝ) ^ 2 = (r : ℝ) ^ (-2 : ℝ) := by
    rw [one_div, ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_neg hr_pos.le]; norm_num
  have hterm2 : (3 * (m : ℝ)) * |δ| ≤
      2 / 3 * Real.pi ^ 4 * (6 * (m : ℝ) / (r : ℝ) ^ 2) * (r : ℝ) ^ (-2 : ℝ) :=
    (mul_le_mul_of_nonneg_left hδ (by positivity)).trans_eq
      (by rw [← hR_neg2]; field_simp [hr_pos.ne']; ring)
  linarith

private lemma tensorPrismLex_seq_basic {r m n : ℕ → ℕ} (hr8 : ∀ k, 8 ≤ r k)
    (hm : ∀ k, 1 ≤ m k) (hk_le : ∀ k, k ≤ r k)
    (hn : ∀ k, n k = Fintype.card (Fin (r k) × ((Fin 3 × Bool) × Fin (m k))))
    (heven_r : ∀ k, Even (r k)) (hdiv2 : ∀ k, r k = 2 * (r k / 2)) :
    (∀ k, (0 : ℝ) < (r k : ℝ)) ∧
      (∀ k, (tensorPrismLex (r k) (m k)).Connected) ∧
      (∀ k, (tensorPrismLex (r k) (m k)).IsRegularOfDegree (6 * m k)) ∧
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      (∀ k, ((tensorPrismLex (r k) (m k)).diam : ℝ) = (r k : ℝ) / 2) := by
  have hr_pos : ∀ k, (0 : ℝ) < (r k : ℝ) := fun k ↦
    by exact_mod_cast (by have := hr8 k; omega : 0 < r k)
  refine ⟨hr_pos, fun k ↦ connected_tensorPrismLex (hr8 k) (heven_r k) (hm k),
    fun k ↦ isRegularOfDegree_tensorPrismLex (by have := hr8 k; omega) (hm k), ?_, fun k ↦ ?_⟩
  · refine Filter.tendsto_atTop_mono (fun k ↦ ?_) Filter.tendsto_id
    rw [hn k, card_tensorPrismLex]; have hm1 := hm k
    exact (hk_le k).trans (Nat.le_mul_of_pos_right _ (by omega))
  · rw [diam_tensorPrismLex (hr8 k) (heven_r k) (hm k)]
    have hmul : (r k : ℝ) = 2 * ((r k / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv2 k
    linarith

private lemma diam_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.diam = G.diam := by
  have hediam : H.ediam = G.ediam := by
    rw [SimpleGraph.ediam_eq_iSup_iSup_edist, SimpleGraph.ediam_eq_iSup_iSup_edist,
      ← Equiv.iSup_comp e.toEquiv]
    exact iSup_congr fun u ↦ (Equiv.iSup_comp e.toEquiv).symm.trans
      (iSup_congr fun v ↦ e.edist_eq u v)
  simp [SimpleGraph.diam, hediam]

private lemma isRegularOfDegree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) {d : ℕ}
    (hG : G.IsRegularOfDegree d) :
    H.IsRegularOfDegree d := fun w ↦ by
  rw [← e.apply_symm_apply w, e.degree_eq (e.symm w), hG (e.symm w)]

private lemma comap_fin_card_iso {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (G : ∀ k, SimpleGraph (V k)) (n : ℕ → ℕ) (hn : ∀ k, Fintype.card (V k) = n k) :
    ∃ (H : ∀ k, SimpleGraph (Fin (n k))) (_ : ∀ k, DecidableRel (H k).Adj),
      Nonempty (∀ k, H k ≃g G k) := by
  classical
  let e : ∀ k, Fin (n k) ≃ V k :=
    fun k ↦ Fintype.equivOfCardEq ((Fintype.card_fin (n k)).trans (hn k).symm)
  exact ⟨fun k ↦ SimpleGraph.comap (e k) (G k), fun k ↦ inferInstance,
    ⟨fun k ↦ SimpleGraph.Iso.comap (e k) (G k)⟩⟩

/-- Literal $t = 1 / 2$ proposition from Section 6.1: taking `r k = 6 * (k + 2)` and
`m k = 6 ^ 4 * (k + 2) ^ 5` so `n k = (6 * (k + 2)) ^ 6` yields connected `(6 * m k)`-regular
graphs `tensorPrismLex (r k) (m k)` with exact diameter `(1 / 2) * n ^ (1 / 6)` and algebraic
connectivity `2 * π ^ 2 * √n + O(√n * n ^ (-1 / 3))`. -/
theorem exists_tensorPrismLex_sqrt_family :
    let r : ℕ → ℕ := fun k ↦ 6 * (k + 2)
    let m : ℕ → ℕ := fun k ↦ 6 ^ 4 * (k + 2) ^ 5
    let n : ℕ → ℕ := fun k ↦ Fintype.card (Fin (r k) × ((Fin 3 × Bool) × Fin (m k)))
    ∃ C : ℝ, 0 < C ∧
      (∀ k, (tensorPrismLex (r k) (m k)).Connected) ∧
      (∀ k, (tensorPrismLex (r k) (m k)).IsRegularOfDegree (6 * m k)) ∧
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      (∀ k, ((tensorPrismLex (r k) (m k)).diam : ℝ) =
          (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 6)) ∧
      (∀ k, |(tensorPrismLex (r k) (m k)).algebraicConnectivity -
          2 * Real.pi ^ 2 * Real.sqrt (n k)| ≤
          C * Real.sqrt (n k) * (n k : ℝ) ^ (-(1 : ℝ) / 3)) := by
  intro r m n
  let C : ℝ := 2 / 3 * Real.pi ^ 4
  have hr8 : ∀ k, 8 ≤ r k := fun k ↦ by dsimp [r]; omega
  have hm1 : ∀ k, 1 ≤ m k := fun k ↦ Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  obtain ⟨hr_pos, hconn, hreg, htend, hdiam_r⟩ := tensorPrismLex_seq_basic
    hr8 hm1 (fun k ↦ by dsimp [r]; omega) (fun _ ↦ rfl)
    (fun k ↦ ⟨3 * (k + 2), by dsimp [r]; ring⟩) (fun k ↦ by dsimp [r]; omega)
  have hn_eq : ∀ k, (n k : ℝ) = (r k : ℝ) ^ 6 := fun k ↦ by
    dsimp [n, r, m]; rw [card_tensorPrismLex]; push_cast; ring
  have hsqrt_eq : ∀ k, Real.sqrt (n k : ℝ) = (r k : ℝ) ^ 3 := fun k ↦ by
    rw [hn_eq k, show (r k : ℝ) ^ 6 = ((r k : ℝ) ^ 3) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg _) 3)]
  refine ⟨C, by positivity, hconn, hreg, htend, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hpow : (n k : ℝ) ^ ((1 : ℝ) / 6) = (r k : ℝ) := by
      rw [hn_eq k, ← Real.rpow_natCast (r k : ℝ) 6, ← Real.rpow_mul (hr_pos k).le]; norm_num
    rw [hdiam_r k, hpow]; ring
  · have h6m : 6 * (m k : ℝ) / (r k : ℝ) ^ 2 = Real.sqrt (n k : ℝ) := by
      rw [hsqrt_eq k]; dsimp [r, m]; push_cast; field_simp [(hr_pos k).ne']; ring
    have hrn : (r k : ℝ) ^ (-2 : ℝ) = (n k : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [hn_eq k, ← Real.rpow_natCast (r k : ℝ) 6, ← Real.rpow_mul (hr_pos k).le]; norm_num
    refine (tensorPrismLex_algConn_sub_taylor (hr8 k) (hm1 k) (Real.sqrt (n k))).trans_eq ?_
    rw [h6m, hrn, sub_self, abs_zero, mul_zero, zero_add]

/-- Literal Proposition `lexi_product` from Section 6.1 (`0 < t < 1`): taking `r k = 2 * (k + 4)`
and `m k = ⌈(r k) ^ ((2 + t) / (1 - t)) / 6⌉` yields connected `(6 * m k)`-regular graphs
`tensorPrismLex (r k) (m k)` with `n k → ∞`, diameter
`(1 / 2) n ^ ((1 - t) / 3) (1 - O(n ^ (-(2 + t) / 3))) ≤ D ≤ (1 / 2) n ^ ((1 - t) / 3)`,
and algebraic connectivity `2 * π ^ 2 * n ^ t + O(n ^ t * n ^ ((2 * t - 2) / 3))`. -/
theorem exists_tensorPrismLex_family_of_t {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let r : ℕ → ℕ := fun k ↦ 2 * (k + 4)
    let m : ℕ → ℕ := fun k ↦ Nat.ceil ((r k : ℝ) ^ ((2 + t) / (1 - t)) / 6)
    let n : ℕ → ℕ := fun k ↦ Fintype.card (Fin (r k) × ((Fin 3 × Bool) × Fin (m k)))
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ k, (tensorPrismLex (r k) (m k)).Connected) ∧
      (∀ k, (tensorPrismLex (r k) (m k)).IsRegularOfDegree (6 * m k)) ∧
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      (∀ k, ((tensorPrismLex (r k) (m k)).diam : ℝ) ≤
          (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 - t) / 3)) ∧
      (∀ k, (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 - t) / 3) *
          (1 - C₁ * (n k : ℝ) ^ (-(2 + t) / 3)) ≤
          ((tensorPrismLex (r k) (m k)).diam : ℝ)) ∧
      (∀ k, |(tensorPrismLex (r k) (m k)).algebraicConnectivity -
          2 * Real.pi ^ 2 * (n k : ℝ) ^ t| ≤
          C₂ * (n k : ℝ) ^ t * (n k : ℝ) ^ ((2 * t - 2) / 3)) := by
  intro r m n
  let C₁ : ℝ := 12
  let C₂ : ℝ := 24 * Real.pi ^ 2 + 28 / 3 * Real.pi ^ 4
  have ht_sub : 0 < 1 - t := sub_pos.mpr ht1
  let α : ℝ := (2 + t) / (1 - t)
  have hα_pos : 0 < α := by positivity
  have h1addα : 1 + α = 3 / (1 - t) := by dsimp [α]; field_simp [ht_sub.ne']; ring
  have hr8 : ∀ k, 8 ≤ r k := fun k ↦ by dsimp [r]; omega
  have hm1 : ∀ k, 1 ≤ m k := fun k ↦
    Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos (by dsimp [r]; positivity) _) (by norm_num))
  obtain ⟨hr_pos, hconn, hreg, htend, hdiam_eq⟩ := tensorPrismLex_seq_basic
    hr8 hm1 (fun k ↦ by dsimp [r]; omega) (fun _ ↦ rfl)
    (fun k ↦ ⟨k + 4, by dsimp [r]; ring⟩) (fun k ↦ by dsimp [r]; omega)
  have hr1 : ∀ k, (1 : ℝ) ≤ (r k : ℝ) := fun k ↦
    by exact_mod_cast (by have := hr8 k; omega : 1 ≤ r k)
  have hn_cast : ∀ k, (n k : ℝ) = (r k : ℝ) * (6 * (m k : ℝ)) := fun k ↦ by
    dsimp [n]; rw [card_tensorPrismLex, Nat.cast_mul, Nat.cast_mul]; norm_num
  have hM_bounds : ∀ k, (r k : ℝ) ^ α ≤ 6 * (m k : ℝ) ∧ 6 * (m k : ℝ) < (r k : ℝ) ^ α + 6 :=
    fun k ↦ ⟨by linarith [Nat.le_ceil ((r k : ℝ) ^ α / 6)],
      by linarith [Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg (hr_pos k).le α)
        (by norm_num : (0 : ℝ) ≤ 6))]⟩
  have hfac_eq : ∀ k,
      (r k : ℝ) ^ (1 + α) * (1 + 6 * (r k : ℝ) ^ (-α)) = (r k : ℝ) * ((r k : ℝ) ^ α + 6) :=
    fun k ↦ by
      rw [mul_add, mul_one, show (r k : ℝ) ^ (1 + α) * (6 * (r k : ℝ) ^ (-α)) =
          6 * ((r k : ℝ) ^ (1 + α) * (r k : ℝ) ^ (-α)) by ring,
        ← Real.rpow_add (hr_pos k), show (1 + α) + -α = (1 : ℝ) by ring,
        Real.rpow_one, Real.rpow_add (hr_pos k), Real.rpow_one]; ring
  have hn_lower_pow : ∀ k, (r k : ℝ) ^ (1 + α) ≤ (n k : ℝ) := fun k ↦ by
    rw [Real.rpow_add (hr_pos k), Real.rpow_one, hn_cast k]
    exact mul_le_mul_of_nonneg_left (hM_bounds k).1 (hr_pos k).le
  have hn_upper_fac : ∀ k,
      (n k : ℝ) ≤ (r k : ℝ) ^ (1 + α) * (1 + 6 * (r k : ℝ) ^ (-α)) := fun k ↦ by
    rw [hfac_eq k, hn_cast k]; exact mul_le_mul_of_nonneg_left (hM_bounds k).2.le (hr_pos k).le
  have hn_upper_two : ∀ k, (n k : ℝ) ≤ 2 * (r k : ℝ) ^ (1 + α) := fun k ↦ by
    have h1α : 1 ≤ α := by dsimp [α]; rw [le_div_iff₀ ht_sub]; linarith
    have hR_pow_ge8 : (8 : ℝ) ≤ (r k : ℝ) ^ α :=
      (by exact_mod_cast hr8 k : (8 : ℝ) ≤ (r k : ℝ)).trans
        ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (hr1 k) h1α))
    have hmul : (r k : ℝ) * ((r k : ℝ) ^ α + 6) ≤ 2 * (r k : ℝ) ^ (1 + α) := by
      rw [Real.rpow_add (hr_pos k), Real.rpow_one]; nlinarith [hr_pos k]
    exact (hn_upper_fac k).trans ((hfac_eq k).symm ▸ hmul)
  have hn_ge1 : ∀ k, (1 : ℝ) ≤ (n k : ℝ) := fun k ↦ by
    exact_mod_cast (by
      dsimp [n]; rw [card_tensorPrismLex]; have := hr8 k; have := hm1 k; nlinarith : 1 ≤ n k)
  have hn_pos : ∀ k, (0 : ℝ) < (n k : ℝ) := fun k ↦ by linarith [hn_ge1 k]
  have hn_rpow_lower : ∀ {u e : ℝ}, 0 ≤ u → (1 + α) * u = e →
      ∀ k, (r k : ℝ) ^ e ≤ (n k : ℝ) ^ u := fun hu0 hrel k ↦ by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hr_pos k).le _) (hn_lower_pow k) hu0
    rwa [← Real.rpow_mul (hr_pos k).le, hrel] at hpow
  have hn_rpow_upper : ∀ {u e : ℝ}, 0 ≤ u → u ≤ 1 → (1 + α) * u = e →
      ∀ k, (n k : ℝ) ^ u ≤ (r k : ℝ) ^ e * (1 + 6 * (r k : ℝ) ^ (-α)) :=
    fun hu0 hu1 hrel k ↦ by
      have hpow := Real.rpow_le_rpow (hn_pos k).le (hn_upper_fac k) hu0
      rw [Real.mul_rpow (Real.rpow_nonneg (hr_pos k).le _) (by positivity),
        ← Real.rpow_mul (hr_pos k).le, hrel] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_left
        (rpow_one_add_le_self_tensor (by positivity) hu1) (Real.rpow_nonneg (hr_pos k).le _))
  have h1t_rel : (1 + α) * ((1 - t) / 3) = 1 := by rw [h1addα]; field_simp [ht_sub.ne']
  refine ⟨C₁, C₂, by norm_num, by positivity, hconn, hreg, htend, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_⟩
  · have h := hn_rpow_lower (by positivity) h1t_rel k
    rw [Real.rpow_one] at h; rw [hdiam_eq k]; linarith
  · have hnp_le := hn_rpow_upper (by positivity) (by linarith) h1t_rel k
    rw [Real.rpow_one] at hnp_le
    have hprod_le : (n k : ℝ) ^ ((1 - t) / 3) * (1 - 6 * (r k : ℝ) ^ (-α)) ≤ (r k : ℝ) := by
      rcases le_total 0 (1 - 6 * (r k : ℝ) ^ (-α)) with hpos_sub | hneg_sub
      · exact (mul_le_mul_of_nonneg_right hnp_le hpos_sub).trans
          (by nlinarith [sq_nonneg (6 * (r k : ℝ) ^ (-α)), hr_pos k])
      · exact (mul_nonpos_of_nonneg_of_nonpos
          (Real.rpow_nonneg (hn_pos k).le _) hneg_sub).trans (hr_pos k).le
    have hR_neg_α := inv_rpow_le_two_mul_of_rpow_le_tensor α ((2 + t) / 3) (hr_pos k) (hn_pos k)
      (by positivity) (by linarith) (by rw [h1addα]; dsimp [α]; field_simp [ht_sub.ne'])
      (hn_upper_two k)
    rw [show -((2 + t) / 3) = -(2 + t) / 3 by ring] at hR_neg_α
    have hmul : (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 - t) / 3) *
        (1 - C₁ * (n k : ℝ) ^ (-(2 + t) / 3)) ≤
        (1 / 2 : ℝ) * ((n k : ℝ) ^ ((1 - t) / 3) * (1 - 6 * (r k : ℝ) ^ (-α))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by dsimp [C₁]; linarith) (Real.rpow_nonneg (hn_pos k).le _)) (by norm_num)
    rw [hdiam_eq k]; linarith [hmul, hprod_le]
  · have hr_sq_pos : 0 < (r k : ℝ) ^ 2 := sq_pos_of_pos (hr_pos k)
    have h1αt : (1 + α) * t = α - 2 := by dsimp [α]; field_simp [ht_sub.ne']; ring
    have hnt_lower : (r k : ℝ) ^ (α - 2) ≤ (n k : ℝ) ^ t := hn_rpow_lower ht0.le h1αt k
    have hnt_upper : (n k : ℝ) ^ t ≤ (r k : ℝ) ^ (α - 2) + 6 * (r k : ℝ) ^ (-2 : ℝ) := by
      have hmul := hn_rpow_upper ht0.le ht1.le h1αt k
      rw [mul_add, mul_one, show (r k : ℝ) ^ (α - 2) * (6 * (r k : ℝ) ^ (-α)) =
          6 * ((r k : ℝ) ^ (α - 2) * (r k : ℝ) ^ (-α)) by ring,
        ← Real.rpow_add (hr_pos k), show (α - 2) + -α = (-2 : ℝ) by ring] at hmul
      exact hmul
    have hM_div_lower : (r k : ℝ) ^ (α - 2) ≤ 6 * (m k : ℝ) / (r k : ℝ) ^ 2 := by
      rw [le_div_iff₀ hr_sq_pos, ← Real.rpow_natCast (r k : ℝ) 2, ← Real.rpow_add (hr_pos k),
        show α - 2 + ((2 : ℕ) : ℝ) = α by norm_num]; exact (hM_bounds k).1
    have hM_div_upper :
        6 * (m k : ℝ) / (r k : ℝ) ^ 2 ≤ (r k : ℝ) ^ (α - 2) + 6 * (r k : ℝ) ^ (-2 : ℝ) := by
      rw [div_le_iff₀ hr_sq_pos, add_mul, ← Real.rpow_natCast (r k : ℝ) 2,
        ← Real.rpow_add (hr_pos k),
        show (6 : ℝ) * (r k : ℝ) ^ (-2 : ℝ) * (r k : ℝ) ^ ((2 : ℕ) : ℝ) =
          6 * ((r k : ℝ) ^ (-2 : ℝ) * (r k : ℝ) ^ ((2 : ℕ) : ℝ)) by ring,
        ← Real.rpow_add (hr_pos k)]; norm_num; exact (hM_bounds k).2.le
    have hM_sub_nt : |6 * (m k : ℝ) / (r k : ℝ) ^ 2 - (n k : ℝ) ^ t| ≤ 6 * (r k : ℝ) ^ (-2 : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hR_neg2_le := inv_rpow_le_two_mul_of_rpow_le_tensor 2 (2 * (1 - t) / 3) (hr_pos k)
      (hn_pos k) (by positivity) (by linarith) (by rw [h1addα]; field_simp [ht_sub.ne'])
      (hn_upper_two k)
    rw [show -(2 * (1 - t) / 3) = (2 * t - 2) / 3 by ring] at hR_neg2_le
    have hnt_ge1 : (1 : ℝ) ≤ (n k : ℝ) ^ t := Real.one_le_rpow (hn_ge1 k) ht0.le
    have hR_neg2_le1 : (r k : ℝ) ^ (-2 : ℝ) ≤ 1 :=
      (Real.rpow_neg (hr_pos k).le 2).trans_le
        (inv_le_one_of_one_le₀ (Real.one_le_rpow (hr1 k) (by norm_num)))
    have hM_div_le : 6 * (m k : ℝ) / (r k : ℝ) ^ 2 ≤ 7 * (n k : ℝ) ^ t := by linarith
    have hR_neg2_mul :
        (r k : ℝ) ^ (-2 : ℝ) ≤ 2 * (n k : ℝ) ^ t * (n k : ℝ) ^ ((2 * t - 2) / 3) :=
      hR_neg2_le.trans (by
        have : 0 ≤ (n k : ℝ) ^ ((2 * t - 2) / 3) := Real.rpow_nonneg (hn_pos k).le _; nlinarith)
    have hstay := tensorPrismLex_algConn_sub_taylor (hr8 k) (hm1 k) ((n k : ℝ) ^ t)
    have hterm1 : 2 * Real.pi ^ 2 * |6 * (m k : ℝ) / (r k : ℝ) ^ 2 - (n k : ℝ) ^ t| ≤
        (24 * Real.pi ^ 2) * (n k : ℝ) ^ t * (n k : ℝ) ^ ((2 * t - 2) / 3) :=
      (mul_le_mul_of_nonneg_left (by linarith : |6 * (m k : ℝ) / (r k : ℝ) ^ 2 - (n k : ℝ) ^ t| ≤
        12 * (n k : ℝ) ^ t * (n k : ℝ) ^ ((2 * t - 2) / 3)) (by positivity)).trans_eq (by ring)
    have hterm2 :
        2 / 3 * Real.pi ^ 4 * (6 * (m k : ℝ) / (r k : ℝ) ^ 2) * (r k : ℝ) ^ (-2 : ℝ) ≤
          (28 / 3 * Real.pi ^ 4) * (n k : ℝ) ^ t * (n k : ℝ) ^ ((2 * t - 2) / 3) :=
      (by gcongr : 2 / 3 * Real.pi ^ 4 * (6 * (m k : ℝ) / (r k : ℝ) ^ 2) * (r k : ℝ) ^ (-2 : ℝ) ≤
        2 / 3 * Real.pi ^ 4 * (7 * (n k : ℝ) ^ t) * (2 * (n k : ℝ) ^ ((2 * t - 2) / 3))).trans_eq
        (by ring)
    exact hstay.trans (by dsimp [C₂]; linarith)

/-- Existence of connected regular graphs on `Fin (n k)` (`n k → ∞`) with exact diameter
`(1 / 2) * (n k) ^ (1 / 6)` and algebraic connectivity
`2 * π ^ 2 * √(n k) + O(√(n k) * (n k) ^ (-1 / 3))` (unnumbered Proposition at $t = 1 / 2$ in
Section 6.1). -/
theorem exists_connected_regular_sqrt_two_pi_sq :
    ∃ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))) (_ : ∀ k, DecidableRel (G k).Adj)
      (d : ℕ → ℕ) (C : ℝ), 0 < C ∧
      (∀ k, (G k).Connected) ∧
      (∀ k, (G k).IsRegularOfDegree (d k)) ∧
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      (∀ k, ((G k).diam : ℝ) = (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 6)) ∧
      (∀ k, |(G k).algebraicConnectivity - 2 * Real.pi ^ 2 * Real.sqrt (n k)| ≤
        C * Real.sqrt (n k) * (n k : ℝ) ^ (-(1 : ℝ) / 3)) := by
  obtain ⟨C, hC_pos, hconn, hreg, htend, hdiam, hgap⟩ := exists_tensorPrismLex_sqrt_family
  obtain ⟨G, hdec, ⟨iso⟩⟩ := comap_fin_card_iso
    (fun k ↦ tensorPrismLex (6 * (k + 2)) (6 ^ 4 * (k + 2) ^ 5)) _ (fun _ ↦ rfl)
  exact ⟨_, G, hdec, fun k ↦ 6 * (6 ^ 4 * (k + 2) ^ 5), C, hC_pos,
    fun k ↦ (iso k).connected_iff.mpr (hconn k),
    fun k ↦ isRegularOfDegree_of_iso (iso k).symm (hreg k), htend,
    fun k ↦ (diam_eq_of_iso (iso k).symm) ▸ hdiam k,
    fun k ↦ (iso k).algebraicConnectivity_eq ▸ hgap k⟩

/-- Existence of connected regular graphs on `Fin (n k)` (`n k → ∞`) for any `0 < t < 1` with
diameter `(1 / 2) * (n k) ^ ((1 - t) / 3) * (1 - O((n k) ^ (-(2 + t) / 3))) ≤ diam ≤
(1 / 2) * (n k) ^ ((1 - t) / 3)` and algebraic connectivity
`2 * π ^ 2 * (n k) ^ t + O((n k) ^ t * (n k) ^ ((2 * t - 2) / 3))`
(Proposition `\label{lexi_product}` in Section 6.1). -/
theorem exists_connected_regular_two_pi_sq_of_t {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))) (_ : ∀ k, DecidableRel (G k).Adj)
      (d : ℕ → ℕ) (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧
      (∀ k, (G k).Connected) ∧
      (∀ k, (G k).IsRegularOfDegree (d k)) ∧
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      (∀ k, ((G k).diam : ℝ) ≤ (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 - t) / 3)) ∧
      (∀ k, (1 / 2 : ℝ) * (n k : ℝ) ^ ((1 - t) / 3) *
          (1 - C₁ * (n k : ℝ) ^ (-(2 + t) / 3)) ≤ ((G k).diam : ℝ)) ∧
      (∀ k, |(G k).algebraicConnectivity - 2 * Real.pi ^ 2 * (n k : ℝ) ^ t| ≤
        C₂ * (n k : ℝ) ^ t * (n k : ℝ) ^ ((2 * t - 2) / 3)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hconn, hreg, htend, hdiam_u, hdiam_l, hgap⟩ :=
    exists_tensorPrismLex_family_of_t ht0 ht1
  let r : ℕ → ℕ := fun k ↦ 2 * (k + 4)
  let m : ℕ → ℕ := fun k ↦ Nat.ceil ((r k : ℝ) ^ ((2 + t) / (1 - t)) / 6)
  obtain ⟨G, hdec, ⟨iso⟩⟩ := comap_fin_card_iso (fun k ↦ tensorPrismLex (r k) (m k)) _ (fun _ ↦ rfl)
  exact ⟨_, G, hdec, fun k ↦ 6 * m k, C₁, C₂, hC₁, hC₂,
    fun k ↦ (iso k).connected_iff.mpr (hconn k),
    fun k ↦ isRegularOfDegree_of_iso (iso k).symm (hreg k), htend,
    fun k ↦ (diam_eq_of_iso (iso k).symm) ▸ hdiam_u k,
    fun k ↦ (diam_eq_of_iso (iso k).symm) ▸ hdiam_l k,
    fun k ↦ (iso k).algebraicConnectivity_eq ▸ hgap k⟩

end AsymptoticFamilies

end Papers.arxiv_2107_14421

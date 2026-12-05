module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "A four-mean
   theorem and its application to pseudospectra", arXiv:2109.14472,
   https://arxiv.org/abs/2109.14472. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Erase
public import Papers.arxiv_2109_14472.Sharpness

import PaperLib.LinearAlgebra.JordanNormalForm.Basic
import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Coprime.Basic
import Papers.arxiv_2109_14472.FourMean
import Papers.arxiv_2109_14472.MatrixSimilarity
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Strict Norm Inequality for Matrices with Super-Identical Pseudospectra

This module formalizes Section 4 ("Super-identical pseudospectra") and the main theorem from
Section 1 of Thomas Ransford and Nathan Walsh, *"A four-mean theorem and its application to
pseudospectra"* (`arXiv:2109.14472`, `paper_v6.tex`).

Given $N \times N$ complex matrices $A$ and $B$ with super-identical pseudospectra and any complex
polynomial $p$, the squared singular values $s_j(p(A))^2$ and $s_j(p(B))^2$ satisfy the three
elementary symmetric relations:
1. equal sums $\sum_{j} s_j(p(A))^2 = \sum_{j} s_j(p(B))^2$ (via the polynomial Frobenius identity);
2. equal products $\prod_{j} s_j(p(A))^2 = \prod_{j} s_j(p(B))^2$ (via similarity of $A$ and $B$);
3. equal $(N - 1)$-st elementary symmetric sums
   $\sum_{k} \prod_{j \ne k} s_j(p(A))^2 = \sum_{k} \prod_{j \ne k} s_j(p(B))^2$, proved first when
   $p(A)$ is invertible via Bézout coprimality with the characteristic polynomial of $A$ and then
   for general $p$ by perturbing $p$ to $p + \varepsilon$ as $\varepsilon \to 0^+$.

Combining these three relations with the four-mean theorem for $N \ge 4$ yields the strict
operator-norm bound $\|p(A)\| < \sqrt{N - 2} \, \|p(B)\|$ whenever $p(A)$ and $p(B)$ do not both
vanish, since equality would force $p(A)$ and $p(B)$ to have unequal ranks ($1$ versus $\ge 2$).
Pairing this inequality with the explicit $4 \times 4$ sharpness family establishes the full
sharpness theorem.

## Main declarations

- `Papers.arxiv_2109_14472.superIdentical_singularValues_sq_means`: equality of the sum, product,
  and leave-one-out products of squared singular values of `Polynomial.aeval A p` and
  `Polynomial.aeval B p` for every `N : ℕ` and `p : Polynomial ℂ`.
- `Papers.arxiv_2109_14472.norm_aeval_lt_sqrt_sub_two_mul`: the strict norm inequality
  `‖Polynomial.aeval A p‖ < Real.sqrt ((N : ℝ) - 2) * ‖Polynomial.aeval B p‖` for `N ≥ 4`
  unless `Polynomial.aeval A p = 0 ∧ Polynomial.aeval B p = 0`.
- `Papers.arxiv_2109_14472.norm_aeval_lt_sqrt_sub_two_mul_thm`: full main theorem pairing the
  strict norm inequality for `N ≥ 4` with optimality of the constant `√2` in dimension `N = 4`.

## Source correspondence

Corresponds to `paper_v6.tex`:
- Section ``, `` (``–``,
  generalized to all `N : ℕ`): `superIdentical_singularValues_sq_means`.
- Section `` & Section ``, Eq. ``:
  `norm_aeval_lt_sqrt_sub_two_mul`.
- Section ``, ``: `norm_aeval_lt_sqrt_sub_two_mul_thm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_14472

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Singular-value mean identities for polynomials of super-identical matrices -/

private lemma sum_prod_erase_eq_prod_mul_sum_inv {N : ℕ} (a : Fin N → ℝ) (ha : ∀ j, a j ≠ 0) :
    ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k, a j = (∏ j, a j) * ∑ k : Fin N, (a k)⁻¹ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ k), mul_assoc,
    mul_comm (∏ j ∈ Finset.univ.erase k, a j) (a k)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (ha k), one_mul]

private lemma isCoprime_aeval_charpoly_of_isUnit {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} {p : Polynomial ℂ}
    (hunit : IsUnit (Polynomial.aeval A p)) :
    IsCoprime p A.charpoly := by
  have hdet : (Polynomial.aeval A p).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have heval : ∀ μ ∈ A.charpoly.roots, p.eval μ ≠ 0 :=
    fun μ hμ ↦ Matrix.eval_ne_zero_of_det_aeval_ne_zero A p hdet hμ
  have hcop_root : ∀ μ ∈ A.charpoly.roots, IsCoprime p (Polynomial.X - Polynomial.C μ) := by
    intro μ hμ
    have hdvd : Polynomial.X - Polynomial.C μ ∣ p - Polynomial.C (p.eval μ) :=
      Polynomial.X_sub_C_dvd_sub_C_eval
    obtain ⟨u, hu⟩ := hdvd
    refine ⟨Polynomial.C (p.eval μ)⁻¹, -(Polynomial.C (p.eval μ)⁻¹ * u), ?_⟩
    have hp_sub : p - (Polynomial.X - Polynomial.C μ) * u = Polynomial.C (p.eval μ) := by
      rw [← hu]
      ring
    calc
      Polynomial.C (p.eval μ)⁻¹ * p +
          -(Polynomial.C (p.eval μ)⁻¹ * u) * (Polynomial.X - Polynomial.C μ)
        = Polynomial.C (p.eval μ)⁻¹ * (p - (Polynomial.X - Polynomial.C μ) * u) := by ring
      _ = Polynomial.C (p.eval μ)⁻¹ * Polynomial.C (p.eval μ) := by rw [hp_sub]
      _ = Polynomial.C ((p.eval μ)⁻¹ * p.eval μ) := (Polynomial.C_mul).symm
      _ = 1 := by rw [inv_mul_cancel₀ (heval μ hμ), Polynomial.C_1]
  have hcop_multiset : ∀ s : Multiset ℂ,
      (∀ μ ∈ s, IsCoprime p (Polynomial.X - Polynomial.C μ)) →
      IsCoprime p (s.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      simpa using isCoprime_one_right
    | cons μ s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (hs μ (Multiset.mem_cons_self _ _)).mul_right
        (ih fun ν hν ↦ hs ν (Multiset.mem_cons_of_mem hν))
  rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic A)]
  exact hcop_multiset A.charpoly.roots hcop_root

private lemma sum_erase_sq_singularValues_eq_of_isUnit {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (h : HasSuperIdenticalPseudospectra A B)
    (p : Polynomial ℂ) (hunit : IsUnit (Polynomial.aeval A p))
    (hprod :
      ∏ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval A p)).singularValues j ^ 2 =
        ∏ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval B p)).singularValues j ^ 2) :
    ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k,
        (Matrix.toEuclideanLin (Polynomial.aeval A p)).singularValues j ^ 2 =
      ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k,
        (Matrix.toEuclideanLin (Polynomial.aeval B p)).singularValues j ^ 2 := by
  obtain ⟨q, r, hqr⟩ := isCoprime_aeval_charpoly_of_isUnit hunit
  have hA_ch : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
  have hB_ch : Polynomial.aeval B A.charpoly = 0 := by
    rw [h.isSimilar.charpoly_eq, Matrix.aeval_self_charpoly B]
  have hinv_rel (M : Matrix (Fin N) (Fin N) ℂ) (hch : Polynomial.aeval M A.charpoly = 0) :
      Polynomial.aeval M p * Polynomial.aeval M q = 1 ∧
        Polynomial.aeval M q * Polynomial.aeval M p = 1 := by
    have h1 := congrArg (Polynomial.aeval M) hqr
    simp only [map_add, map_mul, map_one, hch, mul_zero, add_zero] at h1
    have hqr' : p * q + r * A.charpoly = 1 := by rwa [mul_comm q p] at hqr
    have h2 := congrArg (Polynomial.aeval M) hqr'
    simp only [map_add, map_mul, map_one, hch, mul_zero, add_zero] at h2
    exact ⟨h2, h1⟩
  obtain ⟨hApq, hAqp⟩ := hinv_rel A hA_ch
  obtain ⟨hBpq, hBqp⟩ := hinv_rel B hB_ch
  let uA : GL (Fin N) ℂ := ⟨Polynomial.aeval A p, Polynomial.aeval A q, hApq, hAqp⟩
  let uB : GL (Fin N) ℂ := ⟨Polynomial.aeval B p, Polynomial.aeval B q, hBpq, hBqp⟩
  have hsum_q := h.sum_sq_singularValues_aeval q
  have hsum_inv (u : GL (Fin N) ℂ) :
      ∑ j : Fin N, (Matrix.toEuclideanLin u.inv).singularValues j ^ 2 =
        ∑ j : Fin N, ((Matrix.toEuclideanLin u.val).singularValues j ^ 2)⁻¹ := by
    have h1 : ∀ j : Fin N,
        (Matrix.toEuclideanLin u.inv).singularValues j ^ 2 =
          ((Matrix.toEuclideanLin u.val).singularValues j.rev ^ 2)⁻¹ := by
      intro j
      change (Matrix.toEuclideanLin
          ((u⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)).singularValues j ^ 2 = _
      rw [Matrix.singularValues_inv u j, inv_pow]
    simp_rw [h1]
    let revEquiv : Fin N ≃ Fin N := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    exact Equiv.sum_comp revEquiv
      (fun j : Fin N ↦ ((Matrix.toEuclideanLin u.val).singularValues j ^ 2)⁻¹)
  have hinv_eq :
      ∑ j : Fin N, ((Matrix.toEuclideanLin (Polynomial.aeval A p)).singularValues j ^ 2)⁻¹ =
        ∑ j : Fin N, ((Matrix.toEuclideanLin (Polynomial.aeval B p)).singularValues j ^ 2)⁻¹ := by
    rw [← hsum_inv uA, ← hsum_inv uB]
    exact hsum_q
  have hnzA : ∀ j : Fin N,
      (Matrix.toEuclideanLin (Polynomial.aeval A p)).singularValues j ^ 2 ≠ 0 :=
    fun j ↦ pow_ne_zero 2 (Matrix.singularValues_pos_of_mem_gl uA j).ne'
  have hnzB : ∀ j : Fin N,
      (Matrix.toEuclideanLin (Polynomial.aeval B p)).singularValues j ^ 2 ≠ 0 :=
    fun j ↦ pow_ne_zero 2 (Matrix.singularValues_pos_of_mem_gl uB j).ne'
  rw [sum_prod_erase_eq_prod_mul_sum_inv _ hnzA, sum_prod_erase_eq_prod_mul_sum_inv _ hnzB,
    hprod, hinv_eq]

private lemma continuous_singularValues_aeval_add_real {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (p : Polynomial ℂ) (j : Fin N) :
    Continuous (fun ε : ℝ ↦
      (Matrix.toEuclideanLin
        (Polynomial.aeval M (p + Polynomial.C (ε : ℂ)))).singularValues j) := by
  have hnorm_one : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
      LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    refine LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun x ↦ ?_) 0
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [Metric.continuous_iff]
  intro ε₀ δ hδ
  refine ⟨δ, hδ, fun {ε} hε ↦ ?_⟩
  rw [Real.dist_eq] at hε ⊢
  let T₁ := Matrix.toEuclideanLin (Polynomial.aeval M (p + Polynomial.C (ε : ℂ)))
  let T₂ := Matrix.toEuclideanLin (Polynomial.aeval M (p + Polynomial.C (ε₀ : ℂ)))
  have hsub : T₁ - T₂ =
      Matrix.toEuclideanLin (((ε : ℂ) - (ε₀ : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    dsimp [T₁, T₂]
    rw [← map_sub]
    congr 1
    simp only [map_add, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      add_sub_add_left_eq_sub, ← sub_smul]
  calc
    |T₁.singularValues j - T₂.singularValues j|
      ≤ ‖LinearMap.toContinuousLinearMap (T₁ - T₂)‖ :=
          LinearMap.abs_singularValues_sub_singularValues_le T₁ T₂ j
    _ = ‖((ε : ℂ) - (ε₀ : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)‖ := by
          rw [hsub]
          exact (Matrix.l2_opNorm_def _).symm
    _ = ‖(ε : ℂ) - (ε₀ : ℂ)‖ * ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ := norm_smul _ _
    _ ≤ |ε - ε₀| * 1 := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hnorm_one (abs_nonneg _)
    _ = |ε - ε₀| := mul_one _
    _ < δ := hε

/-- **Elementary symmetric relations for singular values**: if `A` and `B` are complex `N × N`
matrices with super-identical pseudospectra, then for every complex polynomial `p`, the squared
singular values of `Polynomial.aeval A p` and `Polynomial.aeval B p` have equal sums, equal
products, and equal leave-one-out products. -/
theorem superIdentical_singularValues_sq_means {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : HasSuperIdenticalPseudospectra A B) (p : Polynomial ℂ) :
    (∑ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval A p)).singularValues j ^ 2 =
      ∑ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval B p)).singularValues j ^ 2) ∧
    (∏ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval A p)).singularValues j ^ 2 =
      ∏ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval B p)).singularValues j ^ 2) ∧
    (∑ k : Fin N, ∏ j ∈ Finset.univ.erase k,
        (Matrix.toEuclideanLin (Polynomial.aeval A p)).singularValues j ^ 2 =
      ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k,
        (Matrix.toEuclideanLin (Polynomial.aeval B p)).singularValues j ^ 2) := by
  have hpart1 :
      ∑ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval A p)).singularValues j ^ 2 =
        ∑ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval B p)).singularValues j ^ 2 :=
    h.sum_sq_singularValues_aeval p
  have hpart2 : ∀ q : Polynomial ℂ,
      ∏ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval A q)).singularValues j ^ 2 =
        ∏ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval B q)).singularValues j ^ 2 := by
    intro q
    rw [Finset.prod_pow, Finset.prod_pow,
      Matrix.prod_singularValues_eq_norm_det (Polynomial.aeval A q),
      Matrix.prod_singularValues_eq_norm_det (Polynomial.aeval B q),
      (h.isSimilar.aeval q).det_eq]
  refine ⟨hpart1, hpart2 p, ?_⟩
  let f : Matrix (Fin N) (Fin N) ℂ → ℝ → ℝ := fun M ε ↦
    ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k,
      (Matrix.toEuclideanLin (Polynomial.aeval M (p + Polynomial.C (ε : ℂ)))).singularValues j ^ 2
  have hcont_prod (M : Matrix (Fin N) (Fin N) ℂ) (s : Finset (Fin N)) :
      Continuous (fun ε : ℝ ↦ ∏ j ∈ s,
        (Matrix.toEuclideanLin (Polynomial.aeval M (p + Polynomial.C (ε : ℂ)))).singularValues
          j ^ 2) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert j s hjs ih =>
      simp_rw [Finset.prod_insert hjs]
      exact ((continuous_singularValues_aeval_add_real M p j).pow 2).mul ih
  have hf_cont (M : Matrix (Fin N) (Fin N) ℂ) : Continuous (f M) := by
    classical
    have hsum : ∀ t : Finset (Fin N), Continuous (fun ε : ℝ ↦ ∑ k ∈ t,
        ∏ j ∈ Finset.univ.erase k,
          (Matrix.toEuclideanLin (Polynomial.aeval M (p + Polynomial.C (ε : ℂ)))).singularValues
            j ^ 2) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert k s hks ih =>
        simp_rw [Finset.sum_insert hks]
        exact (hcont_prod M (Finset.univ.erase k)).add ih
    exact hsum Finset.univ
  have hev_eval : ∀ μ : ℂ,
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), (p + Polynomial.C (ε : ℂ)).eval μ ≠ 0 := by
    intro μ
    by_cases hμ : p.eval μ = 0
    · refine Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
      simp [hμ, hε.ne']
    · have hcont : Continuous (fun ε : ℝ ↦ (p + Polynomial.C (ε : ℂ)).eval μ) := by
        simp only [Polynomial.eval_add, Polynomial.eval_C]
        exact continuous_const.add Complex.continuous_ofReal
      exact nhdsWithin_le_nhds (hcont.continuousAt.eventually_ne (by simpa using hμ))
  have hev_all : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ μ ∈ A.charpoly.roots.toFinset, (p + Polynomial.C (ε : ℂ)).eval μ ≠ 0 := by
    classical
    induction A.charpoly.roots.toFinset using Finset.induction_on with
    | empty =>
      exact Filter.Eventually.of_forall fun _ _ hmem ↦ (Finset.notMem_empty _ hmem).elim
    | @insert μ s _ ih =>
      refine ((hev_eval μ).and ih).mono fun ε ⟨hμ, hs⟩ ν hν ↦ ?_
      rcases Finset.mem_insert.mp hν with rfl | hνs
      · exact hμ
      · exact hs ν hνs
  have hev_eq : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), f A ε = f B ε := by
    refine hev_all.mono fun ε hε ↦ ?_
    have hdet_ne : (Polynomial.aeval A (p + Polynomial.C (ε : ℂ))).det ≠ 0 := by
      rw [Matrix.det_aeval_eq_prod_roots_charpoly]
      refine Multiset.prod_ne_zero ?_
      intro hz
      obtain ⟨μ, hμ, hμ0⟩ := Multiset.mem_map.mp hz
      exact hε μ (Multiset.mem_toFinset.mpr hμ) hμ0
    have hunit : IsUnit (Polynomial.aeval A (p + Polynomial.C (ε : ℂ))) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    exact sum_erase_sq_singularValues_eq_of_isUnit h (p + Polynomial.C (ε : ℂ)) hunit
      (hpart2 (p + Polynomial.C (ε : ℂ)))
  have htA : Filter.Tendsto (f A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f A 0)) :=
    (hf_cont A).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htB : Filter.Tendsto (f B) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f B 0)) :=
    (hf_cont B).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq0 : f A 0 = f B 0 := tendsto_nhds_unique (htA.congr' hev_eq) htB
  simpa [f] using heq0

/-! ### Strict operator-norm inequality and sharpness theorem -/

private lemma sup'_sq_singularValues_eq_norm_sq {N : ℕ} (hN : 0 < N)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun j : Fin N ↦ (Matrix.toEuclideanLin M).singularValues j ^ 2) =
      ‖M‖ ^ 2 := by
  have h0 : ‖M‖ = (Matrix.toEuclideanLin M).singularValues 0 := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
      LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  rw [h0]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    exact pow_le_pow_left₀ ((Matrix.toEuclideanLin M).singularValues_nonneg _)
      ((Matrix.toEuclideanLin M).singularValues_antitone (Nat.zero_le _)) 2
  · exact Finset.le_sup' (fun j : Fin N ↦ (Matrix.toEuclideanLin M).singularValues j ^ 2)
      (Finset.mem_univ ⟨0, hN⟩)

private lemma finrank_range_toEuclideanLin_eq_of_isSimilar {N : ℕ}
    {X Y : Matrix (Fin N) (Fin N) ℂ} (hsim : Matrix.IsSimilar X Y) :
    Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin X)) =
      Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin Y)) := by
  let e : EuclideanSpace ℂ (Fin N) ≃ₗ[ℂ] (Fin N → ℂ) := WithLp.linearEquiv 2 ℂ (Fin N → ℂ)
  have hconj (M : Matrix (Fin N) (Fin N) ℂ) : e.conj (Matrix.toEuclideanLin M) = M.mulVecLin := by
    ext v i
    rfl
  have hker_eq (M : Matrix (Fin N) (Fin N) ℂ) :
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin M)) =
        Module.finrank ℂ (LinearMap.ker M.mulVecLin) := by
    rw [← hconj M, LinearEquiv.finrank_ker_conj]
  have hrkX := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin X)
  have hrkY := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin Y)
  have hkerXY :
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin X)) =
        Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin Y)) := by
    rw [hker_eq X, hker_eq Y]
    exact hsim.finrank_ker_eq
  omega

/-- **Strict polynomial norm bound for super-identical pseudospectra**: for `N ≥ 4`, if `A` and `B`
are complex `N × N` matrices with super-identical pseudospectra and `p` is a complex polynomial
such that `Polynomial.aeval A p` and `Polynomial.aeval B p` are not both zero, then
`‖Polynomial.aeval A p‖ < Real.sqrt ((N : ℝ) - 2) * ‖Polynomial.aeval B p‖`. -/
theorem norm_aeval_lt_sqrt_sub_two_mul {N : ℕ} (hN : 4 ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℂ} (h : HasSuperIdenticalPseudospectra A B)
    (p : Polynomial ℂ) (hne : ¬ (Polynomial.aeval A p = 0 ∧ Polynomial.aeval B p = 0)) :
    ‖Polynomial.aeval A p‖ < Real.sqrt ((N : ℝ) - 2) * ‖Polynomial.aeval B p‖ := by
  have hN0 : 0 < N := by omega
  have hN2_nonneg : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  let pA := Polynomial.aeval A p
  let pB := Polynomial.aeval B p
  let x : Fin N → ℝ := fun j ↦ (Matrix.toEuclideanLin pA).singularValues j ^ 2
  let y : Fin N → ℝ := fun j ↦ (Matrix.toEuclideanLin pB).singularValues j ^ 2
  obtain ⟨hsum, hprod, hharm⟩ := superIdentical_singularValues_sq_means h p
  obtain ⟨hle_sup, heq_iff⟩ :=
    fourMeanTheorem hN x y (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hsum hprod hharm
  rw [sup'_sq_singularValues_eq_norm_sq hN0 pA, sup'_sq_singularValues_eq_norm_sq hN0 pB]
    at hle_sup heq_iff
  have hle : ‖pA‖ ≤ Real.sqrt ((N : ℝ) - 2) * ‖pB‖ := by
    have hsq : ‖pA‖ ^ 2 ≤ (Real.sqrt ((N : ℝ) - 2) * ‖pB‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN2_nonneg]
      exact hle_sup
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have heq_sq : ‖pA‖ ^ 2 = ((N : ℝ) - 2) * ‖pB‖ ^ 2 := by
    calc
      ‖pA‖ ^ 2 = (Real.sqrt ((N : ℝ) - 2) * ‖pB‖) ^ 2 := by rw [heq]
      _ = ((N : ℝ) - 2) * ‖pB‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hN2_nonneg]
  obtain ⟨c, hc0, σ, τ, hσ, hτ⟩ := heq_iff.mp heq_sq
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · have hA0 : pA = 0 := by
      have hx0 : x (σ (σ.symm ⟨0, hN0⟩)) = 0 := by rw [hσ (σ.symm ⟨0, hN0⟩)]; simp
      rw [Equiv.apply_symm_apply] at hx0
      have hsv0 : (Matrix.toEuclideanLin pA).singularValues 0 = 0 := sq_eq_zero_iff.mp hx0
      have hnorm0 : ‖pA‖ = 0 := by
        rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
          LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
        exact hsv0
      exact norm_eq_zero.mp hnorm0
    have hB0 : pB = 0 := by
      have hy0 : y (τ (τ.symm ⟨0, hN0⟩)) = 0 := by rw [hτ (τ.symm ⟨0, hN0⟩)]; simp
      rw [Equiv.apply_symm_apply] at hy0
      have hsv0 : (Matrix.toEuclideanLin pB).singularValues 0 = 0 := sq_eq_zero_iff.mp hy0
      have hnorm0 : ‖pB‖ = 0 := by
        rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
          LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
        exact hsv0
      exact norm_eq_zero.mp hnorm0
    exact hne ⟨hA0, hB0⟩
  · have hB_lt : ∀ k : Fin N, k ≠ ⟨N - 2, by omega⟩ → k ≠ ⟨N - 1, by omega⟩ →
        (τ k : ℕ) < Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin pB)) := by
      intro k hk1 hk2
      rw [← LinearMap.singularValues_pos_iff_lt_finrank_range]
      have hyk : y (τ k) = c := by simp [hτ k, hk1, hk2]
      exact lt_of_le_of_ne ((Matrix.toEuclideanLin pB).singularValues_nonneg _) fun h0 ↦ by
        have hsq0 : y (τ k) = 0 := by dsimp [y]; rw [← h0]; norm_num
        linarith
    have hB0_lt : (τ ⟨0, hN0⟩ : ℕ) <
        Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin pB)) :=
      hB_lt ⟨0, hN0⟩ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    have hB1_lt : (τ ⟨1, by omega⟩ : ℕ) <
        Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin pB)) :=
      hB_lt ⟨1, by omega⟩ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    have hne_val : (τ ⟨0, hN0⟩ : ℕ) ≠ (τ ⟨1, by omega⟩ : ℕ) := by
      intro heq_val
      have h01 : (⟨0, hN0⟩ : Fin N) = ⟨1, by omega⟩ := τ.injective (Fin.ext heq_val)
      simp [Fin.ext_iff] at h01
    have hrankB_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin pB)) := by
      omega
    have hrankA_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin pA)) := by
      rw [finrank_range_toEuclideanLin_eq_of_isSimilar (h.isSimilar.aeval p)]
      exact hrankB_ge2
    have hA_eq0 : ∀ k : Fin N, (k : ℕ) < 2 → σ.symm k = ⟨0, hN0⟩ := by
      intro k hk2
      have hpos : 0 < (Matrix.toEuclideanLin pA).singularValues k :=
        (LinearMap.singularValues_pos_iff_lt_finrank_range (Matrix.toEuclideanLin pA)).mpr
          (hk2.trans_le hrankA_ge2)
      by_contra hne0
      have hxk : x k = 0 := by simpa [hne0] using hσ (σ.symm k)
      have hzero : (Matrix.toEuclideanLin pA).singularValues k = 0 := sq_eq_zero_iff.mp hxk
      exact hpos.ne' hzero
    have h0_lt : ((⟨0, hN0⟩ : Fin N) : ℕ) < 2 := by simp
    have h1_lt : ((⟨1, by omega⟩ : Fin N) : ℕ) < 2 := by simp
    have h01 : (⟨0, hN0⟩ : Fin N) = ⟨1, by omega⟩ :=
      σ.symm.injective ((hA_eq0 ⟨0, hN0⟩ h0_lt).trans (hA_eq0 ⟨1, by omega⟩ h1_lt).symm)
    simp [Fin.ext_iff] at h01

/-- **Main pseudospectra norm theorem**: for `N ≥ 4` and complex `N × N` matrices `A, B` with
super-identical pseudospectra, `‖Polynomial.aeval A p‖ < Real.sqrt ((N : ℝ) - 2) *
‖Polynomial.aeval B p‖` holds for every polynomial `p` unless `Polynomial.aeval A p = 0` and
`Polynomial.aeval B p = 0`. Moreover, the constant `Real.sqrt ((N : ℝ) - 2)` is sharp in dimension
`N = 4`. -/
theorem norm_aeval_lt_sqrt_sub_two_mul_thm :
    (∀ {N : ℕ}, 4 ≤ N → ∀ {A B : Matrix (Fin N) (Fin N) ℂ},
      HasSuperIdenticalPseudospectra A B → ∀ p : Polynomial ℂ,
        ¬ (Polynomial.aeval A p = 0 ∧ Polynomial.aeval B p = 0) →
          ‖Polynomial.aeval A p‖ < Real.sqrt ((N : ℝ) - 2) * ‖Polynomial.aeval B p‖) ∧
    (∀ ε : ℝ, 0 < ε → ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, ∃ p : Polynomial ℂ,
      HasSuperIdenticalPseudospectra A B ∧
        (Real.sqrt ((4 : ℝ) - 2) - ε) * ‖Polynomial.aeval B p‖ < ‖Polynomial.aeval A p‖) :=
  ⟨fun hN _ _ h p hne ↦ norm_aeval_lt_sqrt_sub_two_mul hN h p hne, by
    simpa only [show ((4 : ℝ) - 2) = 2 by norm_num] using
      norm_aeval_lt_sqrt_sub_two_mul_sharp_four⟩

end Papers.arxiv_2109_14472
